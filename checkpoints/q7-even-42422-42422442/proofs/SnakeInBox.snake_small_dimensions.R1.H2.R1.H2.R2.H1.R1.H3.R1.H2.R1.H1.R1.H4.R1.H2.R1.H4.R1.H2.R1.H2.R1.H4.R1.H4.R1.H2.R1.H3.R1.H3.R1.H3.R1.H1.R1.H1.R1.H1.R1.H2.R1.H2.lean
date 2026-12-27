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
private def s35179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 1153052360450097232) (lf 57349)) (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 95665565155374) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 1044951124644003900) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1409144) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 954876378753957966) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 8560027915313891016712) (lf 8121032777) (lf 8121032777))) (node (node (lf 96216999387275) (lf 9664225296) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089970077883973778) (lf 138552156323916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8781650092566125297806) (lf 950349690858405902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 893033) (lf 6936777493816350752788) (lf 893033) (lf 893033))) (node (node (lf 117110136283283) (lf 1144026468625399884) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 900806794946347038) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023635) (lf 140752454975524) (lf 2023635) (lf 2023635)) (node (lf 14020088513050675216444) (lf 1153049059365027882) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1204363) (lf 3277089) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 9298023803242437673012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1062972120357503038) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 4228243471) (lf 12080070708) (lf 4228243471) (lf 4228243471)) (node (lf 8634004080183119200394) (lf 950350789967396872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 8707718961494147710984) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 12215148598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170917) (lf 139654889193596) (lf 12148170917) (lf 12148170917)) (node (lf 5436448785) (lf 1062965520066510862) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 7674593222366639472676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671562903) (lf 105562780467216) (lf 10671562903) (lf 10671562903)) (node (lf 1423205656265465908) (lf 810743593928343592) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 8120901705) (lf 1062972118746890278) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131228) (lf 8707800049377184710706) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 109961766567966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 918834385984782390) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1071972723750453328) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746023) (lf 12214599734) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 1044957718224109576) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1153019370537369612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957261) (lf 1597560) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 954857689606422558) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 1004410478975811604) (lf 1990867) (lf 1990867)) (node (lf 8523817079) (lf 1153025969217847332) (lf 8523817079) (lf 8523817079))) (node (node (lf 972861642219094152) (lf 864770297587630096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956087) (lf 6442926120) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 1044951123436044330) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204578889919) (lf 1153035866433257532) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 13825065000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 140753327775852) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532497) (lf 116561118134336) (lf 532497) (lf 532497)) (node (lf 61028331806735) (lf 1004406080392364044) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 7010609502809062080526) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422724115) (lf 139651064365182) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 7527091324072197799966) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 950362886474530852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523849851) (lf 8560136018197622521894) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579601) (lf 864770299735310352) (lf 2080579601) (lf 2080579601)) (node (lf 106115691372703) (lf 819754099771097140) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 950373882530496562) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1153049060707205182) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 1153052362060709992) (lf 155655)) (node (lf 55528894308389) (lf 112160387203096) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575613) (lf 9371810776238875213870) (lf 12953575613) (lf 12953575613)) (node (lf 843877) (lf 1071972722408276028) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3375433) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 100067235512366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 1135023662652194900) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 8560036922513145774088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431687) (lf 10939990040) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834773) (lf 13825409102) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 1004396184921784334) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 8707709960891962720276) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 13087211616) (lf 117110136283269) (lf 117110136283269)) (node (lf 67624193450027) (lf 9298077834343338311710) (lf 67624193450027) (lf 67624193450027)) (node (lf 1826967) (lf 1004400584578973734) (lf 1826967) (lf 1826967)) (node (lf 141304224768189) (lf 1153055656434892842) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 9298023787849274884120) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 954862083492184116) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1099000917376532542) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3490135) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 113261777895476) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 950357387037261832) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842271574514024582) (lf 12886237248) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702322573477) (lf 86865311236126) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 1098994317085540366) (lf 6510223377) (lf 6510223377)) (node (lf 112434676543674628493180980) (lf 1153014974101405732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 116557896908816) (lf 12282159251) (lf 12282159251)) (node (lf 139100905971885) (lf 1135002771930857512) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564368537) (lf 1099000915765919782) (lf 14564368537) (lf 14564368537)) (node (lf 9335178535360133824700) (lf 1153052358436831282) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 10603986974) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 100063611977782) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1062977069569114216) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 12885426234) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 1071979315988381704) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1153029266142167052) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 663569) (lf 17046986878) (lf 663569) (lf 663569)) (node (lf 11437512784544503578646) (lf 783713203023888414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 1062965520469164052) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 9003056033251550101540) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 1134986279256391696) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 105559559241768) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056413) (lf 1071979318270083114) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 1153049060572987452) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981860438178) (lf 16912449576) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 140753462091886) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439150206995) (lf 139650862661696) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644900102929465358) (lf 950373879980359692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 1153024868229808142) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12013723795) (lf 954870335600754742) (lf 12013723795) (lf 12013723795)) (node (lf 12282405017) (lf 9297978755151535980574) (lf 12282405017) (lf 12282405017)) (node (lf 974937) (lf 950367284521107492) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 1153025969352065062) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509813777) (lf 7527172381168909221904) (lf 6509813777) (lf 6509813777)) (node (lf 140200686117023) (lf 112161729380410) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1071972721737187378) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 9003083069142965534782) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1153055660864077932) (lf 1138821)) (node (lf 10773348921001831055364) (lf 10201530392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 1135002771931463726) (lf 565315) (lf 565315)) (node (lf 876647) (lf 140750105501756) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3391821) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 950336496316022792) (lf 5302231115) (lf 5302231115)) (node (lf 15638249672) (lf 7674647250169005228040) (lf 15638249672) (lf 15638249672))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 14228062292) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465225) (lf 1004406080526581774) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 1153035863748902932) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 684626310882066448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550600218) (lf 954849990474891294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 1004407181648838694) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304224719085) (lf 8781496953679609561138) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 83570937561112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 1144013269855109172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1062972120760156228) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 138550545711156) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 950363984107126792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 9003056017858387312648) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220149) (lf 927828389891735582) (lf 16443220149) (lf 16443220149)) (node (lf 114912724066449) (lf 950350790772703252) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664330421) (lf 9002812838871671652388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 139647641436176) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681516) (lf 900818886352863272) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761931) (lf 950362886877184042) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 8781505966376422457404) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 1409064) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 1135012667535654970) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1099005866588143720) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006482650996740) (lf 3309941) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 4362461225) (lf 14227767354) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 140752454746120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1153052355886694412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 109964249595944) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388631) (lf 7527082316872943042590) (lf 12282388631) (lf 12282388631)) (node (lf 134704738771141) (lf 1099000914557960212) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280365750) (lf 1153055656032239652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 86441664369572064459407374) (lf 927836090902626320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 954875276826345512) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 140752455024682) (lf 1826971) (lf 1826971)) (node (lf 17249059068) (lf 1153052359107919932) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 12215222326) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 9298113881832055013440) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 92487031301390908245950482) (lf 13422559304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 1062965519932293132) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 6567779561946705330196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46730922074117) (lf 109964249792584) (lf 46730922074117) (lf 46730922074117)) (node (lf 12886393012) (lf 927828389891883038) (lf 12886393012) (lf 12886393012)) (node (lf 974871) (lf 1044957720103157796) (lf 974871) (lf 974871)) (node (lf 1144052860663513322) (lf 1153049059096592422) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 6510092313) (lf 918813495263854608) (lf 6510092313) (lf 6510092313)) (node (lf 140200551768223) (lf 954875282731991116) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353237) (lf 140751649783858) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 1153035866970128452) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 83569326489624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 98962489425972) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 1004410481794383934) (lf 876611) (lf 876611))) (node (node (lf 900799099506311300) (lf 3490127) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 11677925422) (lf 7449468971) (lf 7449468971)) (node (lf 15772262603) (lf 950340894362599432) (lf 15772262603) (lf 15772262603)) (node (lf 8255283307) (lf 8560136001704948105224) (lf 8255283307) (lf 8255283307))) (node (node (lf 113810124955783) (lf 1409187) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 16912449632) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1004410478573158414) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 1153052356423565332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 95667175669776) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1144001175227203614) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385241) (lf 1004417077253636134) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527069) (lf 8707718984583891894322) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 98966650126366) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 1135007169977466934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 140752455237700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 109963377180726) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 950373879711924232) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501029) (lf 9003083039456151584776) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 786467) (lf 5435957263) (lf 5435957263)) (node (lf 134702859460757) (lf 1134993975837786142) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912656949392) (lf 950362885400789012) (lf 114912656949392) (lf 114912656949392)) (node (lf 1103514964915290292) (lf 8560136017098110894116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893321) (lf 711647909854298128) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244511) (lf 100062001020968) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 950367284923760682) (lf 1007699) (lf 1007699)) (node (lf 141304358985967) (lf 1153029269363392572) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 475176) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 116554675683386) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1071986467847127148) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 385041) (lf 17046683706) (lf 385041) (lf 385041)) (node (lf 8707854107422429315212) (lf 1004393985764278284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1153012773601722382) (lf 1957999) (lf 1957999))) (node (node (lf 114358941237388) (lf 100067102187574) (lf 114358941237388) (lf 114358941237388)) (node (lf 16577454263) (lf 810734802398773278) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 1004393987374891044) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 9002812839971183280166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999903581552459926) (lf 864770297587777552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 116554675683368) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 950363986925699122) (lf 2056395) (lf 2056395)) (node (lf 17249059008) (lf 8560226103384309628990) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 13691617356) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595131529) (lf 7822347338732888768584) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133602945163411) (lf 113263388508236) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717199) (lf 1099000914021089292) (lf 131405532717199) (lf 131405532717199)) (node (lf 909421) (lf 1153011674492731412) (lf 909421) (lf 909421))) (node (node (lf 10182981059645083369476) (lf 954875282128011340) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12886376600) (lf 1144001175226892318) (lf 12886376600) (lf 12886376600)) (node (lf 1777863) (lf 1071979317867429924) (lf 1777863) (lf 1777863)) (node (lf 68727329235005) (lf 8560136020396645777450) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 10200875032) (lf 319523) (lf 319523)) (node (lf 1144019871287591070) (lf 819750796135940142) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 794719) (lf 950367286131720252) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 1153055658985029712) (lf 90117)) (node (lf 1400995) (lf 10201022488) (lf 1400995) (lf 1400995)) (node (lf 4362592317) (lf 1135002771930955822) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 1044957721713770556) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 16912842876) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 113257751511118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032745) (lf 1153011673687425032) (lf 8121032745) (lf 8121032745))) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089971177395601554) (lf 139651667968076) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125265038) (lf 950350790370050062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 893009) (lf 9002812830075578630164) (lf 893009) (lf 893009))) (node (node (lf 99516071190661) (lf 113262784675918) (lf 99516071190661) (lf 99516071190661)) (node (lf 67624059232299) (lf 7600977379558972555294) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 950352991003951142) (lf 1728663) (lf 1728663)) (node (lf 14020088513050138345532) (lf 9003074050948594499626) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 7527136356769936703512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1071972722542493758) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1004393985495842824) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1153025967338799112) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170901) (lf 783713199668396062) (lf 12148170901) (lf 12148170901)) (node (lf 6510223433) (lf 1062972117136277518) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300565) (lf 8560036937906308562980) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268893319) (lf 109960827043856) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138605) (lf 819750793317302312) (lf 106115557138605) (lf 106115557138605)) (node (lf 5973286937) (lf 1071972720931880998) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131196) (lf 1153035865762168882) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 927841585239539766) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1071979320820219984) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 12214796342) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1062965519663857672) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 8707709956493916209164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957261) (lf 16912769148) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 6715398556030482104350) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 950373880517230612) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 8560172045895129923620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 918813493921382416) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 139646432919592) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827037) (lf 1044957720505810986) (lf 1827037) (lf 1827037)) (node (lf 140204578824383) (lf 8707908141265799938108) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 14227767336) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 140753327874156) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474180055056) (lf 12885688384) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 61028197523471) (lf 1004407179904008204) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 8560136005003482988558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 7600878300367170224158) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1004406082002976804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 8707709970787567370278) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362330137) (lf 864770301345923088) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117047) (lf 98967589699636) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1044951123972915250) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 8781713133058793504830) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 1153055660595642472) (lf 155659)) (node (lf 55528088969221) (lf 113259898847256) (lf 55528088969221) (lf 55528088969221)) (node (lf 17248559295) (lf 927837187193028654) (lf 17248559295) (lf 17248559295)) (node (lf 876645) (lf 1071979319478042684) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3424585) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 11677417518) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 1135023662652391508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638249700) (lf 9002758780282980319240) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325524299827) (lf 138552290541646) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412365) (lf 950357387439915022) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 9002857866071852417044) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 138551552344160) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94902964506261946789871642) (lf 927828392710619166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 950362886608748582) (lf 2023623) (lf 2023623)) (node (lf 139105067245805) (lf 7010609522600271380530) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 9371810764144247308312) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853765) (lf 9298113875234985246772) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 140752455188542) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 34637770743823) (lf 116560312827956) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 1004400582565707784) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 864777994169024542) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 140751649488910) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576213) (lf 6936777502612443775012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 9664462864) (lf 10671546503) (lf 10671546503)) (node (lf 105565801316524) (lf 1144009971319816232) (lf 105565801316524) (lf 105565801316524)) (node (lf 14564270233) (lf 140751649685542) (lf 14564270233) (lf 14564270233)) (node (lf 9445872510601273245884) (lf 1153055656971763762) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 10604183582) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 1135007169977778230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1062977070374420584) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 13422362682) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121509793800333) (lf 1098994316682887176) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 1153049057351761932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 17047249022) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503480342) (lf 783713204634501150) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 1062972117538930708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1153049058962374692) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871821664394) (lf 1143993478645350416) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148511) (lf 1135012667535654952) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1098994318964588586) (lf 1810587) (lf 1810587)) (node (lf 9445881518900173848766) (lf 8781713131959281877052) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 17046683688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 927847082797678656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 140753864646772) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 63225878470707) (lf 112163608428616) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929432590) (lf 1004417075508805644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 1153035863346249742) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013756563) (lf 900827140743299136) (lf 12013756563) (lf 12013756563)) (node (lf 12953510041) (lf 9371765731446508404766) (lf 12953510041) (lf 12953510041)) (node (lf 729111) (lf 950373881590972452) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 8560226090190170095654) (lf 16980599019) (lf 16980599019))) (node (node (lf 6510092319) (lf 7600959357463881646096) (lf 6510092319) (lf 6510092319)) (node (lf 105015642808479) (lf 918844286689706056) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 1071979318806954034) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 1153052359242137662) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1153055660998295662) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 138548666662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 819754092120686644) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 140751649865788) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154468903) (lf 113261375242286) (lf 3154468903) (lf 3154468903)) (node (lf 5167996939) (lf 1004379691844468744) (lf 5167996939) (lf 5167996939)) (node (lf 15638233288) (lf 1153019370268934152) (lf 15638233288) (lf 15638233288))) (node (node (lf 113810124955787) (lf 13087522846) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 138552693194836) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223439) (lf 950363984509779982) (lf 6510223439) (lf 6510223439)) (node (lf 16846348531) (lf 9003056024455457079316) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087049461892) (lf 86871082516496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 9298113863140357341214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 950367284655325222) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 9002857882564526833714) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 10603528222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 864791188308705334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1071972722945146948) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 139650057355316) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 1004407179635572744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1153049057083326472) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 13826023502) (lf 1140973577) (lf 1140973577)) (node (lf 12148056213) (lf 954849988058611742) (lf 12148056213) (lf 12148056213)) (node (lf 114912791199944) (lf 950352989795991572) (lf 114912791199944) (lf 114912791199944)) (node (lf 1135041812513980628) (lf 1153019372147982372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893641) (lf 711647908646338576) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 954862082686615592) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 1004406082405629994) (lf 1007709) (lf 1007709)) (node (lf 14093884496544365527102) (lf 9002866895261339729980) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 11677319208) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 1144019866924613690) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1099005867393450088) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154452497) (lf 786490) (lf 3154452497) (lf 3154452497)) (node (lf 8117504253868195217548) (lf 1004380791624548364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 1153055654421626892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 79724123619464) (lf 112163272884264) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577388723) (lf 7600869293167915466782) (lf 16577388723) (lf 16577388723)) (node (lf 119311307415701) (lf 140751649538068) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 7010564480006927826982) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87421577519247) (lf 94567664451600) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 112156629106728) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 950362887414054962) (lf 1728715) (lf 1728715)) (node (lf 141304291885248) (lf 1153055657642852412) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 1409082) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1135012667536113728) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1152998479547695112) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 92487031319405306755432466) (lf 13422755912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967695) (lf 1071972719187050508) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712428351662) (lf 6936714443421567451156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801155093) (lf 109964249989192) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565331554456) (lf 86867861520414) (lf 105565331554456) (lf 105565331554456)) (node (lf 103367511432038938879508502) (lf 1062965521542905892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2072701) (lf 1153051258119880742) (lf 2072701) (lf 2072701))) (node (node (lf 6510092305) (lf 9298077826646756917264) (lf 6510092305) (lf 6510092305)) (node (lf 864796144030826654) (lf 1144026467081896012) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353229) (lf 140752455090226) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 1153049061109858372) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 783709901938868248) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 7379562419573154644020) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1004417078864248894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3375445) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243495) (lf 138550143057966) (lf 4228243495) (lf 4228243495)) (node (lf 13758980235) (lf 1004384089891045384) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 8707709954294892953608) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198697607) (lf 1597612) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363464594523139899412) (lf 17046683744) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5436448841) (lf 1004417075643023374) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1153055654958497812) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 98965710602256) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 1134993975838441502) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288969) (lf 1044951123167608870) (lf 6510288969) (lf 6510288969)) (node (lf 139104664527037) (lf 8781505960878864318514) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 100066161770526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 1144014369366425654) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044957723055947856) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 112162400469046) (lf 131404458746027) (lf 131404458746027)) (node (lf 112713566560397) (lf 936823495659749384) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1153055654153191432) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140957193) (lf 1335392) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 1144001175226744862) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 950363984912433172) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 8707709969688055742500) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268876937) (lf 7084261372214724771856) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956091) (lf 100063611633704) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1004410480452206634) (lf 1007691) (lf 1007691)) (node (lf 141304358985919) (lf 8560226102284798001212) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 12885426216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485877828) (lf 8053850170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1071986468652433516) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362412049) (lf 109964048269376) (lf 4362412049) (lf 4362412049)) (node (lf 8707854109071898083468) (lf 950352989259120652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 6936741461720796839950) (lf 8523735119) (lf 8523735119))) (node (node (lf 114358941237384) (lf 11544059962) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282290327) (lf 9297969747952281223198) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406084) (lf 950352990869733412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264484952) (lf 1153019372282200102) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 999903581552459918) (lf 1143993478645497872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 8053850152) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 1004407182454145074) (lf 1663131) (lf 1663131)) (node (lf 17249042624) (lf 1153035866567475262) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 13825835086) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 954873078608461896) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723245044590043146) (lf 3506559) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 819754100241744018) (lf 116561923440716) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 131405532684431) (lf 140751649472524) (lf 131405532684431) (lf 131405532684431)) (node (lf 909417) (lf 8560036929110215540756) (lf 909417) (lf 909417))) (node (node (lf 10182981059645284720644) (lf 954875284275494988) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638710399027) (lf 7600923336363444011038) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 1098994318561935396) (lf 2023641) (lf 2023641)) (node (lf 68726792364093) (lf 8707709972986590625834) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 352291) (lf 11543969816) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 819750797746552878) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 1153049061915164752) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8781713156148537688168) (lf 155653)) (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 1144009971319914542) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 1062965523153518652) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846771849111306380) (lf 17047060606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 1144027563506270286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 6936723444023752441864) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 94568939913232) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 116562057658446) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1004393985898496014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 860241) (lf 1153019371074240532) (lf 860241) (lf 860241))) (node (node (lf 117108257235077) (lf 116561319559252) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 918821191845249054) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1004396186532397094) (lf 1827015) (lf 1827015)) (node (lf 14020088509751603462204) (lf 1153051258388316202) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 918833286473154612) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1071979319612260414) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3408215) (lf 2885787659) (lf 2885787659)) (node (lf 7449468943) (lf 109963242962996) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 950352988990685192) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574581174410) (lf 1335354) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154611) (lf 810734797835272222) (lf 16443154611) (lf 16443154611)) (node (lf 53331750363153) (lf 1071972719321268238) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 9002758795676143108132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282175639) (lf 112159850332176) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472885) (lf 927837185984806952) (lf 139101174472885) (lf 139101174472885)) (node (lf 8120901657) (lf 1071979318001647654) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 1153049059901898802) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 113260301500446) (lf 2751782949) (lf 2751782949)) (node (lf 15503843527) (lf 954863183003811894) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1098994321514725456) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 138550679928886) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 1062972116733624328) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 1153024868095590412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 139273) (lf 16912449603) (lf 139273) (lf 139273)) (node (lf 11437260579116744491030) (lf 783713200473751582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1744981) (lf 1044951121959649300) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8560226089090658467876) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959676955) (lf 927820693310341136) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 900825483422728232) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810643) (lf 1062965521945559082) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 8781695117560772362300) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 786472) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147973) (lf 900825486644019264) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1099009165123027054) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 12885884992) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 950367282910494732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452463) (lf 8707709957593427836942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 954870335063883822) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 819742000042917918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 950363985986175012) (lf 729171) (lf 729171)) (node (lf 8523833403) (lf 9002857875967457067046) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509813785) (lf 9298023783451228373008) (lf 6509813785) (lf 6509813785)) (node (lf 106115691307167) (lf 98967590207540) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321741) (lf 1062965522482430002) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 9003074061943710777406) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 9003083094431732973676) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 116558433779736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17248559293) (lf 1135002771931267118) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 1098994320172548156) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3457353) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 105564793733166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 138546787582048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 1153012773199069192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124972175) (lf 918823944382414872) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 139651802185806) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 1004400582968360974) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 1153024868632461332) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 138551552344184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 9298086841542593069086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 1004406082137194534) (lf 1630359) (lf 1630359)) (node (lf 139105067245757) (lf 8560136024794692288562) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 954846690329395224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 98964100350004) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1044951125180874820) (lf 1892515) (lf 1892515))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 61027123585067) (lf 12080382004) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162573) (lf 950362884595482632) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 900806791724859422) (lf 12685058213) (lf 12685058213)) (node (lf 114912858316945) (lf 140752454795278) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664461525) (lf 7010564478907416199204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282224791) (lf 9664659472) (lf 12282224791) (lf 12282224791)) (node (lf 138551351550132) (lf 98959939239976) (lf 138551351550132) (lf 138551351550132)) (node (lf 119311240331416) (lf 140752454991910) (lf 119311240331416) (lf 119311240331416)) (node (lf 2089087) (lf 8560145037491505184828) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 7046766631) (lf 138549069316126) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1144014369366736950) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1071984268823871592) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006482650996746) (lf 3506545) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1071961176664260750) (lf 13690830906) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 1099000913752653832) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 9003074034455920082956) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114908697059469) (lf 94568940027934) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292339) (lf 9297942726354516951070) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 1071972719723921428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 1153051257985663012) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 783720902826508304) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1144019866924613672) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 1099000916034355242) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 9003074060844199149628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 11678351406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 954868680561950784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 140753864745076) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 113263120072776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858300559) (lf 1044951121422778380) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983726) (lf 1153051256509267982) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953493657) (lf 864777994169171998) (lf 12953493657) (lf 12953493657)) (node (lf 680007) (lf 1004417077119418404) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 1153035864956862502) (lf 17114816755) (lf 17114816755))) (node (node (lf 4362280977) (lf 900799096754339856) (lf 4362280977) (lf 4362280977)) (node (lf 140200551833775) (lf 954873083708735560) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369933) (lf 1098994319501459506) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1153055657777070142) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 139648178307096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 819754094670823476) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 140750105600060) (lf 843843) (lf 843843))) (node (node (lf 110511187435657) (lf 3440975) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243499) (lf 116559910174766) (lf 4228243499) (lf 4228243499)) (node (lf 7181295691) (lf 950337595827666952) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 7010609499510527197192) (lf 1925227) (lf 1925227))) (node (node (lf 113811198697611) (lf 1335336) (lf 113811198697611) (lf 113811198697611)) (node (lf 64325524299813) (lf 139652204838996) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412305) (lf 1004407180038225934) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 1153049057888632852) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 9664004112) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 86869472444446) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1004410480183771174) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653501) (lf 1153024870645727282) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 11544018974) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 100062001053750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1098994320709419076) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 12214288438) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 950367282642059272) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 9003074032256896827400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 139279) (lf 14228414548) (lf 139279) (lf 139279)) (node (lf 16443154597) (lf 86867861372958) (lf 16443154597) (lf 16443154597)) (node (lf 114912791199888) (lf 1004396185324437524) (lf 114912791199888) (lf 114912791199888)) (node (lf 1135041812513980596) (lf 7010609514903689986084) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573011789929414664) (lf 774706006990241808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 98962489376808) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 950363986388828202) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 1153025970828460092) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 12080021544) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 112156629106746) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 140753059340392) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3375481) (lf 112709673787531) (lf 112709673787531)) (node (lf 385065) (lf 983098) (lf 385065) (lf 385065)) (node (lf 8707800064226900869260) (lf 950340894631034892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 1153002877996924942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 936828446616682632) (lf 107214062059566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819292327) (lf 7822230222052832739358) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771093) (lf 140752454844436) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693419988264583272) (lf 8560090982201348735014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 105014032031887) (lf 7600842263873569800208) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 113256140750888) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 1004406082942500914) (lf 2056403) (lf 2056403)) (node (lf 141304291885248) (lf 8707746012778725933118) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 12886310976) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7600977402648716738632) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 7674485120582419595272) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3408255) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 92487031319406406267060242) (lf 138551887888456) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532717255) (lf 1071979316256817164) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 8560027921910960783380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182836929063844724740) (lf 1144024269602144328) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12215287960) (lf 86869472133150) (lf 12215287960) (lf 12215287960)) (node (lf 1777875) (lf 1062972118612672548) (lf 1777875) (lf 1777875)) (node (lf 68727732084845) (lf 8707664936990316838954) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1297071879068254224) (lf 927820694518611984) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1144019871287656622) (lf 810743596881182766) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 138553297895628) (lf 950363987596787772) (lf 138553297895628) (lf 138553297895628)) (node (lf 3227913) (lf 1153051260133146692) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 7084333434206809341976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1044951124778221630) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3391829) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154436111) (lf 139649654702126) (lf 3154436111) (lf 3154436111)) (node (lf 13893197963) (lf 950349690455752712) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1153024867827154952) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198828687) (lf 13087653934) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716799950764785684) (lf 16912449656) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510223437) (lf 1044951121556996110) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867093) (lf 6567788577942053109796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241495) (lf 100065222246416) (lf 3691241495) (lf 3691241495)) (node (lf 68723839311925) (lf 9372080983420424912926) (lf 68723839311925) (lf 68723839311925)) (node (lf 8120967257) (lf 1044957720237375526) (lf 8120967257) (lf 8120967257)) (node (lf 139104664395965) (lf 1153025970157371442) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652258) (lf 10603675678) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302198343) (lf 864791190456238134) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1062965524495695952) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 113261912113206) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1004417075240370184) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 7674485122781442850828) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44531361882121) (lf 1597536) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 810742501530304542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 1004407180440879124) (lf 1745107) (lf 1745107)) (node (lf 1135041811574325428) (lf 9002857874867945439268) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14563877013) (lf 9371657637358869921808) (lf 14563877013) (lf 14563877013)) (node (lf 35738356211759) (lf 1144014369366392872) (lf 35738356211759) (lf 35738356211759)) (node (lf 614427) (lf 950373881993625642) (lf 614427) (lf 614427)) (node (lf 141304358953151) (lf 8707800054874742849596) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 13422362664) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527523827993837576) (lf 139646433230906) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 532521) (lf 112163071557696) (lf 532521) (lf 532521)) (node (lf 1695823) (lf 950357387305697292) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1153014972625010702) (lf 8523735087) (lf 8523735087))) (node (node (lf 114358941221000) (lf 11544060024) (lf 114358941221000) (lf 114358941221000)) (node (lf 16577388711) (lf 819741997492781086) (lf 16577388711) (lf 16577388711)) (node (lf 8117540287063797563540) (lf 950357388916310052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693419988130267224) (lf 7010609516003201613862) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 999903581552427150) (lf 7379562399781945344016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 96111964126363120197550110) (lf 138546787385384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056347) (lf 950367285460631602) (lf 2056347) (lf 2056347)) (node (lf 3162371) (lf 8707908142365311565886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 14228488276) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 927853679867445324) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 6936714436824497684488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590043142) (lf 3539327) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1089971177462849698) (lf 13690994764) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8781650092566125297862) (lf 140752454778892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909393) (lf 9002758786880050085908) (lf 909393) (lf 909393))) (node (node (lf 99516071190675) (lf 112163273048140) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638710399019) (lf 864777996316704798) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 1099000915631702052) (lf 1777815) (lf 1777815)) (node (lf 14020088513050675347548) (lf 8781496949281563050026) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 95667712540696) (lf 417827) (lf 417827)) (node (lf 1144019320927797406) (lf 9371765740242601426990) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1040479) (lf 950373883201585212) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 8781713142954398154832) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 1153051262549065832) (lf 90119)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 864786792409727022) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 1062972120223285308) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 98967723868206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 116556286394452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 7674593206973476683784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387271) (lf 918841536031588368) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538661834789) (lf 13825212494) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 950352989393338382) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 8560136008302017871892) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136316053) (lf 1144030866671910996) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 918821193455861790) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023647) (lf 950357389050527782) (lf 2023647) (lf 2023647)) (node (lf 141304224768245) (lf 1153052357899960362) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 864774699392434200) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 927840485727911988) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1098994320306765886) (lf 1925351) (lf 1925351))) (node (node (lf 1812062219) (lf 3473751) (lf 1812062219) (lf 1812062219)) (node (lf 25841409253391) (lf 112162266251316) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1004396184519131144) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842271574581174406) (lf 1597498) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702859460787) (lf 819741997224230942) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 1071979316391034894) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389300) (lf 1153012775078117412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546515) (lf 113259361976336) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 95663954444328) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564368585) (lf 1098994318696153126) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 1153051258925187122) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 9371900852629469298742) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 140752455336016) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206973497100812292) (lf 3441009) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 855780147877691534) (lf 139650191573046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323533) (lf 1071972718918615048) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1153025967607234572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 7084333437505344225310) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327672045589) (lf 1044957719029415956) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114783987) (lf 1153035864822644772) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 79171279978512) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 954868679756480552) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 1071972721200316458) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 9003056046445689634876) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 783720904639398026) (lf 983080) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514274869385) (lf 9298059838636526469184) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 140753461993582) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284441139) (lf 138551351017536) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 1004410478438940684) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407143362735) (lf 8781496933888400261134) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 12953510069) (lf 819742001653530654) (lf 12953510069) (lf 12953510069)) (node (lf 729159) (lf 1004407181514620964) (lf 729159) (lf 729159)) (node (lf 17114833147) (lf 1153024869840420902) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362330129) (lf 9371810759746200797200) (lf 4362330129) (lf 4362330129)) (node (lf 140200686117039) (lf 100067101327414) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389402717) (lf 1062972119552196658) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 1153051259730493502) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 1153052362329145452) (lf 1106053)) (node (lf 10773348927599102173218) (lf 10201333784) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 140750441922748) (lf 1144009971320225838) (lf 140750441922748) (lf 140750441922748)) (node (lf 827459) (lf 1099000917242314812) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3375437) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 109962840309806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 139646433427552) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 7674611221371986198536) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113811198713999) (lf 89620398997528) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987412517) (lf 14227865684) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412361) (lf 950362884998135822) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 1153025968144105492) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813074) (lf 83572547584016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124558541550665754) (lf 954849988864278558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 950363986120392742) (lf 2023575) (lf 2023575)) (node (lf 139105067180221) (lf 8707709977384637136946) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 954846691940007960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 1135006070466150452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1062965523690389572) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810447) (lf 12080578612) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 1004406080123928584) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1153035862943596552) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 13691543628) (lf 1140973581) (lf 1140973581)) (node (lf 12685058197) (lf 918821190502776862) (lf 12685058197) (lf 12685058197)) (node (lf 114912858284177) (lf 950349691261059092) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 8560090981101837107236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 138548129792016) (lf 12282159239) (lf 12282159239)) (node (lf 138551351550124) (lf 864790088797028392) (lf 138551351550124) (lf 138551351550124)) (node (lf 761939) (lf 950357389318963242) (lf 761939) (lf 761939)) (node (lf 14093884496544902529118) (lf 8707718990081450033212) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 139648580960286) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 9372080996614564446262) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1071984269629177960) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482449645572) (lf 3277173) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1071961176664227982) (lf 13825065018) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629901) (lf 140751649439752) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598572) (lf 1153051256375050252) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059465) (lf 95662008287272) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388647) (lf 9371729702649489375262) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 1098994317488193556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1153052357497307172) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112399) (lf 918828891647868944) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 109957605818408) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 140751649718314) (lf 2056415) (lf 2056415)) (node (lf 141304359002305) (lf 1153051259596275772) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 12081004596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311039013061) (lf 954868682172563520) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 5239505895649074839560) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 92487031319406406334308386) (lf 116561655005256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967751) (lf 1044957718492545036) (lf 131405666967751) (lf 131405666967751)) (node (lf 1076488969238724782) (lf 6125057704176870785044) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 927851487487967304) (lf 1220629) (lf 1220629)) (node (lf 105565331554456) (lf 918821190502924318) (lf 105565331554456) (lf 105565331554456)) (node (lf 974919) (lf 1044951123033391140) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 9003056034351061729318) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509764625) (lf 7600977371862391160848) (lf 6509764625) (lf 6509764625)) (node (lf 140200551833759) (lf 109962706485320) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 1099000916571226162) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 711652306692849688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 140752455172156) (lf 942187) (lf 942187))) (node (node (lf 684626317392527492) (lf 3457359) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468879) (lf 11677728814) (lf 3154468879) (lf 3154468879)) (node (lf 13893214411) (lf 1004380791356112904) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 7674692286165279014920) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 1597480) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325524299797) (lf 983136) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465169) (lf 950367283044712462) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 11543904272) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 1134993975838244894) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901717) (lf 950373881725190182) (lf 8120901717) (lf 8120901717)) (node (lf 141304224522429) (lf 8560145031993947045938) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 95668115193886) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 100063611666486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1099000917779185732) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 105565330604086) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 936823494854443016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 14228676692) (lf 5435957263) (lf 5435957263)) (node (lf 16443154581) (lf 86869471985694) (lf 16443154581) (lf 16443154581)) (node (lf 114912791167120) (lf 950357387842568212) (lf 114912791167120) (lf 114912791167120)) (node (lf 1135041812513849524) (lf 7674692301558441803812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268893333) (lf 6641539514444890226704) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244527) (lf 100059450884136) (lf 35738356244527) (lf 35738356244527)) (node (lf 680011) (lf 1004407181917274154) (lf 680011) (lf 680011)) (node (lf 141304358985975) (lf 8707746011679214305340) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766601) (lf 12214255656) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 113256140750906) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 140753059438696) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3408249) (lf 112711552835723) (lf 112711552835723)) (node (lf 532527) (lf 16912449594) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 950350790235832332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 1153011674090078222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 936828446616682632) (lf 98967590559796) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819292311) (lf 810734800788160542) (lf 12819292311) (lf 12819292311)) (node (lf 121510330671253) (lf 950350791846445092) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 8707664934791293583398) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 999886538786652302) (lf 7084360451406527102992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 1144027563506122792) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 855781791305809970) (lf 1728667) (lf 1728667)) (node (lf 141304291885248) (lf 1153029269497610302) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 13423181896) (lf 103915460059277) (lf 103915460059277)) (node (lf 119310502109321) (lf 918844281589432392) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7674512142180183867400) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370651179753903570950) (lf 3441023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 100617462112403) (lf 139651399532616) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 1098994316951322636) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976937) (lf 9002749779680795328532) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840614172431630340) (lf 927853686511222860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886392984) (lf 1134993975837933598) (lf 12886392984) (lf 12886392984)) (node (lf 1827033) (lf 1071972720797663268) (lf 1827033) (lf 1827033)) (node (lf 68727329366077) (lf 7010609518202224869418) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 1144019871287656606) (lf 819750793585803310) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826911) (lf 1004407183125233724) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 9297942723055982067736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 864790092555223092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1044957721847988286) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3424597) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (node (lf 15772246155) (lf 1004392885984198664) (lf 15772246155) (lf 15772246155)) (node (lf 8255266859) (lf 7674701293364533772296) (lf 8255266859) (lf 8255266859))) (node (node (lf 6420178585566483398790) (lf 13087703092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058227) (lf 17046683768) (lf 12685058227) (lf 12685058227)) (node (lf 53331750395921) (lf 1044957718626762766) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867061) (lf 6936723459416915230756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893331) (lf 9664151568) (lf 10268893331) (lf 10268893331)) (node (lf 1423172670715281460) (lf 11543707688) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 6510288921) (lf 1062965521677123622) (lf 6510288921) (lf 6510288921)) (node (lf 139104127525053) (lf 8707746006181656166450) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 105563719991326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893181639) (lf 9371810780636921724982) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 1062972121565462608) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 116560447045686) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1044951121154342920) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 1153002877862707212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 139277) (lf 1335416) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 918828892587393054) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 950367283447365652) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1153024869706203172) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 94567663992848) (lf 14563877001) (lf 14563877001)) (node (lf 35738356211743) (lf 105557411708968) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 1004417077522071594) (lf 1007643) (lf 1007643)) (node (lf 141304358887615) (lf 8781587031169715273788) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 13690830888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877768) (lf 1144052852273938490) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1099008066416705644) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 335889) (lf 113262583201856) (lf 335889) (lf 335889)) (node (lf 44535523106831) (lf 950362884863918092) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1153019370671587342) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 13087637624) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7084369466302363254814) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 1004400584444756004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 7674692302657953431590) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 7527136352371890192400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372719) (lf 810743601981456430) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956932425629850) (lf 1004410480989077554) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 8781695118660283990078) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884133) (lf 1409120) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 954875279242330188) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 13691191372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191291231262545068174) (lf 950340894765252622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 1153014973027663892) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108257235091) (lf 112163273244748) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064487979) (lf 9371810767442782191646) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 140751649669156) (lf 1728711) (lf 1728711)) (node (lf 14020088513050675347516) (lf 1153024870108856362) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 864786790262194222) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1004417078730031164) (lf 778271) (lf 778271)) (node (lf 3260685) (lf 1153051260938453072) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p35179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c2a484208fbf0cb411246d7901e234c3fe44c98b4e157a25cc4c90972177a194c3291d5a425c74b907f002600b4026805500a239c47528e770fca1ddc754865906523ab483f801303fe1b5c384870b1d220c8418046d7a0fe014473b83291d5a01547528549212e3a5c026802d0022230c842821706423a440fe816102f220343ef884d05e60dfc36b8e8ea10b425c74b83291d5a41fc009802d009a39c402a8ea500a239dc3f287771d521dcc2a488c303fe087c13a8e8f210a07ec85790bf1d3e42e4748816106fe05e4179880d2183238c42650bf88020df41cf50b99d5e102c3f3c34d06e11f962a48647118607fc3f283a108023a7c3f388d102c23a44190834d05f51f9e0ff87090e163a44190834d05fd1f962a4887310ea1f943f3880f0ffe05e400590b2a0ff41fc85c50bd8f7e0fd284fc5d909ad234639481790fd6234283fd09f1cee425c74b83291d5a230c0ff86590442088c13a83211d1e421474881fb06fe1c2c0b082f320fe42ee42888d3107942e675490b9213942c639484a3216142e6329868b0cd6407284fc1ff0666427c11147ab85823a7a3d1c7a30b921eaa85bc2bf1ce942d6338868aa16704fc06350b18a8a152421c8ea4a15f02940fd887110ea1f7c3f388390ffe097c0678695215b128c36650ab882610e284dc7bf0dd9425e196909f212d42660ff804d04fa087284bc3291d5a42947528647082207fc10f822304e209f413f802d00a23a3c8428e711d5239dc0fd80a50d3612bc2a4825f084220e4471887ea11301bc11f5059847608f400c862704dd0ca6194908904e6197413a81ff20b239c475488c300aa085c75284d5095e2a9a844c65d03fe422236bce711d4a07fc1bd826d04ce3a7c35482b91d52135436b43298cba07fc1949089866a087a82cc33504450ca684b8e8f0cba07fc13f8e9720b20dfc748832920b6004c1115059866a4162842ce8f20960a5c842806f1ce94166747865d118607fc111800f210a41645d650859d1e07fc148904b053208fc33b8eaaa0b30a04738827f1d2e00b405281fb118641fc83a883905b61f7c3fc80c6918707fc1829099210a230c84f822300264164756909720b609d413f8e911d1e0dfc74b5059860a07fc84f822300a239dc0268e71005a004c46190a51d4a426418883171d223a5c17d827104fe42247478ea921360294257825f20da416284fc659213d42a675390a18e023aa2461c30503fe087c32c90a08fdb1fb446150a791c620ba84cc1fb1d1e0c140ff90990cb209d410f5099a12e428484c8eaca10b0c140ff90a70cb2087c111827f00a23a5c73b831706123ab48428e90a14f0c148528ea503fe3aa484b8ead2136428484c8e8f213e088c016804d1ce20294257905920da098284fd09f1d5142960ff80550cbe088a851c641082200ec25784210e4a1af2850cea9060a07fc10f909f8ca642763808ea6a137425c7568ea9060a07fc34a86970d363aac747909920ca08747528011009a09ac73884d5057a1b5e25786d6a1330c140ff82711d2e0c2c18b8e911cee01440b382230c420c0284bc65d1d521c0480e8ea7212b19ac345509385ea002411650918fca20ca847ceab1cea1abc05d826e90432314410508d882a01c427d86750895422e35286a70bbd4226747904b052a0d7c74f5087905e238c42250858e221cd43c88eaea0ff41fc12e8e710d360a0475450838f261cd2840c69b04b941fe052825aa0fb20c483dc8e5107541e60b082eca0ef1f9c4295075814a0e7c12d906d10e141ce83687f8a0e3104c02a865f086941be3df87d89027104c02a865f086d1fae3f58812a0db238c41c484f9062239442744db83fa002402c82f1067e090226ac4db0b8e1352835c8af100141a63fe906791a6220a832c1ff00aa197c1105063809a0382830c8d3104d417e322803d0429417635980c104d9416e3888300a0b31fe406748bd8fca22f430d49cf8d5e09aa36bce711cea055c09789ce8da71b4c30f86d6a0af07ec02f82a70461205e4798816a0ab19ac34441278ca21a22092c1250032049a829ce7f1d2e0c4c73b49eb93d6149c28d905293d74154829850d13d54156290851718e94146828900aa0a727bc28889e89e0f3c1c77a83171e713c1e18a83191e0d2fbe02e8663046126d60e789b4973f2e7c3428beea0a3404437b9012a09f03042ef4b8181761aa41374b2d8cee1a8c37a46938d262cb43418b80a09b2374446c8cb1119412e74382931d1d1a4e3428681166d1a46349861d0d213a0612682451d0140d63009034a0930adc822504788ea11942c850458d5e1bba821c60307f6359a820c6ab0dd51c4e2c885df0e2618e43b78750a06340c40ef848d839200aa243c48d0af2121a81fc4130ab2196c21c46ad8f7a1f62355c6ad0d56177a81ec8b3113b23ac44e503b91d622ca81cc6bb189512c624884b09133180c2c887b70bbd1f0630185910f82177a3f7c7ef113140de300843f092e14ac27f5035887e140a379c6af04dd1bc637986270de140ce05f826ca063069c0e381dea05f0b0c121502d8c9e1a2235fc6bf20571b1431c50298d821b1c31c5027876a40961738348a0470b9c1cb831ca04316943ab501f83b2071c0c5501d9d561be475440b7816602dc2ef501b83f60ab41be825ca033059c17f501783ee084280ac04b01c5) (ReplayFast.packedGroup 6 0x3a441948e7f21e20c1418783071d5a3a5c204901d04f232da878c3291cfe07dc106820f005a010401e80390c8a19247528e771ce23aa475684cd207d43b635480b504f609b2393c0bf0bbd03ae102872681cf039c00880eaa18b431441350eb8cb61cd2856c69d215943667558e7521931a7415780a904bd42f602f82a703ee42f411886090c22083c82990aea17b07dc417883111c62394411883b041e182c857406d80da164243ac8c510e942c633586eca15f02a4153825ea15b0aa433290d8a13b01d411f508f882212bc2105085809603a485783b0a0a741b4411504b915e221280dd0a7104532ee313868a897b12f426785de996f1e6c1d84bdf8d361af25d6c66d0c71233e221802a80c308141948e7f03ee32e465e8061048a094c7438ea7069e19c4120801b00e60bec181830506460c9431087151cee3ab401e8649042a20ac34788af089a411c4428ea5118710442a4841e90e707dc054825b107a234c41382148e530a5c1c0c0a921dd0186030834f040a0e04394862904791ca6102834f0606006c11d4439840a189c317824300360c0a1c0c061069e10e410288cf1186006c03782fb060639d418f86211d2e0e0441188e310721ca4747868b10e5233e03086770ce23aac37d8ea68e5302a439448c380c20d3c102824091831a7480d48739d4e01843d5c2b70df63aaa394c3291cfe07dc12f90ef0d3a0df43d58eaa8873081414884390e4f006401082430c520c0a21cc291040a10e4121801b00de0c0c73a862f052e43c221cc2910c4e19dc1378eab05323a3a030c2051d0e0184148829d20960a7c8474061840a0ca473f81f7197232f403088e310460e0474b831f087208440168041007a00e47528e771ce2104c0b3818b032606f40db85570c26188438b8715016e1644015844300e210d425d85df03960bec1a681dc8c27059c2a3c205060110e618f83291cfe19247568711065239fc31d86451d521e6c39a4381865239fc0fb839502be3ab4192871107023aa4322820f0422414c0208ea50cb6156439c4381840a1c448758325065239fc0fb8cb9197a1954172820d0422414c325863f20323a9475383530826014c2ac9047086d0b9632a83291cfe00b4020803d00723a9473b8e7108261564461415f83ee192418a820e80c33a1c1728205065239fc0fb882f107210e40af830506460c7c1928e771d2e3ab44398e8f02ee0e0c1be83811d3e230403087731d5e151c75586650d3a43622a3c40b0f7e1f4a030c3291cfe07dc01e820d105223144678649197632dc309825f0c22185c350822f04621c9c39480610e86151c1a485c110c623ac4564613865239fc32481f7000e02941188e710c26198c3948ea70a921934752804f210923061948e7f03ee3aa434d901d04be02a47578e75081642f2439c8730d5e1aa480e4873865239fc0fb8e97007a083441388d310e61ff44608e71097239d405d826d04de0a3c15e8eab0cca08c437d80071d4e193485648c1865239fc0fb803d041a20a446288cf104e234c460882511ca211c32480b504da09bc13d8ea90eee407415d82bd1d3e39d4200805f05c608c409586110c261af439484a30a92038c0278ea48973028c09780c6887320e44178205065239fc0fb833f21da08b43088665000e017c7558e7504be4324747415f840a057c17d4177907220bc12e825b0c22001c118415f9d0e08141948e7f03ee0084009802902be05ac0b481671cee00f45d682fd0c4218a431787090e2e1c543888ead0c920c6410988271052234c46288c11022233c0bb826d08723a5c13c8ea909721ca43b98eaf081a0eb225cccb9197a15142a48ea5086e411c84e4439865239fc18c864908723aa43bb90b10d7910e61948e7f063200f465c8cbd02f215142a48ea5097210e20bbc3291cfe00f40fb83190c92084c41488c5102220e44178e8f21b2097412f86630cca001c05280a91d4e3aac1168e711cea2f7c0bb8287210a05e20bbc3291cfe00f40fb83190c92084c41488c5102205da85ec2c5217905de1948e7f063200f465c8cbd1d5e10343448373208e06c4752854902ed2f7e65e8bdf058a3a7c1e581d916792eb61948e7f105e3a1c0fb8611045e08c4003805f175a39d2877c1f704b52eb63058695065239fc0b38e77007a05a40b58021040a07dc65e82fd0c421c4475683190426209c46987fd10e643bc7548ba1175a42b4747869d1d560b1474f83cb03b22c92877c6950d3643bc878c26f1d1d42b61948e7f007a0ae4136827b1d3e09e47388e9708020e840678773215943be34d86971d1e0af475550ed865239fc0fb833f069e3a1c122822ea1d70c941a8816905fd43a62d38590a1cf193434550e58f361cf2871c07504814386029903ea1bf0c1410083291cfe3a5c8298307062a3a44756834f0e22406286ece97081a3aba86dc1fb06fa100483a50d983f620bc41c8231000e097a3fdc8e50ff5435e47988d4a1ab20f48489056a1a704fc17150d18c5e1bb23eec7dd0019433e09782e2a13719ac84d50cd905e238c42282e2a1971f8400650c981760af437950c7901e43164698872a1870ffc1b950bf83f20a4411782310682017c74f82b91ce91ac635885dea173234c46047df809a07fc3ef50af8f3e1e3c05b5097826a39d2842c5450a923a9483fc4131187133421c47e58822)) (q (ReplayFast.packedGroup 6 0x2041d8c82f11c61fc21c0c67b0cf21642194c6af0dd90c063a687c685d3080433d90e285cb08041b8835d0b2219ec84e42098c5e18cc0b5830082ef080c8764061809603a2004c2e90522018474883291cfe07dc104817700123a1c1728ea704a643c441188e3107221341d882f3001643bc1c043b182ee0ca473f82e51d4e094c878882311c620e40048e8705d20a440fb861704ba1eac74743819d1e0ad484b42f591762052172c0611d220b94756870b065239fc324817700123a1c338820104120ba41d8867100c23a441948e7f03ee32e465e833f06b60d74177883310a63a94462804107010b960bb800909963a1a0bbc20902ee3a1c10082e5067e0bd433883b1848201bc84b42f59d5e0ca473f80611d220c1c74b830f1d5a0c141048793081a04fc73890a905060ec2172c1771d0e018474883291cfe0c1c74b830f1d5a0c3473b830505d20a440fb871305ca1e6c32a84cb1d4e094c31f8211104620ac47188af1072213444288730e6a1cf4752862f0e12151420882f50842002c25190ef0daa09e4747471382ee3a1c0308e91065239fc1878ead2152132e338903e82ef018474883291cfe0c3c75681771d3e0a440fb8341048a132c753863f0cc608bc41788e31046084417290a089973abc0308e91065239fc1878ead0c9e09140bb8e9f06820c1c74b830d1cee0c14174829103ee1e4c84188730e123a9432580410422208c471882f109a424a104c1771d3e10141044009865239fc12280611d2205dc74f834105d20a440fb90f11046238c417884d045a002417643dda182208a1c0c8290429082617481771d3e0a440308e91065239fc0fb83811cea082474382c3056a3aac747869d04ba20ec472884705c6094c400420986820914171884911a60824265438182ee3a7c14880611d220ca473f81f707023a1c1a0824500be0b8c843822c87030f740308e91065239fc0fb8eaf0702234c4138713060a0c3418790df1cee3ab43c988731d4a192c020821104a60dc47538237207d21ce32d85590e790e061748291065239fc41e884907020b8c7478253056e2006753901d0fc319c4873471385d2018474883291cfe07dc413885121e2094c7538671207e3ab4324870b042a001417943dd865239fc38987e11092211446988e3104e21e4878824504a63a1c7538671040203b417481771d3e0a4465e815b039e0f7419f824100e607744dc47e18e260ba414883291cfe0b8c12282531d0e3a9c338868b0c761934328901d1d4a0adc02088731d1d1c4e0308e91065239fc18390dc85d305dc74f80611d220e1474782e9056e0ad43898157065239fc7388e75025e1f841298ea70ce2200480e48338ca2411c34748019cea3a7c0308e91070a3a3c101837b1d2e32f43548279206609b400c824106b6077c4da47e182ee3a7c0308e91070a3a3c17482b51cea1c4c738812f065239fc01c815706f63a5c0fb87e1042219147548279137d1f860bb8e9f00c23a441c28e8f05d20ad473a87131ce204bc05183291cfe00e415b8eab06f63a5c41388d30ffa032c80e86fb09461aa413c8ea70c9a1b42389c1771d3e018474883851d1e0ba415b820321da4072174c1771d3e018474883851d1e080c1bd8e9705220ca473f81f71d0e0d0412282e91cea0af47558665045e20bc47188230fc239c48768ea90c8a1c4a3f0c3291cfe09140308e9103ee00e48788211060a0c34187863b0c96191473b8cb71d590ba61948e7f1d0e09140308e9102ee3a7c1a0837b1d2e0e14747829103ee03b402f82cf045a1abc417883111c6239441187e121e20ba44008e710072028c108860f0019200610180b504ee09b2104c60d0c1207dc4198851045e0824177420b83ee0e14840417782ee082c747417782ee0ca473f82b3048a3a1a105c177065239fc0fb820b11a620f41228e8705820afc86c420b841621444138177065239fc1228e870582200480e503f8c9e1a2a400c0611d220ca473f81f7197232f44008ead061e1c2c10a8005008200f401c82f31d4a39dc738837f099a3a5c204832f05064212400c355065239fc0fb82e5042a0c1486f840906e1082e428817700c23a441948e7f03ee183432482091d5a082c73b816105e20bcc19f837f1d2e1024198837084170ca473f86491d5a1914754864b1d4a05dc105860b052207dc029903f0946133473880a504be21044578801019605dc1948e7f048a04bc85b8e8682ef018474883291cfe07dc0bb8e8705660b0415f8e8f1d5639d4864883d11a6209c8788305061a0c3c1838e771d5a3a5c389863b0c96191465bcea51d521564872471380c23a441948e7f21e20c3c75681f704220b9480e41778522018474883291cfe07dc65b8e8f217e3aa4322869b215a0c14186830f1cee3ab40bb82e70996234c41e825f0006001c108901b0459132e0fb882710660844000822c82ef0ca473f864503ee32e465e908102ee20f447188d3104620cc108802d0002010401c8231045a3a9473886610cc60cfc209865b0ab240fc2658ea7086e065425d819308ea11940db802702ca1c4a85fd0f3217e3a5a879c0611d220ca473f8307215942fe0308e91065239fc8568305061e3ab43cd8409075942b665b8e8f065239fc87890bd104639d447182c5215a3aaa65bc0611d220aec7558665217e20bc471882300c2) (ReplayFast.packedGroup 6 0x3a7a8b0c6bb0e0d457e357826ca27b015432f8224a22f1d9c3e350db8d021d72865c7670f8942be24884e4a11f3a4483cc053086941d682c80caa0bf125c27f5059801a1ff2821c82b20d60342818c04500921572817c1af203f01ac2c84e81835200aa5f7c5e72279136e10084da91e707ec83a48eb8c0a40c2472c605203d238e3a2911691b70a5486d48d98c0a410a108c64b0421234e1019058918b07e485748bf8c86423a45dc24b1d0122be0fe9078915b093c5f748ab83ee417a116c1f9045921f6100902e85e307f417842ef83fa0bba179c1fd05e50bb60fe82ec846307e4118422f83f208ba12fc1fb04bd096e0fd825a84c307ec130425d83f6097220ec4110839107e208841e88431044210420f83ee083a10ac1f70429139e2fd84e68a9f14ec2a7454b8a76152a303c5f90c0d1ec62fe87b083a317fc0e847b38bfa1eca3d7c5fd0f5d13ae2fd84ea89cb17ec27244e98bf613a2109c1f7042508360fb820c90bf21f442f48a591762292006c8d30019203e469880e8feb234c3fa48a991ca432a440c8e5110120964728824914f236c46c485b91b6216a448c8eb114d221e475889090b323ac42c45c191e61702435c8f310d521ee43d8886901722bc40547f7915e1fda408c8c510211f7647187dc900b238c402461b917e186a2e0c8ab0b81229e45685c08ae7229c2b948a5915215ca3f1c8a50ae500363f1800c846707e411950938bf2424a8aec3250e2205a41a882fe9197169c2f788caa2b706840ec47b58bfa1ed2810c7432041156e2f8855a904f180c41351318b5644c23d5c6050f55027e102809e8fcb00fc3f250c983f64322844c20121111c2610187089703080c5c0505b840a416a824c67720911bce10186f2844b07fc112422383fe088a218c413086110de20984368e33150438c5033840640ca0b6c54302d9087e0ff821e844307fc110421d83fe0872120c2010481090e100824284cf080c133423f840208fa11ec201047908ee100823a8ac714f42b1455d8a7a15722b0c53d0ac1128620b84a08867104c2194435882610d227fc60109fd112e20a844a84df080c1374269840609a2136c20304d909ae101826a8a03180428044fd8c0213f2281c6010a05141630085048f9b180c3e647c58c061f123e4c6030f910c0e102830285ff081417f42fb840a0bea17ec20505f94066102901883bb18140ee41d78c0a075a0ecc60503b11f1e30187c68f97180c3e550f987c643e2755c7471d554176101905ca2b3067c0e05157835a0fac0efc60503bd45562208590a2a7147435d8ffea2a310fc297848aa29f125c26b41db8c0a076a8a6d0dd0ead452e3278733229318a434551478bce1d843a0913c8697066c1a5455b8a7a1cb42ad48278e96209a85cc601087e16424e7c605139d220e85c88829143228447751458ca61a328a1c0ff020a00aa8a0c487090a193c337868aa27b167489e513f8e861d5a89ed0ff0f0144ee46b8752a273143c892508383fe420a89bc5a10d0e1d6a89ac76b0ed218e2899c5cb0bba1ea2445c8db111544c60d08095038144be3ad88d511e323cc2fe88f10f6121464698850a25b20043ad512b8eca17f41e687450f613aa6302843f0a5e3aa2894c7430eb542862d490a0860318141f78300a24f036c015454d8a761532892c43d08bd448e46c88db118d1fa600688af0fd1428639890a0a243193431c455f8a7a17c42af511f838206941b8511d890a446e2c681c0914322ec450489391e6224a88cc6ab0cd61baa4dfc203137d445e1eb91109d2f15ac2b4834a919714f474b47138a7a1c4a464c8cb119144562f987a08ab710a42ad44c98a7a17c439884c8a22718ac01550a18a7a17c4850511184520d2a887c53d214143fe3ab88e9a1fe23a2886d0f30ead442e0c4818100554426340845ea20f17c43d45105892e177a881c17f005544061a7833ca1ff23ac46b50fd8ec61c7c87dc39b0f0143e63a690b78c061f3c85b50f78a761c742a750f5865e0de265bc5cb0b8632da879c89d11ad43c60478089005543be3908756905f1d0441750ed871e218c436c8eb10d943963b0887890c323cc43050e38dc6436286fc75721af435c43050dd913e2352451c8f3114615ca86cc7470e9618e22afc5a90abd42fe47c88979196225a85bc7670f8d42b638f8756a1531d0c81250a1830e157a84ec5a1212f1a043ad50938b36148c30350878ce21a32842c0b70055420e329821ea103043c81b481f90fa207a81dc5dd0f4940761a4886591b62192757c60307d21f1c2ee81d89d5b1dbc3b686389d5715043b687189d53043427f4ea58a7a3a92753c43b0b213a962f7855e9d3f14f42af4e978846156a748c53d0ab522e645d88b8813f059c17d409d813a003c04f4e8f8cd639fe326868c9cef1b8c37286389ce30cfc1e58e709ceb1d8c1cc87809ce30c1417e839b05ce3e2a65cc60507c232de0d681d8939f072407f81d690d321f443449bf8d5209aa4dac8b1113f23cc47848858bfa1d141e087b090f317f43a283d90f61214e11b8364909b23ac474483b913e1e0446d88ec863b0b9c18e483985ce0e3a417c5fd0ec21fc43d888e911d623d2413c66b0f89207681d88e8902b22ec40e4801917222ec46f47f18ec21e023d5c1c903b1084602082108e2717bc211855c8e1302d415b89ce8dab))) (q (q (ReplayFast.packedGroup 6 0x16043b387c90c0601840118025016e40ac10f4061874a0e9c87c8375216e2414030821f874e1f3c3b387c90d461b4432683a5043e43e494c8a51129a25645f286831f4925663cd879f216e15ec1d387cf0ece1f2435186d10cae3a4487c83a525324b1c540895714e60f2c538495796821c847d5494d9e5a094c7cb4905874a0e9c3cf87cf0ece1f2435190f9216e1d2c3a385810c061b1496589050396177c20b849720561bbc10082c701da255c4ad894d12ba49a44ac49058c061d9c3e787c9216e163c2c0874b074e1a8c36292c125964b3487c83a525321d1c0ee92c9259e40ac9628904a59f0e9c48d52cd8d4612f407081cb25920772965c02700524362030c58f0af6018407380e9011e0702963c7cf081e0e9c85b858f03ba1d9c3e486a30e964b1c964d24f021a1bba963c997258b04fc760421f8cb2087a961c04b03254b0600a801721b14afe431886d071521f633b887ca57b48dc80b52bb8cda1d4295cc72d0f414ade3e487cb0e963ab295ac62508694ace2f28606a5630fa48a152af8bca147430341198bca146430341138232044c01552ad809e4aae05880e2a55302d407152a780a2158a952c05100aa1572951c61f0ddd4a862898aa88b6f16dc272529f902205e294ec5bb09c94a6e32a8734a52f3a4494b8e9ea4830474920529985fa1c5c38a87c6a52f014c0c547578ec21d5c86e87aea52b127401552938bb6077a389c5a70e254a462d3848aa51f0fa4207528d8096013c2ae5143a4da450c246d26d03ba076c0d5848ca51743643e552898202041c0155217809a485a943c7630f014a1675690e38f8e438c3e452838c420bf2940c765032949fe2ec84d0a4fb02ec379527b8afa163424452798a62121a93bc1e5147149d65a8850b16a549ce0f4898ea4e318bc39c526f833a47da936c1c7034e07625bac2e716e9473e8e7841ca2db071c8b6526b838a0e6c3b190eca4d30f2c0ce923f038a219c40a81d0a0571a8c815526782162e02932c5f324c71b2c3d352618d96136292fc1c70bbd49762798534a4b7010c07152598a16495e24884e8a4ab17643e4517b835645ea929c10b03b543b617383cb21da48fa478c74311e149163b39244a4a31d0c3a08ac6a49f0f9408581dca39347243ad524d851e2e04142524b87d21f1a924c3e503b9491e2488890a48b1e9420490b6a4871d8c35d8782a47f067491f52418942177a91fc3cb215147f62f391fca47b1d0c470523ba0063e8c1878f46a4730af41335237a0c21ff28fec71f23f948d638f839b228d48ce38f871d18512fde32e8224968748cc5a183db07a22d725a1cb4307a62fda919d231079a0f645a2523187aa0f241eb8b78945b1674516522f80a642aa916c10f02b548ae86e875aa453219447b912aa44f1ed4912c9b50c0d28b62cb85a51459488e23d84690b214886337866d0b21321e2f1854e945f28bc2cf8c86a43f1da432e8738a43b43cc2a751ed8c9e47b290dc1fb0421431686283a0a4331d140cac1950c0d485e32c828104494856302860307f9484e0cd90a8a423165c39085e92349483e73187771cd948362cb85e90e421d0c8d2520b8e3e45363b0914d0f61311e3a08743188d482645c8606a40f1d5c902c8010c0d383e3a08743189937be054829704b5357e6af8e0f1ac60c3c6ea4d5fa40a37bc18a8d5ea40b0c2c1838d7c937f09ec4df52039b02385c1838df290d321a447e48e18b2e1c742f591a490bf217c470431d87360c72900d02123ff437489551fda1fe43f28fdd12b079a066c17391f98e8a40728fbc74322560f34173901da03a23da8fad07b108d23c68a6912a832b23c4458418f832a004c0c751f3a36613aa8f8c71d0ead47be05d802aa3db19343d151eb89e614da8f4c6af056e09aa8f3c0b504d5479620b85dea3c719ac3278638a3c30f448cd51df8caa47763518638a1f71d8c87d51db8c36412c20e51d985861bba8ebc7610e821df43a986f70f5d4756834841ca3a719c48e8c00f0481473e43d882ca39b195c21a51cb889616428e4c8a511bd471e31487348e1f1c3c39a51c5816203828e1c2bd208947062bd858f038146fe0278432a37b10f485748cd8bc6164c28c841b119946ee0888117005521f6037887ca3731a1c89451b7a33e1ea28bbc74522ed46d632f90aaa367225c45b51b18a1642ba8d7c43f0a69153624284190a9946b635186d0a357106438d8e90a353162c28251a787de07628d2d10d0a9d468e0278434914322843be5193a32623e28d0c4e5217e1eba8cfc5d909b146763a683ef0f9946663a091989037225c40d519b8dba1eca8ccc6db0f5d465e24c8638a32b16ec3d75193912e13a28c8c761205b1d043d747e38a76122c243843b08321f8c44e854a85ef193c81686290e6506a60d482f68d731ae43be518f8eca46363a087b089f31aac27c84a0a31710fc27f51898936134a8c3c049086546162b78752a30719543674e81835e3a0281ed03d0a9546063c785dea2ff229c3ad516f8bc61c848b7517d89d642fc3d948cd8a9a227445986068fdf139438387ef119945ee0d3802aa2f31d048bbc7610f6145d6061802a85ef0bdc0b651738cb610d239ed0f30a951cde39e86210e6d45c62f1871d22df181c81e854ea2db069c0b6516b8d561bba8b4c3dd05e1459e3a687c6a2cb194421a51638b4e) (ReplayFast.packedGroup 6 0x32f4229832b098e0e22195c6010c0a36fc6ff869d2192230412f8d1b1c36028400393130656366265ecddf0c02181420e84a3071232f40958133028e346c058812100b201bc9898d98997b020437e80071b7e17de34e825e87131804299438380f218042c28577089a1214263853502560534171808100b6101c68840ad9936010432586b707061bec05643839bbe1bf41c184c701ba18043028dbf197a1a74864825f1a36028467043839bbe180430286fd0a6636fc65e869d2192097c68d80a1015f052c67040ad9936113420f841d0a7617a46ef86010bee350434e90c904ba097c0508007015e02b498986fd0966223c2e08389070637dc6888d8d195e0afc0a58065024535066538dc308fe350264dcc9b0d3a36ea69ac005009e133432b84351a6a1bec6a34005860a0834002820e9a8f377c32b804f099a10d46a3869d104641b412f80a101c604ac17186fd1bf6101c7014dfba58e11c465e4d35860a1bec6a3869d006634d4829820c9a6b377c1828033041a20ac3fb86fb1a69377e300860505220a6414f82a51b9b36146848d9580de02c40944d359a6a351e6e184711a831bf46df4d35889a013c12f80a1000e020468cc12b01c5326e30086051b7637ec14c90c904be230468c80a1000e38649898d95065701bc15f8128800b192431f864b0c1a182c31d8305005a000c0028033007a34d414c825f107a214464d8dfb1a8238dc1958ddf06fe0bca64dc4cd086a326c8708e53258e333264dcc9b08f2351a6a5c1f710922114830906d042208341078003006600f431d860b0c7e19243228ceb04f634d414c825e9a6b36ec69a8dcd099a15649174ceb9a96392a673d30d14320a3c1429335060a180c998820f10562094825884719fa339c1ff87d899cf180417186fd025633ac29b8535098211342518ce70082107299ac291053e0a9466c92f519a54cc6301864919f24cc467e53338c061f42998c7910fa14cbe1aa83faa65b017c1589312a657180c30283f8a65301a401553278c0618141fc932586ce4852991c3cb18092f0e1e98b2696532efc59483c71785352e6628d4b1cbe38c42ac92dea6431f5c6e8531f80be08c298ec0a9217a097c6d0883d0c8a4c6e830820ea62b0e8c98a53198cd6180430186a30dd54c5e09582e2a62b0ea430187d51b014c4e3328230a623180430186f09687180c3028b42a61b4c2c986530f8d8618e2986ca190c061f646c0530586d2285a37ac6010c061abc33b86f49bab180430186af0cd61bd24e2c601138a144c4e34ce180ca048250cca171432101c1b68a5a943328641968ce104e636ca50cc6030c0a4c3452c8a1706420cd41b6836907ee0cb42e786030b8633841408dd50f521f541c28e2a942f285c9828a64942f1814519499193222cd450b81ef1365264650c81e503d2264250cca1903c2271a986c40714b64c2e3028a6514660794984c36d13f14c1e5328a33260b07944fc4d519aa21ddc6a553038eee29a2980c0a9052e47d68fa82e2a5ff19dc84452fd860a0ea497c52fb8072083297cc6030df21f5c731828304f209fc67e8dd11b0200e414c869d014a0834829825ea5eb180430292f4a5ef0a443008605052a0a846e48d2725eb02ec0378128a5e728d42b8c9fb068f079453f4345868e15c41a2426b81760ad413540c98076107483480c8a5e300cc80b51d98d4619dc27991d8a5df00e480b52ed88e641c28fad1f504bd4bae33b8413040647a489a8011017e030495c85dea5d30294149825ea4a70f9492952e7887a143c273497b8dbe144c274497992f625e401543618b1e1f143e3867705820d8412152ab8086052c9554c758a3a31d2972c50d0a2231da63ac5130a4631d2971c6a30d994b860a78538a5bf11e43288049086d4b762cd850f0c0d4b6e0b280b900554b662cd92d78bce181a8f0c76523c14b560d683e103b94b4e28986db25a21ebc2b4856f0c0e46cc27252d191f223ec44b88b909ca4b362b38606a59716a4047818503814b262cd8523032909a6134826f016a0a3a963c0490ca211e421a52c58d52196413a86d0979f1a0c3408bce81d309cc02680e8a5831a044964957962e255c52552bf86060cf295cc5f10be642aa902c6570cb61e8a8f6c68314b9479e3408a5c9cf7094c12682571cf542de32e83350e71417600980e2a0671abc8f34b9f94a21a0c5cf502b808a026a7cbc22914a125c64c4868112e13cb626385349e37196411049839306148c28e896c930725c4288898297cb07a451a4be1856e08f23acc59d240a1d625bad1ed0d15018603087cf081d2d0600a80e0967b0c3c78d495da40a1d6a4adc6af04d125664cf81e9147901861d38a7300c20e9c1d290f914e20b9c537495783ca28424a6cac315aa0b9c55747c996b22dd45b347ab985a316c1738c4880c342dc87c83a50f9e4a641d383950b02163c3b387c90c06018412c905d0d5e09b481987ab0bbe17c43ce8a81129a2cf45f08be307963e724a6c95714e629c4371c1c5247e0f2c95f421f8042064a030c061074a42dc3a5858f0af61f3c3b387c921f2087c100823d04821b8c007801b003e01a486c83750382064c2f892b8843f087c85b83a521f21f3c94c83a5074e25343e78f3314a209147ad494d8b1e15ec10e8047120b01440e0421fa1f20e941ba40618f3e1f3c85b874b0e8e)) (q (ReplayFast.packedGroup 6 0x406c99648c199920a8c4604cc99a4e0a847124005800a296a65ec605147d326e52481f313252f360f381eb135500160028c9b260a2f3250bc605142e28ca64dc20f18eb101c6fb4b5d878e0f041dd8b5c97ab48dc0634bcd8c0618141fb4b29803e18e250cd06b018d285e0f58a64841f180c3028b290c0618141078b2b07a62f32107c6030c0a0ee41dd8b3a82bf0f641e68b6c824b180c3028bff168e0f4c6044005865a4c541078005040e0ea41d180c5051204940af49c5856a4bd2394c05d26250e261e58c52841f0c1400292fb07520e8c3008603041e1ca4148838891830a44152829f1a2a4bd46c847299046429c35b860325f223043eb8e6886570f3c1e88b7e855719dc11f420f860a001497d820707520e8c062812502be0a2441190a725f2396c46086030c0a0a441fc86f51c420a6c6d0415f84f20aaa092c305000a4bec415906b104641b401c820707520e8c0628259014a0a241078125052a057a092c0c5040e096414492fb105641ac01c813f25f2029471286a30249083e00280c5040e096414480a5060a4bec415906b104641b401c83a90746180c30283f90522057e97e825f0d2a04fc092c6010c06032c25187d70d9a18743758e68800b0c14986800507460ea4092815f050609dc107828304ee180c302832b142d083e195820f0557180c990420f860a083c411906d055602bc662820b063e32aa155c2ab1a46082c18f8d0c841f07dc108820d041e00f431f864919350aae15587290d360e1418f8de685570aac054825e824b0c149868033041a208c853800507520e8c3018605024a057c141832b138a285e50b83f925f21f5c7348dd11cc60b14160869b263a34b250bc6030fae38aa4e2c30500660834411906d0c061f5c6e88e6304160c7c6f94389a5f21f5c3788e6886571804301860505220fe4195829505420a6c6e643838c0618141e283c3076e2de2195c2910c0218146db8297052634546ca8d9082bf180c3eb8cfc824b09dc13c812525f233d2092c8c10c06181414886f507f2336414d8ce2800b4c3450c83050c02180c002815f00660834411882b104a429c83687f7108e0494195828f19ea4c646778cbd05221bc2195c00502be0c149868033041a208c8538825108e2864836882b0fee049413d832b0522180430186f1070508ce02e8232870700140af8305261a00cc1068823214e20944238a1920da20ac3fb812504f60cac14885cf0b86396c3808e4f1cd20e0c3d493328707193c65d826886fb180c3ec432b8c06051417183ff11821f647344125806607dc1438285024a285c195837d263227141c181331a3e22b468243838d464c64300860305c61bac3308383115a0e224e2d31900f218042c285771a6a0b8c4e280dd029a122c6648c7525ca2f52664c4071bfd27164e28cc89a6b04ac0a38cc98c0a1804058812100b21a8c30186eb0cc208c46cc84c724b90df630086030c0a382c6d2805d045a08c419f861104ba0df471283f707fe0b8c09581471a810cae3008605065602c40378121025204ac16182bf05c6382c2008e248657180c302832b1c16349c099872905c60dfc1be83ff1bd638941af83f6942f18043018db31b924c646e188ad1b0a2cb416082c31b6e3424200813305c504963008605052234d40588129024a0164095807f0362285a0afc005261a286418286010c0a057c143828519920a4469a80b1015e04a4653806f0526328a69ac2910c02180c6758b2d1a6a34241498d049a6b0a5c14e8d8499d7372414b8d26999333ac6e48e0b199202bc69380a91a6a04ac20382e323ea2124305931a9a6b02bc69390bd1b4a010c3008d351c9e1c146a0cf2d1c8534d6034809908fe390c09c89c4815f180430280ae99d71804302931919d6370c6608d35015e347a69ad319217a0cac6ce4ceb8c02180c31f820f104641b46758ca7195e34d464b90bd0e52328c1be8b2d058232ca69ac6010c061c143788009098e053492e4ceb8c0218141958d1b19d602be05880ae9a37180426381510a6933ae3828dbf1a3642f46cc432b8d46180430186770dd5057e002930d060a057c13d8cf519264c64677863f041e208c853832b197b32f466c8cd3856e1bd265ec6010c0a198c118805900be334c05d82bd02510cae30086030c0a0a445968cd9053a334c05d8cbc82bf00149868a19060a1804147815f104a211c1958ceb1992396c38087031c9e390c23f81510a6d33ae05a82910de5339e3008605197b0194094415f841e057c3228e06865732f409582e3080e0caa65ec3050c020cac0af8823214e23046648e5b0e021c0c7278e4308fe14da460c6010c061abc37890490dd60af4330866b07061c04691931f1b410e0e6ce931f1a3d0cae30086031c0e382c38086af0dd619ac7014005a61a339c002827b06560e0c37c88c119890e0e1c186f91989057e0fb8211041a083c0af803d0c7e326e3228cea870705441c148c18c021be437d83830a6e11fc7254389880e3632195c27b06560e0e37e86f91c7d0cae1828033041a20ac3fb80b504f60cac2268383071204ac0a680810df2016c69143898c0214d21c1c0330c02181406e814501021be402c805b0242348a195c601071202b606e8536800b0c149868ce71a9628641438ddf000a208c41590a720da412c3fb8d351936192c02080ad0706) (q (ReplayFast.packedGroup 6 0x9141fd85c3081e4ccc34887a908fe4c6467a86fd1b4933e66d483fb1c0533d66cc82451ad9339e1fd8cf48e5f0cd467383a108160cdc2c485d1064a05b419a836d06ce2364156800526661cbc3c88287051e080c0578d23174a42541674ce787420d9c0028cbd9b0209141298dad07f6395a64bcdc311b633ba63ac605027e264c4d58c5f83ca263a627c60108fe053c29b4c3984ea4c641644b9d8eee287a5bbc47f01312cb698c87e10591287e3018605143e30e462f83d916ed287e3018605143e313c1e58b9c943f0f4c1e68b68943b35442e185cd0826136450e8e5f19f238dc2578930943b104c3bb8e310a9224da1d0cc9711b200141d08333066e180c65e87d50c0618147158d8107ee0d5450e43a1992e23643018605074232f43ea8e2b07ee0da46738b2c87430cd464b88d9000a287c3b983a106ee2cb42038c7506aa36a21d0c325066a236418286030c0a06c41b483f71bee34f46b38ddb02c200f42038175218e0e8250fcc97000a180c30287d5143e0da41fb8e2a943f180c3ea8377143e0d547154bd597aa08526a0c62b047200aa691c04300d2025c12080d32225345698c8d090596344633882409a1301a403282ca99cf101c70b4cbd8b9e180c2e18cb38fb21e9246cc3a311b2325e2028603197a314e57483d31591276e4de83b913b50e261c48b7e98670f4c6194c0d863e0d9246cc8d9065a181430183a307ee0ea40028355143d2ff683584b8969b208c83690c89687414c10a4a1f8c061f546dd4a1d848a36b246cc8d9065a359a46cc005060a0cbc18f83311a7a376c714803d0e160584324821510464304178833f04a609141288e1f1b2232cc1fdc671070701a412042af8d36097a156c2ad07460014182832d065e0c7c19882af151a18146f38a36855f181430183f9055e0cfc1c18d671c5234f46ed8649007a0f6e385816122d208521c1c60507060fec1ed83d116d90fee301860516fe0f3c62942af8c0a180c1fc82af24622d0c1c18c3e855f359c7148d3d1bb6192401e870b02c2085441190c105e208a46c88a1b0476234c712806f1b6e0abc68a42ad800a287450f82ad047a08ec5a6867100d2485467342ad91b20cd41908a1f143a0ab400285cf0c0618142e18bfd07f6102c1b687a517552ff65fe8d91049a0a7c1498e1f1c4a37546db4bfd8c06181414d9231168636346c4837b18752d361518a1b25ed287e50e88d9055a00145a683050b8615dc190833506663a7c50f8bfd1b2238a469e8ddb0496093438581611966387c96f8e19007e152432388d0943f180c3028a1e969b180c302823d047619c40348335169a287e1fd85cf0b860db420587a5143d2d365fe8ce6943b0d9c50e4a1f8c0a30345a681e5143d2eae3028ba3942629340f28b18943b2e8c50e8355024a31d25d1c369165b18145028a3f03ca2b8a50ec8d90b0e1624190932b06c923660028b2d192e36a446c836706d22eac1228ba3080e181450e4bab800a23641b38c970c0618141fc81251b2123660028c97165a180c30288d9048a369468483fb175534260028c9711b209145968da51a122eae6c882a317f923660028c971b522cb45d18d5911b234245fe8d6691b32eac46c4d098816350264bcc97047a08ec33880691a1235c464fc257193d342612982511a8d325e1b38355024a359c12982511c3e348c659432b80720852092c6030c0a0e0c684832b0249286e33b823c90ef0e8406387d7a0d621da37ac17d03510ab637a932505591bd66ef80051b7e0ab464b86010c061bc46e682ad06ce2ff2156c6010c06286c37887730fae1bd49958e691c56374415684010249286e6df8d111bfe4cac6fb8deb1b66286a6ffcdbf1a220d9c9928dea9bf701bc11d4deb9bee2ff46d9c29b052a36344e28db29b9b0a6c1518da4992f373464b8d1f0ce20d9c11e4c9784ae325c1b38d349b9b01bc1b3823a99cf32cc12b8e1e9757100414d81248deb1bd43b980050c06271405d8ce711821f545d54d099a120e0e1c18dcc9a13180c302812516da34161ed8c5291832304122824b193d230665182511ab11bd66df932b1a2a100468481250536230437a8d049a13345468482950249379e0f58a969b9b180c3028dcd180a0f1c5a24dcd8c0618141dc83bb169d36fe9938dbf1b9a379c5fe8a1b8ee6180c1b387d514352ff6301860516862d3c9918bfc9bcf4c9c6efc773266638aa6e6c2a1052e36da6dfd32701da36fc46086f5053a0a846c84dbf9b7e1dcc30187d506da181454b8dc993fa079451b4dbfa64e03b40028bab165a23046a08a1b86ce0da450d86051b7e28765a38c0703ca28726dfc3991c2d286e3028bff168a078c50d4dbb9b5a09146c04da99ac609146c64da1806e28626cecda10eee36a26cace4b0eee394a6a5c069047d351e11e823b0ce201a46604d419b0209141288dad19a234d6034823a99d7377c6754d2786fe23ca5d5c2751755348e0348671047d2f5e9078e169757385c19a920e965b2cb41438dd50dea2e92596c6010c064c645968ba5974a35641298d9c974b09341228d70967718043018b3b175618043018b3b0dbe2f5a5d1cd59053e35e259dc6dd0db62e92593c60516762c9c59183d917452cee301860516762eac1ea8bbc964f0f6c1eb8b26800b4c2c0024d0d889a14ca67ad319059d338e1a683f69993) (ReplayFast.packedGroup 6 0x36de3168201040618cc37582c896d70ed41dd8b6a9b6707b40f889aa8eaf1d043ab46e385ce1b8a6d4c5ed248536960e290ec9b3b1f3c9224d998b36425a6cac59d22dd36462cd90da9a8308046a0415f8782057a6c6c1a703ad362612892f0945f28b451748a18bc622821c6c65b071936163b088849afb19ac8734be18cee2f821b0c07306c103a605a80e8842306b48d341f783ee084245fc03b117d35e638a862f0c521bbc38b87cc8ab7169c2ad4d758eca0eec8c64d718db64a743d94d638a06140422392949ab314f48744d478e3a44342a54d3d8a1e10f427244f98bbe02f427c4d278e8243fc3f84d2380d6119c2254d158eca4b4a67cc3992485336620984150c56188c2d38cd899eb18ac311868a90771c9441d4cefa41223ba673c5930bd61c7441dc83b0a9d33663458482999b1c748054caf8a6232ba662c4130c6a188c2d4855d1d22061c39a47858e3a1e12660cff70df23fe24c3c74125011bb6376850492ef17743d34879927a261c4bb8cc1012a33143e78941125a252c3a085230b3a427446a88df113e22e430385b310f20dac4914cc58c6a18ac4bb92cf06d633040dc853f037e10544c389170c460254347801706da088c00f8241174a16443a88417081e009401481cd03961f042f88cc50c6a188c39c8941123e24dc390900a998b4b044a04cc1922e25dc00b862b0c46007c345836b04820db411188bb9cf622ec79182511d1132f620984150b5612224c3c93d03d2240a4bbc93d03ca242a4b7c74d130d25b64b6850b0a3225ba4b6c9770a1e25b2657c413082a02542d58484930f06942c84981a1ae48fa4bac98112ea106c4c34cab8206127427f4ca7a5c61b3435287c49143164c30347858bd622842a7438d8ab210da1c5c38d0b7e0e2a3bfc77f0b661e12651c59d22e1327e05d9238936b26d43d94c978b4a47fc8944bc3809e195c83f4bb797862eda649c1e524e526fe05a89be915b07e445643dd87ba0bca63ac069012d313e0268f1a9873194c026822097d7181451a8bd783d629fa5d5d05325f52e761aa867104792cb638582f293d7094c52849c58ca6011c11048d9895a29e2438c7f710551cbe40280f88ba3078c51a45cd8a922c4a265c4af17d50cae324832a855b07a45714005800a1cbc15683351182132c50e43a1a18221c41cf42ad8e5e23640028b9d055a2cb414742ad973a1cbc1d0836711b20ab400285d10b9e161c2c485c30aee07fc10b821906420ccc38c816d1d3e1734657824b04ae36347018b290ce227ac14545cd8ba2170c5ce88d9066615dc74f8589064205b42c385cf0e32086410b81ff040e271439783a106da0d9c1568291000a0c145d58b29051627ac33885cd1a820afc0808c9704ae31d464949eb8c0216142bb8241003e01bc31c86c321ce42ac24481530a6627ac00482571c752ca613282631a822ca25d5c3ff17ae09d461c824b1b3a2eaa61ccccd198a1ddc5d54bd797ae092c6498ca71a4e32aa5ebcd8519b2349c6c44b9d9872271446c8b9d26662f5a594cb2904812e764e28b9c98731cbc0028281165b23043f08a1d943a33041288d70938b1cbc1d088d9055a00142e785c30f4a1ea420589c504f60a045968c39143b094c64f49c58e5e001446c83a10b9e170c3d487a5081628743f08c3904ae324c1b68c75138a054a61cc72f000a325c1288cc0938b23641d08a1d040217441b68367055a16244e2806f050a090410b8321066618ac0b6802b020231d250ec3a111b2170c2e787a508161ea439782ad000a23041038c39192e093412b8ca28e5f1cbc1d0836d06ce174446c82ad000a162450e8c4f19ce2f5c65e931903fe085c190833304ea05b468a8d09012e040401586051216244c0f2893c99cf313c3b99332989f00141d08367143a0fec677872f0b9e236415685c319f2102c5ce87a91872339c98c8c4f1af21bf467a4cf98e5e23642e185cf0f4a2e761d0836d1755287639783a106da23642e785c3143a102c3d28bab000a1cbc1d08a1d081633e41b3806904820ab415f8b9d11b22f5c65e83330b9b080415685d10b9a162410b8321050205b40618d4099f3001472b824d1b592e7646c85c30b9e0e8420587a5055a00142c285870406099415982bb174a19f410c832104ea1c645eb89470c712876677872f07420db41b382ad000a17442c48c97049a33e450e8d67173a364267cc3a106da0d9c46c82ad0ba216246b18d8d173b07fc10b8321066601a40b6824119f2098c6a04a1d99de1cbc1d0836711b20ab450e80af173a0b1c16680691a3f19dc1204b9d8b9e170c139827b1afa1ea45ce8d74943b00143978cef192e09341568d1f143a2e9415b86fb1af1287e01b84b8943b0ab413182030e5e0e841b385cf0ba223642c485c30aee085c190833304ea3a7c0b687a9143e367450e93289a3f0e841b6836711b20ab418285d10b120a140ff821706420ccc0b68cf919b2236c6c24cf980d2090404b86771a8204041664c9787420d9c46c83051ae2380c70f8d3d04ea0a0464b4cef8e5e0e841b388d9055a00141828d23040e2e9403482410cee094c729864919f232f42058e1f1a7a351c1428cef138a00e468f82151aa348dc25c4d47815e09ec1664d3d8b9e170c6ca87a9143d348e00283a106ce081c691840b1979348e00283a106ce081c46c85cf0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x61c46592790e1e193c9ab470f8b5217bc29e871308460254387817f090a161446780b709364e8a39ece210e7a12129ddd3bb26c14ef63418a5aa777235c4268c20a7731b64891511d8e8644729d7d3af2736281287dd0fb27514ed60378240a1f74ed49cd859d0bce2b74551871f0a3a181c459884d21f62b229dbce5300554ed69d7939b2752281456e859d0bce0da49d9c51d14b62adc303912d8d061d0c8965111833a0f5488851b1a3622b7a9d8c0dd14e94ebe0f293a8a75b16943a191c8a7571c4c19b88caa7534e6c571505f8a5a417a604c3cf18114e9e08784fea74b1a1c52d4c798a46144c63c511d8b56179c2ce88e11a8e481c0b784190a0e447261dd0fd0d0e30ea0b9c5eb02e54e8e298842309a501b6038806ca7431a0c534539f80ca00aa9cec39915a54e6e0f5939985ba29928dcc5a1237146fe26191be97530b5c16e8ba8a72f022472d8158a72b1c7473a5393892e14b426b53918c7e08529c7c2dd14c51cf620c873ca71b0bcc3068214a7171d048f8c59723e14e263258214a70f4a3407151bd885640c494692a500ad142628491bca70b39dc9ae53838d0e1d5293cc423012a49e29c0c4230b4e233c0458484a6ff49ac56051419196108c04a853122814d8e9b188eca6fb03740ae537b81620572387c5d90b92232c211870f0caa13429bcc5e7240f167490353778e421d529bac4ef0b2143ae2ae90eb1d3d4dce52982db13314dc634085a1114e116c2b7909c98670f64619523383463562644cc89246630ba8aac74f22a94dbe2a087490b214db61298754a6d7195c2184e1b887e14bc70d53699f3a3c3c1868f4099130c14919872119114d9e84887fca6cb22ec52851aba0e246ac21a5363914e4d863418754a6bf1acc25048cf882a233a8d5c657050d231e89a88c68ebb1fec3f9445b914e222c3ae91ab08b54d763a683ed0f994d6e3a687c482e705cc41d4ba785ae0b745d353598fb61f1a8bfc72d1d3d3fe639686c70f5103ce28680f31ff1206e28680f303a2206c7fc48c78f4e1e9439590288fdf1c1c3f788c70ade45fa891c75522461c1a2b6c491112617042b690aea6af18dc39a535582ba13cc0a95353809a479a8e3c61d238d4d461c08240a5ef187497b4f179e2e1c047894f2d8c5618d43a88f2ca69f188c3158688a69b38d42578e5ca697488434446ed8c56105431884170dd903be0779268a6931894316868aa68f18749175345821e14ca9a1c59723494d06058933e894b17fc0e2876309494cfe032811e9aab36046aa830d1be546d602a91b4a67b1a0c5ba533b8d5209ba99cc68716eb1d043b283d3225d209e4138b749977187c65d533786664cd60288222a66711fc348522d8a5e48b2998c2b9170108960288224a65b02c408f532b8e9e1d24814522b8e8248ac8c653278c4a18cc3685325a442439a915c68324554c8e11d823d00e60e02990c1cf09cd4c7e3e8840e836b16940cc81b4a63b03041374d598886356298dc1ff04060a1298ad31507a60f2c626531598ba0f6461a518b8f9e462a8b2d0dd2139311623891648f0b1e14622530d8cb2088a863c5df0d56431a985c0410c96107c982d04b105607da97ec6a90d994be632791c70d154bde31386cca5eb1ddc803529ba4724a6a972c065012d4b4e1f19166a59f1d0c3a08bbca53b187c31787328eaf1b843ab529586be0c0a939c65b009e42aa938d239234d49163a687ca8aef15dc2ef52438caa195c2b152398c4218bc3664c7b8b2e168463d5237a4d62f02918c4910a161b84907d2d10f69482e28592b2844b196411252098212056a8ffc0b501c947d60878158a3db429424351e78cba088a8d7c7412415469e32a8732a343111c282518b8ece1e9a8b8c601087e356208dc11b005545be2ed84fe8963142c25851698b3a1794390903ca2b30f440ca511b842e0a3a889c3d3231d44361f4810d03b543fe24491af090d43b65e184869bff195c9174cab887e32aa2a5c06901311296426889d0bda165c38e854b094a37fa81ec519083640f430350e98cba1cd286fc34f0591436e2808505087e14e2863c6e909411296252877ca17f187c938454f8e42153a84bc3e700c141fe81881c0a0a70b7417089c8987723a43aa4b6b877e0ee461d4b5d96ba2dac5bc4ff98dbe495a638c54706c9308638f86bb0efd3076610871f0e3a3072610cc210e4231c27fbce490df63962796c4150a7e1642791c90303e624f278dd1ed0d0e479a744c6030a7a17c43b380b69cbf244c0f5893c9cb7034c06c802a9ca716a40bf9158922324ec0f589108e7b165c39e4c9b979a326a727c107046a33d2721c5750b06070271fc19f02d938ee0d180769c6f16ac04a911e9c633a8c7f082551e8138862bc911a99eb110c03b4cbd812a33d465e4b6b87722daa70dc48b090a19448554e1980ca010c04c49f58a42147428689f49c1735d43b2839705ce380e47a886d071d37fe29d85e91121021e49a8937005502164918921005500060428001010d1d563aa85690eb937de46a889f1ae937ae3a08de78db61ed485f92568e7b1cf43ae4ddf8e86437c91f47858b2e1e126edc1a3011a07026eac76707e21f1a6e6c10f0a5e462a6e1c7410eca1b6c8d04dbf8e9a1d1c17f4dbb87760ed456345fd835a0fac0ee4503821e1ba428145b98bfa227c45185b92319) (ReplayFast.packedGroup 6 0x17c48de928921420e9c111924ca80b29ac1ec8a611bce297a992c8c1264a22eaa01c0950b561214244814d0d1619c471d421da61a0a2c10e54018b2e16746144c178e821d0c60b4801955e0dac1f4806115622ab454f85e714aa16749f588df1172181c29485131336043455447538b3a1a0484988010ea54ffe45c88a09fc323b445391f09ed33da4126824b048a3f847518f4127fb011c9fdc65304454fe62a1853d032546063cf9180a7eb1bf437d8ffaa0ff16a40c2907ea7df1c4417e5335838a06741e581d086770cec99a48818c7a22b420e888110614f969f2828f26620a129f2c051261a088c145861f01760ae4137533f8022048a887c5a9221d46560a580b1012e00ac99f81c71c7d1406449889f2329047e27e8501088e047a9f1c037018d4f7619a91e6a77b094c97753b380be0a7411853b180d2026a9d3c5490632308a9d2c16503151cee29e85410e754dc61ff8102a63b1d0c88852eb8e9a1f328cac4eb09d215bc8ca51fd834207728f2c45708393866054825a9bb716748fe4b6b9d5a4e125aecb6b16b9321e2c98c8698f7167463d4d8d82963862359c5ab1bb510e60e38d8c86bf1acc98e40eb86be0acc075843904dd2ca61008b28a393334c9754cf98bda33e28d4d1a90f9546c624c86b4a34b0a2c98682849077179c2c9883aa283105c20984d8a20b1d843c14ebd82763af25d7c6e9175d35c63da856f1ae1322e2f385e31915116e2ce845a8a0714bc2814cab8a5e32aa6c8c57d06c935662f390fc9a7b14fc8f24caf8e9a3a94216857d278a3ab2635c73f1ab12776291852913b930f626c84d5092e14da5d7c10f112b14b4387c4970a01153e36587a888c31c8489f445b8bc6153a217c6012209046e217855c822b045408d407b80f6117a081d39b15c6116c61e81032736148c5d7445ba75e22540dd870f275e116c08188950b5201e42d085f31d4a157438d84190d021d5446e888d0a46118244ad39b15c630f41b8845b18d614b42838c3d02061c3c2f993af273622545d7cbaf15462b84636c721114220049c14baf978e31b45d748958b52296c56f9371112a22d416a9093151a16c469e86d90db61cf45744c6ba73631ac22d4c6d8e4236444504c6ba762057261ec1030b424ebc22d939b0e1e17fc85093f5195e30f46368bc9033a1d0c29d86872252472446a843b087a218463591110a5a125c9d38c06995f4fd438793af2142040c9cd8ae10bc6424c45a88a727491f8e9ee88f48e7b1d9c9ae41038fc6040c22d91b10a624ebc04a914127361cf23f1d39b15c64ebc8d880950b5606940e0816f020645049cd8aa30a9b2b8488e8a5a82074ebc8d880950b560da4387845b0a6245049cd85ff27c62adc57185e3033a040c0b787430b2e14ec52d93bd27d6472446b843b113a1532081c59712522b8c04a85ab06d22adc9f48531195e376c7108a5b090a4fac21388df005622e408188a10a262b7a39ec5ab0bfe2a8c55b8ae115c61c840ce87430b2e178c8d287e302de19fc39e5141a75e116c2d491412361116e22d93a8a10b160c0d19084978b11142c8445ba7362b749d9845b178a4e6c8b48ae088b74e6c56e859d0bca2f1428c86072736116c45a88a7156e36663a18d98a7674e6c9f28aa2a74b4fbc55b445ba7362b742f2939b275e2f14387845b15d21d0428c859d0c0e22d445393a50eb5116e2f885a9034a14f4301874d0b2210ec3408add0b3a14642f28607116a16a422d4bc5a7362b8c5e2939b15ba4e6c2f2859d15d24ef43a0851d12b948c62f29230a3634e6c56d4bc5a7362b8c9cd93af178a025456d4bc5978a318288ec59d0bc61c8488e4c61a7362b725e2cbc5273617942ce93b2978b4f942f2939b23622f149f2851d275e16ac88f816f2736306c6ca8aa298374e6c5704bc58b3a306c5e28c6318c21c849fbc60710024d828d8d3af034a16a4301874d0a7a164421d870f0ece4e6c56d90b90bca167456f851d0c0e22c444991b101e62a329fac369275d4fce34393f18eca44ba9f7d1b914b54fb61b48ab6a7d71a0c89453e9833e05f40e053e78db62b7a9f2d39b0e1e4ebc9f1859715ba2b8c28e92b3116a229c9de939b275e0da455b87430b2e1d6a9f1d0a115c14f8674f85630b4e41c29efc42f0ac53186291851d18c14f764368390a7b7195c85551b1a6ba1b6437491b0a7b301440c9497d883625f29ebc50702b14f5686b909c871b014c1c653d3a4de2c6a9e8c55d22e63a7a9e7c3b9078e2b62897c741225d4f363a1912921ae44429e5c5f301ba1b2c9c953c9875229fa9e3c15302ba14bc09441039c36040c81b51bd8b5606148de53c5840a08041b253c3a4421a2a9e0c15302ba03b428384e69bbf165c3908dde96d70f1c5b553bf84961ca2727c0ed206d140e21f8502835f022c0d78e4ea773481485553578e564e1293cc53126f9458e2f89162a20f1cc4883521d959e142c566511d8d0648743aa50f7911a22da879d04d21391c3e9cd8ae7275e1c3c38e85eb27364ea48798adb2126364645a88a71b2143ce38e809521e6447455b50f38b56165c38e85eb034a070452d816f26c243cc87b50fba7721f32387d39b275e2b8487d870f27364ea42ce85e724f222d44539357156e1d0c6cc8ada8e1f14c4387535786d22a8c52d871f26c149e630390930a0e2b6c387c713030a)) (q (ReplayFast.packedGroup 6 0x207c3b985f51132180c2ef875f1076223c5558a47157e49ac568488f8ee6328c5a48ce690772abc5888ad5073620ea40fc88f163e207c58e488f9132207c4478bf91589207e59c93dd103d2c967b8824b1d65207e1d38061050e0f9c13445c382ca450c0eb85c308124f940a690ec8f831f0445d90a5090e141c3418b0a8f834b3c5998b2f24222c922e1c1650042450c92781d708124f94137814d23da0a1a094c36d06d602542d581c102ce188480c861f0c3a49e40848e1b02de32f4013867f0c9a193c3288193003600842a181650942170c3e0846902b603b409483a70f462ce4205926d103e23f2585c95d182e25746ca8c4691fb23f45238a4b1472447451948fd91322c2c2ce88fd16ea2a82585cac315fe2c241ec87451bcd23f62ce8d9516ea2b4244cca6b162a2c7c88e8ab2903f2264585921d266a207c47e912b0a262c3244cc5130a3a2e0a094c15b094217d42ef875f0ee24ac444c812907ce2d2c206888f22a62d462898af896972d244478b0b243a4a84738883b148d2d26447921d07364a8244cc89917f22a7c6ca8abe91332bfc58e894d0d763e823e0c5ab038205942a1867f02de0dac1b684850a0e164439f92bb167217d42ef87c111321d7c207839516922abc58e883b16212d2659885e512b92ce61d387cf0f45170e30186eb0b861f44438ce690df2398a2e1c5cf0b860e9c3d4416786d60db404a85ab0382042493c922f0446059c2208489090a19fc33885071672488430188c114ce21c42f185e517a12ce62a1819290e34b3c4ae416786da088c04a85ab038204240c9801b02ce0e9c04a927902120dac12085ab038248bc1b6868b1176121c2838b268f3316142ef416786da025493c85ab0382042491781930042150c0b281670f320dac00d8241044621c259bc59d25662cc2438c09524f216ac0e08109245e1a2c45d8487029a075c4384b2794ae2fe4533487186d60db45198a5714aa299c5318ddf14b11e66111809524f216ac0848e1b197a009c14791a50d161aa424484a10c721b342c585850ed21c643cc85de804f042404a92790b5618943168015004e42ac1b687c9032607023e4c0950d1649ea258c7431bb5042608481ff040218b431280950d1622ec48a4109997a04221eac87103ed042604a8e530a7a49e42d587c901b2034c72d88cf0d66068c0c3836b281e04241d3855b0be2500c87083d5166e09ec59c8b2700de12c2593c1a306d6025429e85ab19ea4c940a6848b21ce35f49108b3b164e48547124b3996724c945294b39a64608f4314867105fe28746af8ba0966f0a1c3d4876b04dd12c69918a1b19d50f561d380951cb61d6406c80d3119e4a2471d8d41226a1ea43d286c104f61f3c20586eb0599042604a8e530f92396c1b586b3030e49e408483d509622cdc5608b19155a49ac5694b378b3a2cc42f28bf9158a295c54f871f27ed25762ce895c96632c045538abb0e3e1d0c9bc44b187aa042404a8e530f92396c3ac85ab0d66061c06c80d3119e0dac93c850702b6122c07692890cfe12c42ce8b0b0e861d6c46a88611662142c548931d14bd2cc6549931d14c12c2e55e850b1575223e580850b161512c6a038ac087ab042404a8e530f92396c3ac85ab0d66061c06c80d3119e068ca07836b018a14f493c84b116960f54283815b09161214037867f21c2223c5b28b5716922e5c59a82290e3e3c941288e8a911f49d444785e70e3e1d5446b884d21fa2dc42858b6e911f2e342858b8887ab02541ea87598a5e4822258c36b012a493c916928902b6141c1eaca4907aa17942f38b0087ab0f545a88b2f16c21d645c443d589620f542488b6316a62cc43acc7430e3e1a0c3ac44b18b3a2da48968b3887ab167495988b3110e1aec25941098b56025472987c91cb61acc0c380d901a6233c0d1940f06d649e4084924f245a4a240ad8e3b0a0e089c5258b17018a2b0c5848aff163a1aec2f684910966223c4438861112622cc303856726423a5a084c36b0a7a02542d58b4b166e0424991823d0ce2287453341098346031404a85ab19ea03b40a68109090a10645338ac3118231ac54c819d07aa44444318867110e20540e885b516122c5c2588afe9697181408293231c752cde0d1836b0a7a02542d58b3716ce2e1c5a5822917764c8c11e867114392eee67a814d02122e2c5ca850b1d0e094479047c9812a394c93c85ab02a60574283852f249a0db41b58c11251250441ca8409081a0bec8a194151bf62eec59b8b670f922d2c1148f5a97770dac1b68c0117f630dc5dd83cf1ed1300604a815d0a5e054c0769279033a3002a0ac36d06d61fbaa09d325051150468d280bb119e503c14786a90d9a10a497b90e70911503e852940b8446194c24447ef8fde2fe4a0553bb8e3e4eeaa05ca9716322ab45838afd281629925fcc59d17f22c04534912da25a4aca5fcc59d0e86179c9bc86070e3e22d452a88a727d51fbe5fc859d157a295c5448abb158a1b7c34184910d761fba5fccc4b17f2310c60a8c411772502e38f86df0d761a0c89152f9817609ba608c0950b5610ac96581850ac24be493d4c0198022fec61b83cf28153006a078c01182250361e5940ca81f0f5458e8ad5281b1d8c0e29335103221b44a6838ea8172af45448abb156a50260e2881aa80f2ab49348ad2a49b02540a98e530ab6) (q (ReplayFast.packedGroup 6 0x299465e821b02de170c60c8c25185217a41b58c15185a1d0c2d581930036059c2a181b707961dc661688e126863da4617871b08121e8c90b93248b8732f41b5836d0816450c60a8b57185a30a460c94010e86238461787cf267a30c20cbc0f3012a49e457e80570212009c65e821b02de03cc1b58196843702542d586b30382067c72d4197832e2c5c7079211161d065e06c92b1162e065c61a920d18b1065e5608a491bbe2c3a094c2e71581015e65e836b06da03cc013809502a603b409483a70f0a1f0404a9279021203cc1b6836b02a603b40ae852f0252009c65e83a70f0a170c2d5821b032e015c2078791051e4f7485b90a50cba014431487c90381015e04a836d06d6054c094877124f2042407980ed02ba14bc0138cbd074e1e142e193e507fa015c15c828a8ee30e9c2d5876700c21f3c41383e727ca37ec71087ee8b8730545ab8c27184a30a460c819d0bfe2264248853b0bd207141e58819103622445fa8765212e30c210dc2fb013e05a40e04197804e0db465e8129074e1e1404a815d0a5e141c0a980ed06d603cc08492790ee21eac02b816f27ca01840cb93150436170c6218c411bd631322e1d269111e31720cbcb65172a2e145c78b990e8a484202bc129074e02540a9836b06da16ac35980570476170c15a90a50509015e04a85ab0382067c0cb8e210d660db41b581530f56009c65e8129074e1e140ae80f324f21fbc238881f050a015c8f7481f82ba14bc283815301da4c349628011278e0b241d983e7103e2c6c560888f8e8a223c62a8de718ad223e9348b16903f2d945ca8b7323ee2e623f7c489214a22ea3d5c5ab1afa21f445d90a5261a49ec4824771874e2ce43d1828b08161dc415e86f08ee31eac5b28b7317320f343b84785812a054c89881a1249e1e123d5d3150ee31dc43d586f91f620c2c7f447ab9f5e0c2c7f247719f361be47cc421b99061eac64786db1f3504a604a815d0a5e054c0768cbd06d60db40798027021249e42d58737025244c43598e210382390c8e085f50b12067c17d87c10fde4294a07821b0b8649ec00887c90cfe072c27193c70c4e18a433584a10bbe1dc41f387cb081a207c5ca8c8d189230b47388c5a903f32243aa88d5102e207c524888f1133305499a8c18911f223c1258f6506123d62447ceb90df23ad240fcefd049639e23f7c7ef1176090411d82b525ee0a223f7c47109c6015c8f782888f832cd440f8bda825302540a98cbd06d60db40798027021249e42d5816f036e04a4082924f01fe059c3c28409081a450c8ad80510bae1f04a098bd917722f4c5ed920d17691f0639b827904de1bcc30f86270d1622ec5ed8c8920a11e1607f93e522860144234c28526760a3a094c0f3162e04a40798a49021202540ae836d01e632240a987370a5e141c076836b24f216ac3f7881f020e059c3e0878508d21a0c758824b1edd1f0645d84e3051d1e16028940e82cf09049a385c2825302540ae852f0a0e054c076836b06da03cc93c839502521fbc079836d06d602540a980ed02ba05bc1ca812924f21e1440f81091912103420481b70e6e14bc2d58107020220ec3e0816700a2503c234868316491f0617482410cf219dc3e0416781da207c0b388ba907705940e5481f97722ed49348bc082cf32242fa873701da11a4271828904ca0af425087c10b02161c2ef875f280e059a3e0c7cb262a389c71485908f0b2e145ab8b3527762e5a271d2f721cd059e6258c4120721e12094cb95191a3124a068c5a81e7009c084809524f232f409481970342067c0d181a51cb6054c0ae85070a5e03cc0b38a4b15fe2c2441d8b1f00c20f9c56a83b328122a62079c59d012a49e40848027197a04a40d1819f1cb615940ae852f0a0e054c0d281a109c6181c45888b5102e224c453859d01e628cc9f58a3a81e703b43e08abd157603cc92b8a890db6425c56347c18b3a4cd49f58a588bf3298c9f58abe8acb178c2f28afa89c716740ae85070c0e167445a88a709c622c4449856514ae2af455d8abf0d06124438e91852781159645a88a70e864fac8f88a6289c729a49f58ac482cf2c7464580ed034a068456a8ac314961d8c2fc81c5266a206440b88b10c0e22842b28c7f248e3202094c109012a49e42d581c106d604a4007801101b20144029815d0a0e170c271828f05120e9c204840d012a0dac1b6816704de187c313868b11762c9a0b3c0950b5607040b7836b06da493c0b38b3716622fe44598a3b158a2afc2528ab482cf0dac1b681671586292c56a83cb1ed1138e2d5809506d604a400781c100a6170c06c815d0a5e141c0a980ed00a205bc084927909c5170e17482410ce21222271c36d06d6059c45d93251cf6193487385c50b0215042ea85d725ee1ce41d38d9d0f4a102c8ad88fc82cf299c52b8a5514c6483452f412986d60db4084809524f216ac0b3812909c61b1c9ed930d090e1224283857f05d24c9459344e38252059c30f861d012a49e42d581091c3607040b7836b06da32f40138193003600842a181650b8609042509279103e1eb441d85b90f82138c54f8a57223a2afa3e0ca47148617a43e045b98a3a2d42271c4e315f6365455344e387b206743a0859d0f5a17949598b0b11621a0c44f85b914c2501427187b490772b0c57f8b0914960f643a285e50922147436d920e903f) (ReplayFast.packedGroup 6 0x17542e78590a033166c89c40db81b602440ae426b8d5209aa4bbc5cb12ed3fa62f88e909f43195431c4f9b8e9a1f627ccc69b25d13d6e26180e29eb33d641f283e907663d6c54b4f9783de26a27c9ca8f1522106c54a4f658326003c99f47258e4a321a7adc59d15162a74529876524553d661f28a989ea7165c79ed12b21ba1182798d28304453c2e73e824b1e3d3c0e7818f0b07ca29b2785cf03067e29b4302810b24a6493c78585d7039215f42c782e90c4e19dc13682cc9e17042c92982c7059e07248af4f0385aa29424bdc68312f53bce101820102160f94163497b8a262572471c10d0de110be2f9842e89d74b7421e91f2868b2a147818a7514fe0d142758f0b07a229ca275c3cd14e50d1648c891b068a0a4408583e524a6493c7858c41091a29cc2e5857d0e8a44ac4fd8765189223ec2cf8a7d11724abc2f18a7925923bca1a2ca6d14e61b748f088f911f6225c45c834514e24b545ed80ed14f6144c4bd84eb0b624b321a2c8e313f6478447b886506da29bc1738f9706893cae29188a091c7478447b88650336238c5284f0b94e231745364f0394fe3c0c62e82d714d93c0e5388a731e0344ac47b88a71502167477ed3eb14a13bde36d8ba096e7144c36d8b729de730d453b4ef183ae176c7544eb98d0244ba75ad02f2062025a3dac74122ca1ed2758c5db09a13a5e0cd90249d17061c2b04e8787e239ee08591fc9ae3227c44986db0a2e35c2705c3c11c152fde9528bf69cf3150c92f4e7188fe14e2731c19b11c538ee0f789969c5302c480a4e1b83d2265a707c74705f9309e01a8c269c0714c426b4deb8bba0762673c22919cd33ae1148cea9bcf07c44fd4d9d86aa286a6cac4c12399357e0dd90e10911350611e8a1b0e96432a69ec1dd03b6163c2ee924a99eb08f46fd823b0c56003c2464ceb85ce339e1e48f529993009401481cb1a791b3e32686ce99470c7c17e42a7854e017c82b80f5101620da64dc4c31889323e32891a2991b16441ae9350991716a474848c3807e230a644c0670372025a596c1611659320e02491cc9903266c38f89ae91a3152401f81610e160c444684c7fa37623aa62dc43d18b531ce02a92a698df35e42a34c6b842217748ce4c5d821617f262dc6e122f92dce5b988a098b31d9490c4c578b3a143c2dd92e71126225c45888f90c0e16cc8c645bb8b3a1d042dd85b10329315638e87412299313637c87011c99312e0328043232931260859143251a40c40a94c47a4aa46a2621c5f10bbd31060d092488f9306844e787c921e130de61a85db0b9614c438993a30f0a05949d280d52702442a61ac5db0b9614c421380db09a530c62f986cb236d30be26192ac985b194c9e1433b8cba0cea614ca5314d20f440308a6a984f18f48f248c5a14e41b482b861111891ed63a087b4984b17bc21184d0983f3f447bf82a91ecd2e6e1f8811d0f9a17642ee85050b1a077a417c5eb0e3a20ba5c8c06f056a08ea5aacb9116a92e4e2a0854696b706840eb4b5997222d625aacb5516b52e465c98b9b0e4a2e425c9c71f0e422e4a60ed069019d2d5638e8b5492df180c4b74c198f7a164260bc64517a9305694e9182982330746398c6f0e4a307a600c20104060b2a5fdc1a503420fca5fcc19f21092fd630187b9218d19b633690470d212f6e08692d497b307240eb4bd3a5ea402a413c767104d2f0604480950372472a119c0330466406c80b42e5a6460d6c1724bbb8c8a4bba078c6e101e2464c3d74ba19126227c857856f0f5d2e663a08752972f01140c94b9587ca103a40ec81d25652e3e3b283cd05ce380c8954b8d8ec2466a5c4c8f511ee21b4432838b87160a4c1a24b8786022e162ee8210970701d411f4b738a0222c25b8c7e910812dbe81893d096d3035c06f802a96cf06b40ec4b6587a24fc25b1d2eb0e9a4bfc1b24b618822476a5abd0d511890f76305861707ba08525a9d2430ac63a7c26685a723452d463df82c50de12d2e15a86712111030e24f86b50bba030a5a4c651086d2ce62548453083910c62388430966f1a44327915d064a1c4434592210b4e1ce2599c57d06b60ba2598c83d20c221449c64b2f8ce20ba6174824100e61642593c31911552c2e23c812684270914664821293ab04e427089d4855b2c2c5e682ad13412c2e64d8a3e954f00640088098920b09d44e24315961624145538315060e3c0a592c99b155a07a451c4b0b96162c9479e83111e552c9618483171e612c2e7788ef306163bda553c9051e020c3c785490586320c4c1868f9291fb1c3438a833c91c306fc240809c91330c6432382150a924a7c414488f8e160bc21eac03507aa020240fc019002208fc131822090374ab4955848490330fa403047ef87de0dc23e4c14f038e075a3e0c11d0bf91eae0d1810503ad1e1604a85ab0bde108c3898531237a12140bf88cf01aa46223b8c50d1bcd17a63b384f90f89170e1a682fa82eb05840ba421ba1fe14e20cbc19704363be41848f3284370c4c1838f04832f3cfc786830d1f29059e74e84571f71042600d8021024503ce37d8701201d015e007801b03261aca013ccbd06d60db407980270212025493c85ab00ae0364532821b02de06dc0c9801b0a86059c0cb85c3182a30b46128c290e8617a43c28b5722860ecc3b8478586da065c079809524f20424013805701b2)))) (q (q (ReplayFast.packedGroup 6 0x27ce6e58dc5115a175429e85c5135215246998b971b621ea43bb89f2915b22b46de8b4920631bf46e34b49915a36f45a487051b812d2665288ad1b7a051c0198251215a20ac3fb853d0cd640c481e8201002a360c02e8081089a114c5a48db8a06322b46de87031b8922b665288ad089a40c43488dc0915b32940198251215a20ac3fb8307040e3fec68388ad19b60a2409d808100ba360c86287e11b8122b66528251006642b441587f71ff6341c41190a7029a22b46e090fd24ba371c86e86f91b061f846e248ad84a200cc856882b0fee3fec6838823214e1bec6e38e751b06017445682d90101431618382070512476437d8dc6a0630c1c1039031218a0a2287ec4a309862cf46dc50ed8586371a86ec29f277d431629e844d08ae36e4260936aa15b405c10686490c7e0c146e590511b814216335903ca06314f48184bf18a9212bc5f84b978a7a150c1978b96a0fb0cbc7f8488188ae220260ac7911829415e2a0853d0e711cee198873aa0a3150429e8f4497c71524699430794a20c1c6e7840d14ea094c12282511b82360c65283fb06aa10146da43af881a0eba183c30713d63702183c3071b06091452843079b6229441288ca507f60d541a78db51b5e1004183837b14ea0d9c5f1503d8a8214fc32691dca063113422b84591b7246fc6de50238a92372a7fdc05b026602027f8c04b27f11cee3cd873a90930a744244fef8eee2a0a7f0c0430a7e150c058939e8aef15d42bb4f6b906e202c07c473b8caa1cea7a8c4ad1c5d31de63b85210a3a27b263bc9e90a5231da7a6c6010afe13dc2ef4f458c9e1ce2154c69d05521ca483e825e9e5b00bc09e8080975b1d245d64f2395c636ce6d98a0f03e6263a790c45116793be62f3859d244a464275bd0c5042939d6058814d09e601bc8284b338b1e2cca44cc03d1131305e01c8c1693ab0a944ea4881806a220265ec5eb19792cf60208b3c81b714c406d48d18c8e234269ec3e91a792ce63218b388eb3022c3ac4d9d8bca40f25cdc64b173536661608d9c965b0c4459646cf8d461b3a651c34d194530be0a68c2e9a8f052c9a048c38c8e230a666c0472761332615d86f28ddb1bb40424cc5808e4f72627c281189d0306060935e995f104c657456d8bf615b265ec5971a8d31ee2d290ac88c3165c2304c338bde4e8a5d0c3c718652e6e0208420971b06849659142967b192c8e781f6931b401c7a682551d6d262e1fa8f5907f926260278bc3099a4a448e642c385864bfa4c2c645202d1aae14b80a9055d04c601c84ad0262032a193c32702d6416a104c2090d55260e18683111ea1046e2f7811a92ff25fc122824d1e8925fe7b582531e4125f659e8ef892f349b42a3426d802209b24bac64525e125ce2d58093038125c64ca89f903de2992213c4d70a6e109c26c4849848a04d4171884920c242444b6d0170c124eca4b4c2bd24f9258e9d78a3f13ee07c452449338c42452212ec2990d3a0dfc12e491f878a2e323d7c6e9173516c6209871b0e3e1c7448f8e8b126d15a608182ac810b021449344e98bca12449688ba10f5e22c42b4860683171a1489240ad83d624aa042c941127a24cc056818b128e144c2ce85e70c0e22d445380170052009400f84e9010a4fac48b44e9927a24cc056818b128e144c2ce85e70c0e22cc4268d5906ce247a0c5c5130b3a25a44588607114217842d985b110f224dc4b189131296181436d91991b8623e421e8897125a13a40c585a701da06840ee83e11e5925a644f89651296259e40c88791225258e301896292cb1d948cc4963903233220c5c5a70be2104c00b80290aba062c74849558e8225524b0c1a1249d25562ce876522b1254e1f4915a92a33f849ca4509873217ac2cb87630e3a415a056c0ad01c2142465e890a8a1340c449540e19e4624aa056c941125602b407085f1082614242d490a10aba3a440b7871b12a24b043aa4951802e00a4012801f11aa235c44f88591aea252c48f906920460212284c92b127a07c448540e181c2260c299892b015a250463d934f126625543b385090db21b7c49684130d023fbc4b08951255e106c45a8965114e4d746cc896892a3005c0148025003e25e44b188a126ba22d44b388a71b3114264c1853318f64d3c499841312a21a047f789610a120b744a94509a55e46cc284496192fa26124a8c2dd12a125564c185331266104c318862b0dd61f648008ff10db625d2070c937125a24ac056894118f624cc49e85e30a1e181c45888b71192257c070889f1aea24cc28785f30826105c340895509b2037448d49558c62009435b86cb0e0e09b416b86d912aa42144b040e18be6104c00b8417004a14dc070495f9cbe24aa056c9410c6a188c49587db015a1ccc9a7895f12e2262c666898492bf251c499892b0fb602b42898c7b002e00a4012801f0bce181c459884d1cea1e0e38e8086815b24cc209841712da26244b9898d0a264b643b183990bce22cc4268cf90f0625fc35b895f0bde450405684d092db4d3c66285ef127a4b044b685331ff533168188cc5121543560cd93ac83171cc40c550c7877620ba857c10b16b542161f8810b059941a629f84150b5225ba664c7671991415e3c0884d2275038626984d10d960382828c2c3024540f62c9903c8f4317743d0503983e626a2818c1f112793a2e2d48e8aa04b) (ReplayFast.packedGroup 6 0x4de196909881af01146ad8137066605040228d5b01ae01346d88c4f1b8a1ddc9ee8dca828301146ad8137031a17142ea83350f52372c1908daf028234ca0c6cd3301ae04dc0228d5b0a7a2f0c6dc8321066a36bc4688dca82f70e8445741419b62035c0228d5b189e37143bb8a830a7a23446dc91b501ba26bc16f8a6881af04dc6d880451ab614f40bd818d01ae0c8419a8d331b5e372c0c88db90282204a0c8c53d0a922b441bd8dcf081636d20c6cca5008a356c09b8cdb02f6063410c828b02760ffc0c88dc11afa42d46e38d83043b437414f824b219906460228d5b026e0ccc699817b06da095c0d989f8831b01146ad8a5104ae092c6e08d830ca619c41b391d1044105ee6d88137008a356c0bd800f042e011c5288a75194a095c12584011b82360c6da83551a2105ee29e854302f606346d88d33026e01146ad853d06420cd46d78dcb032236e4409821d02834b7c23981411b81087629e80451ab636c46998cdb026e0c846d783351b9606446dc91b5094600dc1828ca5027603443fe880f036605d20c8c54911a22b441cc8ae082f7336c09b8305008a356c2c18575036205ec6998037064236bc0ba88110ffe12e468381c1006e01146ad81ff0a7e150c032802b014242ca0bdc137008a0ccc6ad41378a8601146ad853d27b236c42a085430a8e36bc09b8db506f634cc1848aa0826f15042a185471b5e36c40228d5b026e05ec1aa8d830322011c0288ca51a66092c1848a548323011410e8d5a82f701146ad92171b8a01349fd87011b8104de2a085430a8e36bc6d880451ab614f418385410a86151c6d7817b19b604dc65280451ab601349fd8dc104ae064209bcdb1008a356c90b81371b8a36c40228d5b0baa14f42e28cc501ae42946e587a91a6636e43bb830b8a9230aa0bdc0451ab603140bd8ca5008e08720bdc5410a86151c6d78db102f6360c09b80c514de29548d28257001e34446e0417b9b6215042a185471b5e01146ad853d02f60c1e18590b71b9505ee125817b0323370403c80451ab615fc2ba90a51b72122422b8bb082f701146ad853d0ca605ec82893371b722ecc5f18dca82f701148528d5a826f01146ad8309061634cc19d8dca81af011c29e8543066606ec0c84045808a34cc5a488ac808b01146e088ad060e081c2eb853f0a86160c01e80d71b9604dc68381d702f6094c09a90ad1046429c37f8d83040201a472d89b3039e1bec6da8d991b8d1fae48889288dff198c9d94137826e035c6e588ad060e081c2a0853d0dfe0cc439d82890e7218947f046ff850a0a1c26392aa826f04dc6dc80d71b9601146e088ad0ba615fc2e285751b7a120c22886ff0086336c26984ab15d51bfe1038307115a1bfc0328098826f00f40228dc104a642b409b8d830df643b237fc14b02f70a1439d828881af00f40228dc10c7e22b418382070a7a0c6410a882b20d6412c06b812b02f6052c0a78cdb051236f481e80d11b72128c210c04927b505ee06b803d008a370431f8319042a20ac825906b115a341c0bd8db9118611446de8151143e336a0bdc8ad060e175c2e9853f0a86012409b8d83040201a472d917481af00f40228dc10c7e0c6410a817b1b721bfc06b8d83026f01146e08663049222b40248823214e0c1c103853d2766341c09b843708e605063828dbc826f189432b8fe10511035e4568049040201a404c84731b7a035c09b814081af14fc2a188ad00920804034802b01420c1c0228dc10c7e0854415906b0a7a032c66d8fe101ae42ac30e84208dff22b402480451b8214f4251918727b611cc6e286ff1b79108645680690bae160c1208355012e0dac0ef8369136e2f344eb417b807a01146e0863f06320854415904b10522044456854902f5084e18f8284808b22b429e92df1b7201043258213008a34cc21089911b96152418c82151056412c3f5817b9186113404e81b102f526461989050808b084c45685d70b0606ec022809725ca01a46c181d7048a2642210cdb1042622b429e92df1b72192c0208313042a20a440884211b7a11fc04e81b102ea05ec6d785491b960c948284421860e081c1438d7d2061084e183820708420a141038307115a2d24699853d25be36e43258041154e36f423f814f13e639fc683873b0ce219ac6e58d831b8e0c641094aa7915a10845a48d3319b614f496f8db90ba6171428384ab09a62a9c57d833120452d2629e8543037601140c64421915a0c1c29e8543008603740a88dbd16920a0c6d88407084234cc0dd818c88431084456853d25be36e432580410a820c4c10a8eb710561dcc825903d0e66372a81ec5490fca230c28c8b0e969322b429e92df1b72192c0208307040e371414384a9172e34cc5538305066208546e5882b20961f92553c8ad0a7a4b7c6dc9051274e372a210c8ad0a7a4b7c6dc8307040e175c2e9853f0a86160c2e286250c9a193c6e28dcb084227cc6de84d109522a9c0218e5b1fc20a1c044818d03ae34cc4b183a3274d2a9e1838207051127ce0a882888843193c6e5864d1b8a22b429e92df1b72192c02089f308fe027455381bb1a662c9c2a4882b209622fc2108cdb0946496a4f9c64f0c9a371431288ad0a7a4b7c6dc85d30b8a36f426884a913e62d240a0cd071fc2050466d4b49915a14f496f8db90c9a193c2e285d309a237146de84a9026e)) (q (ReplayFast.packedGroup 6 0xc142a085430642358446d8d65040b0d34181418d844a096c05283050072084c0c683250bee353c3248bd4831b00e410280a5060a0c940c690850bee4f8c3fe9061115608543248e5c8bef0b7c528418d864a00e40528305031a136e9c882150c923942109c207044a0964062821285e700e401b8d2e84fb12ac7a8422584b6089412c80c51a6e09f41798de109b6183414281ff0bed183648c85f7a10a1c146f144db9bc203142e985c51bca0a2c26b88d885e708941828d3704b609f46e988db1bb200dc05280c5027e4f8c3fe87f920da0bcc6f286ab1a1637c4195c4f316a10bce83390611a6e096418282f3065614c425184c11bba1f946f6865520aa378c31e8215066a3572195c2590656378c84281ff050a4c9a195d09120c20c1419593911ab90cae35185410a7e07fc32c86390cee361c149824d0dfe294c1628d0a85e71a8c2a0853f132e23fc1428219210a18e44ca8de30cee09346c3427d806e02940c6827c84b70894052825b1bd20bcc69b425b8642029412d8d2f1aee0bce01b82f284b7031412c825b060a089426d831f050a14f4192832b14a2091412982511b4e366c65092df14fa15246c944db814a37a46c38d5d008a09145d5425b8656096c11280a5060a00dc26d8321064a0c7c7048d611c1a01143248b4289b702946f48dd3008a20f4830827d860a0cb41988d5d04fa37b2195c225014a0c1469b8d4d008a0c84192883d1a5e353c830832a84fb192410a425b844a09f4338825b1a9a1bec6a242d3864234ba12dc0a5060a00dc46d82d3008a096c4208dd920d612e468582f186aa0afc6fd42d38a82150c178427d844a0b4c13e42f19bd24a5471142d3860a236c01b80a504b637a46ec8045108241ac9f184b90276342c65482bf1a9509f61128d3704b715042a1834f06050896112837f04b6029418282f11a6209f41488299052e353497f8cfe84b702941828a5904b60b4c16893e309971f5c1cf425b814a096c479884105b63682178c305044a0dfc052829304fb096c41f8875080e0e7a112c0a5060a08941c2827d00720bc469c8d3b066210246a78649042a208c853906d008a35346cc8d31048a0a4c85e92e919fe1844162822f067e0fd43df8d5285e309f401c80a503f60c140b084cb008a20f4420906110a2083410a8253048a1834307864905e21fa419f80590bee0cc426d45f79b16344470044db9ca234446d344cb84fa136c01c80a5060a17dc01c80a504a609146cd8d8b1322132c6d344db84fa00e41128385014a0c1426d8df50662132c71344db84fa366426d45f7831a4bea26dc039014a0c1470483311cca132e3248215031b063441542438cee0b0412143dd8a8214fc8ef43078cca08ba13ec0a504fa0c1c1ee869d008a20f4420906b014a09640fd80c5060a14f419683351a72383401b8161099637e48da906509460a2c06584c1028637f2265c70b10a2104432387e9117a198426d43dd844a0e141968df51b323822183c27d044a0e146b08d2f1aca0d54204830707ea2e746b786fb0bee35da183cd65006e029416082bf1aee34040228bfd108109f611280a504fa355c6b08d2f066200dc0b08d7b07ba0c1c1798d76860f058401b83851aca02941838037052602940fd82af25d235cc34a86190c22132c41887df1ade19343358811058a340402f93b30fba092c43f868d193a113423c88c31ad1204684d8d7e8fbf093437f8d01058a262c2fbc7bf1afd132e01b80a50ff642ca1eec293014a0c1419f888f20ee20d441f82af008a4ba46b98d770c2235f411783a1849a35ba13ec225070a0294182832d066a34e46c58df51c1a058414983a104fa0cfc4479077106a20fc157804525d2381470486111afa08bc1268e008743102c709427d865a362c01b80a504fa0bce183804484fb38241498df50bae160c70987bf13160fdc16281d6844b0294112827d05e60cb419a8d391b1638341498b2d2176096a179cd571ac234bc149833104b635ec41e8851165909f60528305040e00e4179816104f9089611280a5060a09f401b816105e60e846b0883d066221445968d7a8743096c6f782911a024bfc0228d7685e70f74598826084fb02941828d391a5e0cc401c8d4f0c920854411906d04fa01146a64225844a0cb469c4225814a00dc1128161006e029418282f30c2e0984183c18d10810bfe01b90b284fb41b4860826104b637bc30b829305de0bcc19f816119fe21f4698422590aa063683590b28283150429e864f0f261cca06bc0c50b8a10642e984d90a7a330c5f88c98808b0a642fb402d808a356c06b802d02820cb49fe4141808a356c016804701ae174c2a0853d0a8617146e0818d1b72050466d8cc51b962e5c1968d33261a15246e284d9095e2f44611824d0622360c6d7834f05fd06360228d5b01ae197c0c6827d0fbd063629e80451ab6204c0168473236a035c2e985c509ae09fc196913c805b01146ad80d7065a32940c6865313224fec6e590992106429499b802d19b609fc6dc8d330276371425787e5032321ec40180d0831b01146ad80d71b82063413f87011b8906366e08141008a356c06b832d194a15fc2ba913d1b72122422b81910e7608946e5818d1a6506466dc8cdb0ba617146e284d90995063665280451ab6035c196913d1b72115c29e854917d905060228d5b01ae) (q (ReplayFast.packedGroup 6 0x150429f82651f420a3a1d0c9fb0ba229d206bc2d3031a00b410180c50ba614f42e283a10c1e173406b8d4b0fae098c40f90650cba13641968e051c1a2fc46fc40d78b9a063401683a10c1e0cd437f8cad199609c483280d719691bfe2e68335031a00b41d0860f05a6095c1968037018a38147068e0106422d2c30a8dd31a1e37e40fe81610146016c20885490fba21fc45f45cd831a00b41d082d30262173419a83950c1e080c2ea85410a7e17143d486ff0c72207c3eb8cc71986332c1ee877704ca422454d82a519291f5e29f8543008e4ca237fc5c50baa0e543d480c50ba614f432f821909b229f45418a79269a15243bb8e2e8c331ddc72845cd8c1e095c19a8037018a17347288321169618546f68d291c6a07f40b080a300b612e420890588b9b17142ea83950f5203143068b4b0c2a14f419086191bca37743bb85cc8c3304ec03c8037018a14f40fe81610c3215240a989a88c3338bc68b87770146016c25c894520b118562e9853d0b8a46d4409847109ad18363068e4c8c1f080c2a0853f0d52196431c43a185a604c40c6802d0a7a19c41d082571c9a0cd4728860d04ea419453e85491c59183637c8e48874319c41698131031a00b41d08cc7197e0cd466583dd04ea1bdc66143dd8a7a419453e854919690e86338861d026206340168047044209d47fb8671068304c462642d38262063401683051a9a0d04169861d0ce2351412b8c99008e088413a86f71a910b4e182818d005a0d0410381311a9a080c2ea85410a7e17141d08c9904ae0b4c6a28335065a34dc5a586531a9e34e467f8639054a1aa46a487a90eee2a0c1328b9d18060dec69d43a1840603142eb85d50ba614fc2a185810b0617140238d4b00d200ac15a82b304c6207c3e681df1a76419432c822509b22fa459f83d317e50d0610185410a7e14f41798d2f04a609446a28c99169619c496f8cff1a7e028c097864b042a20ac83580cb044a096e354912082630634016825b026234bc1a0824504a234c464c8677073f0adc6a5434184b60bcc0988d2f068233fc182839e868306344b4802c8263063401689690261084e12283a08263096c0c6802d02620e54109834107ba340468182510cee0adc6a58c9487bb096c179818d005a031418280a3025e12e43fe906107ba0a3c3068d57182e367a1eec203210a183c1ee86771aae094c6cd460f860a0cf426d8d57069e2f821a0c21304b60bcc0c6802d060a0d0425c87fd20c24bec2fb8d56868317dc6814213872a096c179818d005a1abc10180c5060a17542e28341048a0834415906b0972183c8428213051e1ea46908fef1a51183e12d82f3031a00b410186af06820914182820d105641ac25c80c5072a150429e8d1d0c7e27ac147860f0ee6298c533871d234e34a2307c305080e3ada1a0c0c51a0212e43fe9091068235bc265c24d0dfd0d061ca85d50b8a4214109828f0f5235cc7f78d7a8263096c179818d005a14f4265813103f20d046808d61063e3574051812f00be09e40b08d730c1e092c1268c9d1ade4b7c6b48411095e41d2307c0a30c1e1fe450f460f80be07e485387dd0c2a4eca1a0c305048a0834411882b218241ac25c8d0f07460c7c1988d0b1a520584447833f0682344c15d83f50f7e34aa098c4cb04b60bcc0c6802d018a183c13c86af063e0cc42fb8d571b4e361c6818d9f014604bc59388231056209440290c120d61fdc4238b2d019604c425184af1b2e364c30c8011009209bc65082910576094402d90cf1b1e0ee407a46198a7a31142198d9b089a11cc1298ffb194117de33b82b70bee1bca307c2031b160a3c33b82b707ba0cf41a7823c8997096c179818d005a132c307860d1b15183e182831f066218346d38d871aae05846d58649081a085453a88232182223c59683b512b60aec6c7460d8cee0adc8f485f7803208fa265c25b031a00b410180c50ba614f42e28a51048a092c1268d611ade3274198908525be35ec6b984d917e235a21cfcd510419096e0c6802d0d5e080c3068321065a096c15d8d99073e374c69c8e011b1607f40b08037049a198c4b48d0f01460a7402f93b31062253c454439f84b617141968335031a00b410186af0c1a17541cf84cb1a8a353c12685f7193e09d46a487a9260517de10186af0c1a351415d8cff0bee04bc14e8275139a1c149628d531a8614b43df86f089970aec196833504061abc306853d12d2132c3078a6d14fa0a742a490651a2d183e2ea85c504ea1ea4307824d1c9234743bb829d1535183e5298a69053a1ddc69044cb9a52394414e824d14a50e7e12d8d99031a00b415d832d066a34c44b48037060a17542e2861912b61bcc6d38d0304ea028409787a91b3e1ddc54d8a6905a221da12dc32d066a0c840c6802d04061abc30683050b02160c4b4861906ca183c12d8d8f1a62361c6818401006e0dec26584b884b7096c1cf85f71a6e09d41bd834117cd096e6898e1d04b609349b386fe873f0e7c685837b06822ad21cfc29b080200dc25c87ff20d621d4425839f219e0dec1268de28c1f374c7068d391c0237d4687860f1b15186635782030a8214fc33b82b70c7208644ad460f82c20d0412686ff109e223a306c5410a7e19ac32986388bef35143808d4884b734ec50f8d12844b35242578d3e8427150429f91e2831b089418f8225031a) (ReplayFast.packedGroup 6 0x6340a083db07ba09f414884010ede1774556843103420a8c3dd8fd103ae4be414c8f7e854710040c68aad054610c60f58a3888030f6c86143dd876e0ef460943db8bba08441dcc18d040b4e6c51c418d87fe06342ee821106e106361d78405031a0e743b383ff075a0ee43dd83db03d6292c2588a3b07da081451b43b9880a06343b383ff075a1db41dc83dba73629221dcc39d03d6292c38f8d591f6623b487488a714664db479a43af947a07ac569421984323d821d0d0f103810d0633a844a865b29cc1db8a6c8607084451e42f38b5243aa158c87d1ecd0a8e2ee915a84fb1f0c3dc8fb4831b1d9c0bd83ff075a1db456b818d05fa2b141da82e71f161eec7ca418d8ece06340bd876715ae2a6c1db83ff075a1dbc10287b90f763ec413e92f9054a3b8213eca9b076e0a647bb425b83e626ba102c76f1f6a0d543e18f671fa2307c158826f01763ba20c6c76714d20fb40c687670bba08144d781e716ce293210cc2551e3d081656b817b07fe0eb41098a4d07720812109c1ad0216077a102cf5d048a09341258f351f5a4ff474a418d87da1d9c1ff85dd06b60634526820502062c72102c7670bba0fb41ad818d149a079c4d7418d94d2077c08582db135d05ee1cb8ad682830e6455041318a862e4a065c18d040a086418280cb02f60bcc109820d105641ac0988225027e050462686f904fa03420a0c2250a7a35247fb90b3028203440058e5d0946226412d8e2e844b089437c87031c81089672c86fd1c7906360c6802d0432081413c8795075d081610c817b065a0a8c10285410a7a0cf432a822485470c0c09882a31c461bec70e42a3865a04c40c6802d06820a4415082a3170234921a0c18d005a032c0bd8219065a04c42c085d50f9a0e841a083db067e18742a08543257e150429e822487b718742a0853d07b6089488043db8bae160c5c88bbd03be2eda1a0c17b065a0e840c6802d0d52080c2a0853f0c721954880834087430c0c098857f0b0219f41d08da30df6366a1d0c303060a032c0bd82f30426083441190a702620a6c1d082d3045e198c72643a1867e0d060c6802d018a032c0bd8a510b9a294a181c1310b0217540bd832d04320d043c8833d040a1f342a0854306060d9c3ec42058a82150c10243418c9a17542a085430b020d0419e87d1040a1f321a0c5410a7a1cca196c0cb02f6031419643078276034210cc0cb02f6031410c8307065b0a3c528430784320c14065817b05e6084c0c6802d041a2094423882b20d6384c25c8d2b080e2e0414890d2843304c4065818d005a294413c821885a70a7c183427d8a7a128c2578e3304b7194421842199cce1be4730421382f604c46bb87d702f6084c09883a0842705ec0988d770196063401685d50a8214f42a1864d04b619c46ab829f0426294c52c8d7f043229ac9ae8303067a08963c88732843335dc2e9857f0db62984282811d057228cc1e98d64842709e4528417b8196299c2e2832d0196063401685d514a209d410c817b04260cd43d442138a7a298c2a0873314d21c7472e417b82f60d020fccd491cba1524717417b818a0b4c30a80cb026205ec11283db1c5e14f45318549066a39720bdc0c50b8a0b4c2e9861509b2297c065c131031a00b429e857f0b02032c0bd824b03f2084c30782750cfa27146678c99182a0f74665421382f6084c122824b193a04c46bb93330dfa35aa0fcc17b048a04c41d081f902f609341258131066a18342e285d5072a1ea406285d30c2a136413e8cc30802332a13ec0c50b8a174c30a84d90baa0e543d4853d09b6352472e8e2f0a922bec13e93331c79136e20086f91cc910063bb8b0107b712bc37c8e3283f305ec12681f9026203141968d391c0a38247008321066a1a5c33286151ba638346fc870b0c821524208861b209622fa0bdc0cb02f6367c09886f91b450dee835813f01a105ee0bd82d3831a00b4136c6a904ea1964136822082f7032c29e8d5704a609446cd8ca125be364c0bd84ab2666365a0bdc3051aae34c401b864b042a20ac825841d01af113434840cb8262063401683050a7a0b4c01b80d702f60dec5a5867104b6100412884db07f64b7c19f83db11561be44158d251c6641ac051812f095e032a1edc3051c5e0c7c198864b1bca0f6c72e44db860a325466180a3025e305a200c67104b60e866bb86f91ae5096e10185410a7e096a1bdc0d702f60b4c098818d005a1f7c01b830504a60c7c1988de309b639440b0882310564304835888f09720cfc5c88d1c82f7035c1698131031a00b418283a10c3a19c41bd86ff006e17542c0817b1a6a0acc3e684010fbf35dc3ebc6fb1add10062c18b910bae34d415981df0a82150c1298d1d1c3a12e43ee87fd1652418402482150c9638b21bdcd6104a638020bdc33f06f60d3c1aa8d5d02f635921bdc33f04a60d3c1aa8de31c3a05ee1bd840102f51bfe37f825304a232fa37fcc9d04ae35ba1d0c0d702620e846a5823d0dfe1f7c1aa87d68fbf10043f287df1aed1f961288cc70fbf0d9c1518a8c8743035c2eb80c50262063401685d50b02160c15a82b30f9a077c1d0824100d21f5c2e687dc8dff1bfc6b045cd8a82150c2e692be8fbb29c454283d914691f5e6b2825119610e862c1818d005a0ad42eb82b303be035c88080c50b9a0da41b383a08dff094465645cd8406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac4108924f25aa2f6c61a8a9501da2c1463c8aef0dbe10f48f992d8969326a40f78b5096872c545a48b150eca2d0c57083bb162216749158a6296872d0c5a8c36b14192d0e7cb8b5114622d0c0d68b150eca24d449b83e1249e4b545ed914303b22a540768b05186a0f442898c5b15dd2d462cf8b15157e2c445a8912a9687291c5d588db06d62d0a5d5cb1516932afc588912b11ee229c2ce8b48972f2b845c9c1f114192cd655f8b1109622cd25c0c6cb0ece46741f781a10e9a4f142f980dd139e3a1c8a082110de6450c2ed8b80972308442ee87db06012e0626c8c3517012e1693691bb03b92e06409828896df17cc1d386cb23152d4647b88a716934fac5314b4383d62b8259fc1eb148d2cd61b68aaa9663037c88d4b278a6202549be45018a26140206ac0d5224d2c0606d9142954f130c1474a3183e22b82517c5b3233128b608e929321b51f7e04a87de8b471444879807c83170f848a1407d8b4601f40c54a1fa60a2e6a4f9c1411545275e1428a50939b01349fd417b873a05ea0a0c141156127260ad804302b1270e3a1895c936f16a40dd8b6e932306fc5e0495b8af215ec33e494f9efa0a9476d44fd882a105c27e8084928b079451949118be21da439587a491e714f462148d18c6e1d24468802a91b7283452381e5161d236617c836491a30be438c48bf8c521d3c63848bd949e079450a48afa376123244cc5a9113122b605f81d69157167430348998be244f45fb8fe8911f05ac0e548838d4642c243fc52912b9087e008821e90fb051c0998ebc90f7194c345487798d60b0c0ee48758eda1c343e648678702352a431c64d2695216e010905c90ab17742e5926290a3164c62c484f8c52434241ac9c30d7627222a7c5f30a9d20a6294851d1385207e6ac852919dd207629886cb09a91f965198a6514ce07343b981eb03ca1f949848a5a902329940f58a5a8fcb1f943f4ca5514b2295c2588a688fcb2ed45dc8bdd246e2cd23efc5ab22a11f5e0848f648f6f14748b04781878248623b7c6430e16220c35e4755955e0e5c56a473583e6265a362c6c509b11ca62f8917e82470af403284f3029e048a385c64300761072091c0bb02450ec603f83b10e511b9631f8255202d1a5e28e8a0e8c832b7457e81f114110aa605282470551186e2f984d68c1f0d5c2c8460d83e22a322e6c0850dde4a1437545ada5563a722ccca2f145a164c2cc8a308ac70ad40a943e38eda1dbc73b928a82e716640b943dd88de16b21dccf0314e10a8e10082030591086628e881d1b5106d610c8e84831b0a8c0da818d07722a845018ad307c60f7455a43e3877206340da836b14050f7656a871f0bce1d0c3a99207159614a45398027133d0ee62ee818d07c6254c1ee83b905461d7c1cd85cd0bce158c17384b1149607141e581e9071e26b443788b921262bcc0138a808ac7158c2e6cb1726fe29222b1cac314ae14fe38f84dba6c63562218c1e913390f8e1ee82a3077206d45078a01096228421eec1b507ba283c1dc82a314221c7c6ac88ed114e4d844fc43dd86d606321dccaad05462abc2ce85e7036a27fc0c68a5507ba2a1c1f18aa5212622d445393eb07710f8e3418aad0546179c2ee818d036a27fc4a9836b153e1d0c4ae8b250a26140c55443dd955e29543418aad0b3a17740c681b513fe254c51c836b279a2a7a1e7d0d726390ee61b58a9e831b06342ee82a315922a8c5728ae309622adc108831d8ad228fa181d36114b50bd60f28a3a85e707bc4cf41b5836a0bcc55641b586060bcc151876d0ece2c5c569839b036a1cd432d865514ca1a0c38f8a490bb217243aa88d7109a308453f8afd09b203740f0c1e1135506d61dc831d05e60a8c58b8a49079e05bc569839b14ca1c7c9b093bb11be2bf417a88cb036a01f457843cf85462b4c58b926b15820f8c3a6839b0e3e1db43b385c921d6158c2bc85a715e21a043aa88d7109a308457e8caf07ba0f3c54b82370dca1a4433e43dd9fda10347d943b985e60a8c5698b17073616943af8173161d0c76179818d15c50bce0d882a3031a17741798ae515922a8c2588ab70422258a179c2f324ee0c0e5c281b106e90bce179859f03620c0c0f781e506ea0a8c38f85e70ede1d9c2ee85d9042228f44c98d5911de23b445c88a70c0e1d542838681255e29041dc8a4286070c0c2ee82110362255a181c2a315aa0e6c17985e70eda1d9c2ee875f0b922b0c0f28a4b07d20c0c38d81d90afa43ac0b7831d10b623b43c04303836217742e481d924da15f494b42f383620dd42ee82f303ca084451c42f38546177417981e506050bce2cf85dd0ebe0e6c0b981e50422291a151c7670546284c1ee82f28803079452643dd96321d9c2ee81e5042229321c9c1ef135d0bce1ba82a38ece2b5c0c68ae7054617743af8953149a0bcc1d983e307ce2b1454d8b1d05ce0714934923f10c621b414b839285e706343b38ae705e617744a98a4d05461d7c1b58b1d15ae2b146d28395081d0bce3b385dd031a2b9c4a98a4d05461db42ea85c90c061edc58e8b190b3a0dac58e85ff15ae0bf4562819d07960b9c6ef8743247e375c58988670b520bcc0db8ea711490f6e328864f1d210ee66198c25119603748c142a38ece2ac213ec013013106363b3818d1562063413e8a87077210042ee83f122b509f63b383ff075a) (ReplayFast.packedGroup 6 0x468a642c45908a63f246478fb8981f12b42558fcf19063ee220dc9a3083626a2605c0c51f9e0a3c2578b94980f12b42578fc108e63ee209ec4ad02792f267e881231dd104b6051812d018d04f609e89a4972b41c47dc4669905e26a2031c66900c608c24f0c4f32385271e5d38bc905aa301a473cc0b138e27823acd3e715d11b8e3718dbb15b20f0455a46e395922ba41e68ab6877b1b8c1de8a8b076a2a22371cac9151a0f2455b43df8dc60f7c1db83c515b10f7e54583bb15390ef61db83bd1569090e12193731519090e16c82d7134106ae1ef86db0dba2a4a0ccc19915fa239c0d58b9527322b8a0d5ca9703560b5c57141ab927624f40d58fc10a3614345788759160d06ae0d5928f048506ae54b8ad3021a2f6c69e8ac116360f2489587651f6a23d40d5886d03860ac41c848e79356239c605c2e115c5239e0cc8b9513560b6454b46df8a3627c2121c6f11fa2090c36e8c0a8487321436f8c0e83573d6436e8fd109e63ba40eb81ab04860a747b3481582062b922d6c1430272051c2d643fd94ce3154534419987fa06644b143df953a1b7c586419991ce0ff458b8ad314922c6c1e98fb50eca283c0cc81c5222623d447d886d102a0e440e88cf507be331a67aca4916362b4c88988f7114e169456093eb14c90ac6149829705320ac2393c6a906be1c9c13748e791ce425c677ca9705aa2992629d3cf18a51b8e5468ac907a22ba21feccdb14921b8c58b8b1b15a60f4c7da876507fa0f7c1b68ac11b4a2ab21fec36b07f91b8e4738a49162e43e45609097152e2b4c1b68aad280e0a5c37148e79492336c4738b1915a62c5c1b58ac124d60db45564cdba752292265acae50e3a2b82473ca4912c632d458c8afd15a6283c0e287631b520664473881710d6103c1d983e703a20e44663c297152d26e61dd89b8997f17b488245ad9dd216b47624cb793fa1b7450a4cb592c6103c58c8afd15a62c6c5248da911ce227c8f090e5152e0f7c56046b186be1ac2659cb190d762bf2658d073008932be2a48fd49953092c7934c0b8db6302a2b4c1cd0ad130ae61591a48e2714f43894ca590d2398a650c3eb034232dc83f8b84993b1cb49ab4c0d835a0fbc3a68c0c85633f441588ee899371e4c3c88f910df23e3a64ac687225d1bb6042810d0dd92d0696593b68047008c5a04c79a39a0a3a18fc31f22d90f6e1ed868a87170e2c46a45018db61402638c1890bde4f7a5acd39702b513a628584e896ab013c7ad49518bd62542119c247046513f65aa8b5882f713f46b1414182f60502362c5f30d89207606e881c98ab165c62a4b338b062cca372c0330dc91c2e257870a84270fac1094b39806a2ce262dc63f27792b862cc8ae0823716a408d4c59809e326a614c3b318512e261e48b888bd3180c2f44c49837a357a5fcc58917f1310e1008cf4854f02a41534c338662443a245c8cf09151c4e05b938686731c4c19c88ca98574a94142445d8d02168422e456d8a1a15b2612c3f107c5308e0858be318911a261ed8688970b06941f58b84984345b41d04c1f8b52061c88783a1064a45b260bc67111812f16300874f1789305631c872d085a322a609d28d254a0a221d0c1a1139e0e82601c2e506c92ff63b385f10e524d5c74f43e387c6438a5f6cbed0bf92fde35a91b10b8e423c74f411b830a046a5f9c53d1d692fc67558b9697db05fc0c291ba97d310ac2b04be789fe02125f1c20104060b1a5f0c08525112f762e585dd19652f560e181d6884b1b2426a84d7084a465a5c1c59107022e0a5b3c3eb16cd2f4640580f4979b06844e781d7038e43c40a9438b90c221ac1c546c98d924c3a5e0c3f10f5e49b404288ae8f5f0fc43d7811d0b1e07725dec7950fb52eae2bd857d17552ee63a683ef0bf51f2e33592a3212917ee3e585fb0f992ede86586c121b12ed61f882cc915b1bcc4b488ac896f12dc26285de97670a1c4e6828a9763006c0cf91ca975737ac3e34b818c522e02591c2d705ba2c8a5cbc6e9010a39da4e3c2e105ba271a5c8c5d703ad2e0631786ee96a31b2c88a4895821a22525a4c10d20bd01f6288807c9623175c1724afb87de077249bc10500ed17ee3b387da835f06b4109810b035e30d447545f9823a40da2dbc5fb0e861a04288909d087a235486a88930b6d1666587893715f614742f28b110b3a181c45a88a70b3217e25a1d2a9050d2cd69bd815a8b330dac2cc4b158b4244ba555c68313852a5686d8534945b0634969459995a22c3c5558599126e2bec5898b11255e22c444f8b49166a2c5452387650e8244ac8c791e1233240b455f83b3152a2c1436c8b43035a28b25a4c81911b52aae2cc893715f62c3c5688b4915560e6c10c4b49961e0d9c55f8b110e8624dc57d85ed0a3a25743418a62968724dc57d8bdb18ba2c1454a83d124611d660868759195610e44e4802a966b2c548898b10926f128c49acb0f15f62b445a18935126e2b840f989a9160307ac5238e8714630b5c54a4937968624dc5898b6f14f924de49a8b49166924d650688db14622d2455f8b43126a24dc40c83e91626179c588874303de26a49588b0112ba148c2898aef160a30d48864b01926a24dc3408b0115dd2d265a48ae1167e2e5c5a88b4916862e445c08a7c972f26a45a481f315c12d465cb8b4986d6236c5a190f9162624d449b81ad1692)) (q (ReplayFast.packedGroup 6 0x11c49628fb91efe029406387fd0ff2419c836870b008a182c20f88a1116e232438341679d3a0644762813b005e0284040865920e20f547e481671a561ff424991ad094d124e13a80c7014a3dfa1eacec501424b147bf80a5018e1fe483680451d1e3f420c8c081025b313c05040819d3a384c70b8f3f04a20644095812d089a0f547e080811d8a28646638fb91056316c97792fb1f921924182847508ca3f4c870819722ba16441a993ee81033a740c8812d07aa3f04040820d8e0a3f22040c3d5014206647e0844d1e7e09440198e131c2e2d3413d8f7f09263ee404092f1041a19247e990e1166e065a040c12b104620ac83687f71ff60204774800700ba01147b382c31fa1124e128851d16790f56226812b1e7e094401980a107aa3b1450c8fb908e23f2462d8d2b10561ff434f43d59e7e0944019814d1dd23fec3f9882507aa1b947e443d59e7e094462c81f71f7104b674e812d1f823cfc0cc83d50a3a2baa1eac2510332146452f412d832204ac74e8f3f04a200cc05083d51d8a04b47e48c5b105641ac3fb80c7000e01fc04081670366195c83c8f0c825b02840c883d51d8a3a7479f82510066384c70b864d0a6604b497781f7041a19247dc8fd326d641e42a881970c9a45749a5412d82560664415906b0fee04b40638ee9000e04344a2807e87ab04ac74e8c8f029a3ba424983d51f91124e02d8c8f1f723cfc128864b0a6609ec26e81f71efe208c05482970e5d064674e8f3f04a20644762813b1329064674e80a10332064422684931f8216b428e89a489273cfc2498fc9137e1b920c8ce9d0a723f042d68c85134504f60f9899481433f3c6a6813d025602847628fcf09663a7428592ed1f7212bc37b81910df23f4452f8d071f921a1c57f450b827a12cc74e814f1dd202847628fcf1e7e0a3c01c8a79097212bc3fe8fb920c24b1c62d8fc88967141c09e812b01423b147e7850b0d4211340c884b28d4302847628fcf1a022e52285cec5005e04ac7e78f3f051e09445dd882b20d604b40638ee9014a3dfc64f84ad8df23f4209ec0a11d8a3f3c09e8fc10b5a12b44d2413d827a3a740508ec51f9e142c14792ed1f721bdc29c450b827a3a740508ec51f9e29e46038538827b02847628fcf027604f44d289971f8212bc60584b39f7211c46ad40a19f9e028425981511a9912ce0508fcf033220a46ab8d4c81433f3c0cc8e9d096603a40268f7f01423534095869b029a3ba402d86ab01520a5c420880b01ea073c0f58fb52602095c12586f91f923d9c7e882c1173902860cc80e3014202c4774813300b61aac14b89a51082202c07c84dd0a1614d47e044b39d3a3f3c0cc8f3f006609444ba882b104a1fdc42384b31aa2356c095814d1dd2016c03f81f119ea0b8a259ce9d1f9e3cfc128897510561fdc825803301ce0a1c05a80e3009e3ee459c8fc10df23f4492e85391dd211347fd40e59e7e010c35b80c50a0e05447388fc904a61a848ff80e51efe02840588d5f1dd23f4414b91ad0a721b4c902844d09651a860a88e711f92094c28386b7018a09ec7bf8d5f1fa2497429c8ee9089a11cc14b80a909673ee490d930b167a208c2f188a120da22cc12f88870d4212ca6afce710df63f225a6c64d1f8246b4368c6fd1fa10f5679f8e9d00b609447dc816707a9192e79f864d18b21b448d68fb90d523f443258f7f169a36224dfc251006620ac3fb8ffb0df63ba492e8fd089273cfc62c8fb90c9614e4226850704a200cc35b80c525e24c2c59e88231056178c45090a720da1fdc4598ffb110e3ba4259925d09263f4402290dd1efe3d9c15a89be9abb0d742c84d578086384c70b81511aae3f241268f6700d23236644809908d611f46464d5782a239c2414cd5710523f026abcfcf1aae11fc6adc7011f91355e0a8853896ef010c0a88b7693d314a44f44d519f9e35363818fc09a673ba41618f66998f00bc83587f7198e031a3aec02f025a1d747fd469f8fee031c0038080870f3dfc1c38d32894f1bec7e843878c7a029460e84a70bca00ec7088e1509720a5c3fe87f92122419c83684cb083e097c0228def1ece228434f8fd10cee352c45882c10b820e1c7da4d3d9d8a3f0469dc4ab028600ec69780d10c1618f43fc8fc920da24143858f7e8def11346038643032234bc60e812f1f82029477486f71efd34de62d882b20d612e4699c6fb1dd23f440a7925c9a5f00ec0a184ab23aa034260ec03b183a107237bc47f02463f2437b8fd09a57095c3fa86fb01023fec7e8805d1dd247647b34d25889a3a7409d81911f9e00ec20c8fc1090e12ac06887fd0ff2419c836841d0c161c2c9628f7e8e170294974825f1ece0a4414b867121123ba20c8c03b095e06443854a199d8a04ec01d8f3f04a207dc1ea882b000e286268ec0a30996017c7b54d17829e0262687cf7f014a0112685cd0b1e7d0326052803b0286343c06487f91f9241b468380451fa1344e762803b1e7e342c415906b09723ba468792e11f81343e0a18c0f01a1342e0fb8c5b048a3f247b3864d210d341e33591449a073b14017813b1e7e094432592bd01a134067e0802f027612bc06887fd0ff2419c4028c270df23f247e8853309ba13cc774805b014603e467ac291053a0a847b38b9d1f69331e0038f2c93d314744f440c988a212ac31e80c893d3148c4f44c8f8cae) (q (ReplayFast.packedGroup 6 0x94474c40cf9e1609441228e84819305247de4081853e4c4a03fc2b31739018e22684348073033c7e0820d007203f40678fc100c601fc4e282811d1e3b1422684791a763ee201ccf3f00723f2412980cf1f82018c04084a3019100e679f808100fe018c07e80fb1ece09140678fc10946059c7bf81991d8a00e40a180d10ffa1fe4830906d202e182c974419981f63d9c12284a3099a3ee459e844d1d1d03ee335864d0d4608047478d4b058640dc07d416781fa033c7e0806300fe020425181771d8a00e40a180d10ffa418484889691dd2059c7b3824512d9059e335839e8193032476284cd1e423ee207ec167019f018c07e865900fe02042638ec509823ee401d84a304163f4435180f71f9218f40cc8f7f014a033c60e87fd089a424410a8f6709963ba40a791ea842b011c0ff80690cee352c04c82c10a5a17320ccc07f01fa018c32c80470331082e03180fd0cb201fc0238081098e3b142608fb90076128c0968f7f033309d4110412d814a32c406740fd80c602042638f3f1d8a13047dc803b094604b47e480fd18b504b60318081098e3b142608fb9007601fc251847f1a1603f61bd882a80c73f3c0318d5a81cb019468b406380fe018c7e780e51a9a03de23f8d0681cb12b47e740c9828600e48218c5a8157113404c40639f9e35347e78f3f00c63b140648f670156356a064c03900fe09144c28823105641b48358f99019102ae03f847f1e7e00e432280690ce20fec11f829106aa0d3c7da8f950156065c10a8823105641b4835820b019312e437c8bc91efd02ae0dd902a80c73f3c03f80810946130c7dc8d5b1e7e01047e7867f01423d9c1228985167a287c4118595214e1be47e88063050e2942031c50700f2384470a80b502463ba414e805f2766018c116866708be2224451834319923ed2050c06916ed01fe05580a11d3a0204251807f1f82051c0728ec5005e03443fe87f921221fd483680f701923f2412b84591e5a1d7402e8d328193020405080ab1d3a01fc0728ec5005e128c7e0814701a21ff484887f920da03dc0648f7f0e16184407e8f6700ba092c149823081fb19ac351865903fe0b0c74790370dde03ee16085cc819302ac04080a11d3a01fc0728ec5005e128c7e0814701a21ff484887f920da03dc4028275193e3ba40ab80c900b6028c7b3824b053a274c3ae850f01f103de7628e9d1fa243747b38d0f1fa23a747e0814704ea09ac77481570e1e13844e840e59d3a01fc7e08081099a0a047dc84531872121c53b407f8102128c26084c71f723b1401a813b01a21ff43fc906b2122419c3fa906d1096309c7e487e11ece017412590dd1fa201fc7bf870b05261844118407f900a04ec017866b13c23ba402d80a301923d9c125829d00fe0b8c0f180f4819319ac3299049206e1a32055cfcf1ab6028437c8fd1014f194c84a40a19d3a02042518e131c2e3cfc01982510142029c7628d0302763ee406884130982195c3fe87f91f824184848906d18b64bc497d8fc90c12182c3248fd301561bf47e886a30d9e19ac3c580c91efe0294974825f1ece0a44158820111062eb41b090471cfd03267098c9f23923ba49d98f6681570c142608fc10826029c98d86cb0dfa3f4433586c90e2221cc0cb40a79e7e094425184c7099a3f047dc84531679028674e8f3f04a200cc04084a31f9e2614415906b01420c1c76240a19f9e353404084a31f9e3cfc3228e9d006609444c286f91fa22094423882b2096208c402906d214e384470a850709863ee420e844d08aa113c05080a71dd204cc02d86ab1efe1c248198f6705220aec9d9822d05c63ed43338343077e15cc07a80fd112e02ac27240a7829a47aa050c08109463f3c79f8645006609444c286f91fa220ac82584c31f72309c7e4866b083a11345cd87f7050e03744f08ee90266016c03f89ab0102128c41687ed0a8a141c7088e150bc6228429b88b109ba028405580a70b821d7c34c92650d7a1dd417b8fd28143208c40281e501ed020604080a101ca1964023822101ca04b407d8081014203242268d3d1f7246d42a28ec51f8216b4023865904ea4694182933706423c347ca803702c2124c0c8c6d702f103260968ec501f63f040648fc901ca02048388c0f1f721144575412d825a039207dc08101ca011c0508659044203ec226808101ca4bb47dc80a103223b140648fc90a0e066413a838681f7028404080e5008e1964110808101ca4bb47dc80a103223b1401d80c91f92011c0cc82751efe0294299853909ba04ac0a784931dd21fe414b8d1d100a3d9c07d8ccd03d6469478d836d15c90646140815101cd03260728081014224144e292c71efe0a047dc8ec503223f0469e844d0191064605080e5010227141408ec5258e3ee401d8e7108fe04ac1ea40e581ca3f0410680a101ca35f40b3c6d11f81039679f8081014206640728ec50072059c23f8d371f91059e0cc8081014203946418d131f7102060b38fc1041a059c7e084ab1d3a02040c88ec5094e34948328fb889573a7404081911d8a059c7e084a7027600bc050865903fe09d42498d251efe1fe47dc80a520da104c8da80451fa219ac97189112051129e8388fb90956114c57541679d3a0644762813b005e02040508167089a129c7e492c51efe02940638d2b0ff9129e22685071d8a028435b81990cfe) (ReplayFast.packedGroup 6 0x7c42f38a110e82167496482190aa112ce1a38369068e0d9c259460b823a269a259ca0503b60f043b083470bce0e542cf82190966258c0f78ae515ba26843a0833918ba2b6c1ef92c887830d1c0ed83c103e20da450a43c183b62ba41d18a84868f0d1c30586bd07820b740f58a32878320a455a87610bce0e543a2888507824b2447a81f3109a1f8c882859d0e061e02414c1f114051af60ed8ad90c170d1c0ed864503b61af41dd85e703d61d8c1ca8a3b14961d142ce882f259208643058b3e8d7b0eec1ca81f310522b0c4908923133a1af40f8831f140120a61dd83950bce07cc3b181f10e8a44ac96488f5109a33e488285510fc6167438181948fc72bcc19789ac8aa30ffc1ca8a11140e190419c85508c8b0b74535450b85e6280a1a3c3470a1619121a3c34703b619141d187e315020e8c538859d100b44ac47b87f1914e3bf23f1c7e306da28523f1c1b1117919161a384e1863a2b921a3c34709c2142e1d18a7289c32b241a3c34703b613841d18f01150913b62ce93ea89c320143b181db0bce0e5457483cd0e8a44ac96488f511f6213445c87f11b5220a438d850b09da0cbc4b587e309c113b60ed8395144e191427648298bce181c2ce8ae48a170e5429489dd13c6277c19c850a900b076c1a3880507463c0c71d480595d22b9452d85eb8d06325a1a3cab7074629c20edc34703b62c5a1f1c69714110d1e1a381db07c607cc4d643e3868e076c1f182d715310f8e0ed834707c63a1c2f543e3868e076c0f88a10868f0d1c1b683e28fcb0f2c56447c3840647bc4754347868e0f8a3afc5cb0afa308a1f1c1db15c908861f1822101091a864fb81ef1325100650181e514790cc62008a1283b7076c1988ba70ebe2b8c198c1db06622ea4198875f15cd16c6291868112b90cbe19791308663076c3af83310b62258c2b486a1146e0cfc16887e48b630cc40ed81f30eda1f0c2d8836915120b4452b45b18b62266416889948b631d8c1ca874317de16c438d895114621f8e0d085a9030e0c7c74592cb1d4a44c495a47c383b60cc40f882d713f91db654582d114b10cc63af831d0ebe076c564876d27da0e543a187c30fc6268419f81a1151a180c29e85a9030e30cc0e085cb0bde0cc469a81d903ae2b7452d8e8b00ca147c1148049013211cc2338c191ed91f0e3a1892b12520e5418f87e28edb1d7c0ed876d156e0fbc0d6887718191db65028ac9151a16741e48a5b0d9f08a4284c34b0743218446a93ea863f16a40c3831f0741076e0ed876d0ebe15a452641db8d9e2c643af87c30d9e2b4c0ed810b07e224ec6d98bc10342456c0c189730b9617745328af118664d643438b0f0e7e1422367c7c30ebe1b3c0f981db021626ba367c7c307e21d7c1ca81f303b6042c6d9915b133e172c2ee8c3326b226a439f86ce8f871d7c573875f07e20e543e1915b0b96177461993590e7e2b243f1c6cf15c11f0e3af81db02161dd607389a083b70fc40ed81dd0bba163c9ac476d8eda1dd41b482dd0fc91dd63af831c8bd707ac525453b8a7617ac448476d92c61d7e1b6834787462a0c54089fb074629fc2f3859f14e6246c48c8395043229e41a38a350ebe265c958876d250e23bc47688b9114e424c8108a7714e230d4108476d8e361c7463885988ebf0e8c3aec1ef14fd0d1e1d18346831306242d38be88c17182c521472f94862ebc522470b87e21ba408e8c4684431ba411047099daa3b7c1868ed68def1c8457046e185263e4a36bc0cb19211b4e75d8e93061e3a0a35fc86d0d7d1b4644f891f15310f8e1f683e28d9f1c742f591f111d24a1a0afcb5d02bd12ce2598ae48d7f1d941c846bd958e20bc55f44b395d212cc57046a186d228ea34fc5a122111a6658f8ad507a6292a346c145026a04fc737466987a60f445a343898eca1f8a0afc15f071230fa333c9e70ae715cc4dd415f9742057a325c3cd2455191651183391441184693688ae82bf057c5af460f87e2042c2d68be301b21232305c33914810d2e3a1834a8c130b7417089948b9b0f1c4dc45c18d7632fa2d6c10b02a516561ac860e8ae70f4c4ec4551941a431c50141438272050c737450b8cd22792276ca2b145220bc51244e595322c7c3708b0889c3318c6348c6518ce12ce2f5871d0b2e349a13ac27520c908c68668230895b0d6c6ae4023a052008a255c5410eda12ac3e343438dd2021410183428957180c3e1841282d305a417d40e79b66039c50244a7a26a1c648144493808e088a243c415082e2f9a22fc20326624ada22cc01305f5115627680c081cf07bc791402380461afc07344538d8e2eda134c2b70d5e09a20b3cdfb1436059a194c677056e0ca2227c47f008e152a20ec0b504e6418a209c5df017e1bca1fdc44d0a710f5633584f32089019e033901e877f23846449220873f011c8f343878b963ac21bdc5c9213d0d862e4919e849f075c4b142478a4e31da0dac1b5048e09241278e7c848f3ce474c82471ec10d0e15d83e2860f2b9c0f88a1285ef058400642c38d5e4114655826e856309cc8194281a0ce230a135c4571ff508fe0238c74845b1f9453440d1809a015426c40cd819a000c068422187da491210ac0cb19bd083609d8ec28417194c85a41999c1a37e42a48d3882cf253c14c82971dcd03f6034804302a2323207dc0fb1cfa095c79c40fb84a6)))) (q (q (ReplayFast.packedGroup 6 0x141c10b80d913920a14933828e87472b4c56b83a315422964077837515aa1c7c501859f0bce4d8446f88b90c0e100428992d5021a2b3a1d1caa10bce03bc1b5802715aa2ad456587430e3e1d4a08bc4b1135903be08b80ef0745045e21880ef132a27e41b6811714aa29645328a570a52299c2ce874303d228cc40c8a6b079a23c43b281951d721c6c39085e514ba16644658a5e886303bc17983a3836225c2179d309022e06265338a5914d2295453284b114ad045e1b589f881df03bc08b818883c32b5456992510bc6257208bc36706da0784179811707460f02207c59f0b4a2c5a1e0c765141e2844500859d0c950e8e1d181ef162e17ac56043a3935a17ac4ce41e186da20640f0431f933a47ec4c74117863e2c6a077c11701de0e8c20783c1135a207c58b43c186ea06b41f081dd11a61a0c076831f0b3a1d943a08b650eb6235444f8501205a0f040f78cb7023a282a207c11703c10e8e08b82f394060bcc569411783120dac07783a712ea0a4408b840f1eb20e8a08bc36b08160e8c0d0926d22b631042e580ed022e04740428db718fe41fc2cc843109da2b0458b8aad1ea62c6a276c99124a224442c984ed0e4e1d9432547278bc62acc3908529240d13b64cd8f3d136110c616f899e8747256459283a314922b049e98b1687470e8c47f833911ee229c21881e9149613b451d4431935a13b44ce40ef83121f3c4d780ef16de1d9c84b8603074e14f42f885a90e26462c3938c2a81df0624506909721f220642cc8a1b137e07a45928431162e03bc54b4a1b935a26744cd8ddf1325283640c895992b22b4a4e8ca01263a27f24d7ca2d06e923a656a8a0315ae2b6454588e91569244616f899c91ff0f4c1e68a3a90ff278c1e88a888a170f348fb856b235d0e4e4f18a8907a22b1a0c4c8d30726062226dca15246a27fa1c9c36b06ce136c28589af0726207e0f78a10872707bc2ce85e7103e27fa0c4ca1b06da0e4c4ba8a1b12220db443f850b1362240c4d6899d11fe263c1e68c972402283462a86870e3616644d18189047924464ba8a1b06da0e4c50d836d144a21fe4e885e710fe2442512c5e7135a26743a18a0d0f5e1a0c350895c944328845618a23a4a2376a510c4b105ce2c7c47e8b8f0386456a50dc2df09b521fe3a1868310fd26be1b581ef1425136e4d789ad133e320426d899a82cf059c7b34a19953612c454c4a0d98be264a4f1c9e307920f5c56c49e395160f3454e49df96322b4c1cd8aac93bb2b0454b8ad319d62ab24e9cb1b16322b0454b8869141d27460f78a00938b292458c8ac115a62ab49358b16937f0b5451b49bb92663d124dcc5f1136d269e93b89fe93232c245b98b1e88ab11542ef488780a6221a4c2c33327c125ae4b58251195125d616a82df133125b63d193dd051d23f652588fd158504ee751813b1d8d25ae74182451d19253e2608aa687fb0ff45354911942207bc4d649058e8231ea47ec19d07b247e487248ed83ca2802434ce6307ae21a48bb48e99cc60f5c43288f722f1238e16a8a9887270e4c50948e18b32178c78d895c91a70b7c4d548d19582292498e8a968d43144c29489a683c31a8464981e1141d10c62188ac0879f0f3c9f546a18d4229223bec5ed0ef909f600d827c8e471c748eb46b98e461ae2461c6dd244d22660ed8b308ea3025489885ab0342273c0c1817d06d21d4444c48af875a1f6c01c48a396860a3a44cc02b119e24da442c1dd11c63faa39cc10d1de108f61f286108477068411d823d0ea21eac30e86290b521ce4442488992c206848ad926d03ba310c2e585db020a043444488ba912305349fa488983fe429472d815d24c214ca3a8c6051bf62e449914637811e258437681a10c0a456c0ee91430bae043431686370ea22642443d07118f122162e5903a8ebf0f94927875f24a5059e46981668b9b143477b45738b9a15ca441c12f1a39091e095824681cf04ac07343d5857a0f52197c3ef065d21de850889890e7076c88345898b122cca425c1db11f90cf60ed833c8757076c1d543ad83b60eb2417c61f17ed20b62a18bb0835f0fac0d74209826208223b7c63511a11af6257876e8cd3047404291ba8a57121c4e4914289a3076c98f432f835a21da0edc1db065e4f2224bc4970a5640dc8a7866909a1182e2c78bfb0f8d0ea62c9859f14190e963b2860a865f076c1d483a503d628d41d286bd03e6076c1d4899703b642841d4832f06d22a045388a7d14ee178c3f1c7430b611af60ed83a91bce0e960ed83a5075229d2334c04f2389170671d89fa8747293c0f489b0867344ac8c78ac2863f28540f789b084b7482c96e8b0301b62bda10cc3bb0cd1076e10c8b1904b6076c10c8b1a860f227c889895684b70864569825b060e08641ca8ae307762c5c8bc882f11ea2c3c4268c330b8217bc57e430784322b4c12d821915c6283c3b0839507762c5c2d2882f1aea3ae458788f515e2213419c85c115f9096e1d18a7f0433096c35e8219149a07ac573425b83b60864590825b04322b5a12dc6bd04320c1c5738b1d1aea23ec45c825b128e250c18f832f16263cac57a430784320c1c35ec21907462a0a305c507032915464e786ed21e112ce50489fd140e420450543c18c1626621a3cc5d17b62a4a10cc34704320da44148367159108661e0834709660da41ca87610776) (ReplayFast.packedGroup 6 0x2c0c36580dd1132450c205896c82cf2494493816715aa0f94085875f0d0614ac2cc850703c107960f2822702e5009e0b8821715a62b0458d83cd06ea2b4c0b88b1b0eca03bc0138b1715e22f3c58a421782e203bc10b8a5914d6295c52a87650e8a0f3417387b123f623dc4fc8865004e0d24533856b0459085e0b88217158e08a41ba8ac7156a1d94077802712c22b0c43f859d045b3c6c8974229947623b455a80ef004e2b0c2ce8f1b16e9085e0778217045225841ba422986ea03bc0b881e5004e08a44a68a4b163e1a640ce8745203a0ce2114c59d27d610c446a8861113e48fc8958a4e83cb03bc51e8ad907b21d140f28a03004e2b54565859d0b6216cc75c421782e203bc03e82170dda08a44c5822d06e908a60b8821704520dd40b880ef0dda01f41d380270d2208b4205823b1ee23c6c471422d804e1a4431b8888842f278c0b382d5153a2a1c51b874505ce0674914834882e301f484b8cef00fa425c87c8b6f1032085c0b8836d05aa372210bc0ef1466295c52f85e503ca27e40138a670fc629720b8c07d21f205c41ba419b88b23cc20b8c0ef00fa206487c87cf212e35040b3806107660e9c013882702e20b54544417191c6167478d89bf22523dc40ce88d5045221848548a8682cf0b54545407d8746059c1b6836702e201f410b8393045a066c5098a69158a2c8458e8a9b194a463a116c9d314c9066e1d1816706ce01f40b882170726179c0cd83fd05e6299c53592cf14ae16642078c9725023c6c9d5851d14bd066e1d1876302ce0d9c03e8171042e0e4c1b6819b14022b0c563840f2455066e0b3817100fa085c1b6819b14222c7c4348a98842f0f94268419b80fa059c1b3859d074605c41b6839309a23d64114850902e501f60b8816706ce0db40ed80ef033601f44a18a69128e2b1458e92b1045a004410b80d90bc60a1414785990d521d7c137419b83b6299449e893b162e2b0450792b10e86004410b80d9050a0a3c354826f0f5e183c58380910b462bc203ec0ef02ce076c0b883670bce01f448b891514ce295c95887430022085c06c85b113ae0a3c52e86a90122183c137407d8bce03bc0b381db02e20fa41b3836d033601f4116892312424ac43418011042e0364142828f0d6e1aa413787af0ebe494c9278abd0b3217742c785130e3a43ea03ec1db128224fc9588011042e0364142828f0d5209bc3d7875f0c1e2c242cc80910a262bcc45090f700f908b607783e90e86096c042822d1de61d7c085860f256214ac048850711c108b6077874304b625ec116425b87d2043488681dd0bb6163475484ff1e36141c4ae422d85aa2a4a0cdc9091216280450892b10e861a0c2d8895d140e036c1f1417182ce0d9c1d1822d02e20d9c1b6819b04572c5c5608b1b0bd6283a0cdc36703360bd4113c1e5149617ac527419b86ce0db40b9c3c1142905c60b38367045a0db41d18ba306ce0db40b98b17141e2924207825b07ce0d9c56083cb038a17fc1b68a0f081e066c58b87430ec61a0c9f588d511ae237c40b886110d64cd41a580ed044e08ac16782c70db21ba412c8b07072205c42d787790ef6229426f912282e32c5c1b68a0f06ce2b042db8af103361d0c1e5886106920bac0e289390ec605c42cc93ab0ada2bf20b8c84d038a17fc3a18763247a32f40b884a50a761ae424a8b6084b72b041d088d082e70d9c1b680ef0bce05cc20782f50bce03bc0f28a4b0e86096c341895d0a261474397425b83ca28dc1e486ce82e727dc5008a110e8616740b982910d0616c44ae86970a2612ca0b9ca01074227420b3c3a301de059c1ba817325aa31741f08bdb035a32e493685dd060e096c58f8a9909ca0f443e8888484b7096c58c8aad1636283c54b8b070e3e103c3ab425b8b3a096c5348b21071e2a6a12dc59d04b629545598a87071f1a0c5b2425b8bce167404281ad1ab2376c477873f0e8222e49e28b0d04b6450a183cc6f16c505ce0b3895702ce0e8c0b9838f16322ab458d8a0f1492241418388d4871f0cc426d927707361c7c8a388bc82e7059c1d180ef135e10341c78a6516322ab44ef8a0f0ec61c7c0b993bb26c2166457e88d711ba03742f7884d111a1dfc35b9393051e2c1c852807d09aa14c4578438f82ce0cc41d1838f128a0bca1c7c53f134d059e1d180ef06d6009c0c4838f08d225840b38ac1153e2b0c5118ac482cf0dac1c9818909da2c7458b8aaf15320e6c5108229081610240b344ed89da2c64556850b163513b62ce84ed16424fcc57a44ed8b3a1d8c2588ab3192a2a92234c9c509da167492884690862376c56244ed963a253447e8b1e88d31d0c2ce84311bb62c849378a4c88632acc51c933915490e3e1b5818901de0e8c1c789610342254c1f481dd038e310c40082fb13ba1004561853f158910061738ce714310e3e1b5818901de009c1d189c5071e2a7c5618ac515721c7c2f38c3a871f0e8c1b589c5031203bc0138401163a2abc4a68af31496179c3b1839b038a0f2c1c7886f1172424a200c0ef004e1d0c2008ab115ea29344c0913688031d0c2f384b10b622a921d1cad715a629641d1836d06ce280c20088e90522079451e8f5909a110061b681db124e249407784310b3210041f4875f2286004410b80d908d110c61b38ab515aa1d0c1b681db0bce249c49280ef0e3a100490383e92286)) (q (ReplayFast.packedGroup 6 0x99c0bf802b1d12180c3b3849d0bbe02fc0618c8b02f60bcc31090790a5a0ab2179d0f905d614f42d4896f00e2111c834800305ea06940e5811f04ce05fc0158e890c061d9c2f8849d0bbe02fc06187a9075620bc64586390cbe0a22061c72d0e561e44061863884cf0bd403881a520d214f42d4896f05d643e400184470396047c2f886892142180c2af855d27a21e4c3c881710e1e14b42618099051e0bca08fc2eb0a7a16a44b784470ece000c2f8906909f613c427b8f4d25b602e49ae811f0abe1ca49e8872b0f224f2c31c82670d69072e5dc83ef211a23aa038c0030a7a16a44b781a5089601c457d81ca8467416c2af41cb8a7a16a44b78003089601c43a68603205e006441682f520d217c43b390f9046632749ae8c8b039623cc5fa84bb096a0c1e0aa82ac846714f42d4896f0006112c00c86030e9a20b417a90690ece17c40e588f306be45ac11984a1182a14f42d4896f0006112c00c86030ece1d3441681cb0be245ac3e6872b05f30d3438c42338c061d9c3a685a90a7a25bc001844b205e06942f8868920d243e4175908b105e1e4c9ee823305e50bd63b390f9060209ee270827b05330b74519427b83d64ea212dcd23223d08ce85085f102e20dac00182eb034a16a429e823304aa05cc8d2828726561b2c8148791041e129c873837d0b221c4c17c8c8b012a118c05b848a84ab17c47fc4233a14217c40b88287122a16a42f8800307b61b2c10090a102e20bac8d28ba5117626dc04a8712841f17c43c886cb086a322a092cd811cae095466840038b5214f40d28bc50e9e18b4315861d05d642842f8800306d605c409291552442164433a8449041e157c645817f037641e4015849b04f608cc06a8b3502a6130405d825a84f717c429e87890f2a02dc2ef80bf04b70a241d542338a6e08be9fa90090e0a4002107c1a50a7a16a43a781250b2219d4001879324421e6c079c0f3200e1be48044125a14217c40b8836b000604943c9879b041e08bc3358870845f2e94057420f8cee19c41198d80824b42842f8817106d6157c0dd825b015f18145338a170ad22caa001c00310ee06942d4853d06d602bc1c082370ce20d540928d6713d6387a057c00306d602bc5f58a74815f000c43b874f034a16a42f8853d22aa48842c8843b015e1c6c52888bb00f206ec2ae8419150229dc9c1904d08b903067a582451ee102be43b855f03764d92001c0030be202bc2e787a7004e0df2057c2eb0a7a16a40d291550e9e164422480030c5a18ac2f880af051e0a1c05a802b02fe4f4406e80991c4102be85085f102e1020e66086fd0e064012003c6fb0e0a3ff2001d0a10be205c4365802705d606942d485f10a7a030413d800319160c1c8d5400381821b2c3a7862d0c560bac0d285a9036217c429e87910f16000c05b91550b224f44224817f1cb64052001c27b0cc20cfc6c08dd1041e39a414c869d046619c46d68245045e2d5c41888371a5a209483d87f7015e07dc12f8cd11c72000c00391ab089a020a119ce690b0a1d3c33e8e57046e094c59d420f9b02198498c86771cae36b431f823319a2346c3828e4681831b2c01382eb0be20a1419c87910f16030417a931119a64c6415d8ba5041e38aa17ac5f105d61b2c14283390f1603043c885a90a7a06945e281b10a8a0bd429a8533025602542268d8119fa3344128800126161fcc71c8825188a316c72b43398d96009c0d285a90be214f42af8c8b110e0c1e8aa85cf06fa1e9217ac2eb0be21e443c580c11cd21bf472340c18b5214f40d28bc501821d3c316862b22aa16442ef93d1089202fc88142f38f0e14f43ec8f9b193a2e0c9b242eb8be2069483f425b982e287211dc23b004e2a0c1b590f9004e4bcc1a285c0848f0d9c1f081ad03b2177493692d518ba2f6c183423b86ce009c5378a8114e614fc528422b8b3e166c50340db8ee608ac16f80da845b0e4c4f18ab484571fa453342298b3e4b5a113c5e50329085e28e8acc83cb043c5f041e18a5e33620c5c24713d21b7c4f641738be2231a0b8c5a9214a4a948f38c8a82cf1d042ce895d0b6644ba08bc3d70a52230a077c6b104dd036e4d5899d133e045c4cd407d8bc6481a013c0ef00fa1dcc0b8802706d6036c0b38ad31636283c58b840f0d062d945ba8a9718ba292206dc917122a296453589f914ce1d942078741260e4b5462e8bdb031603b46148a611d721dc452e80db14bd059e077807d02e2009c1b5816702e631740f08c5d11c64b54076859d0e821a0c3ad8b6511aa14041a341e185aa2a720b9c07d02e2009c1b588bd01de059c0b9840f12ae1d04341875b16ea235446f889f117225949578a452796290a0b9c9f71422167499e416795b2280c56a840f0e821a0c3ad88d511be227c45c92af159a4f2c5678a2f12f5009e0b8802706da059c532822b15a5059e0778171004e0db40b38a57156a248c4908ac714022b0c3b2840f24a21a0c5b2875b16ea44bc54488df14760ecc085875f117214ac2cc85071141059e077807d02e2009c1b683a702ce296453589f914ce44ac2078c97240223ec78d871b11724abc52f86cb01ba14c41bd854e82cf03bc03e8171004e0db40f2816702e6103c0f0912b11ee21947318f59225623ec45c85eb255e250449f8aff22861b2c44c41e181de0e9c4a4894b163e4fac46f88b9255e) (q (ReplayFast.packedGroup 6 0xe4600b8b40871f005c650438b802e30921c4c01716b10df600b8b8486f7005c5f64375802e307a1b6c01717990dae00b86c886cf005c22941af802e06ba06ac01701a90d2e00b8b8c8693005c5d64347802e30da1a2c0170f910ce600b917a865b005c5fc4307802e312a17cc01727090bd600b932a85e7005c72d42eb802e3a02148c01722850a3e00b848c851b005c89a428b802e442a143c01721b1099e00b8eac84b7005c8144247802e18e2015c017005508f655691fb15a508ce1478060845b08646048b7e841f07ac59142099b661dd20f7c1f113f1079e4088a3283c306944b141d19ad635b42ef41cb93ea072c289851713e1072e4fa89ef0a5231f20cec02712520b7448a4197804e0dc20c4c85500c103864c1897c815b1f540cb4087a6360182042c28700c100a6556859d0052021452a8683010e2acc3a0875b11aa227c6ba8aa0810f06841ff8e8706e208441f7832f0e9a071c0ee8365021a31ba042c1f113fd00a69b88a38804b172493f401f802e080c8f74017804e007c4a08085082a24ac489892701c22d2400b8931127a24b408c88b1113e35d40e5894a803f2504081890303ce24aa00bc01703c2021200bc0271256009c04387db0c46007c31886cd015a0b5c48e86350e66021420b801720220b8438086bb2016241c6e6934e803f009c4958027010a10540c480e0802f021c00b8029004a007c4a38783128102b64a38087810e244c49e88790159021e013893d033a021400b8029004a007c4a58941010e24ac3a0859d0bc607cc481810d0dda317424386e3074a249a0cec967125606740e5c0850f5e0b5c48e419d92ce257a0c4cb491cbd04662cd8118804f009c0304167851601820aac1cf054d047e14680608237046c5a28c05078e2ffa08dc11b0786341208dcb79078a2db208bc2e7072e0e2c23040f183ca054a06dc59d130d030e3a090ee817b22d445388b3109a22c444f872281730f4c1c4918e80c302f44fd80c314ea17440618a7500c202e453883b514e502e60618a7500c202e462e832c818702e40618a3514fe08ec1dc40c38ae202f603080b9017a030c53a80db06d61f7206dc3b31cf60dac11640c3817a2a1403083bb14e502f605e8a3501862f5c53a40c394e602f451a80610796036a05ec06101723a1c5398a6d07920edc538824714e9018653f8a81017a08ec2ce8a71018628d40ce8061150a294434193eb225e059c46a85bf0a261474291881703a229ec53c8e4f14ed018605e823b14e2167403083e714da0f3c5284061817a08ec53887430b3a02e40308a830bce294434185b112f64f3453b8a7b0a0629b2061c0bd047629c478180b8817b29d416e8a5081732a0453f80bd132e02e40618a8501e229c408b8a350e1629cc0f781f313f629d40d0895306da0fa440c8eaf038e310c53781891b7e100208bce1b14fd03c60618a85017229fc4cb8b8717c9030e53f80c314e208ec39a8a74818729fc2ce880514e502e653f80c314ea08ec538859d132e02e453c851f022e4aca05cca7f0e6a03c453b8a7f01722a0c53a823b14e216744cb852925ae045e3f888b4817329fc53a823b14e21d0c2ce80bd132e1f3c2f98a85092e07a43c88a35119617e405c8a6d0bc6045a078ca7f14ea08ec53889970a4a03c454187cf150a1a0453983cd02cd03c653a823b14e2167496b88b5114e46e452840db86d629c205ec99714fe2f9453f80c314ea08ec4cb80bd14da03c45429097150607bc4fd836d01b503c64cb80bd14f629fc0618a7514da08ec538891b123208f453986db0a2a1d941e684e91ae229e445881ef114227ec08d8a7c817b265c148875d13f629fc0f48a3515021cd405e40c38e6a29fa05ec99714f629b453a8a7314fe08ec53887430792030c5428819150612c405e40c38a2a1d942dd80f0817b0db453740b98b3229d2003c007010501c63a681a521f201c49e283ef0fd501c687c8003214217c429e85a912de1d340d2807122e2047c1f780bd017220ec12d855c8173047c1f790f9055a14f42d4896f00e217c4834800305ea02f405f811f0f7e02e474480c31916118c3a681a522e2348c0aa40bd85ea047c3df83ed0e9a01c42ad85a920d2000c3b382eb0a7a25bc30188f306be072c4678e89017a127c06182f90c71072e0d2817f069a05b208fc76725d61d343018071246606948b8855b0b5241a400190f905d617c429e896f023e2ff464e8b9717da322c465876f1a46118c74481cb09f20c1a0e5c2eb0e9a180c03892330ece41a400181a522e2047c64e855b25d62e5c3b78e890a7a16a44b785f11916118c6918bfd17da43e496d8306823f1d9c9758003214217c430186ef0412099a038c2f50b5241a4001876721f20bac85085f10a7a25bc30181a50d1201c422381cb023e1efc37484ef09ea177c133820f02d608ca107c6030a7a1d9c2f885df214205fc41d8e8920b6184c6458621041e41e2133d0f921421d3430181a50b5214f4601420fa14217c426b842d0f2a083c53a826705e629fc2918a7685e72e7c7dd42678eaa29fc13385230d02100c7ec426795960e5c552411f85ea01c40d290690a7a16a44b782eb21f2000c22381cb023e1d9c2f8860304ce05fc015817b1d1212742ef80bf0186322c6ca85f120d2000c17a8071034a14f42d4896f05d643e422381cb023e) (ReplayFast.packedGroup 6 0xdba11ec1db047a00a41ca848f023a11a429c84971362267c4ce831f171e06845ea44978dc61a34239847d1fd215940f98ab715d22b244288ae088d311a4014448f83b608f4014853508d33e8c1e381f3156e0b9c564423d8c0a04c417d8021038e490421c41d387c2076c0ce879507160f943cd827907d606b42fe848b24da047424741d18c0a117c13c827f03b60674225879b07c21e541f2838b047a042c08e81110a6a12840e881d5038e074c234848b091f151c31486eb21bd122e17a83e110a60e8a234cad30052076c56082fb05ce3e8a11ec44b07c206743ca838b004e2b4c01485fd158208f40d081d703862c5c5718e0b163508f60ed823c83a31e7c3c7879b0052076c8c081310bbe07446f0830f1c89117e245846908be141c14185290a4647d401389a3091e12564c9939b1341123e2fc89a4891711a401383ad07b22bf2234c45f0a0e1474290828323ea26aa22fc44508bb16e457e850d160d11161ec844a8813009c5de43ab812a0de21d4cb7d0a262dea1a3d39b10290d167928eef06223c72184c35505950abe0bf802a8053076c556802903b608ae0138aa2805300a40ed8aae8053076c0f98029133508a614387c683bf0ce449b802a835f4cdc0e0412d96324e7457140bd855e009c05e86d9112a06ac3ac845d0bce04b4298848b212622c444f81af0db619120d7c10b161a36142fe8abc825b02f436c88950356037409641918666064a05ec027017a064457181af0a46144c56d908115bd06be013819115c62ba41578ef915c9064605e810b0c8a03740c881af02b214c457887b5162d06be1dd8ad2832302f406e810b27ae07fc01382af017a19140c885e70ec2042c06e81590b5a0d141158c5d0c0e1b8c4da41918bce1d840858531035e03740ab82dd012a27e452b859f0f0104b60858158817b009c05e8a9d05ae2ba205ec2af091a009c0ff80bd025a2b8c0c886f115be144c0ef90010b3614c456d41918a5a043438780dd0321077e2f387610a26181c458889f07be1eca096c2af0ec21234013812d03fe08a40ef858d034206b45a48ba70bce0b5c4fe8a931512167c2898780845302f41d6822915a60e6406e81911fa108a63b083df0f6623ec45c83ad0bb6179c84981f10452123c1a38a06845300e41cc814107562b2a0efc9c70bce077c44d88b1212608a43d581d7139e03b408686f106120ea42348aef2002053c1c843a98a621e1422f90008453077c45881f10bce424c50385310e721bc42048a0a83bf1d8444f87b3123e0ecc0ef80ed021a140454940bd8bde02f45878ae3152e247c47b88a727162c5a05ec5ef0bc2171c22283a9091e28145708229017a2b92114c5e10b8e424c1148adb0a263aa456f448f87522e4c24781f121264b5c50385131d52282a247c8b1017a1b42222c5ef0bc2172c3b081a122b6075c1d980ed021a1ecc37888f511f6227445c909306122bbc58285310813144c800430996e62bb489883ab02de1c9455442af825a084e0138ae705ba29a20c8c6f1109e2d249c9844506d504b60c885f30ee6123418483d90812084c85282dd01ba181425184d90ba6176c247812d1f0a1c0437c8f8122323e1a096c12b019a1fe483680a5025a3fd416b82ae891f176c2e98ecf0e021be476591191da104b62ed85d302561814066803b0ff2200c3f68401025a403c37890410cee042c7b988c51dd910063218bde8613009c5718309004e2ba42f983d901ba102456f8ac90a26429420084d915b6123c21e8dc315c90c26246821383b60f6406e840b0f4617642f9878b0e6213647018812832306442f98027091a0f6406e82710f46102c4bb85d906c242bc1098e0310261cc41b941918be6123409584a307b2037420482710f461bc4205835f0ed20d843b58e03071a09bc40980210a8a1cc42a381ab1da23f447d48f19019a058401b83090321123601387d889172bdc36d8aec890f11a4583851115e111a6291851315d9117e2898b0488bb2c6c36d8b0681070ce40eb4007800e1c04041423d941e2c6c11e8ac088b319f4123445383e2281a225c027075903563028e7903fe00ac06a805509a51126015844786660c848b6443b9d823afc1888ed284ab3184521406184aa018200bc01700c110c65938060878b0f1403043c187820182216c8a300c110964a7806087470e8c03043898712018220ccc1300c10dae1b5806086cf0d9c03044179766018220acb5100c1102e932806088134f2c0304401903a01821ffcc3100c10ff693c806085eb0bd403042f385e601821f4cb2900c10016002806084b7096c03043e78d8601821f2c6c100c109fe13f806085070a0c030427384e6018213bc27700c1037e06f806084f309e4030427184e20182132c26500c1098e131806085130a2403043e18d8e0182142c28500c1034e069806081b3036403043db8a9e01821ecc6cb00c1037606e806087af010c0258e9b03663c221e9c3ed22cd0f462ef908b09410f3e8ce83ef0342317493681dd021a2e042a38b6287970ffc1b843c997b200aa094c12915a50f1e4ce82e7133d02e60e280b882e71abc1234017802e05ca1e2c0170849045600b81148787005c61043c1802e2da2089c01702250ee600b8b6a8757005c3a843a7802e1f0a1d2c0170c210e8e00b84a68047005c01143a1802e117a1c9c017256d))))) (q (q (q (ReplayFast.packedGroup 6 0x12a43808d4308fe35121c5c54319320e040998cff05fa34c4125905317950e0641a82dd13c90cc60fc85d70a8615fc2c1857506da12140a68cb31c86075c19840e980ae03a21b3c0d500a207fc2a18c4f06ce3f841b6853d135217542e281db0f52009c2eb853d0b06075c52381e902590db604582f286cf009c2eb853d0afe160c2ba8485061626a4127c14d1c86093a185c2df05c22f1a06ac051061603540bd430b8a7a0c2a10ac1db0429035606580d482f7032c67b40d599aa1524672405181aa0d9c1b68271005a3314028844d02f50dce013820886db0d9c023930d01aa009c1b3804703fe150c0b3836d012a0234015826304850db61b393fd0bae009c2bf85750906011c2c1896303ae053c9724367804e01447218378862f0b7416a8a8c86174e3c570417b815e009c01485410a860eb42a3877302f60c2c18b869b0d790c5e66a8cf706223372185cd491cba0c446f2417b9c6a34fc1888ddc81ab3fc4013804d0afe15d4a05857f0aea4ff42418151242e04dc9a9817b0baa17143d483670a7a03520bdc5d50b8a1ea42eb853d1c0235147288e2d02f60c5c18543678e02397206ac6091821015e1b380510ba6171402b84d906ce009c2c180d512e64c321b3c5d30b8a015c26c83d9004e0ccc3ed80cb19f5015e0ff853d0a860f0419186b30666015a191c02701ab175c2ea85d30b06171410489630a62273c0eb810501a9014602893f8862b0c8c30941cb867a0c541154113a4da044c147418b8a0e072c81a818a84fb160c2bf854304f90d5e0988590845708ac102c20507960d5c4cd81f315590d5e62e82d7150d0d465788b0f22c62c62084c20102110d063b383ce864f0a744414319804e040a184c04127110bf610082fc82e7080c0b9430183421542177c2bb08250bb63a384aa8527009c5ee427d80ee00aa084c10905f905ee2ea85d3052618647004143a06a09f40bd400990fa050c00442618176080c00f82eb11b1002e83690c105da0bbc005861704c10bf6058806f00550b9602e86d521b90a4e7258e490bbd0a0e2bd8d9084ff293c5238a4914822dcc2f18b991715050e43e814282e719ac0b942798c9e4d2a116c3090681089e11386fd0e06403a113cfff0df2400210cc2a1052a3b7204dc44d013506de0f98a6482d7155439b416988a218f4697413b86ae26ca08dc0270559030608d822d04320edc9cd8b4e815f06dc0138bbd018204ec057827904fe00a4013820f02d605a41138f2906323e220b4c2210a821c5405781db004e05a20b5c0c104421c5413f813b041e02bc13c81db004e354c77f822702d30d340b583ad02d20fd40eb879f07b217a2113c02906de0a542028a8c8443076c6518978841f4574388832719460762060c02712c6102409d80af04f209fc013822103ce06fc0dc802901820384113873b055a025410740c185060ab404a80c0841f271c10782e51e523c9c1498a8c85cb094c1228dad10c63dc2060c2ad068e1a4434980c085070d3c69a42278052076c0708d550f361cec17285a90e6d0886110813b038216ac2d48029004e0ab41a384451492290c5208a4722d2292a110c1db034a067c17d81b7881204ec13f80290442038209dc13b036e009c5de80af12c60a0c0ed82a905ae28145718ae915ca103c3a083ad15920f7c1ec8b650eca2b743828226855306341804283815e009c54b860d13f906de0578027036e294c16b8a5a836f009c09d8bbd037a06ec0db80af04fe076c4b5834f06aa0a0c15686051622456a141c27f004e2ef44b580af050600a40a9822121120aa433886ff070104ee0138bbd004e04ec3cd83ac84431e6c0ed8445253504ee01383ad05fa06f40dd81b7015e09fc14181db033a00a4013809f06a20aa41b383f5044207741de836d02763e7408683c686cf0f941f08367050e164433a83a286db1bc40d58f4f1f520c3c8094357a73627021a8c02903b604c46f88d7f061e39aa184c60126e90bf60ed82c5804e0dca154cdf31b020c3c736416b83b605ac17d40af888a02ba0f0c309059903c607882ac83a7009c4b141d183b60dc2090c74d06c902be057844a81c3038479981d31f5502be09081d108be09fc14181db033a00a4013879b07c21e5417e923b04420bd41d180af0dce14cc29a81e10756054a0f0c027005209fc0e8879b0f2a067417e8221058a078424540af804e00a413f81d102421e6c3ca819d05fa08841f082f5074608dc22f923b04f202bc165867d08820d42110c15f07ee3fb47a0830f1f3902be014827f08be04843cd87952476067417e81d104f20a0c01380af1266096a057c67104420b2c1fb835706a211fc23d896b015e45540168dab1cce33ec6bf82a9199d0d469a2853885fb0f845f88366844319ac33882c88243074413f81db033a009c098812105f60bf4010816b24721c5c3cf879507a20fdc1c5412183a2117c13c827f033a009c1d683e10f2a0f94110879f0f1e0d341a782c705920d3c1a6835103b604c46be836d0dd622fc00d802102d6048427c80af12fe053c45d43d18c060d9c37483d08717076c04f93ef00524a640af836f9fda3d0418c8f0e86db043c15641d183a2112a18fcf471e220c347d1423d9e8e400c18c8f1083a70c6478241d187c2076c0ce879507160f943cf878f0f36074422f8283004e074c11e810b06da) (ReplayFast.packedGroup 6 0x10343ec821504fe0be616e8a6503e6076c0f38341132909fe20687930abe2b945708ae303ea296c9b088df0e064ffa022c22506a21e54022828883eb09fc01440458f2605bc2af840d005201140fa827f8dee2b920fac045080a18243c9816f0abe1e54898881303ea0cc4657827e83eb1e4c0b7855f2262204c01483110f2a076c0ce812103ea49b47ea8e7b1fba0c0417c8ea083eb02f48988813032e0d347ba8c5d069a0d547cf86e11ead01160e681b1081a1e543c98f831d9a029409f82ff0ff21ffc8368821008a07d4806840520de3f921a8c79302de08942af840d0f2a00a419482ad068e28fc5258721080a3f94198c40d05310ca660d8a4686473bec7aa83111edd0c760818a4086171bec7f142f988ae152457742ed9e923bd41888f2e857b0e5c41c4299857a0bb49cd829885db2b9418e82bd8fb2076c3f742af80522a5c5608117161d09d60f88ad284bb097462e81f1174d09762a2825d08961dcc01483b50e8607c490993d506a109760f88ac0838b4b0c0b29015085e1f5a0b9d0cb038a05cc1af82ec849f0614157417f8a9226a205ccae915ca2b2405c8a3e824305fc20681db0fb2063409087e7049d0486090909482ff048420687d903b606340bf8371212a46720bfc40d055a0484206817f0fb2076c0c6819d212a0dc417c8bb904ba09d213fcb0f16022b8213ac347147d05fe0bf840d0242076c0ce862f1d561f543c4871906920dc20bfc40d0f260eb205bc0b702fe0a22136ca490a3a290a12ed39b1645093e3e692eb1c1d08ee9368962840700a41ca8ae515c62b2455b859d0e860b9c3ad885f0635048633f840d04060854112862103b61f643ed869104764e6c0908b17149607cc1a089ac824319fc11d939b034a00a49bb88d7113a093c52483ef04420cbc090424f8052076c22d816f1c6e182211dc02903b6296c5728ae30b2e44749bb85e302de237c45c86070a5238dc4d04225881a086e0ed8378840710340ed8379081a08540ed87d90fb601c4570820327360d04523421583b610341b84203961e40e457041f9817602c414441c586861f120bfc0bf209d05ee15c82bd0bf503c6013844b0f260cdc0ce90f506e20cec0dd817b06f605fc0c280f1055a0d1c1798a33046a25aa0bdc3370896009c87a8371037606f40bd879d0f1a06740b7821f03f241f402592c306fa059410182ad066e26ec85f81bb07fa1f7c0e284a10f31080e156834701ba29245238a41119a290a0fcc33b0f360a220bdc78d0f260f4c19d879d0f36067438d827704ca064c4dd817b03f2438432d8053086e10c41be82ac83f3001c131827703f212242bf8585087e080c62e81530a6220ec22a4203855a086c5b3837d0bb6109a0bdc32912d225ac0a9817a83f3001c0fc8c5d187a086a0fcc2ad02a6043c1a380ed04fd064e396872b0006091a01fc1530d1a00fc9cd819282f71a340bd41c988160f641b041c5937631220dbc1ff0406021208ac115234200aa0cccd09012d06562b989db0ccd04460e4811103ad00fe01f89e6832700fc4de4191807e26c209dc147027505ee01f89ca828f06dc52d41399f8622047db40e98d5e1a8c04240cb804e2682061c39b15910146032802a807f267c3b2803f135600a41ca8051132626741e3874523f644ac5c783cd131e23dc0e185b5004e21944d09027171215ac4cc819516b604743504051933e00fc0148395038a2e3c4ce403f933e00fc02889a9135a26ac2c98029134237dc0614051807e0144104803f033a0e3c1214051892a00fe11d89aa805b00fc0c881db066a0c84028853d236a07fc0658bc3098609cc06e802d01d238146f28e3d06fe267c0a3813919863f8469040e983b61c0c72287771bf9032e0c8833501d205ec02882150eee00fc190853d236a07fc2a080cb19aa33c466e84c104ea0dac016837f165a41dc41f825d19e619ac0fc8cec8323429401f40e9807e015429e8543032103561258a5280a3150c29e805103b600fc02a8193236a04dc2e985c5015e135c23985830aea0704074803e80a3014429e8541216d014629e803f236a066402a802727f60ccc19085d507b601445e18471044a19ac01f865f0d15014601f80d5005a11c429e92df00aa46d40ff85410a86171430a83c50dae421433880510256055c0f280cb1752335c10e8cf280a30854065905300a233720ccc03f0a7a46d42ea83db004e06620fcc0cb0e0a33a20ccc7db163a4e8472a40e98a7a0c8c8da40d584e609b430a405186fe314201fc0510666014419a803e80af0a5c355813300b62f44420403f83fe175c2a1858301aa009c01f838b06da093a01fc19901aa03a402881db189e39742ea85c50f5238d42088d4f007e013402b81f919960c840168e0d004e150c6f6837f02c20c2c69482fd1b4e092c41a82e1177d0c2e0fd80a90d56016c5b841f983320354074802d00a2076c706802703fe3f8469483211bda101c09a837f13b1066606a805103b6015c0ff85d50b8a06646fc8027189e1ea4717877706ce0cc4829838105be2f2a0ccc0d500a2076c2eb853d0b0607e40cc830b071605440a68e4303ae236a1c5c1ff0a8615fc2ba836d09090c2e29e89a90a7a009c18541f981aa03a4016804d00a2076c02b81ff0baa17140138c4f06ce1ea40fc85490eee0cc41c58fe119fe1aac42187ed0802)) (q (ReplayFast.packedGroup 6 0x1142a28559007e044c147810912d601f41ef8f41143e3f5a03ec027055a076c022807c807f009c15681db01e2011401f807d970e0dc201fc027026e0084022819107ea0d544b581468043009c01f8129018a00840a5807d22da07440ed819d008a0aa42fe830106f101f6014803f025205440628045026e008418f8963012a0d1c5248a410a3203745214021807e04a40a5807d03b61c441078ca306e20d3c01082c7008a076c0f383471ed2086451b412982520822028c04301620142094c03f00fa04dc02180c503b606740228371055a0df410782a9060e064409a80a480fb076c1bc803f008604a46448029008a031409b80e103b606740df8371069e0d341a9836f00fa02c47f080651b1a00ac85c8131a4da338203ec021033a011414782c7027601f415082451db104a601f8137018a0674022802902a2052c06e823d04360e2404a83470872290c5248519148101f60108045058e0a8476b403f818a00fc022802903b6009c03e80470926331498690a50c423b4c21d8379037e04a4110856104a60c0a094c03f018a011475f81db00fa42947648cc51da61524014843b092618846518027037e456c2b08328818b076c05cc1bb063502960228709005100fe01f80c500fb00840578288807f02e4095803f014a011c0ed82230c3a42948f380af27fa0114079807d200e3fd4382803b1ffe031c0a787fd0ff23bb4848906d052e38642658f730706352c1608fe7070a0d3c7d3407d815e011403e40b9807e029402381db044618ec85291e7015e4ff402280290172401c8088ff5027e00ec0b480c71ffe1ff43fc9067025211340f6841e8253152c0728f731dda093446240b9807e01140ed93fd008e02bc85291e7027e01f603e84af052101f60578045019a1ff440190670fda0a4402280290d361c04851900a807f076c05793fd004201147c087011f09008603e802104e209dc013804502e602e44b58129169600fa094c07d008a09c405c896b03b6009c1b8835502e600841888e31056e030205cc173064609c40228029037606140949369080a02e2094c21f062225a40c28323037206fc0ed802706e205cc03e827104ee04c41a78353174a0ab40948067012a08b40ac421f8646009c0b982ad012a1a420c2c323037206fc0dd81db004e0dc40b9802104e201140148ce307f20d641868d5505fe0aec2c8831108da09e20b9c323089602bc01381db033a01140d0817306e206ec0df80bf062206141f5834d0786090a0c2c1a10c0a07748ad926d00ca175c129801f012609e20b9c07d04e2009c02281db12d60dc41aa8323034202fc0ee8b4b062102e6010802704b20e5405c407d804e29940108259072a299c52d859d14d629643b283bb00fa1c14897402186460cc401081a1017f25a40ee82bb1159008605f80210c4205cc22583310ece180c1918271004e011401481db058622ec1b881bb0e9a0f4c88b835f194606143ce82ff05dd02fe2fb833080430cc402283430de60064155832308961d9c022802706620d0c30586af0452008405f88ad07e502fe0ed804505520b0a010c34103b6112c198804506861bcc1af87670c0602fc479821f004205cc1388029061606121a0c44b066201141a186f30ece180c13880af03b61e7482b80b68587009c0f3417382e6112c3b380450662009c0ed837107a60ab433582c30d2105ce022844b02e602bc1298323066225a45ad417386621abc2258767033a01143ce864f050e05ca198c1db008a112c3b3935b032d0c8e0ed831b804e0de2188c0af008a03ca186c04500520d3407042a18542073c2028b46861701140ed8dbf0b861f1a181c1db18224e6c27e422983b60674022818d04510bfe02280291be235fc1868d5285f30c5c52d42ed81862b9a14cc6250c661b340db42919fea1c047f9425d89320342129c5cb0f4108966268ff6842b1abc84d42078e061c047dd42039f861bec7e541f580de4cb20f6c7211359063e0c787010df23f7a0c7c30b1fb906160c28345049a0bb20c2c253048a0c8a094c35706c904862bf854108b10116225840d008a04a4270407d9aea036c47a85b50d7d011609080450f1208540d683ef233a25a40ee4045881a04a4270840d02520894022807d0fb2103457289a115c601c457081f50a52228445a88a7060501f6094840d008a268457182250f26067455b818f15ca1d0c294807d0abe06145e0824280fb2b8c57081f500f9063e55b8ac915c600a41ca8ae90dc62e3c8958745038616d42de88f922b62d6c44b83f501da047456f851509ce159c9404045833a011406c8331052104a60ed8129081a0de2094c12105fe0852022c045024310343ec40458406103410a82f90f2a0a240228203024207c412e4121a736081c206819d00520e545698b17149204840948ac106360ed43a1885710b2218446b8e9708c2283c4738b0f05320d2a090cb170f2a1e4c090802903b60bfc0f685450e42063c78b41ed941e4e6c52483ef035a2c5c3cb879303b62c3c63988e503d90bfe20682f8840701143ca8289044a103410387d9081a2b2457187970f2600a41ca8ae50b3a0bfc6458071156e080c173868106362b6c42e842311724abc56e42ff95ca2b8c2a68028808b0114112425d85ba27e20f6c27f27361e4c0f88a4903da09744d5427f90522b4a022c04502de) (q (ReplayFast.packedGroup 6 0x2642d586d91c0a381c32989cd08da11e4910817d0b22206c1c380251c7e46c438a8246803f01740108001008e4b9403280990b5638147038167003e067c0408f63049a3f0c1df887a81030ad4433405d80423cec02e80810142094474d8065046600847028e0716ee3f0c1248034814300841198085036e020402e80011c0a381c06a80a11ec601bc0fa80a700a20f0417e8e9b009e012c1eb81451f6e263c0d081c1134a25cc2d4841a814f07d493680eb014e45b42628e288143008406a823300ba028474d80bb1a8d0286010823301023cec86e901b014102ee01080d500ba06dc11980bb1f5e07e404280810002381470380a7098a496a05dc0210766101405d8e9b00a249b46a340d5804208cc04281b70102017479d86d9056a0ae47b18faf080a02ec74d805124da0354418882503ee3edc62c820281ab101401382d30fca2caa05dc1450439029e05d81d501dd0206010805e80bb008402f80211dca017474d8f3b014a0214010813304a2016c15286d90142208c41290a7108e02041718f6304060084202807f1f5d028601086e503ee3f0c62c8fb680bb008402e805f8dfa3ef202ec021014a021405a8ee51e76000402e8f6300be09140408831104a07dc5aa8fb680bb008405286d90142080a01ac0fd1ec500ce226838c800300840008203004200047e580351ec600cc0708e9a8067008402e8ee5006600047e582a501a900d6010803300ba3b940008fcb054a19c46a5820b1d363cec1288a52806700840008fcb036e017477280351e76021411986fd04063ef40a880271d3609440198f6305663ebc20281cf165631748e9828e8067008401a8f3b046600047e586fd1f7a054474d803304a2080c09580d705c900d602e8001006a029c16540e180421bf49998fbc814f00840008fcb0dfa080c7de8273266601740a94035804200041058202800300840008f63014e082c0108fc30042029c0008f6301c2059c08b8021014e00047b180e102ce013402e8ee5036e3a6c12b803505823ebc1478405039e009c59540358042029c0008f6301c23dec74d805d02b600d40b3804d036e3b943788fcf004e1efc7d7828f054100d6010825700ba3b9402d80a9052e04ac26e852f0a5a03e483888091f6e1fd401a826a81c319dc15b90490562352c9aa40a7804200047b1826901090006010805d1dca00040538f3b010a08cc06e80e1109200cc0208e9b258e3eda070c021080a3f3c7d782bb0429029e053800180420174772829d00be3f0c2658837101604ac0708f7b015203e426e824d0cc60a9c0b38085009a429c42287f7106241ec0aa8faf0206054474d8fcf0f7e0374171825f03c61a5400086eb0c3a0422081c021022503860108fc301c23a6c081811782a2044e3828fbc8207008402e8ee5099620dc405829d00be04ac76180a3064e03d426e81cf1f5e0aec37887bf1f9d0386010807900ba3b942658831104a054c07084051f5e0aec15886e51e750386010805d1dca132c8538845049a0a7498b405d804204ac081814f029a3a6c0b380e1022627841ea832b09e641243308fc31f5e3d8c12b840500ba0a6c11841138042040c0a78e9b029a3b0c017823302563f2c101865304163d8c08981b3266e3c22089c24b00ba0a7c1d841038042040c7de86fd0e0a3f2c7e1866b024e00840818fbd0e0a3f0c23c815d01ba00840818fbd01c2009c3828fc308f2057437e8fcb0fb21ee43ed80210e0a3f0c328804f25721ea4010814b1d36013c01381b71c0a43849398f090b4e21cc0d987d90226074c710896f032d040e0108fbd0e0a3f0c37e8fcb01c2009c70287d90fb641bc3dc8faf080a2b940818117021a042c3e54117875209b41c3842e8227041407f833907220f8a084c021089a115c21a8fb681e3008412582571ec62d2c7e140e180423f3a062c0270fb502de2c08120815f27cc0a082ec814b008411940458042021201fc5a9251a0cb2010c03f004e00840228c5d00fb0be418b807785ae294a02bc0a900ad011601381d0807f009c13d4029804e447a010c021004e0ab40228191170e0742010c13f0052008402281451ce500a6013813706e600840228029055a068401f81c100fa083c8b680af016e037c03b81d505fa4da45d582830dc501de013803f055a04dc010837300fa083c8b6819d016e0f0406f8029034207042d48e21051e029403b83b3026a0d544d08191135a267c4d4899d1782045c4cc40b7815e009c09b803f008a0ab4010837300fa083c38d81a1038216ac2d491c1089602dc1d981d5014a04d44d08191134a26b44cf89a913462e1c6ea8d9d055d02de022802926d210145708add15b6367457140af804e04dc01f82ad00420dcc03e80af1c861814225878d0f3a02dc0ed81a1038216a485f8b5b0aee0314250811d04850316013813706e60ab45ad803f008a00a4010807d041e45b4225878d1c86181406f84b705fa0c7c4b58149132901f6013813706e600fc15681a1015e112c022802903b6094c07081d90b86328c42d8717082900fe01382ad015e112c09b83730042011401481db007e094c5ad8e29082a06343b481910c260514369403f804e02bc83e82ad0c0a112c3c681370f3a02dc0ed80f1007e4b0c0e28438807f009c09b8021055a03c4057907d0c0a112c3c6879d016e4054251804b033a) (ReplayFast.packedGroup 6 0x7be04a8077091907b60f6801e83cf313c00f81e725560f6406241ed85be032a0f3c1e701c9078e62781e3003e079e3f0802483c7313c072801e83b710e41e441d5814a4bf402341d1887e02f20e7c683003d032e06380ca839b0f64006403782420522013c027006d00be013802e806b009c01a41cb804e08ea0e4c02704a9030e01380c282f7009c0bd412d804e04b2060c027018107160138cda82bf009c0af41b7804e4cba0dac027196906ce01386e28353009c629419b804e17ea0ccc0270c8106560138f9a8327009c3564191804e2ada0c6c02707e906260138b7c830b009c1fb417f804e4cdc0098223064206a471f837682eb22ec00f417382261334043402d8a7a00b44094169804e24a20b3c027147d05560138ae8815f44fc0a44071812a02f200bc027015d000e013807100061f6400b414f8a1e13aa0a4c027018e2b920a3c02715c5050e343801e828343dc80c4077818e050401380c715ca050c55b8743017a168434087af027e10f400f91290b462374502888d1d0e01dc4d04143804e031c03e8a5b004e317416f89a0828304dc16a801e827f009c56f413d804e281209dc027159104e632c86cc8263009c3b98523025901f6013807c817b02f44d1813103e62bc205ecaf3004e0c7409880bd15ee2bc409c8a8f1d0e114a09cc2d7026102f60988af315e207cc4d1802715e207ac09c87ad148206844e787d9159602f457a8399026502f6302859d0f5a35d447d88b9255e2bac2f980bd006203e407d85d5215e03ba09cc45315e1031e16e801e80f70b4400f40778d0a149c03d401f827201dc013801f14ae04e453281e703e631744ca401f827229940f780270272299452c813b14d644ac0f58a3311ee229c47a886d0e8a0eec3b2891503e6265485785cb0386177453382bd0b3a44fc102871b06ea007c3ec80c6827704e453281ef14ca04e409d8a5303d628cc743813c82770b5c09cc02714b504de0138a8c8267009c4574131804e2b6a056c0270159039e01380e6825f009c56e4129921e147448641278a3a148c5754123804e0dda090c0270ad1047e33986ea80430084103411780420a62089c021036d042601093b8820700840e440fd8042072a074c02101d103ee010818881f3008420540f780420ffa056c0210159021e010808680c3008403040178042005a07ac021085903c601084248073008401c40e5804203ea071c02122650386010829281ab008490140cf8042059a066c0211e0d03260108f38818f00843d240bb80421ea2058c0210f4502a601087a6814f00847df40a380423f12050c0211ac102760108f8c81330084656408580423eea040c0211d3101fe0108fc680df00847af405f80423cda02ec0211dc5016e0108f7880b300847e4404780420a1201acb97006900ee0cf802a806f42840c98370806b0a1c2fd403187b20112017c28d04ce1f52012c021019d007e5318a6714b22544534400d804e1f4a000c02700423f3c0068fcb000210148378fae8003007c00089a0803f00840178021001a3f2c018800109e6497429b84a3089a00d479d80850466007c1ea8123098606d40124035804200c40068fcb006a048c74d8273041900d60108031000200347e58fcf24ba059c2618e751ec602c41958faf1ef60a5427984a3036e00d409c8e9b0262014201ac021006200347e580f7028a3a6a018c021019100be09a8ee4804b2cf47db401f804219dc73a89e1023d0036010805f0042007c74d800d000205144ca401f80420094032801f02ce1b645bb8202804b008400f81671c0a381c01a80211dca3dec34e800d0cca2d5a00fc021001a01741398ec3004a3d8c332802f1dca4ecc09780a310621fec00f402f8042011c9ee8fcd00020394972847d08e606ec7db8f090ac204fc0bf40258042017436c8001089e080a00fc02100ba031c066803b09464bb47db400d8042007c772805d000200340128e9b00b604cc12b89011f8609cc20b8653266e3dec1908f0903f602a48648f8f006201ba012c02100ba0034026801f1dca07fc36c8001004a08fc04e8f63049a3f0c139847f03323ef40a189d4804b01740068001083a00840df800100ba00340268c89003e1b647028e071ef600947e1824d1ec601a443381e126a1009601081bb1e1206fc000805d001a013464493dd1f9a007c7728e051c0e194c1df90c916164d2c41e8fb7089a0a02006c02100ba009474d8047003e3b947618001005e124c99b830506423c247c7816103fa00dc0978901014612e43fe880f001a05d402c81b1012d00be010805d0db2194c10140258042007c7728ec3025e059c152805d00b6095c125802f1f863d8c329867100fe4cdc0108f09003e3b9476180a300ba07fc36c8001004e26641328247004a0c841a7819a804b00847d7800112023e3c0fe81611152201c07a81cd032a21d4755401f8042017400f8e9b004a03c40b3406f85ee20f2012c021009a02c40008e051c0e095c1258fc31ec6194c4e6806f1a220bf4338933706ba0d6c0d4868f2446411c1c380e2803f008402e81ff000201940238099003e02c402880811f8611fc010805d003e02c40ff805101023f0c139802481030084000804725ca067c03280990b563814703824d1ec60bc49a8926d095a10fc670402580420174000804725ca07fc028819f00ca)))) (q (q (ReplayFast.packedGroup 6 0x2865698829015e2b4c0f58a3d034203ec566818d023222d445380a1003d063600d8071038103ee56981eb147a068419f81e5031a123407d40af95a603845688593067e05bc0f88a0303c207ac51e81ed0e36321c44e88d7015d07b61ec806b01c606320f0c0e115a22b4c2f18ad30292007c10b8aaa81c30cfc56981ed03e2280c06cd0a1032d027e2f881a120fe42842d4853d0abe322c04f80e10ece01ac755806100c6078406c40e181c206320f6cad30426179c0f38017124a07c40f58a03147a06842d4818703820524047808900e2007c0108687021a270c2878ace83cf0ebc13f81a115a607cc01c848d03cb07943b6418d8342456c0eb810b031907961f8810b03b9047608e915683c704a40c4855c83c3046c037412b83a213fa055c12b0155057609583fa812f04ac04b40cb82ba032a0acc1590195056e0ad80ca830b061406541818302032a048c0910195022e04580ca80e301c406540dd81ba032a0efc52d019505460a880ca821f043c065410b8216032a0a5c14b0195041608280ca820f041c065410d821a032a07fc0ff0195034e06980ca81130224065408f811e032a080c1010195036e02780da81870e74061416b866e05aa0eac3d90c3506f622684368367113421940bd890a02f20d3c42b0179066e23880bc831711cc05e4189884602f20c2c5310179060629780bc82fb11d405e4091812202f20b8c46b0179059623380bc82c7119405e415f88c602f20abc4290179054e24080bc829b11e405e414588de02f209ac4770179022e04580bc811b023405e4093812602f2094c5a70179049e22180bc8237110405e4115833a091a07ac74904c103a61b283690a8d01ae2f983d900d50366146825b017502560ab80ca80df180c3a58590803b012400e806f0cbe46d495c90a102e101be00e804900de196c8b990ab033a02541f2802680df007403784210376157a037c01d009201bc04ac09501e901be00e89b9230d007618d801d01d2012403780f4803b03a4963804907c2108464192b908e6119c18d81230992169c002853d095a007c00e808b022a0a2c06c897e822b007c497897f0a3a24ea00ecbf3012e007417a40e98092197c95c91b500d2124a06cc0d919561172014c0290635036e26190aa81b302f4093851b15f902868dc8148813325540a44077836601d606d814880270994009404b8336123411740238256046a00dc5ab0179004e02380450c3e189c319862f01d2008c025801306d6096c00d8bb500ee0544062807480ef03a400d82cb0c4e02641c1802302b6006e30f86270c66004c023802302160114094862f04b60dac025801b00eb329c8e081d2803718cc31780450c4e096c06240138046006c00980e90c66011c17981071a12056a00dc02301d2011c02284c70026012c04c86a70c660bcc06c80d3022a14cc35981228027011402386270c6618bc12d8023013203a403b84cf002606140af82cd029a043c03a40138026006c0d3814480ef150c04c80450d4a1a9c03b81850c0a497a03bc045008e189c319862f04b6008c04c80e9059a0534087810b02be04d403ac00d08ba3f6a025c6330c5e0114313804700ea096c03b80230036012c0b1809901d2003405081458216076a050c18502be0b241668feb1a22224203bc045008e01d40b286a50a861a9c30185df0c4e18cc31784bd04b617d40c08077026501d6023802301ba189c31980e9008a0264023804b0046079416586a705e6034c6848075022a007c87380a100ee048c0de818702b62f0c2448532826b03740234023808a0f9c02280470c6618bc3138023018a011406586a701d2051454a818b02690516023809902a6011431980e90c3e04a415f8393019606cc0a28ea282a7011402380e9059604a44b5801e826b04d4775409981d2011c022809903c204a61f392aa8143189c87380e4813318bc313861f0c660ee4022814904b6003400f90e70d06020675982511e9501de31786330c4e096c00b406f814a037406c8045016a044c0a892ab00de02040e9833903b6022c03b848d044d020603780a5008a02d406c811303a60ce405f406f80de011405280b501ba4aac0a88113071205240be8543003e03640448021033e0254002888f067a06fc1b4827926a225fc18c826c80df029406e92ab02a2044c1c48149003e03640448021012a1bd43488319000e09b468f897e806b24cc2468cbb006901ae3b380ba80d30cd44c2405f814a19540ea405d814a4cc4023405782a6015a02dc563056a015e34680ca804b0a1c00640218342076a000c1ed003e017c000802502920c64341806901020394010814d00ba09cc02b805a80d305440104025804a007c0a48319009b0b740b34025a6921a44012804302960254045806b03b500969a48025009a273443d820b01a619bc22381de804b007c02f80690afa123409980250ce20cbc81f93b501c6075a034c069034201ae0d6812280d3007c035893300be01140128b4b00d207741b187bd257501ae0508251013101a63028b2f035a31745c1405f83c606241b980dd189e007c0a8818903ce0b740e9806b087205a402f82f3048a01a4037406b83a601ac49d816903e204a2035c43901a6054402182f30672022c03581d722de121a0c4c1ed02a202540f7801f017a1a143488149010a0c6416e85230311) (ReplayFast.packedGroup 6 0x3f42ab8123221e065a017c16302fa00b400988c112d6439c0898045048e00bc131803b0b22009438692b9017500ee460858f05d6048c057803a806b00540008053009e42ac29e92c7003e00b43168671118225ac246866d006a03143dd935d00d64ae401f8122809f035c00080530d16058c0a6817d02e600b40d28015003e0004029867112d6123401a80c50f7601ac2f9806e802b007c0008053005a0054027804900b601ac01a896a80df0fb413182b904fa01bc196812280ff00341174073839a08ba035c001005a029402381770572002202dc04f0092011c15a800980120252029c6570ca2001a014c0b31a310006000801e802f01145e18046801f0c940cb400185be003c000818b033600b40ba400f8002003c0d381570a7a00a400f8181030a066c0af818b028a00b400b8013143a014c2568e9f25721b340684017802e18143019311035603040db8e2480a714f450e84ad0246061c0cb400f805200040c2819b001e014c6ff80be80a700a40008185001e014c9178dff0212187407185890402007c00081810336057c0c58145005a287407280a5008a30bc0699049010608942c881930292033c0c7400f805200040c2818b005a01f40198c2f01b6022c30e800f048100ce02d8046801f0804007807327b60634019806a805300040c2818b005a196c014807f2155022e1ad8355031a07740e9402980020614870801f0336057c0c58145005a14f4014808b25ee03142c48125031a12b4091408b8426007c062898d0d760b74097407f8022013c02380a500b64cea019c04501d6044200bc4ad264500060a48001005a1a0400b808b0066057403181b3188a196c03f822b067a02940a88175069e034605f855f0245033e09080d080531cc40144017802e00b4067804f008d033e045804480d70cf416240178092013c00b802d01e2029402b815d1a1a043c99d40178022005a000c06b0002014c00bc08b005a005c06980a4802f022c00b406b80a612fc2ab81b2806700b4078400180a6022c0008017805a03c4035400180a6022c019802d019e130c6178c5902a206cc0318113008a05d430f826f056e0acc079828f002e08d400080d903a5005e015824f0395000600081d3221e005a067c0530116028e01680a48117195c0f340858352059a036c1370dba0552035c0a5008a013c0f2405d810a1c1437e80a2805b00b485240558e020162016c02d00da07fc035865f00aa018c8da818700fa068402e818c80db01f403591b5005a061c32f805500c607fc0a481c50242059c0f98071031a394c07081a3026101a6046810b01a610e40ad808b005500b6073806b236a197c02a80630252001401680690246172c0bf81ff03a606b40ec80fb03ae0d64036802a817f031407c813280d7047c06e806b00aa07fc0e980ff0b1e03bc082815900ae0a3c2609333019e064c05f80f281df07fc02a811f0b1e03ec2bd80dd000a197c01681db020e00ac08581c701de1304616810281df033c05f80ef097e17bc06592df000d03fe03581d3023e037402a802d03fe03fc2be812701f7006407d4127805a0154035811f01ba03fc2be81d303fe049c082815900ae020c26083dd266617740678873017e0314079412780aa01ac0e981ff089103fe0e9800503fe049c0b780ff089105be0ac805703c20612093c067020a015a088c1d303960444147411f80d6039a081c1ff07ce0f6414380c5023e08ba035c06b0206007c16f807080d70cd4081807b03fe049c0d181a1033e0f04035803902de084c096839902ce07a40c280ca80d701ac06241278cbe015405881ae8207197c02a80b1020504660f481668207040c0de4111820a0e9a081d3dd266e3a92080c0dd02b103e600f821302921a0c5e940d18806059a053c0c5045d021604286fb014d024e17082d9026d00c601883d90232040406e8093198a0292049c127006300c404980f904e6429408185f307b2479c12e839f0cba0674246805701a24be207cc3d901be037405240df85be007a068c265050e05ea058c01b0b5206f2018c5f307b200c406f810101a203e405885070446429436280dd0456007c16d814715c231b40a440f981f216a408840f987b203e47f484c3019d03e61ec85f3083203e2088c0e707b2037406740b1806217cc05881290312078c19d8fe8816302c403580df87b203e406f80ce81f3479c01840b180620f6407c921f0161024e1ec80b100d701ac246407f819a01fc78983131e910236085815880bb0684088801b00ba4fa40e081831a3219a402b405d83420444049808d1a320e940ed802b088e01720f5c07103d504062e385d9017502be0d180ae81c3394c0708057020200aa0f5c185024d079e2608062834b0114266804682a701c404581530c5a48840d2812283cb02d468c41e180ce026a0d2c043034a0bac04b80d283ab0e6403d413b821617f203dcad3027601ea0b7c3d9016104ee0f9813a8143019c2c880ab02c901ee0508a8b00f604ea074c74d034a08441f7832f038e0d9407481dd021a35e2098c0d30055049e06e80ca8143049c51e810b027617f40508ab4824f2b4c0f5813a823303740ea4107821a076a07dc0ff03b503860838056815f049c2c840a195a607cc13a8a030142084c56980e115a2079c0a481eb0e861c7451e923d26f206840b781310319)) (q (ReplayFast.packedGroup 6 0x163e0801c800700cc04380050426002c01b800301b201a4003810d00ca000c0378031126a0034450400780d2000c037800b006e00c45ad85db000e24d4007800d916a229c0a485930051001e034800300de002c01b81a100f62d6c0e1843903ba015c0028213214208ac17d839705ce2e3c01c809f00e21efc64d400380d2002c01b803100ae0014109813b00f601ac1db800d00e2478447d88b9000e2d6c2ed85dd001e0184001400f806224d402c88a12126141c03f400780ae001c0d080ed020a043401a802716e6093c49a400d827603a2005c1f10061001e00881a101f500163b98001800e19fc0008213000a052406280130066051c35d85ed0a3a22ac4e1901112ba22dc0c8871f0e82232411581550f6e0da436c8c6b03a5001e0008005017d00060638007042606d4005800100c61a9c0168659009e001c1098005001a0ccc00a400d807e15842bc857b02520524062804700fa01e40a1900900da043c282400b8002196401f804f014d0006006800b009e0002006c07b0032013c003804d0426003406680c3062a005c064400d803e013c0068213000e013c00c80210ef20e6409680330a3a003c45a888b0056008c0628ff28057006402780c51e95008e019851d003e094418480411056412c0a4871d12ba107c2b7869e804319243238f4280331bec00540018db200040534015802a08aa00bc30f0139002e005801384260754099400b8d6e084c019800b0a3a051a005c0330bda052400788b71192073c3834007800e235c005400f804a051a005c01f26c20522003c84d0d6e084c3bf800f00f50016003864f01ae452c345801f01be14f48e38671000a0cd402f8153018a25aa003c007018a002a003c149003e1a0c0038197066a0314040400b803e0524341821300160da4025822b00aa401a005c01f0636048c1828337066a0c94005400f8ec60e6401986bb0ef9001e6628017000e003c00c801f01be008418280130246002e19f800a8043003c0cb822b0e9a02b200cc3370171003e1a9800e802f33140df816b0636048c1828325067e0062003c0070c0a001418d8023002d001e003801702460cfc18d8325066e0c146628019803e002e0a48683018a003478a8f4b1f4a00f40b08019200e1954024803b0a8a1aa40bc8f81101a0dfc005401984261aec0294017803e004e662805f0112023c0a5805b0042004a003c08b00863314003804b00e5001e02d8019037206ec0458043198a0c9404180670b2202ac003817102da01440158021016a011432a803f002e0172041c53d009201ce04180448033022c0218097003201ca045ccc500bd015602a839d0d7600ca043c2e10065020e05a807280ff04ac0324029a7d6007a003c007005101f6003815c80f3001c6864073800e3462038c007160501be0038aba80bf001c02f406b800e2a42034c00703910196003845c80c7001c09c405b800e045a02cc0070ac9015e003892e80a7001c0cc404f800e138a026c0072471012e003929a8093001c9384047800e329a01fc00725c500ee00386cc806f001c5044035800e2be2019c007025d00c60038afc805f1d9403d401d803a0642013c18d18ae0522012c6070b3a052200ed12b00f5001e06f8006802f01ec109812d0732046200ac71f0291001e003801500620f6406e800101ee0cd40524015800e061400f868500fa084c0ef850701ba031c00a807900ae042c0094015827e051c0a092d880270524090804c800f001c03e400d829203143418058801300dc0b340078202043c07680090292001c00683d9018a084c9fa81c50242074c2f38a45029e07aa004c0dd0119001e006864d01ba439c06b90950cde001c00980cb03a602440044013803601c405e400d81ba028c26a4007800200b400f800d000e012402d88ba8013042c6008068800f00040068007003e00b40098009002a19ec00b89890065005e016801f001a00240098015046e007411c800100a6005c09a80b1013500760028196802f00040068053003e0024314802d0026005411b80170cf208e433d862d0b220094023801d0056034c0dc8096804b0fa400ec19f0245005e01685430a7a0fa400b40158c5a0004029802d174a22ec4ad80b7003a19f400a81e102350076003801d0c5a014c012401d87b20072012c025045d00560dc895b0002001c029802d0cfa028408d8063034a13341ec8159018a0e8403f40098002003400f8053005a004c0048ba5117600540138123016206e4017819d016d00be2c880a102ca348c031810f0e1d009e016800d003e002445d800100a6004c08a8541005e011c01382cf00ca03d2013c02d001a007c45d8ba50002001c02983ed00e642ac0318026805f00b4006801f11762e94000800700a613345e1817700c60b24013c12902ca165200ac053002a0d643a482a3048d00560298197024606ec4258247010e30040b992aa80130004006800700a600b40098201048e00542c58749276a0e0c4c48008802b00b4000800d002a014c0098201048e15040038053009608bc15980c5091a005c023872b25721cf45a9855305d100562c3800500960d540cb400d803e0004029802d0026005402792c72156018c29e817d02c600d40178201048e00ec2c482010a7a20cc8128603000a08ac18d8197069e1c6406a8027001900ee1a487150e1a) (q (ReplayFast.packedGroup 3 0x4fa005c003028e14742f281910292167445588b5114e00a2003c7af01260432002c003028e14742f2889311620092000c0030f5a01ec0a385e50a3a000404280748003000c03d81470a3a17943d68077000a04f40d0807b028e001c09f800b03a2006c300800102d24dbc0068137023a172c2eb85dd178a164412d819501510036001807b028e14742f280988017000c03d8147000e04fc2f290931162227c8f0912b026e0644005800300f6051c2f290931162227c889814880171f040b34007800617942488d14800b00140d881d2800b000c0a3851d0b3e4acc458889f000e04dc01780050b9a04fa003d1e100f5) (ReplayFast.packedGroup 1 0x3e0b740048003028e002c000815507de31ac0d681dd000a1b640769259000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35179 : (runProg 6 (evenMask 217) (s35179,get4 s35179 0) p35179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h56 h64 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s35179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7841 u64 64),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4909 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1627 24),(R (R Z5539 u93 93) u124 124),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6582,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z164,Z3633,Z164,Z164⟩,⟨Z1140,(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),Z1140,Z1140⟩,⟨Z1883,(R Z5840 u124 124),Z1883,Z1883⟩,⟨(R u56 Z2645 56),Z6788,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z329,(R (R Z3979 u14 14) u78 78),Z329,Z329⟩,⟨(R Z1305 u93 93),(R (R Z5170 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7239,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z495,Z4648,Z495,Z495⟩,⟨Z1474,(R Z5282 u124 124),Z1474,Z1474⟩,⟨(R u107 Z2233 107),(R Z6348 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3181 u64 64),(R Z7626 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z5012,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,Z5615,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6616,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨(R u24 Z1156 24),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1939,Z5974,Z1939,Z1939⟩,⟨(R u49 Z2700 49),Z6859,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,(R (R Z4142 u14 14) u78 78),Z348,Z348⟩,⟨(R u92 Z1335 92),(R (R Z5192 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u56 Z2065 56),Z6154,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2962,Z7405,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4758 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z5327 u84 84),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u43 Z2250 43),Z6388,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3205,Z7719,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R (R Z5064 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5682 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z6662,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1192,Z1192⟩,⟨Z1981,Z6012,Z1981,Z1981⟩,⟨Z2769,(R Z6991 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1371,(R Z5216 u22 22),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6208,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7467 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4789 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1579,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3250,(R Z7786 u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨Z2575,(R Z6698 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5151 u14 14) u78 78),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2006,Z6068,Z2006,Z2006⟩,⟨Z2807,Z7137,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z414 1),(R Z4368 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z5250,Z1403,Z1403⟩,⟨Z2205,Z6314,Z2205,Z2205⟩,⟨(R u45 Z3108 45),Z7534,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4863 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,(R Z5431 u22 22),Z1604,Z1604⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨Z3319,(R Z7811 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R Z7847 u64 64),(R u1 Z9 1)⟩,⟨Z898,(R (R Z4913 u14 14) u78 78),Z898,Z898⟩,⟨(R u92 Z1652 92),Z5550,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2490 49),Z6590,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z172,Z3652,Z172,Z172⟩,⟨(R Z1144 u88 88),(R (R Z5103 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1887,(R Z5855 u112 112),Z1887,Z1887⟩,⟨(R (R Z2675 u120 120) u124 124),Z6801,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R Z4050 u14 14) u78 78),Z333,Z333⟩,⟨Z1313,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1313,Z1313⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨Z2893,Z7261,Z2893,Z2893⟩⟩,⟨⟨Z505,(R (R Z4700 u112 112) u124 124),Z505,Z505⟩,⟨Z1481,Z5290,Z1481,Z1481⟩,⟨(R u107 Z2237 107),Z6360,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3188,(R Z7632 u64 64),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨Z1771,(R Z5638 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6624,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R (R Z5120 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z352,(R (R Z4150 u14 14) u78 78),Z352,Z352⟩,⟨Z1342,(R (R Z5197 u84 84) u93 93),Z1342,Z1342⟩,⟨(R u56 Z2069 56),Z6162,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2971,(R Z7422 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4762 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1563,(R Z5338 u84 84),Z1563,Z1563⟩,⟨(R u107 Z2272 107),Z6396,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3209,(R Z7731 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R (R Z5068 u14 14) u78 78) u112 112),Z993,Z993⟩,⟨(R u107 Z1830 107),(R (R Z5699 u112 112) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),Z6674,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3829,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1196 u88 88),(R (R (R Z5138 u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1986,Z6020,Z1986,Z1986⟩,⟨Z2779,(R Z7021 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R Z4186 u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R Z1383 u28 28),(R Z5230 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,Z6218,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7481,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4797 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1583,(R (R Z5377 u84 84) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R Z7790 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u93 93),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3874,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1260,(R (R Z5156 u14 14) u78 78),Z1260,Z1260⟩,⟨Z2020,Z6078,Z2020,Z2020⟩,⟨Z2833,(R Z7144 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1442 92),Z5256,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2213 43),Z6322,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),(R Z7545 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z786 16),Z4868,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1608,(R (R Z5456 u22 22) u93 93),Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z6522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,Z7815,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7851 u64 64),(R u65 Z20 65)⟩,⟨(R Z906 u22 22),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5584 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6597 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3672,Z180,Z180⟩,⟨Z1148,(R (R Z5107 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u45 Z1892 45),Z5954,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z340,(R (R Z4122 u14 14) u78 78),Z340,Z340⟩,⟨Z1317,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨(R u56 Z2055 56),Z6136,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),(R Z7282 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,(R Z4735 u84 84),Z509,Z509⟩,⟨Z1490,(R Z5300 u124 124),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6372,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3195,Z7702,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,(R (R Z5048 u112 112) u124 124),Z959,Z959⟩,⟨Z1778,(R Z5646 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5125 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1965,Z5998,Z1965,Z1965⟩,⟨(R u113 Z2725 113),Z6876,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,(R (R Z4160 u14 14) u78 78),Z357,Z357⟩,⟨(R u92 Z1346 92),(R Z5201 u84 84),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2088,Z6178,Z2088,Z2088⟩,⟨Z2991,Z7442,Z2991,Z2991⟩⟩,⟨⟨Z565,(R (R Z4767 u14 14) u78 78),Z565,Z565⟩,⟨(R Z1571 u78 78),(R Z5343 u84 84),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2299 45),Z6414,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),Z7773,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1849,(R Z5715 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3848,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u24 Z1206 24),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1990,(R Z6028 u64 64),Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R Z7035 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z392,(R Z4280 u84 84),Z392,Z392⟩,⟨(R u92 Z1389 92),Z5239,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2195,Z6228,Z2195,Z2195⟩,⟨(R Z3047 u124 124),(R Z7488 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z750,(R Z4806 u22 22),Z750,Z750⟩,⟨Z1587,(R Z5391 u84 84),Z1587,Z1587⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7795 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1126,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨Z1875,Z5777,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨Z1278,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1278,Z1278⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R Z2837 u120 120),Z7191,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z474,(R Z4604 u112 112),Z474,Z474⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5261 u93 93),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u43 Z2224 43),Z6332,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3153 u93 93),(R Z7560 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4878 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1618,(R Z5482 u22 22),Z1618,Z1618⟩,⟨(R u109 Z2361 109),(R Z6530 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,(R Z7822 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4947 u84 84) u112 112),Z927,Z927⟩,⟨Z1731,(R (R Z5603 u93 93) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2500 49),Z6604,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3686,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1152 24),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1924 109),Z5962,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2686 49),Z6851,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z344,(R (R (R Z4130 u14 14) u22 22) u78 78),Z344,Z344⟩,⟨Z1327,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1327,Z1327⟩,⟨Z2060,Z6144,Z2060,Z2060⟩,⟨Z2942,(R Z7291 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4754 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1523,(R Z5306 u112 112),Z1523,Z1523⟩,⟨(R u43 Z2246 43),Z6380,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3201,Z7708,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R (R Z5060 u14 14) u78 78),Z981,Z981⟩,⟨Z1782,(R Z5661 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z6652 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1188,(R (R Z5129 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u56 Z2745 56),Z6881,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1352,(R Z5206 u84 84),Z1352,Z1352⟩,⟨(R (R Z2101 u112 112) u120 120),Z6198,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R Z2996 u124 124),Z7456,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4773 u93 93),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1575,(R (R Z5358 u84 84) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2307 45),Z6422,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3239,(R Z7781 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨Z1042,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),Z1042,Z1042⟩,⟨Z1856,(R (R Z5738 u93 93) u112 112),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6690,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1994,Z6048,Z1994,Z1994⟩,⟨Z2787,(R Z7094 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4322 u22 22),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1393 92),(R Z5244 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2201,Z6296,Z2201,Z2201⟩,⟨(R Z3076 u28 28),Z7520,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4849 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R (R Z5403 u84 84) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7803,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨Z1130,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6762,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,Z3884,Z323,Z323⟩,⟨Z1296,(R (R Z5165 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2038,Z6096,Z2038,Z2038⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7201 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z484 u14 14),Z4626,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R Z5267 u93 93),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2228 107),Z6340,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3177,Z7600,Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1622 u93 93),(R Z5527 u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6574,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z7842 u64 64),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1628 16),(R Z5540 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6584,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z165,Z3635,Z165,Z165⟩,⟨Z1141,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1141,Z1141⟩,⟨Z1884,(R (R Z5844 u112 112) u124 124),Z1884,Z1884⟩,⟨(R u56 Z2646 56),(R Z6792 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z330,(R (R Z3980 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1306 u93 93),(R (R Z5171 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2047,Z6114,Z2047,Z2047⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7246,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z499,(R Z4656 u112 112),Z499,Z499⟩,⟨Z1475,Z5285,Z1475,Z1475⟩,⟨(R u107 Z2234 107),Z6350,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3182 u64 64),Z7628,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),Z5013,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1157 24),(R (R Z5117 u14 14) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1943,Z5976,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6862 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z349,(R (R Z4144 u14 14) u78 78),Z349,Z349⟩,⟨(R u92 Z1336 92),(R Z5194 u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u56 Z2066 56),Z6156,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2963,Z7406,Z2963,Z2963⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4759 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1556,(R Z5328 u84 84),Z1556,Z1556⟩,⟨(R u43 Z2251 43),Z6390,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3206,(R Z7722 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z5065 u14 14) u78 78),Z988,Z988⟩,⟨(R u107 Z1819 107),(R Z5688 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3817,Z244,Z244⟩,⟨Z1193,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1193,Z1193⟩,⟨Z1982,Z6014,Z1982,Z1982⟩,⟨Z2770,Z7005,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4182 u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1377,Z5223,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6210,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7469,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,(R Z4791 u84 84),Z618,Z618⟩,⟨Z1580,(R (R Z5372 u84 84) u93 93),Z1580,Z1580⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3252,Z7787,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1071,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1071,Z1071⟩,⟨Z1864,Z5755,Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 (R Z1222 u22 22) 24),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u24 (R Z1222 u22 22) 24),(R u24 (R Z1222 u22 22) 24)⟩,⟨Z2015,Z6072,Z2015,Z2015⟩,⟨Z2828,Z7140,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z4392,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5251,Z1404,Z1404⟩,⟨Z2206,Z6316,Z2206,Z2206⟩,⟨(R u45 Z3115 45),Z7535,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4865 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,(R (R Z5432 u22 22) u93 93),Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z6514,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7848 u64 64),(R u1 Z12 1)⟩,⟨Z899,(R (R Z4914 u14 14) u78 78),Z899,Z899⟩,⟨(R u92 Z1658 92),(R Z5567 u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2491 49),Z6592,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3654,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1888,(R Z5860 u124 124),Z1888,Z1888⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6804,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R Z4052 u14 14) u78 78),Z334,Z334⟩,⟨Z1314,(R (R Z5176 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2051,Z6126,Z2051,Z2051⟩,⟨(R u49 Z2902 49),Z7263,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4704 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1487,(R Z5295 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z6366,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3189,Z7697,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,Z5020,Z945,Z945⟩,⟨Z1772,Z5641,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z6628 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1162,(R (R Z5121 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1956,Z5988,Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,(R (R Z4152 u14 14) u78 78),Z353,Z353⟩,⟨Z1343,(R Z5198 u84 84),Z1343,Z1343⟩,⟨Z2076,(R Z6166 u64 64),Z2076,Z2076⟩,⟨Z2978,Z7435,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5339 u84 84),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u107 Z2277 107),(R Z6398 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3210,(R Z7732 u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z995 24),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,(R Z5700 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3830,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,Z6022,Z1987,Z1987⟩,⟨Z2780,(R Z7030 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z380,(R (R Z4188 u14 14) u78 78),Z380,Z380⟩,⟨(R Z1385 u28 28),(R Z5232 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z6220,Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7482 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4798 u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1584,(R Z5380 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z6442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3262,Z7791,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1091,Z1091⟩,⟨Z1870,(R Z5769 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z6710 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,(R (R Z5157 u14 14) u78 78),Z1267,Z1267⟩,⟨Z2021,Z6080,Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R Z7162 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4556,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1445 92),Z5257,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2214 43),Z6326,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),Z7552,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z787 16),Z4869,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1615,(R Z5473 u22 22),Z1615,Z1615⟩,⟨(R u45 Z2335 45),Z6524,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3326,(R Z7816 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7852 u64 64),(R u65 Z21 65)⟩,⟨Z907,(R (R Z4919 u14 14) u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5587 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6598 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3680,Z182,Z182⟩,⟨(R u24 Z1149 24),(R (R Z5108 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1899 45),Z5956,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6838 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z341,(R (R Z4124 u14 14) u78 78),Z341,Z341⟩,⟨Z1324,(R (R Z5181 u14 14) u78 78),Z1324,Z1324⟩,⟨(R u56 Z2057 56),Z6138,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2930 113),Z7285,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4751 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,Z5301,Z1492,Z1492⟩,⟨(R u43 Z2243 43),Z6374,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3197,Z7703,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R (R (R Z5057 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨Z1779,(R Z5653 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6642,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1185,(R (R Z5126 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1967,Z6000,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6877 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4164 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u92 Z1347 92),(R Z5202 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6182,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R Z2993 u124 124),(R Z7443 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4768 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1572,(R Z5346 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z6416,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3235 u64 64),Z7774,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1002 24),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1850,(R Z5716 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6684,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨(R u24 Z1207 24),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1991,Z6032,Z1991,Z1991⟩,⟨(R Z2784 u120 120),(R Z7036 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4284 u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1390 92),Z5240,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2196,(R Z6230 u64 64),Z2196,Z2196⟩,⟨(R Z3073 u64 64),Z7514,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z761,(R (R Z4808 u22 22) u112 112),Z761,Z761⟩,⟨Z1588,(R (R Z5392 u84 84) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7796 u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1127,Z1127⟩,⟨Z1876,(R Z5786 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z6730 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨Z1279,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1279,Z1279⟩,⟨Z2032,Z6090,Z2032,Z2032⟩,⟨(R Z2838 u120 120),Z7193,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z475,(R Z4612 u124 124),Z475,Z475⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5263 u93 93) u112 112),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2225 43),Z6334,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3158,(R Z7563 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z797 16),Z4881,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1619 u93 93),(R Z5487 u22 22),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2363 109),(R Z6532 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,(R Z7826 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z4968 u93 93),Z928,Z928⟩,⟨Z1742,Z5608,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3707,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1153 24),(R (R Z5113 u14 14) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1925 109),Z5964,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),Z6852,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z345,(R (R (R Z4132 u14 14) u22 22) u78 78),Z345,Z345⟩,⟨(R Z1328 u28 28),(R (R (R Z5186 u14 14) u78 78) u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u56 Z2061 56),Z6148,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R Z7292 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4755 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1526,(R Z5310 u124 124),Z1526,Z1526⟩,⟨(R u43 Z2247 43),Z6382,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3202,Z7709,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u84 84),(R (R Z5061 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1784,(R Z5662 u93 93),Z1784,Z1784⟩,⟨Z2522,Z6656,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,(R (R Z5130 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1976,Z6007,Z1976,Z1976⟩,⟨(R u56 Z2748 56),(R Z6883 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R Z5207 u84 84),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6202,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,Z7457,Z2997,Z2997⟩⟩,⟨⟨(R u92 Z605 92),Z4774,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1576,(R (R Z5360 u84 84) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z6424,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3241,Z7782,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u22 22),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1858,(R (R (R Z5744 u93 93) u112 112) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨(R u24 Z1218 24),(R (R Z5148 u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨(R u56 Z2795 56),Z7098,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4326 u22 22) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1394 92),Z5245,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2202,Z6298,Z2202,Z2202⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7521 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4858 u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(R (R (R Z5409 u84 84) u112 112) u124 124),Z1592,Z1592⟩,⟨(R u109 Z2326 109),Z6504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7807 u64 64),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z1131,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨Z1880,(R Z5802 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z324,Z3885,Z324,Z324⟩,⟨(R Z1301 u93 93),(R (R Z5166 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2041,(R Z6098 u64 64),Z2041,Z2041⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7210,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z485 u14 14),Z4628,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1467,Z5270,Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z6342,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3178,Z7601,Z3178,Z3178⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1623,(R Z5529 u124 124),Z1623,Z1623⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6576,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7843,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4911 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5541 u93 93),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6586,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z166,Z3639,Z166,Z166⟩,⟨(R Z1142 u88 88),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1885,(R Z5846 u112 112),Z1885,Z1885⟩,⟨(R u56 Z2647 56),Z6797,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,(R Z3990 u22 22),Z331,Z331⟩,⟨Z1307,(R (R Z5172 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2048,Z6116,Z2048,Z2048⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7247 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z500,(R Z4676 u112 112),Z500,Z500⟩,⟨Z1477,(R Z5287 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6352,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3184 u64 64),(R Z7629 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z5015,Z934,Z934⟩,⟨Z1769,(R Z5627 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1158 24),(R (R Z5118 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1949,Z5978,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z350,(R (R (R Z4146 u14 14) u78 78) u93 93),Z350,Z350⟩,⟨(R u92 Z1337 92),(R Z5195 u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,Z6158,Z2067,Z2067⟩,⟨Z2965,Z7409,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4760 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1558,(R Z5333 u84 84),Z1558,Z1558⟩,⟨(R u43 Z2252 43),Z6392,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3207,(R Z7726 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z990 24),(R (R Z5066 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u107 Z1827 107),(R Z5693 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),Z6666,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1194,(R (R Z5136 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1984,Z6016,Z1984,Z1984⟩,⟨Z2777,(R Z7008 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4183 u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1381 u28 28),(R Z5224 u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2155,Z6214,Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7474,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4792 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,(R Z5373 u84 84),Z1581,Z1581⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,Z7788,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1072,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z1072,Z1072⟩,⟨Z1866,(R Z5758 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6702,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1254,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1254,Z1254⟩,⟨Z2017,Z6074,Z2017,Z2017⟩,⟨Z2831,Z7141,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z5253 u112 112),Z1412,Z1412⟩,⟨(R u43 Z2210 43),Z6318,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3121 45),Z7537,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z784 16),Z4866,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,(R (R Z5440 u22 22) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z6518,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,Z7813,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7849,(R u1 Z18 1)⟩,⟨(R Z904 u22 22),(R (R Z4915 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u92 Z1664 92),(R Z5579 u112 112),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u49 Z2492 49),Z6594,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3656,Z176,Z176⟩,⟨Z1146,(R (R Z5105 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1889,(R (R Z5866 u112 112) u124 124),Z1889,Z1889⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6805 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z335,Z4090,Z335,Z335⟩,⟨Z1315,(R (R Z5177 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u56 Z2052 56),Z6128,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2921 113),(R Z7264 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4724 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1488,Z5296,Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z6368,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3191,Z7700,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨Z957,(R Z5042 u112 112),Z957,Z957⟩,⟨Z1774,(R (R Z5644 u112 112) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6634,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1163,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨Z1959,Z5994,Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z6872,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,(R (R Z4156 u14 14) u78 78),Z354,Z354⟩,⟨(R u92 Z1344 92),(R Z5199 u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2079,(R Z6168 u64 64),Z2079,Z2079⟩,⟨Z2989,Z7436,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5341 u84 84) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6400 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3211,Z7771,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z996 24),(R (R Z5071 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,(R Z5701 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6678,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3831,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1198 u88 88),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1988,Z6024,Z1988,Z1988⟩,⟨(R Z2781 u120 120),Z7032,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z383,(R Z4194 u22 22),Z383,Z383⟩,⟨(R u92 Z1387 92),Z5233,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,⟨(R u107 Z3044 107),(R Z7485 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,(R Z4799 u22 22),Z724,Z724⟩,⟨Z1585,(R Z5381 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z6444,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7792,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1093 u93 93),(R (R (R Z5088 u14 14) u22 22) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1873,(R Z5774 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z6712 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1275,(R (R Z5158 u14 14) u78 78),Z1275,Z1275⟩,⟨Z2026,Z6082,Z2026,Z2026⟩,⟨(R Z2835 u120 120),(R Z7169 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨(R u92 Z1451 92),(R Z5258 u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2216 43),Z6328,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),(R Z7556 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4871 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1616,(R Z5475 u22 22),Z1616,Z1616⟩,⟨(R u45 Z2337 45),Z6526,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R Z7817 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z908 u22 22),(R (R Z4920 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6599 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z185,Z3683,Z185,Z185⟩,⟨(R u24 Z1150 24),(R (R Z5109 u14 14) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u45 Z1904 45),Z5958,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2681,Z6848,Z2681,Z2681⟩⟩,⟨⟨Z342,(R (R (R Z4126 u14 14) u78 78) u84 84),Z342,Z342⟩,⟨Z1325,(R (R Z5182 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2058,Z6140,Z2058,Z2058⟩,⟨(R u113 Z2934 113),(R Z7286 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1519,(R (R Z5304 u112 112) u124 124),Z1519,Z1519⟩,⟨(R u43 Z2244 43),Z6376,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3199,(R Z7704 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R (R Z5058 u14 14) u22 22) u78 78),Z979,Z979⟩,⟨Z1780,(R (R Z5658 u93 93) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6646,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1186,Z1186⟩,⟨Z1970,Z6002,Z1970,Z1970⟩,⟨Z2731,Z6879,Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4166 u14 14) u78 78),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u92 Z1348 92),(R (R Z5203 u84 84) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6184,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R Z2994 u124 124),Z7453,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4769 u22 22),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1573,(R (R Z5347 u84 84) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2301 45),Z6418,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3236 u64 64),(R Z7775 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1852,(R (R Z5727 u93 93) u112 112),Z1852,Z1852⟩,⟨(R u113 Z2553 113),(R Z6686 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1992,Z6034,Z1992,Z1992⟩,⟨Z2785,(R Z7052 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z401 u80 80),(R Z4316 u22 22),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1391 92),Z5241,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2197,(R Z6232 u64 64),Z2197,Z2197⟩,⟨(R (R Z3074 u28 28) u64 64),Z7517,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z764,Z4819,Z764,Z764⟩,⟨Z1589,(R (R Z5398 u84 84) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u112 112) u124 124),Z7799,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨Z1877,Z5789,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6742,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3882,Z321,Z321⟩,⟨Z1280,(R (R Z5163 u14 14) u78 78),Z1280,Z1280⟩,⟨Z2034,Z6092,Z2034,Z2034⟩,⟨Z2839,Z7197,Z2839,Z2839⟩⟩,⟨⟨(R Z480 u14 14),Z4620,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5265 u93 93) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2226 107),Z6336,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3163,Z7584,Z3163,Z3163⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4884 u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1620 u93 93),(R Z5516 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6570,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3353,(R Z7829 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),Z4969,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6610,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3708,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1154 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1931 109),Z5970,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z6855 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z346,(R (R Z4136 u14 14) u78 78),Z346,Z346⟩,⟨(R Z1330 u28 28),(R (R (R Z5190 u14 14) u78 78) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u56 Z2063 56),Z6150,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2958,Z7400,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4756 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1532,Z5312,Z1532,Z1532⟩,⟨(R u43 Z2248 43),Z6384,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3203,(R Z7711 u64 64),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u84 84),(R (R (R Z5062 u14 14) u78 78) u93 93),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u43 Z1789 43),(R Z5667 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z5131 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1979,Z6008,Z1979,Z1979⟩,⟨(R Z2759 u22 22),Z6895,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z366,(R (R (R Z4172 u14 14) u78 78) u112 112),Z366,Z366⟩,⟨Z1358,(R Z5209 u22 22),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6204,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2998 u124 124),Z7459,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u92 Z607 92),Z4783,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1577,(R Z5362 u84 84),Z1577,Z1577⟩,⟨(R u45 Z2310 45),Z6426,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3244,Z7783,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u22 22),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1861,(R (R Z5746 u93 93) u112 112),Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5149 u14 14) u78 78),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1996,Z6058,Z1996,Z1996⟩,⟨(R u56 Z2796 56),(R Z7106 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4358 u22 22) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1395 92),(R Z5247 u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2203,Z6306,Z2203,Z2203⟩,⟨(R (R Z3078 u28 28) u64 64),Z7531,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4859,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1593,(R (R Z5410 u84 84) u112 112),Z1593,Z1593⟩,⟨(R u109 Z2327 109),Z6506,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3317,Z7808,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨Z1138,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1138,Z1138⟩,⟨Z1881,(R Z5818 u112 112),Z1881,Z1881⟩,⟨Z2626,Z6784,Z2626,Z2626⟩⟩,⟨⟨Z325,Z3886,Z325,Z325⟩,⟨(R Z1302 u93 93),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2043,(R Z6100 u64 64),Z2043,Z2043⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7213,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z488,(R Z4632 u112 112),Z488,Z488⟩,⟨Z1468,(R Z5272 u112 112),Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z6344,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3179 u64 64),Z7602,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4907 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1624 u93 93),Z5531,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6578,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3375,Z7837,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R Z7845 u64 64),(R u1 Z8 1)⟩,⟨Z883,(R (R Z4912 u14 14) u78 78),Z883,Z883⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z5546 u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R Z2456 u64 64),Z6588,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z167,Z3641,Z167,Z167⟩,⟨(R Z1143 u88 88),(R (R Z5102 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1886,(R (R Z5854 u112 112) u124 124),Z1886,Z1886⟩,⟨Z2648,Z6800,Z2648,Z2648⟩⟩,⟨⟨Z332,Z4020,Z332,Z332⟩,⟨Z1312,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2049,Z6118,Z2049,Z2049⟩,⟨(R (R u56 Z2861 56) u64 64),Z7260,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z501,Z4692,Z501,Z501⟩,⟨Z1480,(R Z5289 u124 124),Z1480,Z1480⟩,⟨(R u107 Z2236 107),Z6358,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3185,(R Z7631 u64 64),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z5018 u124 124),Z936,Z936⟩,⟨Z1770,(R Z5633 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6622,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3721,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1160,(R (R Z5119 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1950,Z5980,Z1950,Z1950⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z351,(R (R (R Z4148 u14 14) u78 78) u93 93),Z351,Z351⟩,⟨Z1340,(R Z5196 u84 84),Z1340,Z1340⟩,⟨(R u56 Z2068 56),Z6160,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2968,(R Z7410 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4761 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1560,(R (R Z5335 u84 84) u112 112),Z1560,Z1560⟩,⟨(R u107 Z2270 107),Z6394,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3208,(R Z7729 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5067 u14 14) u78 78),Z992,Z992⟩,⟨(R u107 Z1828 107),Z5697,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z6672 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3828,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1195 u88 88),(R (R Z5137 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1985,Z6018,Z1985,Z1985⟩,⟨Z2778,(R Z7015 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4184 u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1382 u28 28),Z5225,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2174,Z6216,Z2174,Z2174⟩,⟨(R u107 Z3037 107),(R Z7478 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4794 u84 84) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5376 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,Z7789,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u93 93),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1867,Z5759,Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R Z6706 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3873,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1255,(R (R Z5155 u14 14) u78 78),Z1255,Z1255⟩,⟨Z2018,Z6076,Z2018,Z2018⟩,⟨Z2832,Z7142,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1440 92),(R Z5255 u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2212 43),Z6320,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3134 109),(R Z7538 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z785 16),Z4867,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1607,(R (R Z5443 u22 22) u93 93),Z1607,Z1607⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3324,(R Z7814 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R Z7850 u64 64),(R u65 Z19 65)⟩,⟨(R Z905 u22 22),(R (R (R Z4916 u14 14) u78 78) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5580 u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6596,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3671,Z178,Z178⟩,⟨(R Z1147 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1890,(R (R Z5867 u112 112) u124 124),Z1890,Z1890⟩,⟨(R (R Z2678 u84 84) u124 124),Z6812,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z336,(R Z4102 u112 112),Z336,Z336⟩,⟨Z1316,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2054,Z6134,Z2054,Z2054⟩,⟨(R u113 Z2924 113),(R Z7271 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4733 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1489,(R Z5298 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6370,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3193,Z7701,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5044 u124 124),Z958,Z958⟩,⟨Z1775,(R Z5645 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6638,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1164,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1164,Z1164⟩,⟨Z1962,Z5996,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6873 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4158 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u92 Z1345 92),(R Z5200 u84 84),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2082,Z6174,Z2082,Z2082⟩,⟨Z2990,Z7439,Z2990,Z2990⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4766 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5342 u84 84),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3232 u64 64),Z7772,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z5072 u14 14) u78 78),Z999,Z999⟩,⟨Z1841,Z5707,Z1841,Z1841⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3847,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1199 u88 88),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1989,(R Z6026 u64 64),Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R Z7033 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z386,(R Z4259 u84 84),Z386,Z386⟩,⟨(R u92 Z1388 92),Z5234,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,Z6226,Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7487 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4805 u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(R (R Z5385 u84 84) u112 112),Z1586,Z1586⟩,⟨(R u109 Z2320 109),(R Z6446 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3294,(R Z7793 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u93 93),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1874,(R Z5776 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z6713,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨Z1276,(R (R Z5159 u14 14) u78 78),Z1276,Z1276⟩,⟨Z2028,Z6084,Z2028,Z2028⟩,⟨(R Z2836 u120 120),Z7188,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5260 u93 93),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u43 Z2222 43),Z6330,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),Z7559,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z795 16),Z4876,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1617,(R (R Z5478 u22 22) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7818,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4921 u84 84),Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5597,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6600 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3684,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1151 24),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1918 109),Z5960,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,(R (R (R Z4128 u14 14) u78 78) u84 84),Z343,Z343⟩,⟨Z1326,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1326,Z1326⟩,⟨(R u56 Z2059 56),Z6142,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2937 113),Z7288,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,(R (R (R Z4753 u14 14) u22 22) u78 78),Z512,Z512⟩,⟨Z1520,(R Z5305 u112 112),Z1520,Z1520⟩,⟨(R u43 Z2245 43),Z6378,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3200,Z7707,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5059 u14 14) u78 78),Z980,Z980⟩,⟨Z1781,(R (R Z5660 u93 93) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6648,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,(R (R Z5128 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1973,Z6005,Z1973,Z1973⟩,⟨Z2734,(R Z6880 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4168 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1349 92),(R (R Z5205 u84 84) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6190,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R Z2995 u124 124),Z7455,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4771,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1574,(R (R Z5352 u84 84) u93 93),Z1574,Z1574⟩,⟨(R u45 Z2306 45),Z6420,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3238,Z7778,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z87,Z3563,Z87,Z87⟩,⟨(R u24 Z1008 24),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,(R (R Z5733 u93 93) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z6688 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3859,Z283,Z283⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1993,Z6046,Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R Z7081 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4318 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1392 92),(R Z5242 u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2199,Z6294,Z2199,Z2199⟩,⟨(R (R Z3075 u28 28) u64 64),Z7518,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4828,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R Z5402 u84 84),Z1590,Z1590⟩,⟨(R u109 Z2324 109),Z6501,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7802 u64 64),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3603,Z139,Z139⟩,⟨Z1129,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1129,Z1129⟩,⟨Z1878,(R Z5791 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2614 113),Z6758,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z322,Z3883,Z322,Z322⟩,⟨Z1283,(R (R Z5164 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2035,Z6094,Z2035,Z2035⟩,⟨(R u56 Z2841 56),Z7200,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z483,Z4624,Z483,Z483⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5266 u93 93),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2227 107),Z6338,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3176,Z7597,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4904 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u93 93),(R Z5521 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2382,Z6572,Z2382,Z2382⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),Z4977,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1755,(R Z5614 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6612,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3710,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1155 24),(R (R Z5115 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1936 109),Z5972,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2699 49),Z6857,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z347,(R (R Z4140 u14 14) u78 78),Z347,Z347⟩,⟨(R u92 Z1334 92),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2064,Z6152,Z2064,Z2064⟩,⟨Z2959,Z7402,Z2959,Z2959⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (R Z5324 u22 22) u84 84) u124 124),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u43 Z2249 43),Z6386,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3204,Z7714,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),(R (R Z5063 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u107 Z1815 107),Z5671,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R (R Z5132 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1980,Z6010,Z1980,Z1980⟩,⟨Z2768,(R Z6916 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1360,(R Z5214 u22 22),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6206,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,(R Z7460 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4784 u22 22) u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1578,(R (R Z5363 u84 84) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z6428,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3246,Z7784,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u22 22),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,(R Z5752 u93 93),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6696,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5150 u14 14) u78 78),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2003,Z6066,Z2003,Z2003⟩,⟨(R u56 Z2797 56),(R Z7127 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z406,(R (R Z4360 u22 22) u124 124),Z406,Z406⟩,⟨Z1397,Z5248,Z1397,Z1397⟩,⟨Z2204,Z6308,Z2204,Z2204⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩,⟨⟨Z776,Z4860,Z776,Z776⟩,⟨Z1603,(R Z5418 u22 22),Z1603,Z1603⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7809,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨Z1139,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1139,Z1139⟩,⟨Z1882,(R Z5825 u124 124),Z1882,Z1882⟩,⟨Z2628,Z6787,Z2628,Z2628⟩⟩,⟨⟨Z328,(R (R Z3978 u14 14) u78 78),Z328,Z328⟩,⟨Z1304,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨(R u56 Z2852 56),(R Z7226 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z489,(R Z4640 u124 124),Z489,Z489⟩,⟨Z1471,Z5276,Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R Z6346 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3180 u64 64),(R Z7604 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4908 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z5532 u93 93),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6580,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3376,(R Z7839 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35179 ok35179)
