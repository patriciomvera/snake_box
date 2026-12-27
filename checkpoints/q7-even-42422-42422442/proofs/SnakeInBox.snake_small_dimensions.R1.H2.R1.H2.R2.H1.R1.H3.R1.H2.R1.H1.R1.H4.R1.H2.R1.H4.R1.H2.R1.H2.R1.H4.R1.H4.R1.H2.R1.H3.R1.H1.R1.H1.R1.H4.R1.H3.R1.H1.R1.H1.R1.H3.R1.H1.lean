import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 846774597486788644) (lf 57349)) (node (lf 3959676955) (lf 7527172385566955733016) (lf 3959676955) (lf 3959676955)) (node (lf 103916332548268) (lf 950350789967396872) (lf 103916332548268) (lf 103916332548268)) (node (lf 942147) (lf 882793497022201864) (lf 942147) (lf 942147))) (node (node (lf 40134926082057) (lf 13086556188) (lf 7231925414389403238448) (lf 40134926082057)) (node (lf 100066766635142) (lf 7822239229252087496734) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107132035209) (lf 1071972719321268238) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 8707601870102859120652) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 524323) (lf 1099008064067895404) (lf 43432789811215)) (node (lf 130304812916909) (lf 7822230229749414133804) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412305) (lf 1004396186532397094) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547829) (lf 6493992585651732906004) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 12214599734) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 130856044576824) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 801737501433020464) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3178857) (lf 1062952877159186468) (lf 1204363)) (node (lf 88521357615247) (lf 98959536488476) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926222979120) (lf 1044957718224109576) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315726437) (lf 846770197561163784) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 954870333990141982) (lf 1098981674983522352) (lf 900799099506311300)) (node (lf 26940786647049) (lf 86869875097630) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 1062972117538930708) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1044912086343680012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 13691805772) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 11543756844) (lf 7449485351) (lf 7449485351)) (node (lf 941365585509941392) (lf 1004399485335765034) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007257) (lf 846774596413046804) (lf 2007257) (lf 2007257))) (node (node (lf 99516071190675) (lf 79173293703184) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 12483035194) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 116011631624260) (lf 778267) (lf 778267)) (node (lf 3244331) (lf 114359947362360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 103365233541158) (lf 4630814725)) (node (lf 10805772432) (lf 100059853537308) (lf 10805772432) (lf 10805772432)) (node (lf 125908377247941) (lf 116011094343692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 936853185225162760) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 94568939520044) (lf 9002893911361545863218) (lf 11476885643)) (node (lf 129205167038635) (lf 100062001020968) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 116011631378500) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 103364831592462) (lf 1958125) (lf 1958125))) (node (node (lf 97316511015053) (lf 10939777120) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416572945) (lf 109963242962996) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 950357389721616432) (lf 134705007206549) (lf 134705007206549)) (node (lf 3187075) (lf 9003074038853966594068) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 900803493189976088) (lf 3691175955) (lf 3691175955)) (node (lf 31339772813337) (lf 116554675683392) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1071972722945146948) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 1062963872007028816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79187223900077411688054791) (lf 89619861864464) (lf 103365501976618) (lf 79187223900077411688054791)) (node (lf 88255274414894044026257412) (lf 786460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 1004393985898496014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 747685508469276684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 954870335600754742) (lf 1071964470836232248) (lf 95117487743115)) (node (lf 59926403915789) (lf 109957605818408) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 1004399484933111844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1712305) (lf 936826793187803150) (lf 1712305) (lf 1712305))) (node (node (lf 114910844559497) (lf 711647910256951312) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213631667) (lf 837769594705231926) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 116011228872754) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3178765) (lf 103365234393126) (lf 3178765) (lf 3178765))) (node (node (lf 10330428896601853558792) (lf 810731504266543128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 116562057658446) (lf 105016045559963) (lf 105016045559963)) (node (lf 1040479) (lf 846753704886501384) (lf 1040479) (lf 1040479)) (node (lf 3342661) (lf 7674611236765148987428) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8707664933691781955620) (lf 155655)) (node (lf 12550627475) (lf 112160387203096) (lf 12550627475) (lf 12550627475)) (node (lf 12685050028) (lf 950356287525617672) (lf 12685050028) (lf 12685050028)) (node (lf 1990885) (lf 1098966279136378888) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 10939269148) (lf 104465416257584) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 102265185058846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 122606285127700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 8781397853597086302220) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 10939777088) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 122606687027238) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800691) (lf 7674584206371291693076) (lf 8523800691) (lf 8523800691))) (node (node (lf 46730922074131) (lf 837748703984304144) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 918836583665762362) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 14966833340) (lf 6510288969) (lf 6510288969)) (node (lf 3440927) (lf 936845490254381104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8781532974780047196196) (lf 1597587)) (node (lf 105014166282383) (lf 109955994943516) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 1098994316682887176) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7674638242969750470664) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 13086752808) (lf 103366038847538) (lf 1138699)) (node (lf 57727112224777) (lf 819754091852234792) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 122606553661476) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 936852085981970444) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854089) (lf 113260637192270) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449436175) (lf 100067638165556) (lf 7449436175) (lf 7449436175)) (node (lf 679955) (lf 122608164356138) (lf 679955) (lf 679955)) (node (lf 8523833459) (lf 9002812830075578630164) (lf 8523833459) (lf 8523833459))) (node (node (lf 117108257235077) (lf 83567178907672) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245968695318) (lf 927851479636181056) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608356753915930) (lf 127557510348904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457325) (lf 12752224416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 1098969576328593446) (lf 13221568645)) (node (lf 417827) (lf 12482723868) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1004410478438940684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 819754099167117364) (lf 8781695112063214223410) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 102261024309288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 127557510103144) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927409) (lf 1098966279539032078) (lf 16040927409) (lf 16040927409))) (node (node (lf 114908697059465) (lf 684626310076760080) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 927840485727911988) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 122608164405296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 801730904363253796) (lf 3285391) (lf 3285391))) (node (node (lf 10671562903) (lf 10200875032) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542185) (lf 1032256) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 1071979320820219984) (lf 1810525) (lf 1810525)) (node (lf 3375425) (lf 1099008062188847212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 89619862372368) (lf 104466222497834) (lf 13355786375)) (node (lf 125906229436549) (lf 86865713889310) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 116008006647822) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 87970325921804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787525) (lf 100066497904694) (lf 1098992666072973368) (lf 112709673787525)) (node (lf 97318390292621) (lf 112156629106728) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 122606552809508) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 1071960074937548814) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 837748699420753936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8929061900174174208146) (lf 100062001102902) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023641) (lf 1062965522482430002) (lf 2023641) (lf 2023641)) (node (lf 3326221) (lf 1071947981517602854) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028832560971784) (lf 100065759117336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393267) (lf 14227865684) (lf 138001394393267) (lf 138001394393267)) (node (lf 12986944728738600517712) (lf 846754804398145544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244363) (lf 9002776810074652622884) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 104464610951204) (lf 1138821)) (node (lf 1279072873654468628) (lf 954846690329395224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105015844192414) (lf 122604673761288) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990887) (lf 738665109437841416) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 286748) (lf 1071953475719856176) (lf 110510650499207)) (node (lf 57727112241189) (lf 900806795349000222) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 950356288330924052) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707628891700623392780) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 954873083104755784) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 109962706092076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 122608298541094) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023667) (lf 765693304271880212) (lf 2023667) (lf 2023667))) (node (node (lf 46731190542357) (lf 79173293441040) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 102263037624378) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777877) (lf 122609506680912) (lf 1777877) (lf 1777877)) (node (lf 3178789) (lf 1098975076840013872) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 9003083054849314373668) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 6442778652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 122606285062156) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 103363220275208) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 10939531304) (lf 1044932977064607794) (lf 80396297311661228071944203)) (node (lf 57728185999369) (lf 918833285130780712) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 122606956314666) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8781695091172493295628) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 14228414548) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288703017) (lf 900818886352961588) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 950373881993625642) (lf 1728659) (lf 1728659)) (node (lf 16846315707) (lf 936830091722686484) (lf 16846315707) (lf 16846315707))) (node (node (lf 954846693886673028) (lf 7822131139562495524888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 109959619084352) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 130856045232238) (lf 2056413) (lf 2056413)) (node (lf 3195187) (lf 129754989854828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 1466531) (lf 13422362652) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1062972117002059788) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 846754804666581004) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 12080930868) (lf 12752224312) (lf 42333143965709)) (node (lf 26941055131661) (lf 112155286831144) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 130856044986478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941737) (lf 747675607227482126) (lf 1941737) (lf 1941737))) (node (node (lf 88520417976457) (lf 83572547584016) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 116560312827956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729159) (lf 1004417077924724784) (lf 729159) (lf 729159)) (node (lf 3350935) (lf 882795697656070180) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 94568200896536) (lf 12282159251) (lf 12282159251)) (node (lf 11511025036863824265240) (lf 116561655005256) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 1099008065611399276) (lf 6241820749) (lf 6241820749)) (node (lf 3506497) (lf 846768000416923684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 89620398735384) (lf 1062952877561839658) (lf 11208417415)) (node (lf 1026919682161262724) (lf 86867861372958) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877768) (lf 116011228577806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908967) (lf 1044923083876270092) (lf 1908967) (lf 1908967))) (node (node (lf 918813498284261508) (lf 12483584058) (lf 129755124301932) (lf 918813498284261508)) (node (lf 130303739125925) (lf 113258154016808) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 122608298524708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 792721505279934484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 927820693310341136) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 900819989488533558) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 14161510456) (lf 1728663) (lf 1728663)) (node (lf 3358995) (lf 93469226237994) (lf 3358995) (lf 3358995))) (node (node (lf 720660063086346376) (lf 837753100017549336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 116009886015530) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457315920) (lf 7674512142180183867400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457357) (lf 855780697229885476) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1098968476816965668) (lf 1138823)) (node (lf 10551960965571011592206) (lf 83571340214296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926222979120) (lf 950367282642059272) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 747672308692598792) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 10939777052) (lf 936852088397889584) (lf 110511187370117)) (node (lf 31338833174537) (lf 954849988864278558) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 116011228626964) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 801717703244398604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927820697673220230) (lf 109962102554696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686631) (lf 113261241024556) (lf 3288686631) (lf 3288686631)) (node (lf 14027432137) (lf 1062965521677123622) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 792714902036152340) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 113259361976336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 113262180548666) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777817) (lf 129757338894444) (lf 1777817) (lf 1777817)) (node (lf 3309861) (lf 1044932980823097394) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 7674638259462424887334) (lf 2483134469)) (node (lf 88521290481808) (lf 11543085084) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747322053) (lf 1004396184787566604) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 882808890184990728) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 13087260712) (lf 1098981675117740082) (lf 13624254603)) (node (lf 3959775243) (lf 100059853537320) (lf 3959775243) (lf 3959775243)) (node (lf 130305886871749) (lf 14966587448) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 738678309348737038) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750792) (lf 786467) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 12080119860) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 1062972119015325738) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1720444884832075870) (lf 1098981673104474132) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 954862087250813060) (lf 810731499300388888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986125593821334) (lf 112158642372672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 1004417079266902084) (lf 1826971) (lf 1826971)) (node (lf 3359031) (lf 1044942876427747396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 107212047613968) (lf 801734195918815274) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 112158642372636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 122606285078542) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 666609714423037964) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 100066497396790) (lf 130854501072952) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 524328) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 950350791846445092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941681) (lf 846773496498749454) (lf 1941681) (lf 1941681))) (node (node (lf 114909770817677) (lf 79169132396560) (lf 114909770817677) (lf 114909770817677)) (node (lf 133602945179827) (lf 12080627764) (lf 133602945179827) (lf 133602945179827)) (node (lf 778263) (lf 1071979318672736304) (lf 778263) (lf 778263)) (node (lf 3227913) (lf 1098968479770247204) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 1414197357163462682) (lf 116561923440716) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832795852) (lf 5460866824533992112136) (lf 14832795852) (lf 14832795852)) (node (lf 3195205) (lf 6567806592340562624548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134925950983) (lf 89620399243288) (lf 8781695107665167712298) (lf 40134925950983)) (node (lf 3691307015) (lf 7822230222052832739358) (lf 3691307015) (lf 3691307015)) (node (lf 128107132035269) (lf 1044951121556996110) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908937) (lf 6272631652368769122316) (lf 1908937) (lf 1908937))) (node (node (lf 918828891648401540) (lf 109964249595968) (lf 1044949475376562256) (lf 918828891648401540)) (node (lf 103915728511141) (lf 8456503336) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 1071972720797663268) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 882793497827508244) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 927841587252805686) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 116011630624824) (lf 2023623) (lf 2023623)) (node (lf 3375385) (lf 936842191719497770) (lf 3375385) (lf 3375385))) (node (node (lf 972865490711134344) (lf 954846689523925016) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9224227824150619963546) (lf 1004380791356112904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 792721504474628104) (lf 876647) (lf 876647)) (node (lf 3293521) (lf 8707655926492527198244) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 855781796741529636) (lf 90117)) (node (lf 10671579283) (lf 109961363914776) (lf 10671579283) (lf 10671579283)) (node (lf 12685099188) (lf 1004393985495842824) (lf 12685099188) (lf 12685099188)) (node (lf 106994141370981130044981282) (lf 936836692550746120) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79790579942186610048679940) (lf 98966985670684) (lf 8560090987698906873904) (lf 79790579942186610048679940)) (node (lf 126456052375714) (lf 100066161770526) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906121) (lf 1071979316391034894) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 8781388846397831544844) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301739535) (lf 1335360) (lf 1099005865178857576) (lf 5301739535)) (node (lf 130304007577741) (lf 810742497369554988) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 1004399485067329574) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 6567779561946705330196) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 819734305474789392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 100064014630966) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 134154579509304) (lf 6510288981) (lf 6510288981)) (node (lf 3440925) (lf 96767761121328) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3211625) (lf 1071960076413943844) (lf 1335435)) (node (lf 105014166282395) (lf 100059182333980) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 1062965519663857672) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7674611221371986198536) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 13087522846) (lf 8560226095687728234544) (lf 900803497552822404)) (node (lf 57727649128485) (lf 10604232734) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 1071972719723921428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 1098955282677432332) (lf 15906726093) (lf 15906726093))) (node (node (lf 9346855575561) (lf 112161125810252) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449485327) (lf 819754092523339828) (lf 7449485327) (lf 7449485327)) (node (lf 1728595) (lf 950357389318963242) (lf 1728595) (lf 1728595)) (node (lf 1908953) (lf 7231925398996240449556) (lf 1908953) (lf 1908953))) (node (node (lf 117108257235091) (lf 9664708624) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 102263037886522) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 122608701390916) (lf 1007691) (lf 1007691)) (node (lf 3260715) (lf 127554087092280) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 104464745168934) (lf 9463472261)) (node (lf 303139) (lf 100062001020956) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 122608164110348) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 11544059948) (lf 8560226096787239862322) (lf 13624500363)) (node (lf 837764100167843978) (lf 12214255656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 122608701145156) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960209) (lf 104464343220238) (lf 16040960209) (lf 16040960209))) (node (node (lf 114908697059469) (lf 13087260768) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215908654132547092496) (lf 7822338320538517733428) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704470204565) (lf 116010288349232) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227907) (lf 747687708834709540) (lf 3227907) (lf 3227907))) (node (node (lf 3691241495) (lf 918817891967893528) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 14227767360) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 1071979320014913604) (lf 1663131) (lf 1663131)) (node (lf 3391803) (lf 1071971071261786192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 882798990016839722) (lf 9597689991)) (node (lf 99517413499013) (lf 8456503324) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 950352989393338382) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 765699906978791436) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 100066497658934) (lf 1098986069003108408) (lf 112709673787531)) (node (lf 11068532859376786243596) (lf 13422362664) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929432590) (lf 950357388916310052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1071986469257216176) (lf 1044913185855307790) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 114910844690577) (lf 7379409277394614468624) (lf 114910844690577) (lf 114910844690577)) (node (lf 6863008549520194945170) (lf 900819985864589366) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777875) (lf 950367285460631602) (lf 1777875) (lf 1777875)) (node (lf 3195149) (lf 882796797167697958) (lf 3195149) (lf 3195149))) (node (node (lf 10330573011789929414664) (lf 819738699360550936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528627387) (lf 13825212494) (lf 138001528627387) (lf 138001528627387)) (node (lf 778271) (lf 7674476113383164837896) (lf 778271) (lf 778271)) (node (lf 3293511) (lf 8560054952304818077732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 8781451909986754379812) (lf 155659)) (node (lf 12550627467) (lf 918817895323631640) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 1004399483054063624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 109964249595932) (lf 882802288551723056) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 10603724830) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 950349691261059092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 6494019602851450667020) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 13087260736) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884109) (lf 11543248940) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 116011094556710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986896951) (lf 9002749779680795328532) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190509587) (lf 900799095143661584) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 927843783054721082) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288921) (lf 116011631607876) (lf 6510288921) (lf 6510288921)) (node (lf 3473695) (lf 1044931881311469616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 8781587017975575740452) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 112155286634524) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 1004380791624548364) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 112163272884264) (lf 104465550475314) (lf 1006739467)) (node (lf 31339370061833) (lf 837768490630152232) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 116009618112550) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1044938477039058956) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898505) (lf 13826023502) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449403407) (lf 819754096684089396) (lf 7449403407) (lf 7449403407)) (node (lf 1745107) (lf 116011228807210) (lf 1745107) (lf 1745107)) (node (lf 8523833451) (lf 103364025581588) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136316053) (lf 900803493189877784) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 954873077803057216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 127558315655272) (lf 1827037) (lf 1827037)) (node (lf 3457327) (lf 107764757299268) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 936852087726800934) (lf 10000375941)) (node (lf 1351843) (lf 116553870213148) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1004417075508805644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 98966985769012) (lf 9003056040948131495986) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 12482723880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 127558315409512) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958097) (lf 6567779558648170446862) (lf 1958097) (lf 1958097))) (node (node (lf 97317584773263) (lf 5829855753602429288464) (lf 97317584773263) (lf 97317584773263)) (node (lf 32439284441139) (lf 113261777895476) (lf 32439284441139) (lf 32439284441139)) (node (lf 9002984002601856041108) (lf 122608298623024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 90170691354660) (lf 3293443) (lf 3293443))) (node (node (lf 10268893319) (lf 83571339755544) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 918844283602698312) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1062977070374420584) (lf 6510321749) (lf 6510321749)) (node (lf 3408193) (lf 6494001601647080685604) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 107212048416784) (lf 882808892466692138) (lf 10134610055)) (node (lf 810742502000967812) (lf 918821190502776862) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 122605076414478) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 103364831576076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 107214598553654) (lf 1071984262045827128) (lf 112711552868493)) (node (lf 130304007577771) (lf 13690830888) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 116011094540324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 738678309751390228) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850312) (lf 79169132494864) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8929061901273685835922) (lf 12214337590) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 1071972721737187378) (lf 1777815) (lf 1777815)) (node (lf 3375377) (lf 1098969579281874982) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 819738703521300504) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 116556689047636) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 7674485120582419595272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260747) (lf 6567833613938326896676) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 936838887815708708) (lf 1204357)) (node (lf 1279072873654468620) (lf 116558433779736) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819316894) (lf 116011094310920) (lf 12819316894) (lf 12819316894)) (node (lf 1892547) (lf 846766899026231304) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 1335324) (lf 1098975073886732336) (lf 110511187370119)) (node (lf 31339370061863) (lf 112160789856286) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 950357387842568212) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 846773496364531724) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 954873085252239432) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707709976289488486540) (lf 7600977387255553949740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 950367284655325222) (lf 14027448521) (lf 14027448521)) (node (lf 2023655) (lf 846770198366470164) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 900799098767605776) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 109963645616186) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 127557510332520) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 97867272749106) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 846770199574429734) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 327708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 1004392886252634124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 936823494652919816) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 1335336) (lf 1062947375842525234) (lf 9597722763)) (node (lf 1400875) (lf 98962489376808) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 122607358967856) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 720657313769357326) (lf 8523735147) (lf 8523735147))) (node (node (lf 44533509398541) (lf 14228676692) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 918833285130879028) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1004417077522071594) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 1062930883168108564) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087250813074) (lf 711652310450946072) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 927853678659469376) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 130856850538606) (lf 1810587) (lf 1810587)) (node (lf 3277107) (lf 130854501482606) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 8781587019075087368230) (lf 13221666949)) (node (lf 1351717) (lf 109959619084316) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1071979316256817164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 7674485122781442850828) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 13087703092) (lf 114361826410552) (lf 42334217805837)) (node (lf 59926672416811) (lf 113254932676648) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 130856850292846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709713) (lf 846767998940528654) (lf 15906709713) (lf 15906709713))) (node (node (lf 97316510998665) (lf 684626316653428752) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 954862085505450036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 1044957720908464176) (lf 974937) (lf 974937)) (node (lf 3424519) (lf 936838893184614436) (lf 3424519) (lf 3424519))) (node (node (lf 10671546503) (lf 6715425574329711493144) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 13422559304) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 1099008066416705644) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 7674593222366639472676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 900827138058944536) (lf 1071960076816597034) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 10603528222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 122608298344462) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 1062937482385784844) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 13087752250) (lf 936856487249707076) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 14227767336) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 1044951123033391140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 801728704534691860) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 79171279978512) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864371) (lf 112162400469046) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 14966816824) (lf 1827015) (lf 1827015)) (node (lf 3178773) (lf 103365502828586) (lf 3178773) (lf 3178773))) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7010609527555859234970) (lf 14966816851) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 9002677715489687502856) (lf 843877) (lf 843877)) (node (lf 3359055) (lf 7231916400593078714404) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 104466222448676) (lf 1204359)) (node (lf 1288081172555055126) (lf 10201579544) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 21475369016) (lf 1004410478170505224) (lf 21475369016) (lf 21475369016)) (node (lf 1925283) (lf 846767998537875464) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 13087260700) (lf 1044938479454978096) (lf 110511187435657)) (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 950367283447365652) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8560090967907697573900) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764490) (lf 109964250038344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288686607) (lf 116559775957036) (lf 3288686607) (lf 3288686607)) (node (lf 114912724066449) (lf 1071972720931880998) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023669) (lf 846773496901402644) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 927820696531877904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574676) (lf 954865382027067450) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 761931) (lf 130856045215854) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 1098976176351641650) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 10805821592) (lf 98960341893148) (lf 10805821592) (lf 10805821592)) (node (lf 112713432342661) (lf 1004399483322499084) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 936852085713534984) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 819749694678155308) (lf 1098982774629367858) (lf 10403045515)) (node (lf 7181131819) (lf 900819985864507432) (lf 7181131819) (lf 7181131819)) (node (lf 112713566560397) (lf 14161510560) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 747685508603494414) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605734408) (lf 1335392) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 98964502741044) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 1071972721200316458) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 819738698689347608) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 113256140750912) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 1044957722250641476) (lf 1728715) (lf 1728715)) (node (lf 3424567) (lf 1062957274937262148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 7231925411090868355114) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 13825064988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503843527) (lf 950349690858405902) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 846758103201513484) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136398098442) (lf 107214598045750) (lf 134153036005432) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 8456241192) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 1004393987374891044) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908945) (lf 7674638246268285353998) (lf 1908945) (lf 1908945))) (node (node (lf 114910844559501) (lf 900799095143366672) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816485367955) (lf 837769590544482358) (lf 102816485367955) (lf 102816485367955)) (node (lf 974919) (lf 116010422566962) (lf 974919) (lf 974919)) (node (lf 3293449) (lf 765703206855852070) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 7822230218754297856024) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414197357163397146) (lf 13690994764) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1826911) (lf 720652915320127496) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 765702100364902436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 107212585287704) (lf 9003056036550084984874) (lf 22541666230281)) (node (lf 6912663591) (lf 810734800788160542) (lf 6912663591) (lf 6912663591)) (node (lf 114912455598217) (lf 1044957718626762766) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6493992581253686394892) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 116559171977280) (lf 1062963873886077008) (lf 1171471)) (node (lf 97318390243469) (lf 1032232) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 1071979317867429924) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662549) (lf 1044923084413141012) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 98965710602256) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 954863183003811894) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 127557509644344) (lf 1630359) (lf 1630359)) (node (lf 3408153) (lf 1044928582776586282) (lf 3408153) (lf 3408153))) (node (node (lf 972865490711117960) (lf 83569326686232) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224218816401005428890) (lf 950340894362599432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942183) (lf 801728703729385480) (lf 942183) (lf 942183)) (node (lf 3391829) (lf 8781442902787499622436) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7674647265562168016932) (lf 155653)) (node (lf 10671579275) (lf 900803496814116888) (lf 10671579275) (lf 10671579275)) (node (lf 12685099180) (lf 950352988990685192) (lf 12685099180) (lf 12685099180)) (node (lf 1892581) (lf 1044923083607834632) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 100066497314844) (lf 9002812845468741419056) (lf 79791760533807327459983364)) (node (lf 126455045701766) (lf 819742002056183838) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769540) (lf 1098994317085540366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 9002749775282748817420) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301854223) (lf 548928) (lf 9003083092232709718120) (lf 5301854223)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 950357389050527782) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 738671706507608084) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 837748699823554576) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 12214845494) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385289) (lf 134155384815672) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 103365905481776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3228009) (lf 1098981674178215972) (lf 1597579)) (node (lf 88521357582479) (lf 102258474024988) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 1062972116733624328) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 792708304966385672) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609030) (lf 107212987940894) (lf 8707908134668730171440) (lf 900803498022609030)) (node (lf 31338833158153) (lf 954857684640038952) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1098994317488193556) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 104466222252044) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854093) (lf 112163273293900) (lf 26939175854093) (lf 26939175854093)) (node (lf 2886000655) (lf 7822239241346715402292) (lf 2886000655) (lf 2886000655)) (node (lf 696403) (lf 116009885696042) (lf 696403) (lf 696403)) (node (lf 135256306680024) (lf 7674647256766074994708) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 117110136283283) (lf 83565568294936) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437233557518980268054) (lf 12483280954) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 614427) (lf 116012436930640) (lf 614427) (lf 614427)) (node (lf 3309867) (lf 129753110380600) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 936839987327336486) (lf 10000343173)) (node (lf 319523) (lf 12214255644) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 116011228561420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 8781587025672157134898) (lf 7453250302387237781643)) (node (lf 1053944578930204834) (lf 100064014286888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 116012436684880) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958121) (lf 936836692953399310) (lf 1958121) (lf 1958121))) (node (node (lf 88520417992841) (lf 1335422) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879686289) (lf 918833286473154612) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 122607358115888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 765702107344224292) (lf 3252619) (lf 3252619))) (node (node (lf 3691175943) (lf 954846689523728408) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 116556688949312) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056347) (lf 1044957723055947856) (lf 2056347) (lf 2056347)) (node (lf 3506491) (lf 1062977066146562152) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 1044928579018096682) (lf 10134560903)) (node (lf 125906229502117) (lf 1032220) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1004396184921784334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 792721504743063564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835723) (lf 12215148598) (lf 1044949469739221048) (lf 112711552835723)) (node (lf 97318390292645) (lf 927853678659469352) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 1004400584444756004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 936852086116188174) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 86871082516496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273753084066) (lf 918834384642506806) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827033) (lf 950373882530496562) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 936839992696242214) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988180) (lf 7822239225953552613400) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648939) (lf 113258154164302) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 9002641686692668473352) (lf 1827023) (lf 1827023)) (node (lf 3424585) (lf 8707628904894762926116) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 9002812838871671652388) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 113259898847256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192414) (lf 950357387037261832) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 116559171977244) (lf 936845484885475376) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 900806793335734302) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 950350790772703252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 846770197829599244) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431687) (lf 918844288233209928) (lf 113809185431687) (lf 113809185431687)) (node (lf 6936768500368374268044) (lf 7527172396562072010796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858317001) (lf 122608164323366) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800679) (lf 747678905762365460) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944596496389) (lf 79171280175120) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 102261024358458) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 122608701374532) (lf 5973286937) (lf 5973286937)) (node (lf 3490079) (lf 1062946279820984368) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3195245) (lf 9002947946860493013028) (lf 1089541)) (node (lf 8191075032088930599054) (lf 113254932480028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1004384090159480844) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7674647250169005228040) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 113260637044776) (lf 882803388063350834) (lf 2885787659)) (node (lf 57728186064937) (lf 98960341893160) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 122606687879206) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1062952875548573708) (lf 15906480301) (lf 15906480301))) (node (node (lf 44533509398543) (lf 116559172075604) (lf 44533509398543) (lf 44533509398543)) (node (lf 1360147563826954254) (lf 102266661453876) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 1728707) (lf 122608298573866) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 104463537209364) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283269) (lf 954846689523630104) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512781245968597014) (lf 109957605818432) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810643) (lf 129756533604460) (lf 1810643) (lf 1810643)) (node (lf 3211569) (lf 114361827065936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 1062952877293404198) (lf 11074117765)) (node (lf 1368227) (lf 524316) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1044957718492545036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 720654015100207116) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559941) (lf 107214463828020) (lf 9003074055346641010738) (lf 15944059559941)) (node (lf 1417261) (lf 102263037575208) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 129756533358700) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958065) (lf 738668407972724750) (lf 1958065) (lf 1958065))) (node (node (lf 114909770817679) (lf 684626310882066448) (lf 114909770817679) (lf 114909770817679)) (node (lf 63225610002451) (lf 927840487741177908) (lf 63225610002451) (lf 63225610002451)) (node (lf 9003002017000365523092) (lf 950367285326413872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 103365100175396) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 6641602569237720039448) (lf 12282175639) (lf 12282175639)) (node (lf 31339638497305) (lf 113263120072776) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321741) (lf 1071984268823871592) (lf 6510321741) (lf 6510321741)) (node (lf 3440961) (lf 6567788577942053109796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 83567380332568) (lf 936852087995236394) (lf 11208351879)) (node (lf 1026919682631049378) (lf 927828389891735582) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135164195684672269221896) (lf 116011094360078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059530792) (lf 882793497290637324) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 112711552835717) (lf 954865386523361338) (lf 1099005860212703288) (lf 112711552835717)) (node (lf 103915460059301) (lf 112158642372648) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 122608164306980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 747685509006147604) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638256168252833928) (lf 900799095143464976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 100064014368822) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 1098994319501459506) (lf 1728711) (lf 1728711)) (node (lf 3457297) (lf 792727003643379754) (lf 3457297) (lf 3457297))) (node (node (lf 88520954912905) (lf 837753097870065688) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610995) (lf 14228111444) (lf 138001528610995) (lf 138001528610995)) (node (lf 1585320401457348696) (lf 720657313366704136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342667) (lf 792723698129174564) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1044925280483213348) (lf 1335429)) (node (lf 1279072873654419468) (lf 954846692342661144) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819284126) (lf 122608164077576) (lf 12819284126) (lf 12819284126)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 548892) (lf 104466222546992) (lf 84122371432581)) (node (lf 26940786663433) (lf 918821193858514974) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 116008409301012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 7674638245168773726220) (lf 16846250155) (lf 16846250155))) (node (node (lf 711647915559436422) (lf 13423108168) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 7822338316140471222316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858284177) (lf 1044951123167608870) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023607) (lf 9002776801278559600660) (lf 2023607) (lf 2023607))) (node (node (lf 29139004465157) (lf 112159850332176) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 112162668904506) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 127558315638888) (lf 1777865) (lf 1777865)) (node (lf 3227941) (lf 103366039699506) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 792724797640802342) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 8456044572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1004393985764278284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1044909887320424456) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 1597480) (lf 1098976173398360114) (lf 10403029131)) (node (lf 3959791659) (lf 12080021544) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 122607493185586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735119) (lf 666610813934665742) (lf 8523735119) (lf 8523735119))) (node (node (lf 44533509398537) (lf 116559172321364) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 954862082686713908) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 1044951123436044330) (lf 64327135043605) (lf 64327135043605)) (node (lf 138004951548090) (lf 1098959680723943444) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 7822230218758660702340) (lf 86871619387416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 954875276826345536) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 134154580115572) (lf 1827019) (lf 1827019)) (node (lf 3309875) (lf 134153036365940) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 846773498377797674) (lf 13221798021)) (node (lf 29140078370853) (lf 954875276826345500) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 1099000914021089292) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 720657313635139596) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 98966986276916) (lf 127555966140472) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 116553870213160) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 134154579869812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709681) (lf 846770197963816974) (lf 15906709681) (lf 15906709681))) (node (node (lf 114908697043081) (lf 711647907975233552) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 12080382004) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 1062965522348212272) (lf 729111) (lf 729111)) (node (lf 3178761) (lf 1044925284241702948) (lf 3178761) (lf 3178761))) (node (node (lf 12282224791) (lf 6862999526919656341528) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 109959619280968) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241755165) (lf 1099009165123027054) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 8560172049193664806954) (lf 7305658333200028598407)) (node (lf 1368103) (lf 86869874638878) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 950367283044712462) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1071944681640542220) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401546) (lf 107214866989114) (lf 1044942878306795588) (lf 918828891648401546)) (node (lf 130304812884139) (lf 116556688949288) (lf 130304812884139) (lf 130304812884139)) (node (lf 1712209) (lf 1044957720103157796) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279156) (lf 87970862792724) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3422773267) (lf 9664004112) (lf 3422773267) (lf 3422773267)) (node (lf 29140480991253) (lf 918834387998048310) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 14161526840) (lf 2023647) (lf 2023647)) (node (lf 3277077) (lf 104465014456362) (lf 3277077) (lf 3277077))) (node (node (lf 972865490711134356) (lf 837753102030815256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224227824150620029098) (lf 1004379691844468744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 738678308946083848) (lf 876645) (lf 876645)) (node (lf 3457359) (lf 7674638258362913259556) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 936852087592583204) (lf 1335431)) (node (lf 1288081172555055118) (lf 86864103194652) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 21475369008) (lf 950373879711924232) (lf 21475369008) (lf 21475369008)) (node (lf 8929278100447367282850) (lf 7674593206973476683784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 900827138461597726) (lf 1062952877964492848) (lf 684626317392527492)) (node (lf 57727112241161) (lf 954849990877544478) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 1044951121959649300) (lf 15772278987) (lf 15772278987)) (node (lf 1639370194860933164) (lf 9002812825677532119052) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 927828394321764486) (lf 927853686511222860) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449485355) (lf 954857687458938924) (lf 7449485355) (lf 7449485355)) (node (lf 14027432081) (lf 1098994318696153126) (lf 14027432081) (lf 14027432081)) (node (lf 2023657) (lf 9002803822876323872788) (lf 2023657) (lf 2023657))) (node (node (lf 83418980840616371454885892) (lf 116557896908816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 116560715481146) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 130856850522222) (lf 1007709) (lf 1007709)) (node (lf 3162407) (lf 12617777208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 801731996895559718) (lf 2483200005)) (node (lf 10805821584) (lf 98962489376796) (lf 10805821584) (lf 10805821584)) (node (lf 125908377215173) (lf 116007872430092) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 1044938476770623496) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 8560172053591711318066) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 918834384642424872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 14966816928) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877774) (lf 765699907113009166) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 79724190736521) (lf 786499) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416605737) (lf 7822320306140008218676) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 1071979318270083114) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902529118) (lf 9002893894868871446548) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080579607) (lf 837753097467265048) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558581) (lf 13825065024) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1062965523690389572) (lf 2056403) (lf 2056403)) (node (lf 3178809) (lf 1098986071956291652) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 14227767324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 1004392886386851854) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 9002677717688710758412) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136196747268) (lf 900827140072210486) (lf 127556100358200) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 918844280247222312) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 950352990869733412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908913) (lf 9002812826777043746830) (lf 1908913) (lf 1908913))) (node (node (lf 97317584773257) (lf 9663905808) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213615283) (lf 7822257256844736544822) (lf 133603213615283) (lf 133603213615283)) (node (lf 581655) (lf 122607492333618) (lf 581655) (lf 581655)) (node (lf 3326217) (lf 792724804620124198) (lf 3326217) (lf 3326217))) (node (node (lf 31337759285257) (lf 810731502253277208) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559987) (lf 112158642536524) (lf 105016045559987) (lf 105016045559987)) (node (lf 794719) (lf 6493884492663606050824) (lf 794719) (lf 794719)) (node (lf 3260741) (lf 846770199440212004) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852274697) (lf 107212987154460) (lf 801737494453698608) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 98966650126366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 1062965520066510862) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 6567779557548658819084) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973579) (lf 116561319460928) (lf 1062977068025610344) (lf 1140973579)) (node (lf 130304007577765) (lf 7379508371979579588652) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 1099000915631702052) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662517) (lf 1062937482922655764) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 810727106220032016) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 127558314950712) (lf 2023575) (lf 2023575)) (node (lf 3424537) (lf 1062942981286101034) (lf 3424537) (lf 3424537))) (node (node (lf 2080612379) (lf 10201071640) (lf 2080612379) (lf 2080612379)) (node (lf 9224227823600260169882) (lf 122606285029384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 87970057486344) (lf 942187) (lf 942187)) (node (lf 3424597) (lf 9002803831672416895012) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 8560090981101837107236) (lf 90119)) (node (lf 12550660251) (lf 7822338305145354944536) (lf 12550660251) (lf 12550660251)) (node (lf 103916332548268) (lf 1004396184519131144) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925349) (lf 1062937482117349384) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 107214597963804) (lf 103365904629808) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 7379535385880762466334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 116009215361044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 846767998806310924) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 1597504) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 100067101294636) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 116009617260582) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 846766899831537684) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 102264245534736) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460787) (lf 900822184887844922) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385241) (lf 14161526972) (lf 5973385241) (lf 5973385241)) (node (lf 3408159) (lf 882802294725836848) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1044939578161299492) (lf 1335443)) (node (lf 105014166282391) (lf 4295295004) (lf 105014166282391) (lf 105014166282391)) (node (lf 614467) (lf 1071972718918615048) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 846773496096096264) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803498022609028) (lf 100066497314856) (lf 9003056039848619868208) (lf 900803498022609028)) (node (lf 57728185999397) (lf 11543085096) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921869) (lf 116009483894820) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 882808890453426188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 954876381639639118) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449436199) (lf 819754094670823476) (lf 7449436199) (lf 7449436199)) (node (lf 942163) (lf 116011094589482) (lf 942163) (lf 942163)) (node (lf 2056315) (lf 8707664924895688933396) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 810731499300290584) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512781245968695334) (lf 918844280247222336) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1007643) (lf 122609506697296) (lf 1007643) (lf 1007643)) (node (lf 3326251) (lf 134151156957240) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1044926379994841126) (lf 11074084997)) (node (lf 352291) (lf 100064014286876) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 122608298328076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 94568939765804) (lf 9002947954557074407474) (lf 1155085)) (node (lf 1053936882281627786) (lf 102258876825640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 122609506451536) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927441) (lf 1071944681774759950) (lf 16040927441) (lf 16040927441))) (node (node (lf 97316511015049) (lf 1597566) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879678096) (lf 112162266251316) (lf 11879678096) (lf 11879678096)) (node (lf 8117540287063797563540) (lf 116011094638640) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3260675) (lf 792723705108496420) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 83569326489624) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 786496) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 1062965524495695952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 1099005863165591656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 1098971775351849002) (lf 11208302727)) (node (lf 125905692565637) (lf 837756396002148382) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1004399483456716814) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760168) (lf 801728703997820940) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95117487743109) (lf 13087719478) (lf 1071971067906097208) (lf 95117487743109)) (node (lf 103915728511147) (lf 954875276826345512) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 116009483042852) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255332403) (lf 1062952875682791438) (lf 8255332403) (lf 8255332403))) (node (node (lf 7674638247921714299016) (lf 711647914417700880) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 954863182198341686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777863) (lf 1044951123972915250) (lf 1777863) (lf 1777863)) (node (lf 3293453) (lf 1044926383753330726) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028832560988168) (lf 819738701508034584) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648923) (lf 13825458254) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 6493893499862860808200) (lf 1826975) (lf 1826975)) (node (lf 3457353) (lf 8781415881189735350308) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 103365099323428) (lf 1106053)) (node (lf 10478164980977407000588) (lf 927825094578389016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819316918) (lf 116007603994632) (lf 12819316918) (lf 12819316918)) (node (lf 1925351) (lf 6567779555349635563528) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 116561319460892) (lf 1044931877552980016) (lf 84122371432583)) (node (lf 22542605918217) (lf 109961766567966) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 950352989795991572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 8560054939110678544396) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 927851487487967304) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 7822320301741961707564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448525) (lf 116011228774438) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 6567806583544469602324) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 9664200720) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 12482773050) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 116012436914256) (lf 14564368585) (lf 14564368585)) (node (lf 3522847) (lf 1071953479075741744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3244397) (lf 8781695104366632828964) (lf 872488965)) (node (lf 8191210140627843104918) (lf 116553870016540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 116009215295500) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9002812823478508863496) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 116559171977256) (lf 936846584397103154) (lf 2885804043)) (node (lf 57727649128457) (lf 900818886352863272) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 116009886548010) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1071960074803331084) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175837705) (lf 116561319559252) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 837768495193604148) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 950367284923760682) (lf 1990867) (lf 1990867)) (node (lf 8255266875) (lf 882786895388934164) (lf 8255266875) (lf 8255266875))) (node (node (lf 810731505810817156) (lf 10200776728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 13422362688) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 129757338910828) (lf 1810635) (lf 1810635)) (node (lf 3162419) (lf 127555966599272) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8781532975879558823974) (lf 13221601413)) (node (lf 1400995) (lf 918844280247222300) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1062965519932293132) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 6493893502061884063756) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 98966986031156) (lf 9003083062545895768114) (lf 24740957921293)) (node (lf 26941055131685) (lf 109955995140136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 129757338665068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040730801) (lf 846766899428884494) (lf 16040730801) (lf 16040730801))) (node (node (lf 114910844559503) (lf 684626312492679184) (lf 114910844559503) (lf 114910844559503)) (node (lf 92484965266054652776169490) (lf 954862083492184116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 729171) (lf 1004410480854859824) (lf 729171) (lf 729171)) (node (lf 3326211) (lf 104464611803172) (lf 3326211) (lf 3326211))) (node (node (lf 10671546515) (lf 7822194189957278826520) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 927851482857455688) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 1071986467847127148) (lf 6510321693) (lf 6510321693)) (node (lf 3473729) (lf 747687701855387684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 810737553325326360) (lf 1044938479052324906) (lf 13355835527)) (node (lf 1026915284114751620) (lf 954849988058611742) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 122608164126734) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1621353596925313064) (lf 936836692819181580) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 774698310208405636) (lf 954870335869190202) (lf 1099008059235991608) (lf 774698310208405636)) (node (lf 95119232770189) (lf 113256140750888) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 116011228758052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 765699907515662356) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 918813493921382416) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 109963377180726) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 1099000916571226162) (lf 2023635) (lf 2023635)) (node (lf 3522833) (lf 801734202898137130) (lf 3522833) (lf 3522833))) (node (node (lf 119307280490633) (lf 7822257240352062128152) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816351084699) (lf 1032288) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348688) (lf 666607515399782408) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391821) (lf 846773497975144484) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1071946878650089508) (lf 1597573)) (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 122608298295304) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 6494001586253917896712) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 1597468) (lf 882808892869345328) (lf 110510650499205)) (node (lf 57727649128487) (lf 113260301500446) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 116011094409236) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 8707655913298387664908) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 13423370312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 1044957720237375526) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 6567833605142233874452) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509573) (lf 918813497277120528) (lf 46731190509573) (lf 46731190509573)) (node (lf 846776247694688404) (lf 918836587021303866) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564270233) (lf 129756533588076) (lf 14564270233) (lf 14564270233)) (node (lf 3260709) (lf 882803394237464626) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 846773498109362214) (lf 1409392645)) (node (lf 88521357598865) (lf 810742494416699420) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943859833552900) (lf 950352989259120652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1098953083654176776) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 10939777064) (lf 1062952878098710578) (lf 11476770955)) (node (lf 3020251147) (lf 98964502642728) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082829) (lf 14161281080) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538450182222) (lf 846758103335731214) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10035389090457605750796) (lf 116561319805012) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 98962489475124) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 1062965521945559082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884832141406) (lf 936852086518841364) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 954862087049461892) (lf 711652312464211992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 13690830912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 950373883738456132) (lf 2056415) (lf 2056415)) (node (lf 3326259) (lf 936856485370658884) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 8707655929791062081578) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 13690830876) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503794375) (lf 950340894765252622) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 6567707499954620760076) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 107214464335924) (lf 129754989428792) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 6442975272) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 134155385176180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941713) (lf 792711603501269006) (lf 1941713) (lf 1941713))) (node (node (lf 97317584773261) (lf 79167521783824) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816619602099) (lf 98964503003188) (lf 102816619602099) (lf 102816619602099)) (node (lf 974931) (lf 1062972119417978928) (lf 974931) (lf 974931)) (node (lf 3211529) (lf 1071946882005975076) (lf 3211529) (lf 3211529))) (node (node (lf 12282159239) (lf 810731500105793560) (lf 12282159239) (lf 12282159239)) (node (lf 1414197357163462698) (lf 13422805064) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832804045) (lf 5239505895649074839560) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 6494019616045590200356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 8560226092389193351210) (lf 1122313)) (node (lf 3691323431) (lf 94568603549726) (lf 3691323431) (lf 3691323431)) (node (lf 128106595147913) (lf 1004417075643023374) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 1098966279404814348) (lf 1908965) (lf 1908965))) (node (node (lf 918828891447050372) (lf 109962102112320) (lf 1062957276816310340) (lf 918828891447050372)) (node (lf 130303739125901) (lf 786472) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 1062965521542905892) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 103364831641620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 79173293244432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 113261912113206) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 14966833208) (lf 1826967) (lf 1826967)) (node (lf 3293461) (lf 882798996190953514) (lf 3293461) (lf 3293461))) (node (node (lf 972861642219094152) (lf 900803493190172696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029082) (lf 950337595827666952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827459) (lf 765699906710355976) (lf 827459) (lf 827459)) (node (lf 3211601) (lf 8560081973902582349860) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1044938478649671716) (lf 1597575)) (node (lf 1288081172555022350) (lf 10603446300) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926222979120) (lf 1044951121154342920) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 918841536971112478) (lf 1071960077219250224) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 10603986974) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 1062965520469164052) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 103363488710668) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 927828394254614662) (lf 13691543628) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 11543511084) (lf 3288653839) (lf 3288653839)) (node (lf 14027399313) (lf 950356289807319082) (lf 14027399313) (lf 14027399313)) (node (lf 2007273) (lf 801722101290909716) (lf 2007273) (lf 2007273))) (node (node (lf 83418980840616371656237060) (lf 9664462864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675319459988) (lf 954865384040333370) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761883) (lf 134154580099188) (lf 761883) (lf 761883)) (node (lf 3162411) (lf 107762877497400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 8560090982201348735014) (lf 4630683653)) (node (lf 88521290481808) (lf 12080021532) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111478853765) (lf 122604942196748) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1062952875280138248) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 927836092177694764) (lf 8781532982476628590642) (lf 13624270987)) (node (lf 102815948431499) (lf 954863182198259752) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323589) (lf 14966833312) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960233) (lf 792721504877281294) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520417992845) (lf 1597536) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416605713) (lf 900818887963639860) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007206597) (lf 1098994318964588586) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 9002947938064399990804) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 83567179005976) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813353) (lf 113258154016832) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1062972120760156228) (lf 1728667) (lf 1728667)) (node (lf 3277113) (lf 1044949473497514064) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 878304191582781456) (lf 9002812842170206535722) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 116556688949276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777927) (lf 950350790370050062) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 738678309214519308) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098436) (lf 954863187500105782) (lf 1044942872669356088) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 927851479636181032) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 1004396186398179364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638077617) (lf 103363622928398) (lf 15638077617) (lf 15638077617))) (node (node (lf 114909770817673) (lf 711647908646338576) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 116011094655026) (lf 974871) (lf 974871)) (node (lf 3391755) (lf 91270202982438) (lf 3391755) (lf 3391755))) (node (node (lf 48932092846101) (lf 98966247473176) (lf 48932092846101) (lf 48932092846101)) (node (lf 105016045559979) (lf 13691240524) (lf 105016045559979) (lf 105016045559979)) (node (lf 778319) (lf 630578718380752904) (lf 778319) (lf 778319)) (node (lf 3293509) (lf 7231889378995314442276) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 10939072540) (lf 846774598292095024) (lf 40134926016521)) (node (lf 127005875298439) (lf 810734802801426462) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1062972117136277518) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 846766899294666764) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080514063) (lf 10939531328) (lf 1071986466303623276) (lf 2080514063)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523123217) (lf 950352991003951142) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443547861) (lf 1098966279941685268) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 7822239221555506102288) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 954863185017077814) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002143725928598) (lf 129756532932664) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375389) (lf 1098971778305130538) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 83571339952152) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665325) (lf 1004392885984198664) (lf 103916399665325) (lf 103916399665325)) (node (lf 876611) (lf 103364831543304) (lf 876611) (lf 876611)) (node (lf 3359063) (lf 801730897383931940) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p29234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f634a85c68e8b210c4174741907a2124411444d8852132c226461f884618bc29a8436898f092c028838f04e512e626384b90b8d09a616684231839099e13382691c52092c3a282cd22aa390c211861f04de09b4016804d00a2378c6f882d105be388c7238e3b0e821a341c88e2d1c963076357862f0a6a307230fc745059a4554721842304ce09a4714861f0c8219147238e4b05be0b4c6f18e231c76013413580b7071e0e0c6f88e2d01ee14d401f8c1d894a387421b47458e8a38ea3d7c8470f5d2a962e084d490831ddc420482b8cfa192c34e86031056211c40c483f88521132419c0730afd1eb641b883e8e8b1eb472582691c52092c60e8deb071e37c47198745009a0c1413791550c76390c7228535055a45ac55247459bd60e0c716838f1be21eb472582671bc600dc41991551c86108c31785351c3a10dc25287450966391c320868d0d5d387637287498fba1d2441f86f69bd7099c8b08e431bd61904723826b1bc6134c259883315fd09ae125804d060a09aa6f5c24b04da20ce17687448f5b092c32287451c760e44176826c8ecf01b4142474d90921eb23a2ce2304d238a48a0831b0e8a01b46f547459c4609a4714824b22820c74142865d1c91099e41982cd04ce392c8be874c84cf0db4125826704e201446f88013106638748bc83d304d20de47168e3b06c60bb47204267906645c441982cd0c8246041348e470c8a392c3b382670c3e18141b691611c86108c125803b09661a7c41787450fb610dc8a085330a6a0a146f8801b036d20ce1b682691c52092c136826b0c820134723917f22391d463a88832a297211c3ce4e1d848e388c8a582491c5a091c70e8e22a303452c88e517986da09a4714824b22f20b34136826b0c820134723917f85be378a8bcc36d049645e4320826d22fb0c1c71d51798e9a392c88e914b1c461d9c723862906da4584721916922e3378c1828e3aa2d302b425991470579458612580550c8e09c28afc6290d4312cc350511d8e9a392c1b6824b04d601446f8837f1c651d9e723836d049619ec33f8e2322964474135474d9c8e0db4125864504da09c4016804d00aa01446f18e431be21d3433f915e8e9b391c31584b308461a7c41788310e8a1d343ed8767086e066406e80ad22bf452c711481f8c061d4440f468b8d121a2c2e34e41a2820ebc720514b85da38ea70ec36d0496387430386091c760f941b48021059138761b6824b04e60044009914b06d2185c1644741809a378c00882691c52092c16f8e3b1c8e0f948b442698496457c71991611be209a41b6837106fe38b471d8e4b0c8a09cc009840707ba3902134d1611be2457c1258e1d22aa390c134917d1c8245c4137800f050a0a0432d83a1075e3914716862502e238ec1c88e4b0a6a1b943a08352a2e345846f886451c96457c70e91550c7612248b8861f0c0a4594711917d1c8600fc211824b05060a1402c806d1bd602bc72083af1c5a05c4372800d0dee45e439f5165849645ec13786050c0e45928bec26922be092c12382491c4638b48bd826f0c0a181c1418357058945ee0078011050a183c1634269a2be4554721824b04da09a41355179908e20ea3a0c7af0e8220ec37b51778d1a0b1a8bac171069d1ece3a487b29c3b390470e8e4b0db238ec723864522be092c1c882730022013402a8de31c86134c2598aff05b2388c1ef82c28f7b1ebc42387bca2e710a402a8647089145c629985351c8645be21480550c8e112a8b4c68d0591387670e915f22d238b471d916d870610228b5c5910a951dde3a687768f3f211c3cf5169848a45846f8915f1c6605c437283a306a61ebc3a0883b22aa390c31785350ded459e32686668f6321243d8448f84920a6c1d1848f00120d4a8b2c28522c700641635161a2c20e3c71d516180a2457c26cc24b04d5134e26c85af09a5457e17c8e3aa2bb126c26a515b906245664048766a2af1d943ebc8430fb5101e376836884d301446f8804d1bc600b400884230496181c30f86410c8a09a47238e4b096614d421b87d70e821e7c1638e23048e19fc05682d9057a0f4c2038e3aa2ab092c02a864704dd454e29a89cea2a320bc3cac8430f29453e316803d04c1453634b80c30591452e1f28e3a8ec31d843eb80dd033210da40dc7451036180a8a4c693058d451e34f879f108e20aa8a2c64b0ccd047642787848237046c00c811ca287197434386bc8fcf20e43f351419c3a38a418c8e22a27f0a5c1458e14a25717948954d4f816e0ba40774d4d9a9e35342bf4c45988a311c2bf513d8d2a0b1a399c7330e62187289dd11b046a44e6102802a891f193413e4489891e159c24446918852150c321844c8d1f1a4434785c6a26f165c0fb51358b2e07e2899c80d0cdf212c3fd466d8cde17cc3365131840a0312897c5cf041e17ac896c7811096203225ac493096915662af85590e6d44ae22a84f0a253125c26751279c2e389414d8e2aa24b1a4c16551238f0a213c3bc51218b3207e288fc7370fef1e3440a885483f707fc1ec41f183f615ac0f843f58fb221243fb43f387ea17141f9511d80220b1a88dc1cf040608d288cc5e303fa444288bc207045d44561de834b0751444e2ee85830b9617b2888c1c30435443e2e68507096917a62c585e8a21b02d405c85c6a21705f41b3510984860972883c04b01e1) (ReplayFast.packedGroup 6 0x1794279436984a20da21b5c25106d50d9e128836686c709441b1436584a20d92885c25122154a9e0e691208467179c119422d8bce08b288bc5e7222d08be2f3822e8463179c118522f881648ba8c1c24d23054536127914ca2cb0b948b2511b8bce446a952c1c703e54a8e2ca86790e4908d62f38234a543115c2bf529f8432169426f529d88aa1454246529b803606d22f4c1bf0b1617740f391f90bd14a6624b84d4a52f010c04e5295870237ba949c5e508aa15fa239c66308e54a461bf8381201d4a3e0fa81f90346487a102c5e704094a3620581d5076d48f62ee83c724791f6e0fe82108e8b1d143ed528b839a07da8dec5dd23794a26083810b005517b62ee85eca50f178c0de821aa50b174c0c891e4a40b092c9025283a33a1062940c7c9083947fe2c191fe8fcb21143f2527fa3f2078293ec417248a079a3bec77d108a1f3420d527ba3fe154c8dd52798b1647fa93bc1c9046e026c0f95275878648da8ffc1ff0b9e177439691ff0bd949be39691c2a3671c3c93787c3a4da46cc3e152738b9e1cb40ff91afa35e49c62aa8553223d49be396920ea4db1cb439bc5e10e6d49ae074802a8a73149429c526981a2084a933c337154d46c60c891b0a33f178c8cf52658b7615fa931c7810f951eee3c488450f7648d2916c5d5245949861258398a4bf178c3c29258a4bb0664108524d873249341cd474b801a20243a5525b8b9e07f4900c5e3240149661e4841aa293093c8a452578c6a187292ac1bd03c9494e2a18488a4a314940c2853aa49f1b640b6524d80a209ba888c5e322211f562bd81f28edf1f543b7524b879e0f244e647f3909e1fca8bbc04301dd07a6127917683c307a42aa81e0a493169c2ce8210a48f0794922d1f70f99490e19b9088a47f14042e785dd092648fc3b5876d109e20e43f9881109be15442f552418aaa154c1d645458a56151291fc0d109f604da8c9c52b232548f60df91fa9027204c40a87d1246d48462c39210a47307242f38237045a07e40fa8107247148ee32d8724a24f40ec1589126a473068490f5237866e108291ac277075948ce289912a8f5720e43d55231832208428d0c5e3234115262958548a3db178c19d80ff23da107288fc5e1223d46ee2f091ba834b06b40d2802aa45f179c0ea82070469481e0ff9206a45b0344107522b892e171a88fd11f043548a62c981f4a383179c8e0519f8436467c20f522789ce046a912d19d0839488e04d9134a44307fc8d3521f812a023c015521d8b2e07d290dc84b0f851ee642787b88fff213c3ff8560a433474420f52178b4e470a3e9c7d50fa5485642987f590721fd2909c07d03cd48460c881e482e70e9c1d6817306a9483e1a581fa8a9306ac2a4520d86ae0e6a905c52f0b8d482628b84f0a40f063c10841e380fa078a902c63b04d9480e2c485090bd52136427884d238546f62e791bca34f1cb48ff47858f921f4442788150f0a204c8d351ff8bc247fa900d1bd037a205c10d878f8faa1e3a8ffc80b1026213c40a87c1109a1f441ed8739063a10728fecf9d1f6a0df47a651fb8b9e162c8de81e523f3203c8fbc8450ef947d638987110c3946d639691b50fee470a8f3c7c90fa2213c40a87851026086c2cf85eca343468410d51b9a372470a8ced19d1099475e2f085cf23cd473e8eb8784a2d714ac8b5478d8f1a473c20e51f38652427a8f8c52b0bae15228f7c52b0a91151621c8544a36b070c8da51ed8fa246a410e51eb8a5615128f4c8151025479e2c591d30bd947960ff8210a3c708448ccc7810ef5448e0fe81bd2332086a22cd12303c9029e22c857e814b029400780a6a3c30cec20e51df8676105a8eec5e301fe087a8edc6fd0e0218728d6c1910a4a46b28ecc59903e946be2f091aea3af213c40551af8bda202c4278785109a46ba8d5c599235508161028107045946c62c385252361475688991d38836474640991cf902a1f428e6c80b2397213c42651c98e2a07548e3c357076d47164059112a38717843878736a383102c0ea9116a37f17842f685530e6d46f62c585eca3771cdc8dcc84d109e1f2420d51b788aa12328dac5e30402086a3fec8450ff944ce29285830a7644cc88951b3909621428d8c53b03ca1fee3fd884b0ef546be10d855f0e6d46b629d87fd108a1e0c10851ab839a07d28d4c8150f19469e2f685550435469689682108f03212c3c051a3a232468620d919f8f0a467642787c8a33707f488c91998422465e3c2884f0efd46560e4911684bb010412e51938bae10e42a35191816e45223cec0870f3a211c3aa4287849a197c1434e238e26388a8c7c61b0c1e019c142518d809603da8c5c0b701dd46260a080ee8e9b1d343c951878182171a07cc141068d03d607a801101f1458e32e869322c60a228c2c68d058946061289180a307196c3b3518182fa0e34203517f845210328bec0bd058d45e621184b3086d45c62e3910d097603da3efc8090fbd450625e84cd0b8d44760be8e4b809606ba724c64d0cd5391e22c802a9c8b108c29a84349c87094430786170512006c1b54e4184a2006401082890c220daa719c0ab024a0352716c58f0afd38a60298543036d0a1e03982869c47197c2bf469180a61a42412c843104937c6105820900551d8e42487628e7f1cfc0064deb8452104a6f1c20907ed307612283a306a1)) (q (ReplayFast.packedGroup 6 0xd963048364a73319a49cbc7ed0f354e5610382308ad715ac2bd848aa6674ccc888410d88ba043427653938406073c11752bb8b964aea9c8d325086548d61019234a71f19a4043938d8eb6209a9c5c80d23794e260df9360a70f06fc4235385808603c29c1c4f90926138295ac1d3256911660c8858703fa11628d8c5d3037e46c222cc1c308b244429c0c7950ec94dee9bd9383270241529c1c2cf05b63a329c0c2d51d254dee7f7937b1fb94dfe16782dd20e14df616b909ca6f70b4473f529b801e4a6a9bcc05126ef19141395375837a1164943537380a620fa32cc59d0bd9195e32c86570afd4dc62e5853aa6df043c11641e5837e07929b6c4310a714dae17b81e8a6d30b0430e536788aa144c246536583864d8e422841aa6c3063c4235347831e4d1a9afd1f7242106e603d81e0836706e400981b2906b141c0688834a6bb0644423535b8b2a19e424253598a3a059a9abc75f0efd00363f0800ca6ab013407744ab89561d7a9a9c0bd00554d460b184d0a69f06442e981fd269b46948de534ba25a46f29a4c37107b14d1e1e081e4a68b02dc1635343a2264d0690b880aa67f143c277529780ce4a5a99ec049107d08660828218a67747a4889533980fe04e299bc5cb0bd54cd608e880b10314cce8e791128fef1fdc39d53318caa18dc30e532f8d2e030c16351af84021cb48d7532d8c7a1a1e343861ca657455c219532982020862993c26f001e0a12992c7e10f354c8e31f8448a64307f410d531f88c215fa976d2ed04314c7607f821ca637047410e53198c86111298bc7db225a17b298ad1e90bd94c4e0e580a0a62302cc077530f839a07e2986c45509d54c2e102884aa61347a42f753078e221bc2223c04f088d15f62be81f4a60b170c26a53038b96160c2818431256d4c06086802aa5774aec29d52ff889618fc26a52fd80da0a22894c50f22514bee8e785eaa5f30d8437852f78ace15ec0fb52f58b3207da979c647107d4bc63fa8810a5df07240fc52ed8aba137a975c4f923cd4ba621c9162a5cf013c22452cfa59e214a90ad2150e794b1e28992c6a5cb1f9423652e380c6027a053c7f50f1501ae03580a6a4a31bcc92852e18092010c26952df809603ba96ec7fb03c14b663f991cb25b14b6e38b83590de14b6626e92d78b461cf296ac5a70e6d485e08e91cb242e4442969c61d25a3127435c84eaa59f1fd427052cd840e08d2965c0bd22914b2635a873aa58f115427652c589361342961c049088d075e24c85c683a3075c0e852c18b9e17b40fe880b023a086295fd1cd0bd94af629c92bb8cde20342f652b989c6485439c52b78a7219bc40685ea8ee31dc442a52b5839e00aa959c233256308b4103840ea55f198c392529f8c8611223a6c49709d50d0e884874d06854a3e24984dea46b073c0c152098cba0a223f1c74b0fc5480e31c8448a3f701543238272a3cf124c26e51ada3d647bc0d68448a30b47ac8bdc053089145e624b84eca2eb07f494351698e2a1c928b1c455090917a61e385e8a29f028c02280490a9544fe02280490a8d44ee0eb913380d215fa897c44123d5448e14f8fa29c3b0a9c7c141d183a200aa134c37304d11d862118760909f177c94f484b8b264a3a424c62b22d1211e2ee91fa908b17748f345e38bc6448a421c5d323591e162ee878490730dcc70e48378bce44ea41ac5dd225d20b638792349053172c899481d8bca482240cc5dd24050976319825c902b093c8c248098c5645e2403c24f22c5201614a913e900709248ba4801849e45ea162c24d05891fe6121914e843b178c10e45f18bba17c21a9c24906a50d46124835086ab09241aa434f84920d3a15ec247057910ce2118432886b108c21a4437884610da12dc24304b50986121826089bf177c26f453b8a4a14ea29bc5250a6d17be2ee85ee8433178c10c421f8bc6087a39cc5e10e711cf62f0873c89cb177c27244e38bbe138a26ec5df09b913862ef84e084bf090c12f4259848609623b8c8150ee11d0e42187428eb3210c3ac47d990921f623c9c8490f251fc6424882c8fdf20e43f847a990721ea23b6c8390ed9018642280608163212c05847c790961fba3afc84f0ebd05de42781768f83213c3e0474f8f8e1d3a3f6c7c710511f863e387e088a7202422947eb90121fe23adc8090eb51efe41b87be8eeb20dc3ba4603908e180a39fc8470e7d1fa642388348c07206430147e3903a180a2d4c8050b511dc640385a88ebf200c2d445619002158224ac7eb09291d4e3f484948e9f1fb424a44538fc6114a0bbc77102ed02c63af80b080c31d4c030400d8e9e00323a3c74700191d0e3a1800ca55b193413ec24504f9086e2f1821a8bd717742f545458b1e175c2a252ab839208ba39dc5e10e7549de2cb9276a32b179c8ca461f807e187a8bec24f22f91d9e1268766a323093c8c8440784a2101a89ec24f22794496127912484e7092c1394271849609c2222c4290889112e214844a8de314bc37841838a62060a136c24b04d909be125826e8513093414442c3849e0b0a142c24d05090a0e126828285030934140454d8a5615322a3c52b0a8d152e295854a894710b425144478852111a224c429089113b62f284ec88c310ac23042cb849e0b2a954c24f05890b2612782c8858f093c16344ef8bca13ba275c5e509d513c62f284f089e7) (ReplayFast.packedGroup 6 0xbde1818c49182a33ec4558c2d05ee3182570c05d04f90bde34985e50d7a192457080b7224a2ba41b682cd006609643cd87ed05ed34f6235866885ef0bdc2ba85770bce34f420a83eb077134f66d78dd31b5531866248d9c985b0cbc187830d0bca179c63080b3023e046c036813f195a0c646584c1598920c0c19788ab0bca179c60a830f061a31840598c2d023e301c0368319180531862f28c35228634f4632831918c134f618d941a986b34f418d8c82985b17942f38c2c982b31241818c1505ee314c5fa85e50bce450c61a831f185602f46e54c1598920c0c19788ab062e02dc60a4dd38c5a199a686c5e50bce372a60ac5e50bce367460a8ae91a1a0c7c6378dcb80c6047a624c3031892372c190832318de17942f3811b027e503c6564dcb86063404624425b8c4e192c9cc825a9b7f192c3344d018bca179c18e8321064634046328c5580da02cc08f4c518a864dca624c303065e22ac1868321064630d4a078c2a860733ec45582cd06da15cc2ba85770bce15946a483030f221e6c8a5875118aa0bac1748c51188a18b46df8c3515d2314c33e8415075e0e5c1cc8c510b6a16ac370869f189613542568691189136fe17485e71b7e30ac02f832b18a62b8462692ad074210526dfc5e50bce32861a2811a98ab35242f285e714d6311c69686cd1b660ca4a0a8c7294d7179c5358414985b04f408d430384860b3412e825904b600cc01e86270c6218b46e58ca1060631245fa8c2d283a3152650cc251942374c6df941d8a864fe26e5cdcb06063132a0ac141023529ae535841299f722ac67d8c3319be179c654823d02ae04fc670831b18b933ee4558c3305d23384a0a940f18ba2ba41918cfa95d31794574541585d217942f3941518ba046c09f8ca8a82b336c18f8ce095d31a4ca104ae18bca1a4c32a86bc92d302f489248ab91560bbc1768c42915725a44558c4294db07f42e7820e915729b44b4941504ca098c12585b90b6a15dc2f385ab0aca0c1c1c18391071e08ec11e8c51030647bc04d808f028a057c22580c518961354624802b095a22aa536d4150aee179c2b28a6d071e25ca536c969188525ce0fb823a92d30c1417d8d49282a5074a13896912e529ae2dc85b7284525a65368a6b060a179c574896901d608f24b4c5e50b7216dc2ba856515c225bca0b85cd2852148433c8725071646bc1fd8968a85317942f3811b18ed2ba62f28971027e31ba570c5730aca05440ac813f18ee13f427c942915b929b62f28af112ee0564075813f15c22bb2535c5e50bce29b44af815901d604fc5358ae189f231da4b9d427283a50542f285730aca2bbc4b9815102b203ac09f8ae918ee13dc57094298cf21232a13d415024250962f3823ca7c31c0c9f053378b064cdaa11c35707f5507618d941ca843197435e541f895a2b72a0ec3051a51506e18f8d00a833018c08b54178bca25cc4b884f912dd505661882ef05f632c4659831d19a632cc18d831918b232b4a09c65d0ecd504601c8258a81f17942f380bd00da047a876d0ed1afa35141518ce8a2070dec81250eda1da354c1538ce0a1db0a7c1568cf4a04f406487682a321250e9e813837d22050e961d3855f0749503615182a91c49502e2ca859901455026039806d09d94546316940522a21a7aa03c64b0c4e4e64a02c039221117ce2f985f90d3d500e04394018fc21d729ffc6b50e714ff622884fd09bd42be37683669e133c24798901306ea42ba792c37b06e23faa784cf091e4a0dec8024f0986de0dc478453d580ca07ac9ea53fb8d76116c27544418bae125c28786a90882133a9fcc47f0c72012422553e18b3206ac8f893e10a954fde2c484fd0bd54fd60bd80bb00554fce191832b20714fc62c485f09057188441553ef8a2e0d1437152d98b12114427e86b50be24b6440551cf8aa215742f591cf04354fb642988550fea47a426e85510bd54fae2c98095035207ca9f4c5cf27cf474c2f653e59d263fbc170909ca7c74aa416580b7062d30763728c1ca7c31c540e693df8e4a07dc9eec0490c7211fc22453db85de013407b53d982a2057c26850b584ee410a70ad0b5202a3f5414c8e14a16b42d414682a51c3d42d671a828f208d385e70b82a3052e0abc7054e17a16a0aa41488e16a16b42d470653d7a03e3aac16d909aa7ab011405153d3837e4d729e2d3d3278a3a3416b8e7ea78b0b649e253d39d5a408416a9070a7a3004401081b0a79f003c00d81b0a79b009400b80f6a037425480d82dd21e14f2e320826ea7931dbc40b413b81a204ea9e3c64504d94f161708fdca787013426c5049a07a41241bc8f0ca7831e0410653bfa25a084a9dec69325514eee16b8efca16b0a747e54f29a696481a78fc021036d3c0e78f8f29201a0dfc7814f2986fa0dec7944f1fa16a3c7c1c08ffea773190413652fd809606da10ac65d25f90836106859f04294ede27093b58b3617aa9d9c5cd0bd54ec608993af822200aa9d6c04f016603c29d5c8270cd14d0602880550a8d0eae9a085ec8493091412483aaa75347ac8f78053035d1fde3fb9118a74f147c8b953a59c460a2241bd11b274608d441b85c308ba13b29d1c57b03a613b49d0c49f00554e7e27884ef0af6170c11a51938b1e464a7b4c31f1ed14e76025804f0a8d4a269c9928922734e4c119823103a644e29cdc0b30231))) (q (q (ReplayFast.packedGroup 6 0x196c033828884ff0bdc2ba85770bce09fc1ff84131aee30b417c86fd19e2305c1dd4c2d8aea15dc6848c2d07060eda5f9ccb9055a0aac6864a6b8aea15dc1dd83b917e629aa6c6c2af17fd305e15382a51b562eac60b46fd9aee33c414682a7054a1bf26abcbc90d6a2ef269ec65d0505344665682931971340e036828098cb31946818c0b051e3382632cc6505160a545ff4c6598060a8466d427f84fe3622622c67d0d3d30b66a58d7705260aac15686fd98ca3442175c5e7047509fe53585e708260b0420a835705ee35cc69e827f072e0e6c1728cb30e3e0ab4665427f8bce105420983570aee15d41dc8a6b049e0b0417b85b50ae616ac2b28c451a120e6417582e9068a1b8436e87030dfa1c0426a9373185a121413f8d4d1aa3354415882a519e9354661082a717fd353602280a09a7b15dc2ba83b915d20bdc69e9425188a0d146844c45849e16dc2ba856504ca0e5496d8c449a7b15dc2f38565072e0e6c17882e5284a1c7c11d8d398dc6057c0fb4d338cb630b2686cbfd1756332a684d0ed1a6634246a2828d054a3432699d0ed19c233a414982ab19b62eac5ff4d0985160a7c1508d0917563042686d0ed1a062eac6054d0180ce0a12632c2830502196c0338c20986b019c1404c159a0230d25d5c0671103196c14245db863a334a255c12307f3016c04143039102487c4ab42f789560c0c17b80c707f22eac18685db17e7179c1f5841297570c0c5f98a6b068a2eaa5f9cbf3068a50925f9c2eb07f20bdc1668ca917e61b346694bf3999e19f460a4baba84a32fa373c589175512ae2558c070bb70c0c6c444ab98ca176c2ba857709560eda2edc3a105ee0fe4166836d0bce3394a0887970f7e08ec0ec83d11ab912ae2f3841307a60c0c53583a118ca0fe417b82cd06da176c2ba8577072e0e641dc8185281e50940908ced17e631bc01c941101561e443cc87af22b20d441a780d901aa1b9c0ba84a50baa0844348877f09563632650c67d22a131961818cbc982b1b848a884b1198d301e2f3841487f3301c18185b90b6e305453583f898ab173c2c483aa982b301c131824b06060afc60a8c2507120d6c65e8c55116a00aa62ac5770bce159411d823d011e07da612c5b90b6e15d42bb85e707ee0ee420a4c158b6e305460382c104ca092c2ba8565184a1bc4622d23b185b0a1400f861c984b15d42b2835724760a0a60acc07060616e42db85750aee179c1c583fb07ee0b9420a83b9281e2ba46ce8d49064631ba603c3031156362245cc10504390c0e1ff88b906060e3c2f285770bce1594209811b197e08ec564c14503ed22e618183ff05ee031c2dc85b504960bb41c18391071e031456488b914652b262ba85770bce29c457c8ac9236a2b04537c413076d22e62d5856523de2b642f388b914ea299c8ff8a6e917315dc2dc818303fa173c56c925b0f0a10746a888b924e62b2a45cc5770aca25dc4e588b9243e07da181c30307fe179c2098cf086070bdc06382cd06da094c01c94110f321d6c6038c25182a30b4188869b060631546334c2d982a3094603836d059a0bdca0887990eb6456401c85e50bce0c0461680ad068a08f462c805b0246021c06c8463094a1484a0b8cc6985b0b342f28d3918ca02ac02d812301b2021c25284b108c634cc1a28520982b17942f38ca1184a0bdc12983ff018e0c446168c15188930961ff82e7184a30b262ac5e700b6048c04181d9047632ca612c3ff0bce104c6128db3224a2ba405e8d11063e31ca612c323064231cca078d10980f0bdc1ff8c25180e02a405585e7082634346394c258bce104c60b4c0785ee031c1298c250d3600e41b682cd28221e648ac83ff1a7a301c1888c550bce353405e84131aae129425884b31b4e368c23d83ff0bce104c6d193dd1b9535462f38d509aaf179c06c8d518242049411e8c589a9b0db4a08879922b200e42f285e71a9a03640908125047a506462c4d4d894a12c42598d4d1b724f740248dc51aa2118c224860705953546a0391251b91353625984a51a9a118c240847b1b76501c8928dc29a9b17942f385210292104c8928c73064636ca62ac2f700720db416694110f32456461283ff1a7a301c2f285730aea15dc2b28c0b1aae315425284b1096635446a6847b0a42057c6594dcb8aea159400884490c861c9262ac5e718aa03626abc0a9015634346334c0785ce301c6308cb09a7b1a6c12980c70bce0acc1888413182e31246398325065234446d98d2d80ce33ee32e8284989317942f38147023530961818c491aae30946678c618bce057411e4c4985ee0c0c62480ad06da0b34a08879922b200e42b985750aee179c2b283011816318406c84a5196608ec11e80950136057c6a884af26463532630c5e718ab048411e8cb29893312417a83011a4131266ab82e71a710c0e1ff8c15188a179c1814c458bce0bd42098d2c982b0bdc60a80c704a60cbc1598311063a17946d983192286344260ac3ff11550c0e2098dae85ef0bdc1ff85730aea15dc2f38565182a0c0c17b83ff05fe30b66a588ab8bce104a181c2f707fe22ac18185e7082617942f38d2d06360c646398c551a2130562098c4491570bcc181c5e70826311a17bccfb11560b341b685e506060cbc6248c15006609643cd87ed185a0bdc18b8c530d1a1afc62686270d7a1b0c3248d3d1895) (ReplayFast.packedGroup 6 0x22ae32d863b264d15ce16192a900222ff22b2cb210d6a2c62208cc3f18850bae1758cbd284a0bac4558ae91b3a104413f85730aca05440ac813f1b2231bc26d8bf915ca1234368827f082205440ac85730aca0bac4558d91027e31bc5748d9d09b62fe4572848d161a30c45534ae58bca2bbc5538adf17e6140c8aa8ae5099630c25fccc0b161a30aa5f9c5e50b6a16ac5778adf0a06306c57284cf0da23652574c2eb11562fe4208827f15d21b143608c2b1b8a2a9c1c58c3094d7094412783fa92e702dc9b548ab8822055ca1245759a520b5c6cc42eb97f2104413f8c6b0aea29ac3688391072643b44b98aa705d6300c5f9457598d6104413f85b70b6a15d42d5856518e61c9458686db0d8a19dc33c86711a122a9c45582eb12e60e1402581ab0de2112c26793cd01ee008c05b8c778d321872639cc6b082209fc1c883930e3e43b44b98aa705d622aa635c41106da1b6436686dd1b720e441c9897305d632e46548ccf19963224669862d054e00f4610c64b1aed300e1ef8cbe97ff1b746018cdb19ea0a745ff4c0398d6300c1488c2098d70a3c1548d1698bb054c94b4c5380ce0272616cd8d1859312e30782c6983711ac2328c1a988f467439d4bf98bce104c5fc4c3b859e33b2618cd991a920b746764c2ba1da013413786451b89304602693ca97fb181c1374bf998a636225f9cbf319512fd605b82c297e732cc1678cb0961b18ec564c04d04dd25ce2bb85e70aca34440fa48b5a432444a455cca9199e0b7465945db80ce0592208c4110bb622d458688ab18ce31bc16d82df18ba31fc1c88a6a91572c3445a88ab0bb625cc5644a6b8aea15945354ac99b1215d42b28d4b05b60b7c6788daf072229ae368872492e709fc2dc85b70bce2fd45648d5314d625ca564c5770bce15945644b0d916a22ac2ed841104fe15dc2f385651856310c6238bf515930e3c11d8ac9047922d645a88ab0bce2c3411e48b59156104466f48ab8bb609fc6188cc3196636ac65e45db8822176c62c8cbf115632cc45a8bf31a1922d613f8aa6915732e413f85750aee179c455841518920d5c1dc8bfd2306332c1588aa68bb717942f385db1876176c2088c73185622d462e86d91b721b8463f871f0d9a31dc2588c111942320a2edcbf90822312c6338c7b18d609fc2f3823b0bb6370c62e4c7b98ce31ac13f8c7b055a2a9a625c5e50bce312c0a2811a989709fc2bb85e70aca08ec0fb838f18952fe62088bf918de354c4b98d890b7216dc2f38ce114d70e2445583fb281e29ac20a4ce19aa609fc6254bf9a84a104413f814b02ba31cc6358bf9116a31741528aa699bf50940a58c6e9877052c08d4c398cb60a0a619c6e506a92fd66198bf5187233841688da319bd30e616d82d51b463482619cc3b18660b3c6218da3187131366218bf597ea33b2612c2a31b4d301e00c82c697eb0b6c6a448b58b7216dc45a942502ba25cc1c488ab07f6459461248b58aee179c2b2838f1899176e13f85770aca0e3c69c81f68823176c2ba856517ea104460388b521da2c4e1c88724916b03ec2ed8b130822301c2f3823b047a16e42da85750aee159462983dd07be0314392839303ee060c45a88b3243d314e13f8404980f176c58985e7082203ec5fa8c0718a609fc69c841307ba354638f839c9a7318ec6304c538bce07b411d4c07a84a1b6c0b344118bb62fd458980fb0822301c368864104fe31842ba856512e60e5439249738aee179c2b28972980f176c6b98bf5188609fc6768d4905b6370a208cc4318a6509413f8c071aa250942ba85770bce15946e2838b072a0ee4208823b15d234e2603d42504fe15dc2f38565180e0ebc6a88db30dc6057c6dd8dc58aea15943924db38bce2ba42094d518db618ec0b38c61808e09ba629cc3f04fe34245534ae98b6e16e41fd8ae91849312e6058aa697eb2fd42bb85e70aca1b646dc86dd18960e4c626c23b18c207da608c27f182205741a34c4b84fe50940ae8dc9189630466a88c1119d1312e5538c3f99da0b846cc4bf58bca15cc2b28c3f0dc21b3436e8c4b18a6313426d942502ba2fd424682b108d62b7a6bbc667272e097a589cb13188d1fa63f488209627371413f8d4b1b122c4c1c88d7719e2369e16d8aa69afb35f43cc4b138bca16d42ba85ab0aca1c9436d86d10d8a369c26a8daf1b660b7c25884db162537166e294249afb1d6c0414c1198220aa46be4dcb810e1d6c3cc4dc98aee179c2b28dba9b8b2c346c44dbb872a25ca586c15d0aee179c2b28973072636e22edcc310bb62c34661ccbf1b7632f2586ccc30bb603ec13f85b50b561b8436c8db9161a059426a87010e064cf22edc0fb198605a4659827f197a32fc20283df0d96176c6584dc3853e2a9a6dcc5750aca1b743924cc3986232f46dc8cb31b86330c09386e1198d370e6188cbd1b7232cc65f8dbb84fe10141ef86d919620b646674db984fe04946618dab85a232c465f8da387be1012661c27f12f12c366618c310b6a15cc2d585650dba1b643708ccb090a333c26b8cc708ca12cc5864cad995232b41468cb89b1b363461082a119e936361518d8c9817368c6d58ce1054a302a6d5c2ab053e2ffa6d1cd4519d20a846084d779aee0a7c6784d53828a5092688c23d02a207da686cd11196530b66708c0b0552354a60bc65b05111bf61d7839c85ef)) (q (ReplayFast.packedGroup 6 0x2212061c697018521fe1d783eb1c82390c1654269807609a2181c87f06051d8601d8760a747073c9d14849848e2122a37c4990d3151b61c5946b8dda1c12a34cd9d1015518610091cb023a1cb464454558d6a51828eec1c328a9367608e8d9d23b9519e05e81149b3b03fc6ce5465a42e516aa31c6770e49156610e821f0b4e15629dac50927e119d636d86d109a5115e33a84570909213e1e583c116d5040628081010b122064228880b276a1fcc42754619016247608e91cb0e721cec2d3891ca8bf1f243e88845239647a432c8558a8bb0ef48dc51dda39604742ac91dc9cff0b7c73f545b901617baa2cc3dd07753b6e31e87049ca7394c0978edaa8af14c42978366a89f0f0c20f53bfa77e1bd29b2c58b078a4d9226fd2f109bd447e1e3882c980701eca2743ab8b1606f438783ab1806167c88f54558e1e447aa29c59123e1514633c8488a6134c2442a45e9810217a2a27c3c703cd51368e885f0a87f0474a1f5347809a4d1aa25c51709e1512603b8139867204e2a23c3330839060e1af81829b5709446d55445892e13baa21c5cb0a6d4cfe19f8341154d48ae287844108561d32905c497267d110629585e5092e143c9fd84408a8f179491544438886151a894c5e5092e143c9fd91290d521a8c90554418fb2208aa1fc2012639143624b850d26194ed63c5811d0fea202c9da84dea67b17949fd920a8883110499e520b8c3a1ccc905543d8b3e17aa976c49302024bb29dbc78b023a1fd440593b6a8771464246543988b62072a1bc5a309b94b9627e92e527ed50a6a148850a86b116c2bf4e2d8b9a38b2a19d12d0a5114ee0c8853aa8630614294542f802a009c0d7542da21a03daa15c191260515368f7854d0b1e45caa14d21b07b5509e31f883ea84b0b5c7b95423806618b412f5421a3765046a08841aa83b01440db43d780a60f5aa0dc7d123d24fc2a0cc78508394a7e2a3929f23dd505e22893f110161fcc9755415a62a1f426acc1a11ab1015e2cb81a900ad50463e587812491503e0fe818f26e944463568345062d1eee0e187bb222145e602581b08a2314448bc540d8a3610e4268540780c600aa9fec51d02d94fb620e93e3a4c6084a9edd11314b94f36019825ea7972974528843114ad4c9e5c99327172935661048d58a5ff4bfc26844478982111a8cfc1c3233d4efe301883aa76717540698212a7570cdc51953a18a1204e2650c20119414e7628e84d2a2b7456c34f5399867604e29bec60b00554d0628e8168887f033c109411580da045202bc43f227e4e749a080568f1b1e3410d53798872163c7238091090d4dce21c8488a6db458418852e5a5ca203a98dd31b0f914dae0828cc2a3db07f48f6528f89f24a3a9adc71925414d1e1778dd289f718fc22244b589f612d299ec7330b8d1ea63d487ce9c8f10ac72347638ec61d5a993c43117394c8e3e6841ea62f117c33053018fe61392979c51522554ade22e8074a54b01346e450dda01e42a41ba8f2a874f0e9c86e529789e61b2c2765269816648ee0318114a4330154979520380a209c2900c0b3022947360be8368a3530a0414191a180e2388a061c0c30595458e125824f0619454623c9202a207190413850ed8dd61cd2852c0630139428632282fb15913c2e1d7836a9c5b124c27c86b527da1cea70bc4f92765374e05b80f2821304249804dc98c8a09c26e2c51709dd370e2f2845519b5109621293aa9b77115c3304db98d4a18726d9c067014136be8e5926c9b57092c1cb4da7856a0f6a6cec5a70439365600780110229029e05384de9b2346842d391ba84e70b2430382729b1b10ac296857e9b130384073802a9aef164c0d192a49ae71b6c36b90a49ab30d6c0c1457d8ac615c40f94183838e060a2b4c5690af9223e128824d077122362b7852f06d20ee2443d097214214d478d47d58ace1f52442c06300860282046c88d111e00aa045c887110a00aa000c08b00020232699c5c3045917462e8936c98cb0934699425b8546096a5ffcbff18c9354e17091509a97173c1d54d218baa49a268bc1bf268d3076153940c8fb70dcc60e475386fe440a3a7c2cf26f914a62e787da82ef14a40bb4427884e1d4a24ac4270e9d114e2138494884b109422943d78c860f5a688c0b727b5343602384d899eb02f4161425d84860972404c03b101133c62c185cb256d33861ca9378999706646654ca187b21f1490d91a910a2328266fc78d043913c627884ef08ba4e8266dc52b1c59137627e845109b9334e103822c999f08dc0e481f9040a487a665c5cb0b064c5a661c49327f932fe14283b8996714742684c838a36320a63fcf031e6a0dbc78548059c2e31fc4028fd50542387a2b5c56b226932861008c898e6e24762af821a921f4f8c1874811902213e4281890e9023247427e890c8fdf1fbc4084c83885210ac04d8597090d31fe70b8e2b1fee0a3c81d4c7b885210ac9ad4c738b964efc99b4c6f83fe210a635c5910a8d319e2cc852d08561c540e6857e987f064c0c7888e9877249448d8431126d30e6084849f09d930b6289916287af150c22543d587ae169c1ea48438b0e210a615d1bd183747349374c158f1e215c9644c038b3a169c9004bfd982a34846ac832918cd0fe609483f897f3112c2674bf39a9230ec6944ae9987230b2226c04f0c7e1132572c4bf22e5) (ReplayFast.packedGroup 6 0x3f267bf82d71f91549665782d719993eee7dd82d71eed4eee9dd8eee9f8b3dec16b8fc4a84b50947d850b99046209c85c875b0111548e29986f6aa433bbc7b78f712a3f14d441c8808aa3b12cc29a8a06aa373ec416c8f72aa33546473182cf1cbd546616d82d11e89545e1bf8f82aa2b51043365513859a03d29bbc2cd1efa03d47394f8d87224dda7becf7d05be0b647b64f7d9efa0b447c64e739cca39cc1698e62a89f0d04a27541983fa173ca0c5511a2aa152aa87c67908aa30b46e192d1087a47d2992c633086a4c9412e550d9eba3d1c1478df8aa1701b408c5461848208f40e492cc88b30f1422c53718ba64dc2940d2b50afd13fea30928089c7114427f84e2a5731ad495c55098e5a1ce2a2fc6b52837517c99b44e58b461392897d3c9225d137638784dca5af506c20f478d83fa1e3420e855f0f921f2c8e5878124921cda26ed3f70d6a202c3f991cb25ae1372a83c1910a7149161e591d68a77174c29d4421831e0f2c922820d0f061e048fb87cb03c204d42105245826604c4210924503c154162d38212aa0716448f55501830a53fe3819452896b175406884b4a6af17842e9852503fe4a143969356a9fb15542f651bf8efe1e048e5880d237d08be10381c9046e08baa7dc1c9046e334aa7cc599247153de2cc8095034e07da90dc7030a912146396926d10a2486ca654149839208dc1028149243d4f969f285eea81b0ad47b95379825e1082991d1f726453ea62078fa88877165494940e981d2170c2d9851b2326503402b817b2902038c9bc81a481d3170c2d9851b087603a426854f58f024792a79c595091953c68089043051642229d6c4c12759480e3229202a8e71894a39400b8016001c1d183530bf609f2a77c5d70872133a3dec3730f7953b60e381a123b153ae1e78585832202042c2527fa4fe17b2a74d1d32379539e1b790cca9cb14bc1b454e380ce3532a70c0bf0231537e3f0875d010953760e59132a79b4f347a34fd785b23f5a9e6cf6d05aa39929bfc6312799472620591c8a52316442254fdd82ae0504116474f9fba4dfc3a790549fbb3fbc81082d31fb9436e86d8f2aa15342a41b9837d200142a680783772151436e94890daa9b71ae498654d9877a468a92ec5d324b91ef61e887bd2949535e17c8d0ca9ab18b41709404a59f1ad408192cf0e79534e38a83b6a34b06148d254d1a3564a9c02281b6a99f181432d94cd8e0a1c929a6c18f2699532e0ff8da6a9870f54a6183a4a9930ef420d54c7866e1624a62d41508394c562a9931489cb156c27254c386321062a60c1d70c3952fe189838f0621471e38a91c6a97b1c3ca1054bb8e5a46e2a5cc0730509517ea3e880aa5ab1f24a2f87852396154c96a51b9878a46e22f8c5f128c2202aa26c3cb0b16513420d54b7923a4a028cfc3bd233d1aa6354861ca5cb162422892e481cb0394076802a98ef14b429785bb0b7a31daa5acef71f6a0dfc7ce54b38c72112aa58c4ad08ce10caa57c47908891d2629a87491c8952b626d850aa56307342cb935a9f1f19fc15e4ec78cb63b1a7b4c6ad09a53b1e143828900e215fa75fd2b108293aee75d8f8f1ed23b1a75dcebb06460cac7ae4ebb9d7e0c8475d4e679caa210473354ab8032004405054a99f0a0a2c7b0409d8032004404e54a782e2066aa52c6e506a5528e313825ea9230e8ca4854a1851a097a0f2c3c503c9484e2c692129c8f165c723802b0126121aa3cc10f0a2e51e2976c063273505260a492dd840608b22c2d2dd0b09473e3f9811d03fa4bb2053c105043a473c053549f839608dc085822c80af026c2cb85d70872464c28d8057090e068c72380e325894c4e0fa931303e152761828b0c908305c429a86e503361be642086f8a2170e34885549b8036008408c54998966354a52ac5cb0b9a173c52a54978baa2f6a536c5cf14da52563c0880d0bdd2ba657491a8a9274584138863b09154f969e481369c3b38749f25491a2961ebc57085fb06a5500631284690002500421953f583f207d4031804527e94df6125937d04e1523e023948d8c7609c2a45c5310a5606daa3cc1c9040a08b40b58203243d480e1ca9202a247016c0178123010d42e631987930fb251e412f5025817a0b2a73fd1231cfd15262c985488d2b1a541644cc7a17240941b790da998b331466385c6a16f435c1d190b6a8fb1fcc8e5947c865b09dc1965149a29251de00c828484e70e0c17683e528ee0da40108272a9133fb480a82971f9d4f967a38f4b055a3d52782cf0506f24062891d12327ca0b6c756512385c20b747494e7fa04239fc9f24e1d9c3a0a8c8914e1d9c3a3e2aa43ce23263d0eb638783aca90b1a5495445e3831e178aa41c5cd0a0e17baa40c17b035d51fe295852f0e0951f627184e10ab64b5aa3dc57b0459485610f821d0aba157c2d285a7242a1392a3cc193086951de009801107ca0bb416486178c2e0da23b0c62b09661d82a3ac02f0c4212cca39c469086551c61f59124a8870ebc10a5239a472080c667543d8d1a45f29bac19126e94ede2e785eca6e306442f1533991b249c60e68715111d17c6100872d24e217c22acd1cb023a156297cc21f043a1554a1e512f86824ce2721c78b276e1fd42a884e29c831bfc2c8912e8413160c9b841838412060a38bc5832885174638b92f88b0b16142e84885827a)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1c18605068e0adc331862b085e108c12381530282056c24481f1069a0c94212828500b2095c6fe8fa11dea3e4c01a94b102e2003212bc2571dfe38240ee82b11381095e2b58ded1de61b9412b44259dda15ac7b5434d9d9215ac759417789a614741a3414f856e0b6433f82d3048e0b342128347029e39843268325064e39340a38ddb006a0a740bb414f829e39341948e750cba1b3c2ed8284829f198c2178147029e376c2448e6f069a39a2212c2cd01ea0b34026826f0c0a09ac1c78663085e054c0a0815b03e2122407b8019050a10942568add14022e9c1e78dfd053a3d7a212cf65064a3b1207cc663085e07ac16c809d059a397c07c834702a6056ca968df51ea612241a6c2b1283d03e625281eb013a0b3416c8e5f01f23ae40c4812102a637d401a805b28e61f843ae808705623d2a0c4c2cd068d05de315842300ba11dc4108823104e452c301873f0fb21d6c5708527296251cc21a8089010e06fc1a6870b0952161c0c481370ed61db43f9817709c21684212856088ef18ac335426d8d3602747a6951b009a07ac1698f85059a136458690a11f5e09b477b8fb506da0b3423b856b807e18ac24787490fbe17ec413866484db0b4c7c290a11f6a0b34026826f0c0a2c347d784d906da0e247ce8f9504da11de231846901e637fa136c6e505a63e1412b8dff04da19b414d8d011ec109b6372862b084619fc12388210c06192c3668fb284af18ac15886f50e8219b20f5cf7108ee3ddc31581eb08c602747a2869b059a1ef47bf8f7304ae13641368051008e18ec7778df70ad63dec1bf82b103ba26e23dec2cd2a56191412b826f009a546a247c03f1c89095e12b838f007e3bba23bc09d1e8a1036166915485ef05c4a484257871e0e447778f7f05ee39120f5c09d1e8a1a6c16691551eee18ac0f58f7b0c764814586826f2a36398c028839109663bbc7bf82f70c3d07ae04e8f45059a07ac02884d9071e3dca0f5c1eb1bee02747a282cd22aa3ddc23480350c56095c34d8eef081a546c731947505ee4f1c23b8f7e89070174326829d04f911de7778df71ee207c40ee837f13b10bde1c88f7f0a6a0bda206d1551eee18ac02690a109b23dfc29a8e451ee60bde1c18f6f10723dc212bc1eb1bee02747a2869b059a3df47b68e73009a3dcca4e915509b23dec7bb838f08d20abc7778f7103e207744e041eb813a3d1434d82cd1a723dec31081eb1ee60b340238f8d1efe3df47398d391ef6455426c8f7706da0e0c1c78f6f1dde3dc4372803f0a6a20e43a4861f08ca12947bc815526ed07ae04e8f45059a34e47bd8621008e1a6c6868c610c8a191c7bf8f7701e6546c7318383071e5482079c1532625027616e82d71eda0b84731840d1bee054c0218cb10d365494a128253059a54b475e836d013a0014020803d04ae3eec7778393070a03d40778fc91ede006401086e501e63f14a5584630a8a11f433681b1104207640f5914b0f5e1ef424783a1274a3d6a079c47f2955027675e836d04a654b416e82d71eda0b84731840d1bee054c0218cb10c5a1a6ca929425059a03cc777838501ea03bc24d80b5226a3deca55809d08fe120c2408477280607ac2bf84cf0fbe16c43cc94a11eb60bdc1da83fd080944d675e82d705c2398c2068df700860b3416e8f6d02a603bc1b682532a5a18b4153825f0f361fb43368463295503ce75e836d04a654b416b840d1bee0b8473182dd1eda18b434d82cd030a4eec3cd87ed01e63f14153952f08c644d4334552f82a6010c989d4ab01dd03ce31682d705ba3db41708e63081a37dc129952d1d7a0db49dd87990fbe054c021869b01e6500c2cc9312a8070b5c2068df70c5a094c34d846308fe1204a978f79095a10ca079c043059a029404e846308fe03cca9784a508654eee0a9804304be52841538f5b1ef60bdc0338c5d039a028424181f4a26b19243268d011eb53af6166869b08125092206c2d705c2398c16e8f6d0c5a1a6c12982cd00ee00cc206952f2a5a0a9489a95311dde012c9dd8f792962119c3ef8ebd0f3203d4077825f0042126c1be81b7099e15047bf53bb8096056c07a80ef094a130c01081b7035e14cc2c9843703f247ac3ef81cd0f3242bc12f836f1edd44d6129952d054a1a6c206952f00660b5c1708e6305ba3db4316836d28461e643ef94b11ef2056c89a94730dbe3dea89ac2cd1eeb129407a4ebd824205040ad8ebd1ef2016ca0194b0881b1a6c16b95392a6610349dd81dd1ee11bde0b88c32881b0b3434d942505ba0b5c1708e632a7254cc027803300ee3db4316953b04be1e443cb87ad081a3dfc1c99134881b1ebc0ec9535070a3dbc37286f70a6606c4010816f02f605e407794a506aa3f741d083d3081a3dd2a9ac1d9036606bc299817d1ede1bde37286f6aa670b5c1708e63009e00cc03b82dd1eda18b434d82cd2a6e3bbca9a953b04be1e643ad9533010554ee1b691351f920df47b85135809e150c1eb81b70366071c89a553785ae0b8473182dd1eda18b4a9b836d2a6154de0278033059a54dc12f5539854a3dc2a9bc7990eb654cc04195358242013c07a931109823af40958f78aa67016c75e918981664622a98c2532a5a07741bd82a5030a01dc0f889b8aa5f3eec7a8552d9e960b5c7b8552b859a4f1aa94c7e10eba0222a93c75d0fda19a2a8dd51b1cd5) (ReplayFast.packedGroup 6 0x6ac8c99137162e01dc99f850729064f2409d4195963e09ac4bc8a39163631745889193162e03d428380d129063aa472d880d0a261b5c36586db032a1f1c58c8ead1d5e3aac25a867d0c421a743a2843498bb09ac4bc8b1f276a205c3e98b0b188f09ac8f08978986706ac2a54c03830a47624e0c70f1c59159648e91c484d72c2c51c8b21163e173c13588170fa620343c0880b0f8227045828565161207fc8f2872d2692106a2b2cb1f0b9e09ac40b87d31016159453b841d15bb1564191891c84d7166458f88c3222617b42f78b1b0b122c4404d8057162e13e41358b1893832c7c51c85cf1382202c88985ed0bde2c6c2c484f503562c4404d92f70cf253ca4e0c8c5118653e453b8b1f138228e40fe8d59023a087499080fb020a06ec58c94f716422474358944a856f19e415b4a01835653fa2b2c8c5118608dca7c94fb23822c14590810f160e1594a64870f188d27065848a3924e62c82420c841163e162c9f48a3890832c7c1e283cb160e2c14590884114ee472458492791471210658f925b147120ce0e492229043489439c47dd8e2a4a4a3b8c77124d9078e2c681e28fb3411c771832520c91ef62e992308f6315e438892d28f5b20cca434777878a46c23b5c1fd0a52465c10d4749a25a34823a0c1fd22321e1c3c08d208e17143c269466b9f9e0dd481e46038dda442a2fdc5b10d31176e7b382a71e8516861c893c68ad715ac84690450516404a2b5c56b1fea0a4c7e9456b851a0a7c81c4527837e447a270ce251c320a2c70844d98f724452263c0b3220d12a61e281bf250a46649084477806a51ca220d3232425109682382a320690d3681b8ed9064a415215bcc2d163109b60fe858726e909ae33c936684af162c0df8c0283df175c22041eb8a264c320cdd31b082d05de20b91d1266d05be92e877f0f021ee43e087cb298503ce8fc81e48173016c2348177010d02be1b994a4813b1894232843328821992002c2cd013a02bc7a68005081102162609150807f13b435e400d809e45c2002c09d03d60b640578e5f001a3d44027952d05a63d1c7a682cd007e3d4c05c812102a605046fa8eb9056a0012018c63925cd001602d80851eb205bc1948f5701e60db400280311dd60e146198f48829f11ac158866c81e7053c07986c9010e3d540bbc75d0fda19b20b7c7b70fda0ca47ab814f01e61b243368f5481e711ac079414f856203ce3648f54810b016c1b6838707263d24775817103ba00c419483251eae3d0c07987b50eb61ddc041808503360ac4231853329663d52079c34f074234f205cc09d03d60b640578e5f001a3d440278f4d1952329c16680f501de1324886840507c63d3a057c00d03d60b4c057840d1f0e02e43708fb681730b647368257059a0b4c7c382d91cda2c347dc804d1f1a3ef47cf86291df20dfc135826f070618147cb86e502e202e470081771ec6193414d80f281730ac405c40f38746199c1a987b1104502e6235866d10421ebc37b83d3080902be00682cd22aa3eaa01fc15b098203d2006c0f3007e07ac169809d029e3d1ca968f55001a3bac0ee80af1e86460c75c80b90dbe3d4a05cc05b006a18ac23394b10256537a057ceeb03ba0b4c7a380350c56017414c86df1ea6119ca9494b0801b00fc04e814f1eaa07ac079826d059a10241c283931eb20db416682d31e8e0b6472f804b23123ae402d800d1e921b9405780f501de02e436f805b006a18ac217869b1ea6133c233812b2962175c3f081b10eba076404240af809600d4315812102b63d4c23394b10fba1f843d6875d010a0764a9181b0801b00d43158423048e00840b780ef0282056c75c8f53015e016c00694b0829f03cc01f826d03d60b640a78e7103de095e1c7826a83df0b340268f8d1f8e3e8c01a8efb03ba0dfc0f7916d1f3107be3158840829f03cc01a826d0c5607ac16c82cd0c76131c07c8e691caa48140ee836d07220e0c7338e7681f30b3458640f3807e09b40f582d905a60b3407980f91bb62c3470240f9859a34e40238f8b1ce23e8c7c694d702a63f1c1c783831df60adc7cc40f3807e02747aa81eb05a61b747a3403f84da10bc0f582d905a6027416680f908c611a4232803f01e63d1c72f8df504ae012c98940f380a233841c780f31cca37e47c4815501ea03bc26180190042027c0db81ef23d503ce1c78ce100a2535c6ed8e0304ae03d407784c3004206dc0d7859323d500fe07c846908c607ac16c82d3013a00fc7758ded1caa3bc40238153069900fe04e81eb007e03e42328f5305a61b847a3403f81f21194234826d03d60b64169803f01e609ac73240f3a9ae1b84701403f81f211a4231826d03d60b6416982cd072200fc7c88e0901e639da01fc0f908d2118c0f582d905a60b3401f8dfd1f0639a4079c04701e500fe136838306da00fc07c846508d2118c31581eb05b2053c2128ddb1cde058405281d91ccd10960268257056e37ec1a6c0a1014a072c8ec42b78a6a00fc31582cd10723dd421b425782a6056c701414f8a6a00fc07c846508d218ac0f582d905a61a6c7328df91f123e040aa883926ee129421b40f984da07ac16c82d3013a0b3407c8f471cca01341358f8d06da0e3c7c8856b1de103e613681eb029e03e20bbc15300ce317414480a1039a48720a7c42f0d360b340a78177009a09ac850826f06da)) (q (ReplayFast.packedGroup 6 0x47843e487d1239647a42f6855324da2dfa228c9e516fe237c470872d24e62a04a7c8b25157e0f2493d426ba4f22dfa0cbc0eb0d5a147473386e327f2059a08bc57929e503ce0db802b0396212a066c5d3019a065c10740a7892613e4053409f83224aea046d461272900960fe821c802f005c49f401fa6be1f3200bc92b0852005c30c80290c26023404f81170bce114427c860b0be2242c72286bd003e470459091c9245e319c2c888d7035e053443d8c3b187e3cea00fc5cd09f2391448d85890c26007c4758289004a08dc2f5887b01e6226a012c5cd09f2391448d85890c320094a0b85eb10161fcc66180fb06520cac75d8f5b068a0b1a079c26b01e517c62f888f48c17023404f84511256137635a84dd1c59177ea3e945a89bb13e42e685530ab617ac97891e688a31144722881088a324944958e45121a4fc440587f323961ad4a1b93fe8473026c89b4117813e02344958e45102208e408b86b51149045e495808d013e3914408811687570ab41538e0c822f39141d58589022e385c40587f326d508e611c8451282e045e08b892488a339141d5c117123508e6722889f282e227204fc08d1256027c11c85011146045c4a34239811a0eac4958947124239d44e088e684330cec91f409f813e218a08bc1050d6a390c90a409f9256027c42d84f90b9a124c42c81fd014d027e2f8885f125621ac04f89c110b9027e2f391c118ce0902046c08d0432219a046c219011a027c11e801f0432009404f81171256040c62c8c67082a3b0a080c60b1235027e49585e70b3207246c687070a02380c2f7880b23964b244a3408d90ee182c10c801f075604040128e731256213c10c8017005206c400f809f004a023446e808b11c201f40c882411bd902362c585011c0617ac40791f71016177c00b8029004a007c0df8239011a222c29284510ffe1c3c44d4239837e162c11c81911226484c1e288fc847306fc0f181e511f1040610c892b1c06213c305858b0a0217ac405811d002e00a40d88239003e027c26e81bd265204040fe888a89bb227443e88a100fa1372305c51918f513760c88dec843308641d5c5f111e508664958e031966086464183ab1136222ca2a93f687570eac10c84dd18ce16ac0e68599085210b48d593d903ed13761d5871509ba380c659821918ce182c30986190d7a009400f811f0b5610a4216887309a2133c4b98bfc90e7061470184f5286617ba305c1cd065e07f400b86130c16007c14283b906ae1e141388873083a22a2439c5ab085210b465693d917fd08664958e031966245c75c880b023a21cc10c49179966380c4958e65113651542f748738d6a247210cc21910f50eae44b8cb31c0624ac4a388e71a96485c1d58589101621cc641891699671374451484f8852005c01485910bae47ac6dc88478bae31aa26ec92b1966241c8e08e03112e239c42388771906251c26e8916908f239c0df83c5109e211c9ae81851d5d3ace1e2935c9c9b06440f24cb3920e14742148e67046e380c4958eb31966225c75c880f23ee005c01481b110ee3934499858b03223cdc0f284092392239a75cd1bd10e53ace11b80c710ee225c8de880d0f0208340c28191031e234c757d4ff126509ae0c7826b11ad08660de81fd043139de1e294e89ceb009400f8e73823248ba738c5cf246132ce214842d0bae32ca419c237106539be3e991e09cdb4d2c9424da78f82369a733c51d01d63da209cc103027109ae2148185032209ac49b4e6589fa39144454c5d98ba3c0c1b983771e09398e27e941a998f42a46634e61a61249ba2f8c5f1120d397e97d93209cb70dec7c94e039cbe24fa466c8cd2366242a2f8c93f1c06228c4a38e4d0be121ce9fb85ef10e613d463d4e038bce380c4a3887718ce239c937885523d2396c72fc5cf112d396e2f78e4d925613f427a8c7b122d391628f8c7a9c07225c4a39279127d37ee1e5853a909f234c4279361127d376e931841a9b731c0c0d74cb1a3c64952653c5910e2a3632135c59104d531fe3818c338b2630ca62ecf0318fe0dc41ba9018988f50947a64b218e2a2c7e2f381d51b192c6e0c291aa8b6f16f42db857e9633056407a4b178d5636e2588c63d0c392c26322946c960f08a491d4b0585ca318253bc3911b9129b60d592289473063c77a49d1a4c249321b2c36504e125e670982951fa1231618e90ea91874cec42a4841837e01f42c683c524f91f76146908e8a7714eca83862f277d1d2639688208e8b170c2674195832a27444208b0a84d71c0c2a541959616065458f9113102e1f4c623419584d625e458f819514ee1d1458b85072906202c3a48b19239e28e23a4cb1f04d625e40ca8a770e8a2c5ca41880b1636317458885930a562c8490b8b07039a1f723a2c19514ee2c6c62e8b11232628e40c287450e922c223a2c19514ee2c6c62e8b1114722c7c8c981a3035206142eb8439118a230c582874514d92c161358979163e231446184f50a02391c58c820b22511d2658f826b12f214a4a1f877e856f1d24a414195963e09ac4bc8b1b1472317458888c5118606540c281a903461a7458b84390bae0adc4068781041a1d160638519258a391a15bcb1f04d625e42e78c5d1622164c2f78501056d1a760689483225a08320cacb1b16161a74582840903291a7658f826b12f228e40e48c5d1622) (ReplayFast.packedGroup 6 0x77e25784b31a621b5c69b41db9a6a0b6c2b6856308c6121412d86cb1a7506c60048cff00ce189c61b803900160a7c16d82590f361fb43a8824d0b7e16ec2968531009200ac06281b108c6096ca098d3a8363012429592c30896129431f8d370be6199a003cd351a3e30dc16d803904a614ac602812f184a020c0008311000e118c23480d91a5e129427d40a99a6a347c029856f0ac602a460281dd191e03561c987248153076461b800919fe09342df85bb0a5a14ac2988067015203546978049005603140a292e3133a11ec0998d3081ab189c61b803900160a7c16d82590f361fb43cc87df11ba20242328d371a621b0c0d840a9964a323c0ec86270072002c14f82db04b21e6c3f6879922b2014c0048cff032238cc63181450152012469785351a7e0e1c06a81b1a28a34ea06ac56f0ae208541db82291b2902a601c800b053e0b6c12c879922b238cc631800919fe019c126852d0a6200ac97180a908c6035406e825b026634ec698847b0d8634bc2598d36833f16ec2b692970a41014e0cf8c0500a6323c01e800b001233fc6968d3b175634d431382a71841067e0298c8f001615c42b18077054a07740fb89b8810b14ac02794b3010a118c0a1cd31026a0002044c56f0ac61c92029c00b0a5614c40208c37007206dc0d9804500a607646028d2f054a18cc12f87990eb612ac63180891a5e18cc0058c3700720a9412f87990fbe002467f8d3728ea460c69a4089801614ac0d981d90ae2158c29881b7008a07e460282a500a634bc3198041186e00e412f87990eb6456420484ab18c614ac16683011a3e04bc0418001000e119c06c8d31086206c2005c36d06f60df41b78c8f1a7e348c38f8d35054e010461b85311c520674697800b18090106025948a8017244c69b871f1a6a11a417088f8801309d4695800906da0dbc608887d1a4e0f7469140099a560a342958bfd0f321d6c00486330c5a18c43138d2f1a6e34fc69a844d27f230dc602803900ba217c043808308c607741eb8c8e801334ac00483a31a4614bc1d0853106d60f746934009801630dc5fe80891a5e01043cc875b0f221ebc8a58d2b051a349c004819f180a0174570864f1a76050c631831f03bd050e6028d2f0286076c0efc6c91a3d076e0ef81db244d077e6028d2f0ada158c698848708ce04d44b641438242050c04384671a61067e0cf8d1f063e318c45281db845232ba0cfc2ff02a60d1a004c56f0ae234d432692ad15c2002402f8c0518c62ffc128888f1a4630ec1a7400b97fa022469780410f321e5c3ba87910f5e452c695828d0486002c285419d8a5614c4022838d036d002e6938caf00ee108c3ef8bf10a5e148c2988b25191e002c1ee8c5906d634fc1d0861f0a6a30fc06884af033e06740ed81df001209f495686530ca215843f38471091d002e13a856f0ae20ee469183a3001605c4401874b07a6017c8bf8c6298b314bc29883dd070e0da261fc52b0c3e14d4257899d02be34c2592c52b0a620114592450b97fa022469780410f321d6c3c887af1a560a3413a852b0ade15c4602805d10be142c0418c8f03b2349c0d98393070a34fc1dc8d230fb630ee1e9840e836305344ce40898f321d6c0448c3718761e6c3f6828d0a5606c460293f922ce34d20d8c0391a560a34295853100ba217c2858083191e07640d8485f8246217a61dcd2b051a01240298c05191e01740ee850b0956217e0978c63195e248468f40898f361fb43cc875b051a14ac02791671a6a4fe4a598c0508c600cc02e808910be07645908c8e97fb2ff431886271a7e1c7c69a4bfda94200b4019803d180a323c5fe8cae98230db41b794571a452ffe021852d0a6202cca034bfd8a5614c4592c1ed03612c86295853122f12c3664b81dd18252c1e60081dd1919279664881dd1811142e147803306f607746be94a087eb10cc1fa850a92ff175c26a496f895e25ba16cd09d1d260b6482a492b92560b6c16f82d11fc924ae4958e81059e3a42495c2d305ba39e2492c2db05be33da490c229029608f248dc37d29cd245e2598db6922718f4a3f490d896236f2274c5e50ada13a42e34753a1b61d4c783837d1e7123f65d78431178523e6259885c91eb54649e644e78166050c273950a91d700d4a00485d80822172255c02f0955027e2c1809e91cf02f458348dd80824c9246bc5872a0d21f6298887c90930b6442444378c6610da37bc3790ded22a60a193ac914b04f493448a3893a536a247c62f091d22862e79496913f0bec586489d8612304244dc5d71c8122363b3860f22f9222e2eb922a90fb15c444648498cfe212243dc0eb222121de1c78051035d10de020843690e7173c72f4863a25e20622e8c7310ba1217e0ee808890bb18cc9c8825c90b718b4884485990b24e04a6a4859807212c409380d883030e1c1f38181080d204680a829d1f9d1f76a8687ff0fba3d0a3ffc29505261382221c5d708851f7614f8f5e8f9b1f343ee9127055a0aac70f47dd8f9a386481a82af208d1f363e687dd052a0a5c71a47dd8f9a389414e908e8f9b0a4c14d82991c55109621287cd29120a4c14d8ff6884b1f74212829f054e40ea3eecfcf1f960ab47ea47cd85160a443ee4619a18e3cfc1b890e88c2738dc6f983711c5d182e72c8e5d06e6395a2f8c3751cb51146156866684d709ac228897f0b9e))) (q (q (ReplayFast.packedGroup 6 0x192406a443599220be464b43f98c7615c42b1826f154e01440fb800b03be0e3664a8299115632320efc0c70b5a10bc2dd84d70a5614d44e78b1503ba12cc6bf400b818e16b421785bb09ae14ac611800b17f5014e0cf842f018e18ec00385bb0a5616b419782d103be135c1c68c230966014c1378b1500a214d45fd4053984612cc06385ad085e16ec26b8313297e0e0c5fd805318190e36063800705a20cbc317852b0ae2158c097838d062652fc1c181f707f20aac21a8c9f088f14d40ee89c4886b0b4401d80ad096619fc8ad80d887f3031c2d6842f0b76135c6bf8c951ab612cc029c53500a50e3606385ad085e16ec26b852b04de2a9c02882ab192a002c6bf43698632341a13ec3271919077e0cf824b0012001c0ef82d104be0e3c1838c9517f60aac55341df85a214ac2b88563030a14d40fb81df060e273c553827d069f0f3c58541df830a077a13ec31d1b01077e2b1857103ee14ac6b88c13161a0aac4e2419f83be34e40cf827d000d0bde18e8d6a84fb092c00482fd1a8e097e18e8d9a83bf067c69c80c70dba0c4a0cfcd39085e031c2dd852b0b5a0be41c78383060e135c5d5819f1ab635a46498d051a8212cc29a829315cd067e2b7857117560ee406385ad085e16ec26b819f0a6a32546488c9f0966323414983a31579067e06385ad085e16ec26b852b033e2b9c5da8053066e32420cfc52b0ade15c42598d551afe2eac1dc8d1905260e8c55f40538c5e14ac573861f176a20e419b8d42800f14ac0038cdd1a4e014c0cf8d39291e4fe4182830707220e3c1c18d2f186e34dc69f8d25191e348c317951e833f001c66e8d27011214bc295864507221c12029c0531a49020e25988ea80a73014693800719ba15c42b1825f191e07dc0ee80831a6a09f40cf8c37009a0c140ef80531f1a27641bf8d3e833f020c0038cdd0ac614ac2b6819f243250ec8b7419f833e347c602812f04fa020c69a800719ba349c12f8c8f03ba158c2b881f7055615b4697848b11d611a425989d91a6e0dfc4898d3e84fb020c0038cdd1a4e096e2b1856f1625020e602800719ba349c12f8c8f03ba158c2b881f7033e347c155824b0b7614bc296852b0b5a18ec12d8c370106196c4e2861d04fa0e4469f85351a5e48648b7915508f21a9c26a427d986e349c0038cdd0b7616b49029161060e34bc26b8d370966270a12fc52b0a6201441c781b6810733fc02e802f033e347c09782ab1a4e0774041875504be09f4691837105ed09f629785310ade15c41b4945906cd097e0cf8d1f0556349c0038cdd06da0e0c17b8d2284b7001c66e949d1a4d090e252921883bf14ac2b6856309161234260921883b714ac298941c833f001c66e819f000e33740ed85a11a4d076e69f81db000e3374028856f0ac609bc31d872483b734940ed8c8f0ae2158c0fb81db180a07740038cdd0a5645546978535138a0a641588cff115634d20edc00719ba067c0038cdd0ade158c6308d3903631914392419f85f2349a0a1c6270522392206ac6d50d9231da004c6550011014e29581da801714d42598b14800f34940038d26801314bc29686350d0d001e657800700120bfc0ab83468013001c029800b186e00e40a18c05054a002469a94a30f321d6c06a8c8f03ba12ac6318caf124234aa06ac56f0ac60352004c143180a0a9461b803900a6002c0048cff0a56196c8c18c6300b602ac0cf84ab03b2077464793cf0509067e12187550eae1e4c12f937f0bee34fc39f83870726348c0b88c8e8287002467f806702860a9c4408d348287001c0048cff1a5a30dc12685bb0a5616b46578b25191e050c69a865b27f21b5463b8d2f09ae34dc31b84b3033e2b9a0a1c00919fe34b469d80390016528c3cd87ed010b192c3138666800f32bc68f829f0016002467f852b000e02140338b2500860544647803d03620b3416e80f51a6e12942268d2f0c66097c3cc87df028610ca0d8cb25191e00f40a8800919fe010c033829f001614ac12c879b0fda06c40ef8d3527f22a9c0508d2f0616120442e8d37095a34c20efc29f0cd906c60048cff00ce010c0a8814388c60282042c0071a3e0a7c005852b180a050c0428d350362076e231846908d634bc2238d30836300cc005829f04b21e643ad800919fe096c0548d3b2826318a0a1c0330a560b3416e8d37089a06c46978d310c66119c12f87990fbe1d6c21980a9094a318c09f80f4810b3014019829f0016002467f824d0a5a14c412c87990fbe1d6c04280a918c601b4059802b0096323c0ed81dd0285076e2968531049a01b4059802b0096323c32d81b11a6e18b445484e71a5e31dc21a8637033f14d469f40a980b604a40434085980a00cc005829f04b21e6c3a887990eb6014c0048cff0a56118c0428c8f07262c840258d3f03b252cc69784671a6206c469b80a91a76139c1fc8c6281530564318867d0d3e129407880b3033d0216602803300160a7c12c87990eb615c42b1818503ba07dc04280a91a5d06c618584c5163102a62338d3102b20902003cd1f053e002467f80070cb6347c61b82db049a094c297852d154e2c5c1884007986e00e40058d1f053e0b6c12c87990eb61f7c8ac805304a616fc2de85bb0b5a34d40548007164a323c0d88d2f03b6077c30f885d1a7e11941c38d3102be08f436b831109ae10140cf822907f9) (ReplayFast.packedGroup 6 0x14c00480070d26093c297852d01061874132863b042a2a9a041cd0b033e19540298009000e020c965834e810708540048007049e14b429882f104c60afc015834f00c6158c2b881f7018e16ec29585ad1b26365c6098b0d197604bc041894d1b16053426a9218833f00240cf8006869f0c7c636427d863e31c210ac293055a3452029c053042a0e5c004800707d6361a10ac32f0012001c1278053073e08540638317069e19740cfc96918da022618f8d0a80a702240048007042a0ffc4b482f5059a02bc349824f065e0db41c3805306a2109413e856f0ae20ee4003824f0d26014c4b4819f0f321e6c8ac87ed06d202ac09280d915860e3418f8d04871b129429583a31a3212cc68991250c86004441f436998be31f463c862d22cd0d460048007049e1a4c296865d23b50a6664f84b31935085600480070d26093c2b7857125960854123839d05320bde40383b707be4ef214cc053065e097c16d827d98b60c7c66c424787ca4ef210ac009000e1a4c127832f072e0e7c9de8357100e014c12f82db19d5014e297852d266100260048053048e085212fc425154d091e00480530636091c32e82990ece31c2123c31b063200246878c5f07ba37ac655421586320c6c6c38d0b288631b2044c6c5011102be01c8037191501e6257890c8013014c0578c931abe0b4401b82b3015a01e467182470f324564295856d0ac608543658d650266036425284b11ad2509c27d801500920024246424786da067c6ad4215856602b4168807919c600dc1b68d630c6609843cc9159042a036409986cb1ac9085625784b31ad21b0c6b240798ade158c1c88d5b1ada08546b180790e49085601b852b243245bc2528463042a03643b288250eb2091c60682ab03ba0002123c4630a564fe46b382ad0cd90856099812f1aca11ec606405380a60c7410a4053815e0bdc029825f070e0c746ea4053815e0bdc12682b30a5e14b4295827d048e0e0c6c9865b0c76014c63b861d1b1648643539154848f02bc13e836d063a091a14cc52f0a620f747854247849a0b44056852f0a5a360467c8dcd033e196c3c8879f048e19ec33f861d0c6a373a13ec6f30ade158c9574247857a0f4c29785311ad63c2c6d842158632346a057c29907a60d241b4831d0ade15c418d80af076e0852057c29907a602bc1298349072e0e741b4824d063a0acc19780c7048e09f4668424786360a641e980af04a60d241cb839d06d2093418e82b3065e031c1238c8104fb197413e834f8a5e14b4996424785320f4c6f540af815e0e34057824706a109f61888404848f504c18d8c5a815f0d3c18e83f905320f4c05682470636108c1d08435072209f462b8c81190a00dc0b8865d015e1ecc62b85710ac60a14680805903ee2fdc3a382ab03ba21b213ec3910742504c6518dd502e202bc3db87ed080a0c1c3b38dcf0c92196c314827c886b366ca098c6c8847103c10acc71042a36c21fcc29907a60da61a4856f0ae20ee418c831b1a1e317c8bf8caa869f0da418e831b1b02504c634429985320d3c1b4438d863233621a8c31d19f10d3e14c8c9505320d2416880ad006e05c41a7831d071a36021a7c171006e0b44056824706da0d5440186010bfa0af43d0874307420164140429986920b44056824706da0a641a78791033e0d4401b8171071a1bdc1aa88030c0217f41d083a3057a1e843a18059241203521c6c2470ade15c43da87b30f460af418d85ff06321d2c02c8cfb077232ac6878c5f045210521a8c36d05a202b414c834f0f22067c297852d192e322c125839106a21ecc3d18f8f057a327c33d83190c82323432e861c86a33294372836d0fb60d4464683a1042a0c6c62b434f8f3e1ebc15e831b0bfa0c641a88355074205c462b821519190a6618e82d1015a0db46518d9b02e20a6467c819f0f221e7c3d782bd0bfa0d5214cc2d1015a14bc296824b0722375437b87b70f661fb43d18f8f057a373c33d85f50bf20c64320861d1a36196c13ec4511b99067e01c829f04b103566858d1d0722336203cc053033e001c056863b048e0354166826f00a201e4364827c80f3158c2b881f70c5e00ec211836d0a5630246a18d47192207741c18535138a35040b88839294e123c3b980790e7d09f62b185710c760b34137805103ee18bc01d842f084602b4063836d0b7614ac2d6827d0a6a0a641c18d71161a26b406780d3197626749a88a068533158c2b8863b04de01440fb856f11560ee414c8d07160e3414a5386e50df10a661238299181e36046ad805d0d06193c37281710fc50a66123834f0532309c60686830c9e1b940b883a3103e1edc057434f8a56271455f81dd0746303213ec63b04de014465188ab04f90356029819f085e18ec06a83f904de2a9c0288435069e14d41c68bfa869f158c2b881f70a5615b44e7834f181e020403d8b0f196e26740b18486869f158c2b881f70a560d3c4e744358ac615c40fb852b1a8632444f2915287f30c1c17e8d4681ab014c0cf83f901aa302417c8c1281ab067c02983f9018e16b421785bb09ae14ac2b8856301aa07dc21a844d1a8635544f2951c889b031c2d6842f0b76135c29582f91b2e54740ee8d7081ab067c1fc80c7071e52fc1c48d970c5e00ec00380ad096619fc6af86e501aa1d9406c81310dc2363a06ac4230c76092c00382471036)) (q (ReplayFast.packedGroup 6 0x46bc51a43918b2e4a721c6c6ad1cce03ac28e887b062645bc061897e871716448b442d592563fe482b82d51d2d0e1e3d683b886d34f8c20b420b858e4cbc954820b0b8d0d461708858869f44348c642f785ee0d3c842836f1ff90d3e1be83731fd50bde8498fed06ee41f2178c38b1b910b2e315803b0865046605e811885330bf48aa427d8c4e0aa488442738b2215fa134c5d72531098e1e58a3884c3173ca4a820c84bf4c44007939a84b71ab407584d484b306640c789f88327064c52542539a422f6a123d27111c909162e78f288487004c05042158b9e20620f9c9d5079e2aaa0b8d21f03e50356392948f0ea502e60408e26815f0c3c3a7819481130f241a09086810b1f043e440838a62539203cc7ad0775017e396841b23764c543e8400b80f2245c6e34009810a0024003805f07be002c20240538452053411e400b810a017c004800707be08541b6800b010602bc04480b904b21e6c3f685bf0b7a16ec29585710b5a014c209822d017a0b2c303867b199a354ca4c84a50962330422284630cda33140b88cc880a7021402f8009000e0f7c10a836d0016020c0578089017209643cc87df22b21e5c3df80531bd6090c36d840f06da15bc2b183a10e4a0cbc29580d507a2076412081970a3e057c98c824702420912123cc7d17ee31d4a3a8c78848b02ac19180d91b9e12cc6e042438012001c02f808507be37ac10a8053065e090c38f86e28487021402f8009000e0f7c0418053081e1bf4122405f842a0db40058083015e022405c82590f361fb43a880530a5636b46d8805f0c5a19f46a984a5096236940b891451b51017e6d68db11b4218b402f4215810a0024003868d05ea45f40048007010a08540298c71064636c210ac2f51b45021604180530012001c127852f0a5a15b42b782150d1a090c042839710fe1984588839e810b090c1b6800b010602bc04480b904b21e6c3f680531b6202146d4424381061c7c1cf42158016020c044832f018e0c5c55341df8966362a0b8c639295d02e604180530012001c05c8ceb19f20ffc1918c5b017a0c841658cd90c1e1d9a05cc08319d6020c0298009000e33e41918c5b19ea0f7c677408985b6020c0048007124a0b340298cf9287a077a041c0890106002c0298009000e02e455382f10a56365c6cd8d930cfa192c310866710461fc402f869f0486362a05cc56d0ade0b3410a9155192e364c32081711b1600dc1378661008e22346098c6d025e02e2122c2451a360c7c640424586420c8c62f421585be365a06acd81064631a2044c25b0107002c00480070106022417683911a72035416f8aa681ab158c2b881f7018e067c2958c9f184636f46e884471afd022606385ad010616ec0cf84d7001614ac6cb8c971b1612cc57385350e3e367a041c63b0012001c06385bb0b5a1a3417886d322aa1344357400b80160a2c1498ce700160a5c14a82930012001c6078d7105da34e46bd400b80160024003852f191a020c1298089059a0b7c8aa8d0b01aa346468982730d1a190468282691a0d0226041800b018e16ec29585ad0112085490c916f033e135468a847b055e300210ac00b011234640418253191a014c68d8d130c5612cc02f882f0fae187c06a40898106002c0298009000e15b42b781710da21982041c00b19b20a7c683405f8cfa1a82005c0530012001c1b6852b010600dc00580892306196c02f8925048a0a7c150821527f235fc3fc82470f3232046e091590156049425980d8848f14ac9fc836d0c5a1fe433e879b0ea21a7c2598d78842b08546134245a30633e40efc32318b5017e127852f0a5a017a044c00b01120a7c1518d7a811333cc1568ce6801702246808009000e02240b8824503be304c6118c2905da0b7c8aa800b1831077e1228009000e02240b880830ae2158c1558d7105da45546c181f71afe35e416f81de848b0e4460982ab1ae108561918bf6833f16ec29585ad243245bc23c84d482e3093c297852d0d1a190430e40898cb6022415582af1af5022632d8089183e0ab460740898012001c302804704de14b4298824f00ce00ac05e82ed18da00240038605008e09bc17680530646366a041c0530012001c127836d0a5a14c4651808302e2196c64e82af17f6011c033802b017a02220b8c053194634045fd82af193a460c044c32318ad020e127852f0a5a14ac0578c8b05b60a8c1508c9d17f6460c32d93f918ae326c05581250c6609843cc915901b20a6402fc68d24ad014e0298009000e017c965896907fe35c202fc05300be0c7c634405f80be014c00480071ae20ffc683865d28ee449202fc0530012001c02f8d711a0e091c0cf405f80be014c0048007065e09d46738d7105b6091c6a8825e80bf002400380530a5e35c417682732596067c634831f1a0d014e00480070d26017c16692cb00a64ef416383df003231b467d808880a70024003805300be0b342df85bd01060e441c583f72779020e004800700a6017c16692cb05be09f4041839b1a164ef41ab8806810714bc139819f0d82346202fc0530012001c297808305da09cc1c892cb033e4ef42b785710772002400383d307be343c6388c991b6a358412280ab00be00dc3ed83a302e21ed445d874a833f15bc2b882f68107014c00480070d26093c297852d0106197430e82650c8a34f490693bc8107) (ReplayFast.packedGroup 6 0x59c11386c5241613bc919881d0b5e159c22e871f275206cc3a984e704b2093c6c4932e84b31d3c1878b01154e273451b8afd29d62bfa113c04d291907ce0ae8151088e523c73f83170d8a043c0f98aa71616492ca4785f50a2e482c2779233103a13c42d785670e3e44fc3a98325160507ce00e801501461b14979410d8a46059403a810f0bea145c2f38259068a4fbc35c8375049645847338227224a0c4c0a880e7254a36243538489106e4e8c0d7810d08ba1b542d785bb076a0ebc2a6857f0b0207cc2ed848f0956064c18d8eb6895712ac2c283cb079226922c2c31b1dbd12ae2c284ab1e5516161e583c9137a271c31f89ca83e719542738585079e07cc4ee89e1134e18fe0ff91a70d05139e51d89d716662cdc598942b1669089e03a81650a4609649f786b906ea4584733824b068a043c2fa8517245e1b543538151088e011c189883726fa3724a38810d0b5e15341138b390bb6064c27386f10781139e786831f1d69089e273822707822ad2273d08720820c7c76f4375868a043c2fa8517062e0c3c4878151049e48bc1ba425989ce096231cc2912081139e28b832f0dc61aec35c82c70c72054433d84e68c730cbc16c926716150966087851704b2057437186bb0d723404163834c84b3145c12c81570cf61b8c35d919109cf0a149e188050e9e2a9a12cc10f0a2e059c36684ef103a4cbc2b3857909cd064e12c81931351139e0ca93c5278e1c92255c8a109ce12ac0cc818f00be2842291c10f0a2e18fc29186cd0d0d148e28b810f00ea193c2bd85230b8217d431c85c314d6075420782308c9f145c08785f50c9e18e20b2c10f0bea145c11b81c9045a08cc2e1852302ca18e49388ebe82cb02549f5816525fa1f5203ac10f00ea145c2fa86530c721a1c366863e8d0f05ac021816880eb198403a468394aa17b204bc3c523ad01d604b8075046e2b644e48afb15ee475c519409780ea043c201922f046e025c1e0c3c107960ef44dd43c195720f044df43758daa1a9a04bcab500eb043c201922f046e01d404b822787860f2434340978a2e043c2fa86530812100c91786d50d4e111c0a88097044e1a0c350837507ba1144335828b1d9a405c1948fda8cd719ac7864683a91e011c41b83dd14ee1a0c3ec829720911a9e087816701ce36249d192b6844f01d40878403245e1b5404b84090ca617d428b86f70d42109411386a702ce4adc6c446a782a21a9a37bc2370ca6043c2fa851710ee0c1c182916102ce134c023802b14ee043404885af0a9a16161928b4f167e2d1451e858513b90c9620d87d123d229548ea85ef167a140c5a14075821e100c91786d5046e025c20486530bea145c03a8877060e0c148b0816709a6011c015883714ee04341ee85af0a9a1bc41928b23166e275c51d93d316690c96192848e8de31bc41e683bf13c51bc659183c713ad01d60878403245e1b5404b84090ca61a8411380748dab34f4143881c80eb17d428b84250daa00ac278845d0d7e01d40a883108dab039c353c6d106211a8608785f50a2e20dc9cf80e71a7a0dd618886bf0849025e204810f080648bc32985f50a2e0bd417982ed07be0f940b38837273e111c04b92e11a7a0dd2343c3cf13a50dd63628425156a3c24343837515b11a1e5608abd0a062aea1bac3bd1e5a40441ba90aa8cf7043424b8634864b19ec76b832520691a0e78c909306f241f233dc31906363b4232acaab156e26e45568a2124f22aca329c653046e1952330c34508111956201810f245e195446c88cb11fe222443886612711195643a8655079619ec47488992712250232ac8c9078a195233dc3cb1126475c49d466191b2232c1e088708caf0f241e188c88cab232c46788d510de475c4414653802a043c28b85e70ca605940b582ff0caa15c42bd85230b5e170424b942c8ca718fc08785170ca61b340b4465599a61002329c63f02a6092c12686c50ca31094459464f845a334c11985c3081e148c2bc888e8c7f043c28b84ef103a170ca3d4639821e00ac9d18d33021918de5598aaf0a062ac231ac00f003203da318c05d0c9a4e3a304d07306463b522fac42d0be918062d785b3018917fe168906e8bfb3d347b982cf1f0917e6215842d09d6005a1adc35b1bc517de05b82c88beb10ac29180168be7140c43945dba10e3c6c1b8907e8b43352469482d118850b6616c85a10bb60b4475645dba0e2168616f82d31d19158618f90328a5b0dfc7ac45238a2e13b2290c015004e06da285c3b5075e1bc463244fb8036003c0db44e78332063c4f744d7821e371216ac92b05a903061618cf5018208b2256c72d056a50a493644ab8332063c50a448f891e3c44833837920b1123e2478f1506e2417a247c37f06e63c3a16ac2d5091e0b847eb448f9cf60b5c74544819c46195c212445188a2120478c837520f912061bd836f1e2d11467f68f251e0111360088f1e888f07b402281ae888b0cbc09a81291ca50a3614685db1ebd0a362228fa3051a3d52222c29105363d2a21ac45d050910ce7118d00884710d421191fd230210ca211c423086b3e747ca836f06e60dc47da8f4d24063bda219cf9d1e9a0dec77b4423884652d4203801305e1108e02891cd0c1209c220bc35d0de1104e2eb950287f30fe415282ab1fed0fe684782a120290fde08192b887a3483c04294c88747))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a0bac70f0fc60f143bb81bf09521de43bd91f70f2e1ee48e5866f0c5e0eb41d4827b02e91fde19d87af8b06174ca6243878392179c2cc8237199e0e1c101936e89cb139439c42b98e2a073415c47838e1e1fda39ec53b07711cae650834914dd02160ff872d01091bd64d089411286333c550468583fe4a149ab872d10861dfc3c187810f82472c3fe87cb07b61a141ec43af878a0eba372c7e704ee2ad2340d251072d16a61e18337212114ee2bf8e23297105d637285870bc2174c292853b0dea1cac41d873d0f5e1a041aa81750b51201e3e485a710991f6e5c087e716a911663ed81fd08b24ccc50b480394e60f0c54147fb8392166497791d9012a14842079288870f07242cc8715080246aca6888330a6205f41c3470d8e1a49cc8da8b808e1b2a7c5418c1b22251a1634286e50b0e174c39b841b0e1a37ea3a3ca1723fe27ca378c7472226202c40691cb0f021bc44f4926f13e51bc694286f08ff32e945f78e6d143516de6f881cd06ae35641dc802b1a020afc32f85b707f51fc60fe937124ba277a3f3c1990fad1f8e2c38e4c8fb71e844da47d9936a0f3c53947d7877a52f23eac5830aca444ca62880b064615623e1c7a113bd0d2e1ff819482df0d2c0ff83bd02dd1efe2c18764810b021420e47b38786468a3d6c50701a231ca3d1c58329891e860c8858703c91e5e2e992110ff6235a3c9d11b06cd1e4676c91f320a903c602194ab01e11df600d81c7263d1dd61e191d4813b192c04e4773936a210c0ff8a888e8f1d1c50b46d58daa26d23b2c6a70bd91d6e1528fee8eb30f0c1de8ab2845b16fc1164757878609dc6ba91a920851d565c0899f10822f4a378cba10de22d7a3a3cba109522e02288c10f0a211cfe1e7841a8de306fc75946d5951212a454141e5878a1df40f2467b8796503a271c10309c5139e0ff821284d72d741358b7a821b04342bf449d893a1a62256d469290506e61e681b888bb1c3c3dd445383fe4eca211d0d705ba403a042c08507b110062f3927118ce53e215cc5990e4a07dc5d583ba818312b415c86f108ba2f642738bc307a610140e485e708a6267411b80c124e2319ca7c84230801139e22e8bc317b20f4c15c86f10daa2674229c45317da07fc19d91a710420854273440187a61004a068b0086eb1cb41ba44ad88ba1bc415c83d30cf61014256826b03fe173c1e984530dfa26741ba8b1d019e0cfc9f646fd846e3ea2256c1ff04d62c2c2568bc48cf72f6422e82b90de22f0c13583d30daa19ec4ce437583fe173c8e18e61237e215c10987d306e91b5635681c90a3a399c07582370da91bc6378845c8def16c42e084d08dab0d1491186f70da91be63c087cb23c11bde0b6816927f225a437146f197da49cc54d46d5a2de0c4235fc931126653e2256c70f0959114e3968bec85731afc22e86d50742284c8de880d0f0207fc2e78211030e202c2c5836d0bba0ae45e293e9079e2bd215cd1cb0f821cb4936873907b64ffc1ec85570e121acc15c83530ebe1ecc22946d583fe1aa436a8245237a469c59a46d58d521cb40ff85cf13f2276c0fdc05f234e46fc10885ed06e2154c3e181fa8d7f117413586bf185639dc5e246bf8b9e28544fc86bb80be0f0c4e2426b84d62d9a354cb53048a285222ec45d14b91a9e73788168d431ee49204687846e47022edc2170a5208f458d445d88ba2e722c0d3352639117622e85810bb5195635186a88bb7176c32a91c91535195638a8599039a2a6c917840b251a0eec1b0806d299e0a12273c6b10d6a139a1a3c3ff068d176e2ed8bc30caa26745be867b8b9e2bcc327c2770786193ca2746558caa238446f94f9150119566ac8a9b040e0724a4f8833046e0814a7d91d9021e069c00b802b126a249c488870f25b1176e5e185cf0bb62dfc5a98af50ca70ef4a6482770c9f1f243e8863f8f7247a492085ec8bb72d442e785db08361f243e887b923d217b42aa8b7d105a2bca31bc6ad0a9a0d1473380eb07be4db22edc3c9077a2afa0d8c63b0361161619b94188b0307f42e78bc30f0a107419b8af28a9b399c8b0887a8a470cdc8cf44e797a214345f0445d94ba2e74509845d09d247240d991c90816139c5e1425984b253a2273c4e716a113a6509925b1535139e0c783cb1e59136640693b688bb284c5be845d14b912ae071926a88bb39dc5e144478af64b32143c3c50b160a1a1d7c58b08360ebc8dc43b5819e0832143c287083e0ebe2ce941487230ef49f4841b0aaa154c26c87c886eb04cc20e42b5856a0f52187c6790513026c1c84287a3860f149414259878a0f2c5bf91c916a507ce87e901f05c23aaa0b2c2911c310436037856d0b8e13a4a704075821e0434291816500ea17d428b86d9051209641ba82870d7e34f40f9830f075e2ad2143c517021e1b641ba85f5241648cc40e8287061e1b440f983af155218dc4dc83c51dc2411419590e6875f1d4c1e090af21b90dd60d784470096059a12cc25902190c3e125830f22050c9635d9438861f4ee402386a684b3043c0ea86d10d8220742b3857908ba116c12c87248513059408686d9021e1b44360881d08ba116c144922f050a07cc55689bf144e2b5c1228ac685130a240f98ab9155a26fc5138ad707824e2212cd22f080e32fa0f9c4250f9a011c881410d8a46059403a810d0dba07cc08785f50a2e) (ReplayFast.packedGroup 6 0xf6439c849123564bd411c800906921ac4047814502be15fc1dc84ef0cbe1182272c3370109125600f8a7288b30c941d2801f08b212543868b5e892b07f438693331741116600f8325074a1c345444325813e0e9400f832508b20bac0e685990e2a0d5c1dc853b086a1bcc0fe85d3092a444c3d78829101a06143c080090425125617581cd0b321c541ab83b90a7616ec2b681fd15ee0cdca5b8cdf0d621ad407d84f317c511661d2801f064a174c3ea843f9702468c1e18af6886b073438a83570772471c938859908690c962e98a9f14e6160c19244358b7a0d5c38a87250cee19c436286d10a1631dc1ef82c113a10fee356851d068a21ec73386e30cf245ba1d2cbef0b06174c57d8325866e5312136cb2b0f662ada10dc3df07ca0eda07fc7130e222c5a04fc09f01fe086c9b88746843703fc9b88a1a83eb14ec1dd40ff803e26d400f809f01fe1c542c381910ba61dcc54f86f322264a8c4068781250a2a1c5338081079e49fa07fc09f003e1b5204fc01f03ea09b4889880b101a04743c083a5013e07f492d85650ab2086c35881bb0fe203ec38a8357077203fc45c8951141a0c9421a881c813f26d438a9113101e47dc0c8809f0de64a8c3ec8a8f14e602040f043a588b20704541426d803e2a7c50b826d079e2bda1b0c0811bf907d60fa8361269e16144e54361936e29d41a9c3cf29d107d62e98af9154228641e781fd0322161c65841c1a4b627a20b7c3c9158904de3ac8ac107922c9a07ec3490e7900a611b81c90b3207d49778521012a06dc014813681630b84735401f803e02c407e81c10fee07040b7911324420d4a0b7c53316b2268c5d28945128e0e1c0b78b8486a714cc596898711e623c43f3838716bd07060e08ba116aa07fc37c925c838314cc49f893b133e08dc09bc3870ff503f6058801f01fa070409b81c58d4e444a09bd1130b32488409b41c181fa0db405881c1174207141d0833b0e5a07fc2f085d30a4a09ec8f080850e924fb438487c90f961acc35a80d101921d7c3c0849523ca1edc0c58352838b2e845c0870f04f5070600f893f127653e44cf417781a2443a09bc98711e623c491c40fd803e174c07e840117de1efc4d140fd803e16642e980fd0b0625144a392390eca268a07ec01f016216642f38b83081e1d5c57c40b1803e02c429991c908161c5494683610b3207241dd94cf0ece48ba058c177016203f43ed9113102e1f4c8f089810fce25ea07ecbef170a2d641de91d4816305dc00f81370162444c40b87d301fa47844c04173818e1ab438540fda226205c3e991e124ea25d2058c207133e24e45c0893d15ee09dc1e1870f06da0f4c2e992750f921f2c3dc91cb0f0220b41d291c3038207141a485a70b461c9c394843f019a05cc0ca87b507fe1d2c1fd80fd01920acc058439da7da201c20e43478e1e4b2210cd225259104de2e98533026e08642d48d590392166410b8bdd0dea2e0c0688af907860d0413b92750f921f2c3e787b90f021db41d2820d02760d240c28bd525ea19e46168099243220fc380839c843304dc1a389a317be2f9c0818218868f085c30684e4826f174c09b83470b532e144d1864f15f50d1e24b850f27f635642cc82170dea2e0c19d8af905060f0c13b9035068e410209bc1c90b32174c2d480fb0c1a160c4d18be70a020cec2f588170ede4e6409b8077018e033c0fb8195030a1ab4678842f09a614645eb886315f518365c18d0315f20f0c13b904304523d7a2d4c5990bce2e144d18afb17ce0f0c081827718d246a47684505a3c225da272cd590b321bd45c18be50676040c57c83c31dae0d1c76f4177803e1394a7d84a90b5203ec28281770c1a06643eb8b77170213e4a2f460d82ee2ca43878b551c5a2d2a0bbc60d170a0ef45f78afb17ce13e419b81768c1b2d5c55b87751655141600b82370392166491c91d90a0a20cc0c29303122916a62d48bdf168e06643eb8b728b53005c2cc891f2471141600b82370b3248e497786150c36250447188b11252051c35e86b50b51139628e801f045e081ca4f8281095253ec11b84e50c6e10247b08fad0a0a20cc30646858cda00069c680008c1b2f5c30681990fae2dba282c5050c1a06643eb8b7709fa2e02306c6e5165114165f784fd17cd139600b80fb046e1664299923910664bbc30680150496093c4428147089623d473388bf117a231c46086b51cc504ee282807f027505d633c85951859007e00f87f90e8e007c3fc81752226203433787810ba614cc04f928511ae1bcc378871525464c9c889880d0f024a140c888170fa6202c8e5924927fe478439c8b99130e1ac43bb4175803e1fe450b8ba1127a24e4342401f82ea1de43bd801f13d2277c50b922f2382066488982411016203408791cb0f02283492493fe803f1e5c889880b0fe6472c3d0922f238203ec120810f003e2d2c35a84e525911e8600f8b288f2f007c5aa477b94362fbc5ac83cb23a91de60ba87790fce1f0a3bcca1b17de2d641e5938882eb05d48e489e92392174c2c38b81298a0cdc56147778a2e043ca22417586da1ddc0ba8a172226205c3e99275139105d60df81748eef1e8450c862f23a905d61e2935d127a24e40ba462f878a0f0c4e544b78692021207ac4b701e90436086922e8953043ca7d427ba3c24674936401f87960644a10841b0abe)) (q (ReplayFast.packedGroup 6 0x12a409b841b0f92472c5c0870f0e761ad45f143a9871a285a065c01f004e032c1d4927923ae0f3c56543a98052164429585e704921c540ea853b07720d245d084e515ed09265d094bb1701032e00f8027019600a42f3824903aa09e620581f58e2a164429581f4849309241d791bd101a1e04594818f079649242374249a3920ebc8eb83cf1585032e01380cb049248bc087835516aa063ca08827886ab0f2c1e78ab284f3106c23787c9031e472c9ff8b4884d730e403a4249830e2c9c0c6c18f0796504423741878e1e0f14a10818f16a9032e00f802723922e041b683d300521c3c1e281bf2372106ca1085a70b3a1ca43e487cb030a06340c387b90f0253fc1d683a90492084c5ed893d06aa032c3da82790e9500a61ea83d104d6144424a84a709ce173c02f802913b60f244e244e791da23bc1c389ee894f24bc49683871421125628883d507a209ac2f0840113de125450881ff0e5a12942ea91bf09ce469c34185ef0a9e154c25387708a232fa41ea9279173911be8dd841b0abe154c92343d187aa11bc1e883a1081e173c38785110b32072411b8233040a4e4c0878587002e0f0c4578cce8b0f173c02f942111da23bc0c281708a231aec4f743d188de0f54497892d14222e6ca7c872d07a111be1e294e907aa52ec5cd43d58a220f542378b7d0d0e284a237cbe9248a2d421eac3d517b211bc5f48a13095227045f04511a3922df423786bf142511be04b8be887ab1294159c0c117d103a628185e8804f009c2f3801f01d20acc20183d508de072411b82050dfa13ce9388c67109511be07488a108de286ca7483cb079e2ada237cb571746286490383cb1bb50f5649b8beb126a2d4c5cf86a907220e1c5bf42b3803e009c07485e717da14ac2c88703071a2fbc237871503aa329c39292a3111e19dc33886c50da214848d6880b102e16bc2d887c10fa64b6c30e853b0d320ee4159834908360f544fa83cf159911be1c68a1b237a205c3e994e90c5e161a12cc44723ca27d20a4c7030b2214ac2f38bdd172e282c8de858b1cee20344078b750f021f9438a81d523ca15fc39292a3030a113c3318bcb0a962bb4217808108dd03a645082070a2209645f784f3039208dc34394fb0952527c681820527d6005c30d80e911d22cac5628b7900560f2419b84f903464b5c93b8b7081d3005c0e4823727d608140a483bd29921f243e887b923d217b42f78589248213e45e780e9034649da0a4c017039208dc9f5820511aa2d3455b802b09f209dc6bb81491ec9186e681892316ea2bb40158277066e35dc0a38f5c89e7164429585e709e6183638a81d50bd7102c0fa45a9a5e217ba279cbef114213cc4f089eb077a53243e487d10f7247a42f6924104ee272a279c4f3079653a212ccbeb04b208dc34394fb15ea340c5bf8277066e3d843308f5c84b3096450a451191424724288838d17de16a44f5862f1396106c13b83370f921a84a6245a9a37a205c3e98e770b0f1cfc5624511a39224dc5f5893516fe53e473b8a14887b2dcc13b8aea871b072411b8a6c86b313b400b4079887a152a013c01f094a0f642c8802700f2100c1ac81c9046e08147d48715163e49c4425435997de173c1ac91bd14350d66406851103cb2d640c78a1a80f3009c2eb889b0b2214ac28e85e729fe1c0c0d68a01030a151442780790e2a075444787250ce21b74368853b07720d641c283890c3a0e3424c84d517ea02ba03cc40f03ca161c2238079021e20da223c5cf088d16165f785a90b0a063c27945a993ea27ac1c889e08b0b16f45b082451655111e8de85bd101a53d45b040798b9e27d45078a0523ca44b49fb40278b2214ac2f3820700f2072411b8a010d0e08bc254949f27d646a41028637002e10247b080e9004e212a074c585005501e62c882070a5614742f385a901d21c540ea91c1081648bc223814500f2115e33c937281d3213c074919308ae161c0f7860d0bd627ac0c78b2a8bd7173c73b85ea88af28645ab818f03c903a6427889b0b220614a1781ef17de18342a2843908ae1bec39980e88c1b18344f58b7116f22cac27e944c8c1b173c2de85eb940a283c4f093f723a253222dec3c5270d16a64278207239253fc38181850826151421781e50b9e161c0f785a913d62dc45bc8ac501024b922d4c5cf0c5e4e1c50294c71395161e43c8e7711d1079650c8b8317aa16340f2458591d209dc45b43d187a22d3a290c5cf237a17b42c48a048a231e048f28ba481d3175c44d884f0b2214ac8c9843908ae50bc30e80e903ad115e28d845689e739dc59544958182284222cc0eb020e126c15f9130888f043c223851087b303045f543a5a5ba01d2192c7090e6d027e3408398803f0e9400f809f064a0f64889880b0ab215942c185d3064653121ecc1fd16aa49743c087cb08360f2457b432594e62a7c53e83c923a908e604d851f29e5027e192809f074a007c2e9845907b2125427991af0aca444c358880b0ab203ec889880b023a4c842ae880f0fca20343c08583039a174c29991d5298a176c29482ad05560cbc19e8185032a08e40cb8b93264e11ba279cba10e5a073438a872a892b0e942e98acb235e2bda1ecc01f013e0c9422c83a5092a073438a82eb0bc216642e9852515122a7c0ff872d0b06444c8df8213298a202c8f283410f82472c3af818512ca) (ReplayFast.packedGroup 6 0x2bec62a8ae2849308e44018a8f0b124f9a11cc09b0cf24bdc11c41fb887e2a7a07ec02701fa07ec92d89e90f662722123d25b143627a462a8a0283f72a8c0c3ca83075e26d20a4c18529fe2a5207ec027012e2a7a065c6790471029e0d48442812f285c0148b8080bf009c00f805f17d2173c54d8b5117da4b5420d83c915e50226294876b0f02155426c4085847602140d98a7904c626c202fc027003e017c5f48a9b173a49cc5f6405f80be1c54175835717d2173c06084a50bb213a42cc81cd18ce49c41dc853b0ada16ec2df84350e022a6c0fe80a717c2145c968933c810b496c509405f97d22df402f85990b9e2a6c8cd9119030a047440593b70bde162427a8bd1013619e497b848c80bf017c0e08a8080bf017c9b28a1280bf26c404b8a9c80530f148d1402782920224013801f019602142e7802901fa096402f81c9030e0cec13d85532989061e5af833b0e2a53142a9858904322e4c6e18b9880bf173c0c381fb00be49e44ef83710491061e4f98b2d0842513207ec0290b9e261c4bd805f079225d2014c0cb030e03f412393e1140200a45b942478196061c07e85910a56179c129871503aa14ec1dc8349049227cc1a98aca81fb03f45008246830f032c0c3826127c22602130c98724f2254212cc3750b9e2cb41de87d7299204340c287d1172a464c8f488191725091e1b0926f172a2b2ca4191d1289d061e2e78987075a25d207ec3af06ea27ca042c01f004e02240a480cb0bce091c0c381c9133e16442958ba117021c5419d80fd0109061e12385910a56179c0c3871503aa14ec1dc83491742267c124c33b0109091e387899f04f62e820c3c24913cd040610385e7020105261038089004e179c00f80cb0a5616440a48187039209641308495048e0cec2e791e1298a1f243e88553239647a439d821929061ac45bb888b16e509860e485910a56179c24a898084b3081c12c82610742173c29583690fae51741de94c9030a1c9c08687c90fa21ee48f488190bda17bc9208501087a175c2a3919317990da638788d111a60cec1ce821901a22d2c0f78b4684c331fc500842f04c10d8642a885723d21f4ca41944f15d509862e782610c9e2baa12cc5cf04b225ec1de94c90f921f443dc91e90bda1554416897484b3219c43281c90e0606ac63f8d591402129c2a492f5132a15e42d780491382266494b8063275d061e044801f004e052412091c1030e2604129c9e90d4e46f20c3c027003e02240a481870b9e025c32789c8830f025c4a841498196164429585e7029207240c384951701061e0c3899f0e1e081c49d893f16aa0cec8f0821928ba1f2c5f185a70f0207bc12941879402267c4508bdb01a20cec1ce4149829209048e08b808293032c0a48187142d052638182412382267c50b83c523720cec2d3859d0eaa0da42a280d117b5032e4ce8be900520302044c0cb004e11bc5f7814904b20d8420189a316b22bec1e480890db21b3437086dd21ae436486990d50c4219f432585090a0219943f486b686c34f8463f8a01130610bc1308b7484b3009c065846f17de05240e4825906c20f641c88b5887b30d842018b2f077a0e8420790d086c331fc500842f17be09860689483056e20342d287c7221d09662e78989072225f450083d9132d052601380cb08de2fbc0a4825903ca0d842238261143609145ac42618b9e27d4597858b237a10840c783cb102e098493f87d326f1111e38a870325461a9c290436193d616145ba9501088d0966120898912a6260c122871512fa1c0c4bb92a3079e264c05283608293009c065846f17de268c1d085cf0b0a1c0c0f2814929fe15140c28521225a0962253c5910e0606ac2538c7e896f4f7439244a794024f7a237c01f17d904368e9948282031c5408640cb803e009c065810108de07242c8852b0bce2e1424ac7150bd511be12091c11709115e295889b0bae0f5639994c08203007c01380cb02022fbc01483d5039217541ecc3d910d621a42c885ed0bde162427a84f91326543c4cd43d9902e1f4c93a850487ab0f540f2c0d10b22520c34e880d030a1e043e38d210b4a443c217854b0e0607921eace7712a50f4628c845682032fbc4d185cf0202193c576410181962fbc4d185cf0b22081c1e884f50a12140408083d503de246433c92e887ab193c57843d18b9e1a9c2f741d78e2647d439981d6875313e42d49382819726741ec8beb00531a9ca414027804e007c065802883f7173c39691bf23c900a601483a907a207ec2f381c9046e081427984030df907ee01483a907a2285c2e789f313be07fc39681fa87a300a41d485910e060e341e883d50b9e27cc4f481ff22d2469c33c85ed0b12280a1eac5910a56179c4f889e70e2a075429d89c707720cdc25b43d1942e173c4f989c9075b0f0c02f43a98752173c1d683d1039208dc34384a9040a005c1ea846f08361f243e891cb23d22ddc2f68553259111be4258657114d0f560e48237040a0f541de88d110950f5638785cf083650843e487d1030a1ee48f492770bda1624920827715c50f461d683a90b2214ac2f383d10c1a27a21e8c5cf13be194c4e443ad87520e348e489e9071a1c0c2c883ad078627221d6c70f0b9e106ca1087c90fa206148e591e923de4b2439d85ef0b5e283435884f5021e13ba1d4c3a90d0e285a1d4c3a9142e))) (q (q (ReplayFast.packedGroup 6 0x12dc87d44e989d2407c70982b1201d13a627482a5054e38f2274d0d5055238c2273c64d0c4e199c9cb940485c33b9c72882e11d9d139614082830032312a271cecf05ae3b52139c52b04e5136687d901d05c23aa225bd06d05ae4072147c28f1c4d094e1298e92893704ac76c4495803200440514269a2e609a48b7447988f20cec19b895688f3289c19c895888df0b34954445d8bce4a02223c4471daa0c6476944478636158201fc9690d26030c01f43d987b238ec0968de886d70fc4377836a81bf011c62940db81b6000c06f444385a643c2220c009188104962208de1024a37a2220c129025e3942052c0a1014a1664a6e443f9b3e362c29a8c96887b10f471e82ab21a910f615782ad1c6110d6304831d06363ba2210c2dd21f9105e20b8e13055e407a20bc2a3054238f21f3c97905420a2c70d41a383463ec21f0ccf522fa0454103883c815311a405443d9826a04a477243c5849e1ccc34a43b782b23ec21d6c2e92689035e11488a4815700bc05591230ec6035a1d4c47922e504660368118815300d431280a9073b4e346df4391aa4e448a17ec64105fa31821bac03b026612bc99580de86d300ec16f84b3035a455c06f436192ae269403e8a2886ab1c3c6c84353929e27dc03f89be800b00147d8435185b63d32058cfb101623d321a5cd090a750d0660a88b88597033c1658212821b029c0864233a7ea08ca19ec34501d64d02165cd9d0efd0aee1f083e7076d0a36146896b0102262a146c07d00f62b3a13ed2e10216028a13dc01f178d096e84382db201d096600b810f0be9094e71381231db1092639782bb07b5091e1a280eb27f9089624d92fe843308942bf420d8caa133a084c5f909e1038e071810883cb02ac1a841c1806609f20d6c4b3059506a6398841683470514473419b8ba6235a053c593014d065e28988a2831b1844a67403d807a42e20c3c7130f61060e1a2819682e3464c1c985448293040c0a4416f835a110a0a4c6b50676478410c88210f92156c2d19300826f1ad4271410d8a3200a4a7741098a3a457207ec5e50e3250d2042c5010d6a177a02fc6b5075100a624d9193087214640d18e46804f072411b820502e1009608492f2803f009c012802901fa47b400f8027004a00a407e805f021a02142c8852b0e2a08f453e8149136a07348d5820d035209c409b8a728293173c2c583cb031e49fc34e807700fa2a4c1e88a8e826f0f241a08cb91f061b7429d828c81fb04342e7823d12ca03f48d585db030a1e0412c4085821a017c11e899d01821a740c291ab0109043654f91ed133d017e38a823d021a04dc0a485910e06017c8b492a30dba029407e925b1392280c1a0807f1bf105260fe8096826f1c5411e8a9b0e06017c95180a5026e26d453987d900f637f209bc0a51296257c1248962821b08f4086871517d2267c381805f2546285c57b8bd3037a0f3c1a08440821b1c5454c870300be4a8c052825281fb496c4a84097826e2672014c025004e007c014809723da25eca6c8980812f2a7c54d89651506173c53e8aa3077a1f5ca64810d030a1f44549919323d220645474029804e009411e801f0052017c4ce8a9b17d207f409b402981fa05240148703012e173c0e0925b28ca254412385070a8a28220a4c0fd030e2a7a07ec0fd00522fbc2e78b851346466c3a0818529fe2f7a014c1fd133a00a409bc2b7018100a65bd8029142103f607e8a9f12ce2a144db81e5029216f207ec9b1150239dc54c405f8b321c0c0d58a0118fe07c42b484b6804b009c02f802501fa063409b816f0306173c96a91af083610740cd833315ba06543bf943104d9066e59683c91595060e0e6825b24e216445aa81cd03fa2bdc1e4833703361e34a5b84ff01f604140c286b117422f8c0fb81830a2e0254278416f97de173c0fe8785083610740b783c915f509b60e6825b24e216448d5823903ee060c04a808f02a2051490f8df1057e1804062849b253d098e38a820d0b22174439292a30ce21b1436887330c3a0b04130416f866e2ada09bc02700be063401280fd02de098c0fe813715ee11745c042638b9e4b5420d841d15ba1dfc40585290bda06142c4823916de0ef45a0416f831a07f4012816f17062d5c2918af884b31dac40694fc82df173c0fe8785083609b41de816e831b009c02f8025031a03f454f82590b9e29f453983c9246e0cdc3e494c52396154c2c492c9151e0c3c54b42618d3251bc2d7918523dd096e00b85e5194d09662e7871514fe29d41e488130bda17bc2c484f51522026c33c823924a64a8a106c5910dfe518a0c6c027153e009c0c641e18a3a096a0c6c5cf1506200c539827708361f243e8863f150503f607e818d0b9e078492d92d5139249644ef41e1831a173c0fe925b13c2497c4e5418d942e45d43c491f706aa2d540c785e30cf60784450858d00ee0f445e940fd81fa2a8c4da87d923ad03f653d89b3031a2a82012c02700be1644175870301fa1c549f09169254608ec36e86770db607ec0b5816d01f6031c12c8185041a00949e08786841b08ec38a92a304a608343c0938b13690966381859129fe4b9c2a5425393662a34538824981020f3c6fe41fb8a5644ec8a740fd80be1c0c01380fd0356280463f88a103f608e48b9839f0492094c5c28ac316de46bc2c494c516be0cf41a542538f66) (ReplayFast.packedGroup 6 0x7c4fe40b986620cb2045c01f161603248de880b0f7202e40458ac716b6149c5c8408ba37a20343c0880b2396173c00f81ff08a6022c10895010bc102e600f8b0b019246f440587c100c2179c0ea871507b614ac2c886570e7a1b741a482b5158e0cc43818ac70b221c5495181fb01722e1a1edd1bd101a1e0400f808b171d032600f8b0b0b9e27b44ff80c90f8a4c5442843cf98562f22148c29109cd02ae09180aa805310b4014435986b24e8a1cfc359106d02a615780a8873718846df4201865e08021ccc06107350e5e030839e872701841cc438780c20e5a1c2c06108110e0e030840286db0184489404180c20102165c0611b5503ce07981ae8203075408041d78ade075a130c60704c10356098896e814f0db406a4029814e00a202fc5cd00bd027e030809e84ff07342794275a4e20e1a124c5310ef9089614e8630842708dca3c418d8e260632100c2750ffd062e2c1858b135905c62cb860c812b19ec11b81ff0392173c2f6880d0f02300c108408b88a6194a030c63f0d02018404583ff032a02542f1859f288d025604583ff032a018400f889711260894a7c895d067e10743e891e92226520c33e8a5c8117018400f82250bea292404585e3235e08048ee85cb148a4f8452e408b80c2007c5248225012a022c4ae409580c247840b887c90aa636ba030c06103160ffc0ca8a4d1516173c0fe80950596263a04ac18b149a0184545822503fa173c48383ff032a02240c28239175e16242f68d4b101a2dac3c0809527662eda0c5c061149a2e3c9398a8a81931cb4a654061844a01841ff91c9032a241c4818a4d16d653e4387898f019e173c066911329060322066c80b101a472c3c095050e6d01865c78061044a241c4818a4d16d653e44c781ff0b9e0c0c15b858301932edc5008bc280c308940e485dd08024f844828901149a2e3c4c78bc30b9e1cb40ff8525222646fc10987ad1016203c10880cd01921f048e5875f030a062c12483db0e721cdc9ff842725ea0ca4193855f0ab61d0c03b8060844b09fc00f89af0b1608942f181bd108a0e1420d422584fe007c4d783af148a07542c582eb0e2a08940ca817112ba0d141c9852b0e06164495181fb0e7a28cc29d8a5107060f3c04084e08727007c52e91d5070b0f3c5194303a57e49ba13fc9fd149a09fc92d8a8a84ff09fc5b5870f13fa0c0c5c783ff040e06545268903120e46f4405880d23961e0439b873b0b4e1ad43de93b30bd62f0c0f78bb6860709fc5b589fd1856293213fc303032a09fc1ff89fd070a07543274385971e293438a8385176e0e4c5e1852b0e06164432b92a30e7a1b6c5d78ad90cc20e0c28186dd0ad50e4e0c88c6f26061bcc9518bae870b1c541c98bc30a561644a7f83850e790e4e5c7872d149a173c8df864c860708944fe8a4d151607f41f18528844b0b3420240958a161c540e6821b1ab2166404a839322d21b4418140958a3a4f849388599251608e404a82248a17073438a8357077216648d592a70726019c4409168880b47242024233839208cc955445796d2007c52143e3a32e4a1a1e1c5910a56081c2f385d71136075c0d487250ce2115a1c7cc6f178109f63568247067a147413e422582a2051490f860104490c0e2cc81cd06ae1c548b491c70772086c33b86c507c651bc285400d89920032045c4050392048411b840129da47640d3838f0b324bbc0e4801f068a0814181808f01160f0c140840f29e11a762808bb28d2b1af437146878da21092341c41d0b3f1f2496a811d2396167c2ce8c888d032f2430dc01f14c90c0e0e4820506050cce199861a8cfb280452b467b8b061b9a330c52b0b2214ea32bc7030715194e32680c08c9f293492d85e28c9b07fc738452983fa14a473893b3030a2f0ca7f8bb682e3007c8f0833b0fa253148f485cb0b9a4ed452e8a5702e2294231fcbc70c5f007c53044b58356164c61991f1085e12d45c4461ba88e53143e4859f0b3a369a03cc58f00f118360e681a7013207da03dc07b06c201fc4d54609a45e1e4a03dc1d900f60d822fac72d149117ce38a81cd077117ae52d85e9803e2ef22f1ca8b003e287a2f0cbb924de2d922edc7390e761cb43878b5e8bab258400f89548ba3262c00f895a89ff12ac26944eb9bf23e2c1548f4688632f0c5d78431176d070609681331bad046e0988e4e822b11ac6e581c0817f046c08a80bf09d503a62e680e8885713fc21544f789ee140c27c8ba88b7b04f4976442ba1f238ec23490f286b310ac216835886c7004c1b142db99d6351c16d8c40888311046a344f7975a13dc5dd43e7a9523d32147c28f07ce40da2d4c13f0b5110d621a87908b5301b41149200887b10f484d90870562389a20bc4171fde389c154909a893708a4a3343d987b2126c71345a58cba45222c6c6050c0e301c142458784763ec2163c04700ce037c95880a084a70b341634125824a094a2c2c151270915a62c485f28937126c84c447788d2545423b444782ae3ec2032c06522650d36223834c8ac3011c6e4455582a23ec2077c2cd01dd153e2d98744851f0f9c1478fee8a9316442ca916e8a8f16c455245238b664c12290c1c9046908c612082308a2308f46234505961a35c216bd02305ae41ca27fc4ff21ea11ac71c44ff88ca119c71e44f189e240041b88f0689e30dbc1bd8f20896f)) (q (ReplayFast.packedGroup 6 0x29e2e7801f0b06444c405880d23961e043378b39033220a41da85390de62c2c21780a716d61c3c39b85a7245a083c0b98bb6814f007c59c81990a6601f42cc871508164a3415c92a30e4a0d7c97e867501a501fe01485cf003e02145de4029803e2f24014807e813307242f38278805300a403e801f035212a44c7407f80f201fa04ac1c9261501fe03e801f00fe08dc4c7407f805206a403e81c9003e465466991c101f6263c5de8b6b0d6a27043878ad90e762edc42987ab0c6e02e45854079814e01e403e8029003e2e446ac890b00fe02645d882152792025204cc5990cf24d9c04c80930056044424f92c6812b007c0148b91239201f46ac806117621424064810280ff007c03e85990b9e2efc03f8501178a17bc3818137102e1dbc04a41038a12007c5b68adb027609dc5dc920b0a1e34f482540c99216072407d8113022200ac0d392f528922b6a03fd113102e1dbc00f8bbf0a02032403f8bb08193140488988170ede2034337801f00fa16640e480950de608240c292f515b601dc09c40958cf2007c28085cf254615e456d80950272034403b943b177101fe56d807f027101e603e85990392179c2e7801f020614ac0d584a70e0631fc90d8a01026e032497a80790e0e1c441cb842922aa16bc2d88b1708f647d40c3816f05821a64358873b10aa47a4a41869d0bdd05be014807d003e2e245c594830fde12d2081c0e9239201f46ac85cf003e2f0c5b5911311861c3c042873b101a205c39b8bbd0d621f1c3b785a3020648cc905843102ee2eda081c907039203ec08981110056069c97a8ad900ee026419c93a1175d03a601481a8810b040c04240a7803e01f44c780978b32096491c40958a020ce408193e4805301f400f809700524ce40f381ab059500a60b780a7012e063c04a81ff00fa07242f382b701d214ac2cb80c9003e06440148b6523662ee2014c5190bae10e42a280290df608320b7c1ff031e0adc03e80950b2e179c04b852b03924d6c00f8c670e2a4a8c37d8bb70caa0432053c097031e02540ff807d0356464c15b81a4812f007c04a81ff0b9e17745e18bc90a4a444c396880b23961d7c39c93ff09221ac40f58bbc812b025c04a80a70b12007c2e781b916d646cc5e440a7803e2d8c1028b30812b063c38a80a703fe025c15b80950b9e142410a91a5037d029e00f8bae813f1bcc0c280a703ed025e04a807d0b9e007c04b886111ee162410a880d0cde092c1288137013e23ea04bc07d012e04de0d5870318fe28048b98396812f007c0b7809503fe025c00f867b0b9e17b4406818f101e1f94337813703f504ee19c813a83f7007c33d81ff00fa07242cc81a5106a23f45d781850e2e141c97a86f300ee11cc8b441a5803e2eda09bc01f026e05be5e4801f0cf6173c2f6880b239649bc5b5413780fa007c33d85cf02de17b440587f30bce319c09b84970a1e4fec0d28229241613b435c856723b61b148b441a58a1e125c03e93fb03921c541dd9409050904de00f818f17922ebc09b8bbc831f025400f898e82df007c33d85cf02de063c46d83031215063e03e859907a6063a0b7c095034a01f2069cbb726062eba04ac07d106601f411b8095071a034c00b81c927d605bc0fd8c3b251108168d98bb083f7007c99c81e7919646cc484409580fa007c04a41bf8b9e17bc40787e500fa16640e485e7003e07dc03b81bf04e6113c5d78bb70b1211b42178846837f173c2f7880d0f0207fc108801f012e066459c41b996760c0c59141a58b3207240fc91d90e2a01142f38d4d014a018c1164191803e233446d418f881e08ca0b7c1c9046e08142f3827f18ce09d2079c00f003603ca064c713254101f60c8816f0482470403e801f0192063c8de8245101e26148fb81b9158d066e33f9147057905be0b78191803e01f4064858b237a203c8fb8d1716d5022e22a808b258d05be064816f245e470407d814d021e051400f8bc9237a203433785cf003e17a402f86b50bbe13f40c880c1176e0f445d74191803e066c5d7842f28a105be064801f00fa09145c7407d80fa03a600f8b3881a7145c069857b039e09aa069c10f040a0e92045c59524c901f603e808b0482470406491bd101e47dc00f80d316da264412b8ada81a701f40458241019246f440587b9003e06448e081fa8117022c1a2807d239203248de880f23ee202c3f987b90b16179c00f825902de14ac2c891a9034a06fc0c8890915b6034c1e38bb903ce03a403b8bb10a3e19e49b3848d177e113c27c928f27e64baa0d2d1c916d505be8de880b0f72007c0fd816f0323149c56c416f803e2f140c8923d15b5034e2c887030a56081c2f3845928a6226c2eb816f01a606940eb845f08b9078e0a2824080fb007c064807d171e007c1e78b6a80fb032403e81a9803e2e3a03ec01f17921cb40ff91bd101e47dc3f2880b2396162c2e785dd003e49b42af855b0aae1ce49ff875f0d622ef424884d703d6263c5d7850903c601f40c884711786198c32b40d38e0614ac2eb889b03ae06a41ea408b8116007c58580c9056a2f242c88703237a20343c0880b239647242e7801f1206241c5b5870f0e761cdc35886b50b4e2ef41e18bb701a6083c0c2854b23de0e5c2d781eb22e50ad600f8bc3003e03240458bc9239206448de880d0f02492440591cb238607ee00f8b6a8193) (ReplayFast.packedGroup 6 0xe8c03081eb0c8e080c125802b092e06420dfc51d037e10340e781d71fba22742a741d7837e103436c939c839f06fc206851d0496074c0e786d904f506fe05c81bf03ae088c9178d3c844706fc360851d017206fc0eb865d1a0205ac1258203070a0fdc123822302ce04842f384a50d8a10f41d7827d1a8e426484d8e27210e11dc235868503ba425c1cf8f1a84fb0b4c13e43af84961294003906d20de3884830847708d61a140ee906b1e260e7e26486470a920f3c347836684fb3b9c18d9070848f0e7c83490952286110a0ebc0b9070a06fc1a683c50d82075a0dfc51d0172080c0df422994ca29141d789ae840701340238166837f129c137863b0dc502e608381bf074607a405c82030452052c26684a2840702e40df84cd0746190428e8421249d075e206939c837f06fc206851d037e043c269814108da03e430286070d2906fe083810b0496109c02a802b0172175c8b7864701d60d148b08061092e07ac0c8d2a307f61a4c18940b98496179c24f80130a62080c0e784a7037e0d140f0842701d6170424c91610c8e01840f5902501723564114827d048e075c0c841bf893e004c25382030a62043c28e85e7081a09bc26981bf0c0a18ec0a08694894f190413783a2893f041c085851d049600ac196805509a61b6428e824b02160cb4083802b00aa011c21384d303d20f44030816d027e08a424f44a3870a127e84a8ea505a241a224bc395161248d21b2c62508d20892069c5910e06034a166c2cd06c9124616685f6832b0b349e1418f831e06520b7c2cd02dd03a616680e881cb03940ca41e183c20652069c2cd01a50036166800c84fb09f40ca4473859a1692238c2cd0b1911b61668ac888bf0b3427243e1859a0f8207ac2cd01e9117616692de86930b341a4433d867a0652123c247032909b6136819484c7098c0ca43318662065207fc0ff03290fee1fd819483d30b340f444598a9a0652229c2cd0c690d3e166834e889f0b349aa420b859a082a12fc2cd04bd10c6166888c8307060c0ca430386060652216c2cd240910a6166943c884f399c0ca4423859a4622210c2cd18c1107616691fa88370b34a42440f859a4cba204c87b03291016166881488070b346e942cb85960652200c2cd1a710ffe166857287ef0b349de43e3859a4b2a1edc2cd26210f561668d0c87a30b349dc43cf859a33821e3c2cd23190f16166919087870b348a643c1859a2002162c2cd05890ed6166913c860f0c1c0ca430986120652180c30103290be617c819486170c2c0ca4305860a0652177c2ef03290bce179819485f70bec0ca42ff85fe0652076c0ed03290bd617a819485db0bb40ca42e585ca0652174c2e903290b9e173819484df0b3413742c3859a0b0a1d2c6a503290d161a2819487471ab40ca438d859a1aba07bc2cd01ed0b2616682c8862f0c5c0ca4311862206521c4c6ab032909961328194861b0c340ca4385859a0e12070c0e10329039e0738194857f0afc0ca438183aa4d6a075c0eb03290d9e1898724859f001c6a382cf19d50d960a99176846708cc7ec8fe906e63f6a1b1d0fb203a0b7484c41fb9f623d3416e8f84831f07ec0c7409583f60252072c1fb01c90d6e0fd93b0869307ec1e2433983f61172086c1fb0219009e0fd802684c707ec131433183f616da07fc1fb01fd075e0fd81d6865b07ec255431583f61952189c1fb23e90c0e0fd8b16842707ec10942d983f64ad20f7c1fb03dd0b2e0fd8d8883a307ec0e842c183f644e215ec1fb23b50ade0fd921e856b07ec399428383f61872015c1fb00550a0614082a70c710a067e8829b201d09fe80f8421213509ee0fd84fe84f333ec371427787820efc1e483cd13c509d671183b880ff01fc13a837b0a5909d67d383811e95034613a85f101a109d67798ef506de3baa03fc07f1dfd030611d8e1c80f3007c0608ad715aa01e4567426b8c7a51aa060c01f01822b5a12cc257144e0efc520425787920ef45114251853e0aac70540c1803e03046658a68848b1664392424384863a8c1bb8e9884870dbc1be8e9c846708cc833836f20bd08ce1be837720b108b617d9154842b4e4c1ee92348423084410a90b306f243ba10ac21106fe0dc486642119e823c9c1b98f32841f15042ec420da00a40b41b990128413240c00f8892840b093c125916326f60652079c68f04c1023e0fd824f26a5007600e808f03e207ec00c80f283ff070c2b441fb920e007c44b41eb85b20c4c0ca41e7862a4f140ca41bf89321a2c26741b98e0206c41cb41ab8a3e51420d4c59f0835069e396945c83331404042859d0b360fdc2ad92ce832311d423e857e831f093c9b4418d94d2007c50e4187805209ea07ec60f01fa128a03fc07f1de905de1bb8f4a82e7108c843416f9cfe462c3a7411187462892012c1110849005e01280170a2a17e209dc39702fa0e4a09ccd451a8614ea09bc36306c9040e27581031bea0abc7aa411385060a04308801b06cd044661a8ae8820713ac15182a11c0903a60d585930e06034e1cb839907125442068cf4906e23d2a066c2df2131032600d8242817301841ad40a7a40615840f8407f86fa3baa03ec18d050900a600f8903005101e60cc93028053007c5e4802900f201f42e7801f01d2081c03f80a7017202645b589070e1e07bc5db948301a2033205cc01f1785)))) (q (q (q (ReplayFast.packedGroup 6 0x32e08e880b0f161fd470b8551251d03160fe85cf269a02e2053c0a70e1e07f43dd805e814f02e41df805f830628ca020c38300c216640e680cb0e2a02e40de8041261e46ac05380452916017c29d4041847a0d1401281cd0e2a086c0308599019608f4062804118160692065d2030ac207da020c1cd037a086c01280c503ee0c44020853a818b05740a88310814f0fa41ee835f0dda1c540e682bb037a086c2cc806104124c3c8d580a729a2019c0228541033a1bfc01580cb0b6a04ac17f8c490189032e2e38e2309420a0a060c01f0246287a02fcca919720dbc65a4025804e044c03080c100be09ac2c8836d0da20c1c18080250349030602f806101fe009c089826b0b2206d41b686d1060e0c0409580c10349017e065802702261bb4030820901fe0c0c13581b506da1b441d183070602179c03082090b221bb41c1860901f603f48578021002605fc10a83391c46116ca4d8145100a061c02f40fd8bce07540fa40cb874a009c08986ed00c2082407f80cb060609ac2c881b503020db436883a3060e0c04301817d239a150408185e70c12075408085c7020e03f2081c0610256069411d81af008a040a095c1cd07760d2c0d241138da2009c183830100c204ac0c58113030e1094519418b87460e0c030820901fe04ac0eb81870bce1b4418383010172470491780fb032208bc087814500be0f240c582630365017e5158a31146a017c516419180c2064412041d7830e2932095c0ff0da20c1c18080b9025606920dfc0b90792490a0d2c1c30307007c56c412b874e04ac15682a71fe104ae80882a3211103fe01383dd0705032e1f48734813b39f41b98e84804f1b04013403b88ca00ec3128182804f03fc01383a305ea0c1c18580b9019639e41198fe70d223f7c01d86d70da23f8404e8fe281970c1c18580ff037e3a0c01383a3201602e480b837320621a44814812b05ea1b5c368902b205e032c25781a4837f0c7409541a983da09020c1c4af07e9032e0658fdf063a40a2095c0ff004e0e8c183830b060202e473d86d70da21b047fa8ff71ff60bdc3488ff300760276257809c81ff02e4183818305ea08cc18082f70616090c095831d004e018431382a3280a1e6c3f6866307120e8c10480ff0e4a091495182910cce16448bd864925360a140d441838256009c1d182f5060202e434881830dae1b040df81d706de4384831831d2115075e84090bf063a416a0dfc62704ba1e6c3f6866d0cce119432581be83531b5c36090531d120784827418380c2009c1b6812b0cc60c1c18084250cc6342460e81a9030504ae01383070602018409586d103ae08041b68d090352060c1fc8e35053e38aa0c1c3a30d220e241d28209008a3404308865f1db6502c0c193d50dae1212100c0b903fe409c1bb90b083af1b440eb80b904020ddc18090a705ea41ec18e86c12209080636882f50602420c82e831d0d8243220ffc36f06fa432a0ebc6d1004e0e8c17a830b060202e434881ff06de420c82e81d70d860c7486441ffa11e437c750906503c2439436188c483af430c74d90bd03c2420a0dac20901fd06a610480710352388c29d86e9060506a600d800f0a7a16640da412b8da20c0405c812b21060dbc847412b817204ac81f836f208d04ae095802707120e8c17a80b90516075c0f0831920ba0ddc0d441e1826600e431984af04ba0d0c3cc801f22b2036a0ebc2f506163a3c19386c11d6104ae36883010d3604ac6b990a2825704ac36b905082570bd418c832120ee1b0c83c40cb88ca18941ba4027819648d41838301041202e40958027030e11e4228412b819604ac0c381cf949a08a4530412b83aa534c205838281971b5c0658382823704b40938ddc80d304ac03440d19ca604d408d40cb8172032c11d830701a1032e0eb836d060e0c0410480cb039a073c07f8599047209b439e8d0900f1073e11e91aa81970c1c0f083a3060e0c2c18080cb013630d434381ce819702e4228816725ee340c0ff80cb039d07fe10082510cd5078605c823d01a1075e05c830718b9073e09c81c3003e29a455c8ad103fe2b3a03cc0b900f2070e50e8123144d062e813818b252a38420c5c3f903160aa47f641779f4e05dc7c940dd8076187c29a87e10ed20acc06e41bfa1ce0dbc86241a9a0ea314483d418b855e0fe209cca7115ae048e05c801f035228c41e483830246062c0e68715037a166410b8139047a4a9c65c8cb7086504e60e68715037a02e400f8a310792166419b8139070a0d120ded459077106a60d4801f146506a600f80b9079206a45324191839a1c541dd859922d207d415c84fb1101048e0918457003e02e452382590351062e317818b003e26ba0c5c0b90b1606f41e59362824702e41de81230352186a091c0b9077a070c00f835514c502e60308b3900c2028e00f8a3e80d3111472981231d29009e2cc8026807f02e428e81bf068a03ac0b3833d046e109c32382030496179c01f849522de028c16c85d700d2078424c8183862609ca01fc1bf074603ac1a2842722c201840f580b90a3a059c19e82370c8e10bc2f3843908fa11d423f81830d62064415f80e30b5a17240e786f3007e0e040c5801f00522e341c789fa831729840c585ed101620348e5866f0bb614dc52f41cf84961a4c1b34191817214740df834501d6059c21384390122) (ReplayFast.packedGroup 6 0x430201bc0b9060a03f401b802504220bb424780ad05f20184a4780ff0c26424c871812f01b2129425883a90c3103fe03080b906f2458485640fd83b6182a013c0ff01f9000e11d8177004e000c7ac4223817208ec03f40fd81fa357206ec4b301b9087e3278bc6843710e40ba421786463b9a013c37d06e6009a0efc1df06fe0dc484241df9e3a0dcc78b41db83b63a741b88ea283b70dfc1bc8e98837302f405981ae82372b5c00f8a30813f092c12780ae8103377c6ec837f1bc901ee03d811b013e174400f808106c1031e063838703c106c637086d909b106b616b90fe833f16bc2fd416387260782080c10115ad056614d82b11c15031e27890dc813f253c00f89488127166438a81b9039a4bd49388357018e17cc023842100ce0cc2048c98f0107007c4ae40098e2a07342cc85cb0b06444c406866f0e2e027c29c4007800e14ac0048061083a0c14012819f0c8e14bc2b7856329990026004871f000e1034003852b0ada158c0ac848d2432092c298808301220394049821e8107002400386470a5e14ac382839501060566004800708f615c40ac8395226e001c29582232431056600385311c52001c29592190a3611ec2b89137043d020e005852b243216ec2d6829905f61352003c083000e0e54004c56f2545001e0418571000e44dc2b1856d090e05640308d471976058c120400782b2020c030800705fa351a003c0090c8a10840ac80830012191403084631b16351c6cb82fb160a18ac6208007096606b433f87df10621a7a0acc08300c205640d8800703b6092c5ff823883b7020c197800a8363020c19781b10015056600485630ada1c7c245400982b2002410d856d0ac6227c17d848b02a6544a0acc08302b201846a341598012020c030843f03b6077c0ac8cba83bf092c298856d0ac6121c24284010121076e0418061049614ac2b68563133a076c2438d8f17fe04b463641db8a5626740d88335000e020c030824b0ada158c1848265063609446368bff091506c610d8d108123024416540098106002c2b1856d048e020c00482fd0017018422040098106086c030852b03622f640ed8c4f0012002c3708d5483b7077c62041b18106018421f40838ac6020c023856f036209c2041c23503b6020c1218217004a0bb4003822f0ac615b4245863b28fd085e2b1856d09161c7c0ed80830afa085a11ac5630ada10b424540838ac615b4245871f03b615c489b8083042f14ac21f8505042d020e2b1856d091618ec0ed8245048610b40128271001e02e42b1856d090e122c23185bf0ade15c489b823b048204840a682350106096c13b88810771096e2958c95187a35fc6a18d790326007c1b4408387ba020a128c6c70ce631da122c56d0ac60914123c48b0dbe121a122c04704e2158c2b781b0845f30bc6668cc1096608ba121c56d0ac6090c44f82fb07aa122a121c04d0ada158ca49856d0ac6523c24281550436544c1829347000e092c5ff8d47060a08e618d8c6c8467001c62082d11a8d08be2958c2f1982335464380ad01b9086e28c821a8447146c10fc2411975086e2dd856d0b5a158c26784d1090e12142008308842f27e400f89ac842b096c74f413b840604ec0be8cc703c1009e0138ffe841b0ac41d54203872e1d4c0f04201a7260d6c16041ff89c63b9a0fad0fd1c7e0ac486b41f1881e106c8c382c28147028c51d41e5898a544a021c043009607c20f1c53106b507860518b38820b107c3e487d1239647a432c91c28197124c27c81050196087c97c855d09bd070691781e32381022e2f2808a836b00d41b24095846e02520d7c2d5062106769bd830c832b02f41f041919cfe0c5a03dc1210236007c03d418b881a129c2694183a6f61b640f34181807e10220a7d161032a0f44269412b89220f0c3038bf882370a341a9411399d6365c16e8d4681b7013c07740c9a2560324084406980d2099c06d811b1bcd034600f93aa80d301a406841079c7e389c16e8e1282073e141a88e6a820300a451340db81b6111413340db888a0702063c357070d027638a824480a7263401489588073003420940278202009c04e8003198e0bcc11982ff05ee0c647e6831b1d963d242d49002804f000c6638027018e00e4119831100a6401c06d900b198e009c804900d18ba0d1408186e10419040e3258629096231144178825064e053c3328fcd1c1e118ca7140db998e009c06380390d9a0c42029c003198e009c01c8233018e0c4402986c92015014e19483271d96460c7e640398006331c80183df0705000e001809d198e0404013891b06de0df462e8039210a0b9c11980531dba0dbc1be8f9b124242ea029c37d06de009c48d8039210a0dbc1be8053054e1b740ff405383ca0ca486386cf219d00e601c862d053e50143cc91590206036c1a18053003e38cc76e40db825e3e6c0d48e2e80a718b414f94050f32456401c8343003e036c7cd90bb0962014c86341038c5a0a7ca02879922b200e40908343003e036c7198f9b09623b740a690c68007331c080836f06fa317417f82f305ee08cc001810306363b7409f8f9a8207131c18d8edc8007331c0808383198e1294013891b05e608cc33f82ff05ee0a7c31683d30d3e066c41780030f2a216a080c385198d03fe07f837d06de35ba07fccfd06e6339204ec243013903f66c2837719d1)) (q (ReplayFast.packedGroup 6 0xfcc0128414806f1854308803681331854308863d012e0e34266804b228244340bd802b0e361c8401bd1a1006d025e34486a3041e0d3a016c00312e60f3c31e838d097a0b3c2668bf30da2012c04b8283057a1bac37d802d036d025e1268650812708f4049409580063eba002c0030009002e38f800a8127000c2fe40898e061bcc04480930d02178c526895d14c20cfc3414093800608f400f898f019e39aca8984a50566174c00186810bc62f1c10f91af268620a44fe8b8f16d6061404940898e06061c526895d14c2297419f85cb0f45020600180b080fb000c66381628023000c008818900a202bc0058065878a1b8a028c00303120642008c00309ea00440d8819080231b840084039800607ea008c003015e02dc22e8202801b000c623400b800619e4104800b01f2080c09d818500961b6c38e87230dba30c40578113016e00ac0328107001a45e40db816f078e025c008812b001e172408d818d01120442008c003072602bc1f5901a801b000c3388677016e0d2407c82030096082409d802b001a0784663801107de00e41e3400d816e0e4c1e384130bae00341f781f08017002c0018677002609bc216805107320d5c03e400b8cee0204137842d001601441cc40818006004e36e8190801719dc104867104de10b4009805105d6034c04086dd00fa0dac00583ef06ba0a0c34b85c70db6103426985d88103000c36e81ea80fb1b7403e407f8006546a03ec00307fe07aa021c0431c2a01f40b28e1080fb0aa4408407b847600fc12040798066045203ac4c1009e100a013c02702d501a675585ff213501860018f8480833ec47c282df1cd500de36886c1262e0c52012ca3300522bda007c17305561d6a001c383004a000c1c2807500d200dc0078061047601e470e82ed22c2480c2b087cd0e421c6c63585ab0b6216cc295866123520ecc1d883fc804b0e14012807500d200dc00780b900c20e0c1e9823b036603040d281931c3a3bc418282ed22c201ea001c38500ea01a401b800f00fa0e0c01280610446000c88e804080fb0e0c030916105da0c1401280b907a608ec03e81b300fe3e947348f7110923e7a03fc38b04ed01f611d83d300c245841768305004a02e48b5807b1f22545c778407b847601f4777807b1ca901f605c8193003e0cdc0e1407b9dfa212477c40798272070c03d818c80eb01e403a407b824603144df4079817200dc03481a507920f344fe4075870a0b9c17f802500d200dc00786e1068a08fc7d2838304760f4c7348fa31ee23e8431080ad0962066a034c037001e0e0c1c2802500d201d40ea8715238248bc0de8241029a052c085827880eb061c037c229149901a60c38a6080873854153815880830f941884037806e061c0204037870a003c01b80410bc6007c5b580a71791010652681230bc62984021804104120252020c0430706081c1c28025149a0824020809123be1f448f49483276a01a452c810d14a501a60a48a5703de296a020c041149a095c05c404380820e0c52680b904b2010c254825900d2034420c40698f92472c5228681068e17aa021c479116a2972020c3830e2a01840e481bd013248bc036859900f900de020809c804f0f8c371401d85c61ea420c401b80ba1e7424140118032006c30b82c88007000c05c400f801e19dc030820901721c7c391871d0d8a1b4436e86790ce20e0c1c282b50022317401393070506063c079804b035d00461c186710cf21b7436886c50db61c74391871f001e19dc030820907ca0f7463b81af00d2004488e8223006e445c09f92cc80230e0c1f281af07ba082400885e7259a15fc44281b900de07dc0be804b005500461c183dd070a0184104801101ce0384075801d0b0a04fc0fb817d034a04240df834b0ad613dc5db401d841200748ec817d0595004611e801103f2010c0524069870a08242bb817f00d207240e681cb1d8e039416581a5047a03c43ee406982fe0184104911d044600dc0e982ca806f02e4120807e805b05ec2e34011817208f466b8ca906fa32e2007c03700c20044391948f291a01440fb81cd026e0f741c281c9001e305c0dd871f22c245ac17c830501721b6ca28806900f203ec0df8bc70cf600b496085e2805b096485a8a40802301ec030948d002600440079161070a0be4182802505da523c33b82090e461c74016823b0bce1b6c36294510ce201d40b38c7708c20862016c71f00c24584a46805122d601ec090802d070a0be418282ed291e009405c80811dea3dc47348fa51f3e3e9c05680dc8103020477f8e091f22064c15581dd003e2692040c37f1caa3bbc77e8ef9015a19fc25980d90ed21d448af407b84820184a46805122c20e14182802505da523c05c871f0db6514403d8383010237dc7038e0107a62122034c16700d21754091898e81e7067c07e80f2806f018401b8051291903f6130849d049206da079d48b290203cc0d9403787060e141e9871f05f20c1401282ed00c2523c05c80fd0422123c056867f1f1e1e943d3879f22b21d4401b80ff1bde3cd478c802f025e457c06c8f2f094a12c41d48f3081ff02e4012821105da123c33f830501fa02b417c8061291e077c07f837322be458479140ff8c2600bc09780d9094a12c4259861907523cf201bc0b905da123c18280fd015a009410880610ec200dc1bf837122c2) (ReplayFast.packedGroup 6 0xc0fa802d802600b435880010166018c02380a10b7a14349c2402d8006004c0008d971b3200c40018013005a000c0008047214a018c05085971b2e366484e81eb011e071c219904d0526435a018c767058e340a016c00103120b94016402786424272009c003004e42740098003005f3ec449090f0805b4134015c32720e100a602783da804f000c19781910026012c00190f10b523ec2009c0031dce004c00dc3232139004e00180131dce00040c4800305d200ba009c003204206440f38013000600b2009c003049e3b9c75686b1000243ec09384db003638fc00990fd007643dc02490d7054e03244b840138006006c71f8ee71756004a00dc0031dce43ec756801b0c4e192c154846b0721007604b90f680270cac826400b81f20bba000c0030002004c0148e3f005643dc005801d21f6119c013909d1102122401881411d5a12bc5d3801f149d00c600180130016009c84e8cfb21fe0a14307802b003a220487e90f721f6048477384db00763ab419483ad20e1009e00e800b002622041978278803b000c01590f7005238fc36d90fd0dc21b2c84e90ff01523b9c0a68fb08017000c01590f7005238fc009806d1dce007436d90fd0dc21b2c005909c803b000c014801300da007484e90fb1dce01cc0158e3f00661b1487f881d09b600c40134033800638fc87b90fb08ce43f424482af006d007600180291c7e00ac87b90fb08ce004c0368ee700e6048419783450dba1b3487e848921fe207426d803b15be2ea415482b1003900ae00180291c7e004c0008121005600d487e803f068a08b40a0815b20423b9c87d80330552189c02d846b010e1d743f686690c92114c142403f806a004c01f805d04f100fe0018029006a427401580130002048402c806d00e601c4773803f000638fc87e909d055e366487d8097204202bc0328078812f45cc90c811719b5017600183b7005500d6009888100061b7484e86c521fe004c03682168063000c15590d6805f0ca4838402b800600a4009802f005643f436e918302cd00be00180010a3e45cc016c6e1032100ae0018663002600ac77394130dc60d14206843103cd00ae00180291c7e43ec2358ead005e004c09080fb00b6059c1a2840d2042079c154862708e6021c1ce90fe8053000c00980010242019c014815d02a60d140a38d2d110205841428c35231e3ab477390ff21fa43ec30284db0842079c1e082c5238200ec87b8449013600aa014c0030052057c7d840298052004c03388810dc500a66968013800641340098e3f005200b484e4029800641340098e3f028e3b9c366832b21fd004e0018013052a0a7484e801b8dba43f2009c003000200a400d8463006a43dc8b9801321fa11ac87d86e1076e0642009c003000245cc0188012806b000c09081b508ce43f436d90fa8053000c01a8033005e43dc8108ead1a2208b483883192139006e001805d0242021c3ae87ed005243f40da8143044a006c87b90210c46015488082f1216d00a636e800300524272046c0031f6100fe19186cb21fd00b618f8ee7028a3ec2014c6c5064243fa005c0a921fd0006001851d005a1024000800b213a02bc03286c5005204fc7d840298006085c87f402795a6007c516400b8006111c000c003001600fc71f802d2042147487d812103221b3436e90ff21fa192c23582a90c4e00ac33481d90001002e001802d204200fc71f80330812147487d84a50242002c756819103ce1b7487e846b0552189c1128101209a007c21880ab1dcd002e001802d007e102428e8027213a02bc005813f1dce0194362832321fd009e001803f1c7e00b4810851d21f61b340a086dd21fe482c77390fd09b60aa457780291459002e00184090a3a02bc0058026807f000c01f815d1f6100fe001802d0aaa0642016c03f011a00b201fc003007e129409080971c7e103487b939d01f200ac87e81d903ea23aa04bc003008e14742aa818a811b000c01f8427011a025c87e93f90bae486c0154097800600fc0468345213a03ac0f584270a3a198c37180971dce0c7c696904c812f018c05e811f00560a24134408d80060d1484e80eb1d5a147487d81211c7e4d640178093011a43f4371846b2826413400d83a1082a43c2046c0030d8a460c046409380060a54157904d230643f2016c003005a1162046d0ff00970c84826402d8a3a053a015c0030b0d009600183cf004a0674346863d071a0b6c62686d70056118c1eb86f7011a000c1e78025033a1a341298003079e00940ce868d0c7a0e3405e844d005a4d64044402b80060f3c012819d0d1a1b5c31e838d05b6313401583d70dee012c046c5410415012e001802b004a0f3c36893d7042a00b410680379452007c567402d80060f3c012819d0dae00dc21481e902d207b49e8402b8006012c0168037004a0f3c36893d7042a0834015404b80060f3c012819d0d1a1b5c31e838d05b631342a185410dee082a015c3cf004a1bcc0c2802d0056046c0148829145d00de00183cf004a06a4081402d80060f3c012819d0d1a00b404d93d104a500b600183cf004a0674346863d071a10a49ac402b800608f40814025800625cc1e78bf3059e025c01680990c2a18f41c6804b0e361c848768037004a00ac19680b30112024c725808d081607249d2834c804b000c1e782cf17e605e40be82750902))) (q (q (ReplayFast.packedGroup 6 0x54029815500321b8c04a82971a5a017200cc005002a014c02f86c5014200640058bab01c9006609e8035065200ea00ac00500c2017c155804a800b055c0a9815b00a6017c00a83450dba001400180b7009e001c07b4015913a025c152804a802711a405340118026017a007c6d10259003637183e3019d001e00385b30b7e16e42e28015001a132c351840d041602e2006c015000e003429180cd0a321074323805508960334074807b0081003600a80070b7216fc2d9840d011a003c010800c801f005420680070032004402f80b5004605ec15b800f020d008e046802307de031a011c08d0b7216fc2d981f08043081c0f84019800e02d406d4015881a001c00a80b5009e03bc36e801502a603cc02f40158db20064003401180221b64125824f00220054011824d000e170c04c84c10dba1b3421182cd09de032402188ac80331b842914011813e132c076400d847600e2003c007081a003428e84bf00a10036003840d001a00840c486dd0db2040420784d500be16b42eb8019002211c404080428033017c97083c10085004602f86d9081a1b74069811b02021b340c48121094a004422584630032078412a8001013a18843258665104e1faca568111028e10c4021401980be1b740c48019013603ca00cc05f0202093c36c80c10dba034c3668189004a006416180830102117c021408182ba0202041c71506ae074439e40198c1e017c00c828501f90096127825308de0c4c9e880c706ae0d7422f8dbb0505008606280cd01be12e2006c0070a8e1b6400640118b2a4a42006c0070a8e103405c840507e20092003c4c90996001c00880e3081a00840ab83b5001901e612691a903a214ea010c3b50119004620684cb009e039c2658011000e013c6a780790a8603bc00880210166049406180c70e060fb420340798996001c00886eb0c8602243824007899601e40038113031201e404180078a56001c8b740838996044c0ab808280f3132c25d84c90b8e0bac20e80bd00f20bac20e80bd009e02bc6a780be8007000c244812a809305d428984550cf253cc0248201024608ac1ac412382ea144c22a867929e601240cb81230876078c045412384021c54091835b1d7d048e38d83130c8e048a09cc59f0e7d04de39d87390aa61962096c6d70005030e2908230804f030c013412b975e007c528410d803e4ed44ae410980da00fc23380a6815b11a4056407d85be1b6c03b80cd0a3e45cc053807d021a007c0848a4e821b01f416f86db00ee033428f9173014e2e9c084c469007e057c020407d819a1294258807d274e00b6016800080f3055c03c40c98192042426d810c8253071c0d081f680fb12cc16f80a6804b031c012807c8007000c215400f8006003a020c0030081049e0018232824b000c2884069800601a204fc003013d048e001813a818f000c06341138006044a08dc003036100260018008822b000c2d0411180060b82086c0030359042e00183d8820f000c0834109800612da081c00303010406001818281ff000c1b140fd80060a02079c00309d103c6001827e81db000c10240eb800605ca073c00302dd039600183e681bf000c16d40dd800610f206cc003082d035e001812481ab000c44340d3800607ca067c00303d5033600181908193000c0ff40c580063132060c003082102fe0018574817b000c61840b980060672058c0031d0d02be0018cec815b000c75540ab80063a9a054c00320d5029e0019096814b000c84f40a180063eca04ec0032045026600181e6812f000c7a640938006384a047c003201d023600180ae810f000c78d4083800632ea03cc003197901de001909a80e7000c81b407180063fba036c0032131019e0018ea880cb000c6f04063800638ea02ec0031ec101660018e1a80a7000c6ff404b80063e72023c0031d2500fe0018e268077000c7b940378006388201ac0031d8100ce00190868063000c718402f80063b62016c003019a3aa2015c0031d560b7c84d4027800610d200dc0030699004e001828e8003000c7d88013000208f404180528027000c00990ff0d96006a00ec003009a03b41f180ae8037000c00d909d21f604cc756812d1dce04d471f8fb101ae43c200dc00300261b3487f4013803600040c48003003600c487d802d00261ac400086e3080203e471f840d1d5a19d406a90f68037000c01890fb00663ab400d801d026600bc84e401d8006006c00980011b2e366400e8e3f008e009c82680df1b661d9c2cb82c72351009e0018026803b000c03b801d209a009e013800300260b94015401d8006006c0198ead006200b4358800123061d9c681865f017e075400e86b512ed0076001803121f643f401680130d6200046cc897100761d3400e401b8006004c773832920e20b9400d40338006004c17d909d05de00ca018c0030dc242740258003006238fc370909d006a04a4773808d000200dc8784035805a000401a4037800616a424d81ea806b25ac00f89568063000c370909d006200ce18e90708063000c0198031209900ce0018013008e1b8484e80011b2e366403380df1b66165c1918ee7011e071c219403180060cac87881a31dcd00b60018031002600cc01682e520e100b6001802c806700040c4402d805a0ca47734031800600b400d8ee6805b000c0168e3f0062024c84e40318dba) (ReplayFast.packedGroup 5 0x453082370122293429581c514b900060e7800b047609040e08001245e043c2f58a610d021374002400b847609045268a49135e29842c58333000626bc530800b0d02040c52b84dd0bd6043c01384d68017293452486810b161ac4a84885510ae47a43e985ed288e1734002c10314ad000e1a286d90dba1b84002800d0016000c0ae807e80171b341a2800b22ca00040ae814701420174195803480170d1400286d9001500361a286d9000a1034005c0810001001e2e592bc8003001c000800b0dc2000a005c6dd0001001e02f8001081a1b740794001800e000400584cb000a544a005c00b0002003c0d5812a8017000400586d10005002e00081e5000d00060088015000e000407c80130256003428c800b2a26001a00ac00d0016001c26095128023002c19a80908003002c0488335011a001c00883c5014a00340058075014e01c405b8107017a044c000951301ea11742618195010e00bc02d8015002603c406c803d0735005600c800d000e002ca898107011a02dc22e8087094a00040388075014e03ac1bd94230f321f7c21b871f01a900360058091000e042c006951307b60074286825e801b001c0058091021602cc095800d089e03fa006c00b001a0244003810b016604d42278106801b0244085800700520422005c005000f002c00380010036003400a812b00424e7403e86db015a02aa010c015025600340038001003600b4084846705be02aa00ac00d004a5142006c007081a0332003c00d0172001c0158ae5005604ac006802300d2004c00a8469004100ae00380258a3e002a011c6d3000f1b44003402180ca0b4401b401581560b440544007801a02e43208007000648648b9858f024e04540058167022e01ac8db816d071a0054345853f2545005605d8221023d001e0038002801b005400586d70019005600584290da6059a005c091004a033c010809101ae002c28781190029008601880cd019e0004048802101ae002c36d8015005604642898022802b0054000802100161b6c02f829d005500c604880258dae002a011c12b22e6004c234812f01550086005801b0dae0002009c03f002601da00dc03f05be019200ac05900e604bc058400d82ce10a4006400b801600540368131008d005609a812f00cd002e01f806302660192002c023002a054402f800501ba002c09f801b004600540a8805f000a0374010865b01f2038411382eb001618ec026809f0e461c743628c7700f1008e00a800500be054400c4021913a006600c8021007e0a94038402185560a7c04940198062023c1508032802b017c0028061002a227404b829f00950056002806100be)) (q (ReplayFast.packedGroup 4 0x295c19d8287135e0724959800d01460ef40d381051492160c10381ef14b900360e494ed22424764022835a8013001c0488005148a2934a4188170fa6513c02f40078016178c00282090006084c0374005800a178c00087150d0229840068a5d0b06444c2b2880b0d62156407d800f135e46ac0c28829000e1ad437985eb25460022006c00d135e003e02f8a4d000a178c340813914c1003600285e30d0229340008a610b3e073453680a324b2017a002c001041200142f58049025600048e086810bea293453080d100c2000444a8a4d1122000c36c86cd0dba1b840c48091021a14244058fc11f863efc8e583251055001634080050122066453040058002293400180d100c100065268005148a000440b87d300190006000800f0bc629843408237012206642f5911329064ed452e8a57043604aa007c005148a1a045268a610b3e003693a805e800b00040028091046e178c005ca610d02293406886828013482c9e54005800a04ac53093b5102e1f4c8f08a4c800b001411e8715000a178c00081cd041229840048a5d00ae370c52b80cb0bd5002600580a30002298404d8009085e06aa005c00114c2026c00285e30b2e1a0410493e102e204a452e85650d621ad400b85ea800b00045308237012207343408715000a10ec0cc85ea800b) (q (ReplayFast.packedGroup 3 0x3ec2f28517103a482c2b68bb70a0614ec9f940058002007c5e381d70bc61a0492d89fd00122dac0e6871503fa00149db880b023a247410e8d5701f6022a002c001003e2f1c0eb85e30d02496c4fe800916d6073438a81fd0aa6160c1a0800517850026000801f178e075c2f1868124b627f400380911a961e0c2c48d57061e04aa003c001003e075c2f181fd178e173c3408581010a12b46ce931d025617ac5db880b0f1e143442b86b1026d00166e185ea80031a04530800500de00042f58005148a1c3c104819909ba4b2496c809114ae215409591e900ae4f6a000ca4d0016178c0028a450002082400380910012) (ReplayFast.packedGroup 1 0x801f0d022f1c0eb85e303fa001c048925b13fa16640048b6b0e2a0734002812b0b124edc4058003023a247410e86b11aae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29234 : (runProg 6 (evenMask 217) (s29234,get4 s29234 0) p29234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h62 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s29234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R Z7435 u30 30),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z5021,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5974,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2502 49),(R Z6772 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z161,(R (R Z4128 u78 78) u84 84),Z7636,Z161⟩,⟨(R (R Z983 u84 84) u87 87),Z5252,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1882,Z6158,Z1882,Z1882⟩,⟨(R u49 Z2693 49),Z6942,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,(R (R (R Z4581 u62 62) u96 96) u126 126),(R Z7792 u30 30),Z309⟩,⟨Z1136,Z5437,Z1136,Z1136⟩,⟨Z2058,Z6352,Z2058,Z2058⟩,⟨(R u124 Z2987 124),Z7190,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4847 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,(R (R (R Z5700 u62 62) u112 112) u126 126),Z1327,Z1327⟩,⟨Z2242,(R Z6558 u92 92),Z2242,Z2242⟩,⟨Z3452,(R Z7332 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7457 u30 30),(R u65 Z28 65)⟩,⟨Z752,(R (R Z5075 u78 78) u84 84),Z752,Z752⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6012,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6809 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4232,(R Z7658 u30 30),(R Z190 u84 84)⟩,⟨Z1001,(R (R Z5306 u112 112) u127 127),Z1001,Z1001⟩,⟨(R u109 Z1936 109),Z6220,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2759 u62 62),(R Z6996 u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z353,(R (R Z4644 u62 62) u126 126),Z353,Z353⟩,⟨(R u23 Z1155 23),(R (R (R Z5508 u62 62) u126 126) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2097 u112 112),Z6404,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7239 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z488,(R (R Z4897 u112 112) u127 127),Z488,Z488⟩,⟨Z1360,(R (R (R Z5745 u62 62) u112 112) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2305 45),(R Z6602 u31 31),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3521,(R (R Z7356 u16 16) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R (R Z7522 u30 30) u92 92),(R u1 Z45 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5128 u78 78) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1774,(R Z6066 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z6857 u31 31),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4350 u112 112),Z7716,(R u65 Z237 65)⟩,⟨Z1077,(R (R Z5358 u84 84) u112 112),Z1077,Z1077⟩,⟨Z1982,(R Z6266 u16 16),Z1982,Z1982⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7059 u16 16) u30 30),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z382,(R (R Z4706 u112 112) u127 127),Z382,Z382⟩,⟨Z1218,(R (R Z5623 u62 62) u126 126),Z1218,Z1218⟩,⟨Z2200,Z6450,Z2200,Z2200⟩,⟨Z3318,Z7288,Z3318,Z3318⟩⟩,⟨⟨(R u43 Z528 43),(R Z4943 u84 84),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1416,(R (R Z5774 u96 96) u112 112),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6642,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,(R Z7384 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z113,(R Z4010 u96 96),(R (R Z7588 u30 30) u92 92),Z113⟩,⟨Z908,(R (R (R (R Z5185 u62 62) u78 78) u112 112) u126 126),Z908,Z908⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨Z2626,(R Z6918 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z276,Z4492,(R Z7751 u92 92),Z276⟩,⟨Z1114,(R (R Z5385 u84 84) u112 112),Z1114,Z1114⟩,⟨Z2020,Z6304,Z2020,Z2020⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z7131 u92 92),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z398,(R Z4774 u96 96),Z398,Z398⟩,⟨Z1293,(R Z5662 u127 127),Z1293,Z1293⟩,⟨(R u43 Z2225 43),(R Z6502 u31 31),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3372,(R (R Z7311 u16 16) u30 30),Z3372,Z3372⟩⟩,⟨⟨(R Z586 u16 16),(R Z4990 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,(R (R Z5841 u62 62) u126 126),Z1495,Z1495⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3641,Z7417,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7440,(R u1 Z9 1)⟩,⟨(R u109 Z663 109),(R (R Z5034 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5982,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2508 113),(R Z6777 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,(R (R Z4150 u78 78) u96 96),(R (R Z7644 u31 31) u92 92),Z165⟩,⟨(R Z988 u87 87),(R (R Z5266 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1886,(R Z6172 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z6956,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,(R (R Z4586 u96 96) u127 127),Z330,Z330⟩,⟨Z1140,(R (R Z5462 u62 62) u126 126),Z1140,Z1140⟩,⟨Z2067,(R Z6364 u92 92),Z2067,Z2067⟩,⟨(R u43 Z3011 43),Z7196,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z463,(R Z4858 u127 127),Z463,Z463⟩,⟨Z1341,(R Z5709 u96 96),Z1341,Z1341⟩,⟨(R u43 Z2247 43),(R (R Z6572 u30 30) u31 31),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3463,(R Z7337 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7471,(R u65 Z32 65)⟩,⟨Z758,(R (R Z5079 u78 78) u84 84),Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6022,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6823,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,(R (R Z4276 u84 84) u96 96),(R (R Z7688 u30 30) u92 92),Z194⟩,⟨Z1005,(R Z5340 u84 84),Z1005,Z1005⟩,⟨Z1949,(R Z6236 u16 16),Z1949,Z1949⟩,⟨(R u120 Z2772 120),(R Z7003 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z359,(R Z4654 u112 112),Z359,Z359⟩,⟨(R u23 Z1164 23),(R (R Z5596 u62 62) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6416 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3117 45),Z7246,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z500,(R (R Z4911 u78 78) u96 96),Z500,Z500⟩,⟨(R Z1383 u31 31),(R Z5754 u96 96),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2312 45),(R Z6610 u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3531,(R (R (R Z7362 u16 16) u30 30) u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7529 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z6076,Z1780,Z1780⟩,⟨Z2575,Z6871,Z2575,Z2575⟩⟩,⟨⟨Z249,Z4422,Z7724,Z249⟩,⟨Z1093,(R (R Z5368 u84 84) u112 112),Z1093,Z1093⟩,⟨Z1987,(R Z6274 u16 16),Z1987,Z1987⟩,⟨(R u120 Z2873 120),(R Z7066 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z386,(R Z4733 u78 78),Z386,Z386⟩,⟨Z1254,(R Z5633 u112 112),Z1254,Z1254⟩,⟨Z2204,(R Z6460 u30 30),Z2204,Z2204⟩,⟨Z3324,(R Z7296 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1424,(R (R (R (R Z5788 u62 62) u96 96) u126 126) u127 127),Z1424,Z1424⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨Z3614,(R Z7393 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4046 u127 127),(R (R Z7597 u30 30) u31 31),(R u65 Z118 65)⟩,⟨Z929,(R (R Z5198 u84 84) u96 96),Z929,Z929⟩,⟨Z1853,(R Z6130 u92 92),Z1853,Z1853⟩,⟨(R Z2651 u56 56),(R (R Z6922 u16 16) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z286,(R Z4510 u127 127),(R Z7757 u92 92),Z286⟩,⟨Z1124,(R (R Z5392 u84 84) u112 112),Z1124,Z1124⟩,⟨Z2035,(R Z6312 u92 92),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R Z7142 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,(R Z4788 u84 84),Z403,Z403⟩,⟨Z1305,(R (R Z5667 u96 96) u112 112),Z1305,Z1305⟩,⟨(R u107 Z2229 107),Z6518,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3380,(R Z7317 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5000 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1499,(R (R (R Z5855 u62 62) u112 112) u126 126),Z1499,Z1499⟩,⟨(R Z2456 u64 64),(R Z6739 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3665,Z7421,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R (R Z7445 u31 31) u92 92),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z5042 u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5992 u92 92),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u113 Z2512 113),(R Z6783 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z7649 u92 92),Z174⟩,⟨Z993,(R Z5284 u127 127),Z993,Z993⟩,⟨Z1890,Z6186,Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z6967,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z4598,Z341,Z341⟩,⟨Z1144,(R (R Z5479 u62 62) u126 126),Z1144,Z1144⟩,⟨Z2079,(R Z6372 u31 31),Z2079,Z2079⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7217 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z472,(R (R Z4867 u96 96) u127 127),Z472,Z472⟩,⟨Z1351,(R (R Z5716 u96 96) u127 127),Z1351,Z1351⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6580 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3488,(R Z7341 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,Z7486,(R u1 Z37 1)⟩,⟨Z774,(R (R (R Z5083 u78 78) u84 84) u112 112),Z774,Z774⟩,⟨Z1742,(R Z6040 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2531 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,(R (R Z4294 u84 84) u112 112),(R Z7692 u92 92),Z218⟩,⟨Z1009,(R Z5344 u84 84),Z1009,Z1009⟩,⟨Z1959,(R Z6244 u16 16),Z1959,Z1959⟩,⟨Z2787,Z7028,Z2787,Z2787⟩⟩,⟨⟨Z366,(R (R Z4686 u62 62) u126 126),Z366,Z366⟩,⟨(R u23 Z1202 23),(R Z5608 u96 96),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7251 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4931,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,(R (R Z5760 u96 96) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z6618 u31 31),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3555,(R (R Z7366 u16 16) u30 30),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z7552,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z6088,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),(R Z6892 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,(R (R Z4462 u62 62) u126 126),(R (R (R Z7733 u30 30) u31 31) u92 92),Z262⟩,⟨Z1098,(R (R Z5374 u84 84) u96 96),Z1098,Z1098⟩,⟨Z1991,(R Z6282 u16 16),Z1991,Z1991⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7085 u92 92),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z390,(R (R Z4749 u62 62) u126 126),Z390,Z390⟩,⟨Z1276,(R (R Z5641 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u43 Z2212 43),Z6472,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3328,(R Z7300 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4964 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1437 u60 60),(R (R Z5805 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2334 45),Z6694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3618,(R Z7402 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u96 96),(R Z7601 u30 30),(R u65 Z128 65)⟩,⟨(R Z933 u84 84),(R (R Z5203 u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1862,(R Z6138 u31 31),Z1862,Z1862⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6927 u16 16),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4546 u62 62) u126 126),(R (R Z7772 u30 30) u31 31),(R Z295 u78 78)⟩,⟨Z1128,(R (R Z5402 u84 84) u127 127),Z1128,Z1128⟩,⟨Z2047,(R Z6320 u31 31),Z2047,Z2047⟩,⟨Z2942,(R Z7176 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z414 1),(R Z4792 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,(R Z5679 u127 127),Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3401,(R (R Z7322 u16 16) u92 92),Z3401,Z3401⟩⟩,⟨⟨(R Z612 u92 92),(R Z5007 u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,Z5903,Z1510,Z1510⟩,⟨(R (R Z2460 u16 16) u64 64),Z6758,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3675,(R Z7426 u31 31),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7451 u92 92),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z5050 u112 112) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z6002,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6796 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,(R (R Z4186 u78 78) u127 127),(R Z7654 u30 30),Z182⟩,⟨Z997,(R Z5298 u112 112),Z997,Z997⟩,⟨(R u109 Z1924 109),(R Z6202 u31 31),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R Z6982 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u87 87),(R Z4618 u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1149 23),(R (R Z5492 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 Z2087 120),Z6386,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3045 107),(R Z7228 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z478,(R (R Z4887 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1355 u92 92),(R (R Z5736 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6588 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3495,(R Z7348 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7506,(R u1 Z41 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R Z5100 u62 62) u78 78) u126 126),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1768,Z6052,Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z6849 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4312 u84 84) u127 127),(R Z7703 u30 30),(R u65 Z227 65)⟩,⟨(R u23 Z1056 23),(R (R Z5353 u84 84) u96 96),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1975,(R (R Z6256 u16 16) u92 92),Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R Z7053 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4701 u62 62) u112 112) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1207 23),(R (R (R Z5615 u62 62) u96 96) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2177,Z6436,Z2177,Z2177⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7263 u30 30),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4939 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5767 u96 96) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),Z6632,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3572,(R Z7378 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),(R Z7578 u92 92),Z88⟩,⟨Z904,(R (R Z5171 u78 78) u127 127),Z904,Z904⟩,⟨(R u107 Z1819 107),(R Z6108 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z6907 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,(R Z4474 u96 96),(R (R Z7738 u30 30) u92 92),Z270⟩,⟨Z1105,(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),Z1105,Z1105⟩,⟨Z1995,Z6294,Z1995,Z1995⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z7109 u30 30),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z394,(R (R Z4758 u78 78) u96 96),Z394,Z394⟩,⟨Z1284,(R (R (R Z5652 u62 62) u126 126) u127 127),Z1284,Z1284⟩,⟨(R u43 Z2221 43),Z6484,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3353,(R Z7305 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z565,Z4982,Z565,Z565⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R Z5826 u62 62) u126 126),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6714,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z151,(R Z4118 u127 127),Z7624,Z151⟩,⟨(R u23 Z953 23),Z5241,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1875,Z6150,Z1875,Z1875⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6933,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4556 u96 96),(R Z7782 u30 30),(R Z299 u78 78)⟩,⟨Z1132,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1132,Z1132⟩,⟨Z2051,Z6338,Z2051,Z2051⟩,⟨(R Z2971 u62 62),(R Z7181 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4811 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5692 u127 127),Z1317,Z1317⟩,⟨(R u107 Z2238 107),(R Z6542 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3432,(R Z7326 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R Z616 u92 92),(R Z5015 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1516,Z5960,Z1516,Z1516⟩,⟨(R u49 Z2495 49),(R Z6767 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3694,Z7430,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7436 u31 31),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),(R (R Z5027 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5976,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2505 49),(R Z6773 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z162,(R Z4138 u78 78),Z7638,Z162⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5256 u62 62) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1883,Z6160,Z1883,Z1883⟩,⟨(R u49 Z2694 49),Z6943,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4582 u62 62) u96 96) u126 126),(R Z7810 u31 31),(R u23 Z310 23)⟩,⟨Z1137,(R Z5438 u112 112),Z1137,Z1137⟩,⟨Z2060,Z6356,Z2060,Z2060⟩,⟨(R u124 Z2988 124),Z7191,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z455,(R Z4848 u127 127),Z455,Z455⟩,⟨Z1338,(R (R Z5701 u112 112) u127 127),Z1338,Z1338⟩,⟨(R u43 Z2243 43),(R Z6562 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3454,(R (R Z7333 u16 16) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7458 u30 30),(R u65 Z29 65)⟩,⟨Z753,(R (R Z5076 u78 78) u84 84),Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6014,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4248 u62 62) u126 126),Z7673,(R Z191 u84 84)⟩,⟨Z1002,(R (R (R Z5312 u62 62) u126 126) u127 127),Z1002,Z1002⟩,⟨Z1939,Z6222,Z1939,Z1939⟩,⟨(R u120 Z2763 120),(R Z6999 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z354,(R Z4646 u127 127),Z354,Z354⟩,⟨(R u23 Z1158 23),(R Z5588 u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2102,Z6406,Z2102,Z2102⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7241,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z489,(R (R (R Z4903 u62 62) u126 126) u127 127),Z489,Z489⟩,⟨Z1362,(R (R Z5746 u112 112) u127 127),Z1362,Z1362⟩,⟨(R u45 Z2309 45),(R Z6604 u31 31),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3522,(R (R Z7357 u16 16) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R (R Z7523 u31 31) u92 92),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5133 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z6068 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4362 u62 62) u126 126),Z7718,(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z5361 u62 62) u84 84) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1984,(R Z6268 u16 16),Z1984,Z1984⟩,⟨(R u120 Z2869 120),(R (R Z7060 u16 16) u31 31),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z383,(R (R Z4708 u112 112) u127 127),Z383,Z383⟩,⟨(R Z1227 u56 56),Z5626,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2201,(R Z6454 u92 92),Z2201,Z2201⟩,⟨Z3321,(R Z7293 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u43 Z531 43),(R Z4944 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z6644,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3591,(R Z7385 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R Z7590 u92 92),(R u65 Z115 65)⟩,⟨Z926,(R (R (R Z5186 u78 78) u112 112) u127 127),Z926,Z926⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨Z2628,(R Z6919 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z277,(R Z4494 u112 112),(R Z7752 u92 92),Z277⟩,⟨(R Z1121 u30 30),(R (R (R Z5388 u62 62) u84 84) u126 126),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2021,Z6306,Z2021,Z2021⟩,⟨(R u120 Z2889 120),(R Z7132 u92 92),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z399,Z4775,Z399,Z399⟩,⟨Z1301,(R Z5663 u96 96),Z1301,Z1301⟩,⟨(R u107 Z2226 107),Z6506,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3373,(R Z7313 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z587 u16 16),(R Z4992 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1496,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1496,Z1496⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6725,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3649,Z7418,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7441,(R u1 Z12 1)⟩,⟨(R u109 Z664 109),(R Z5035 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,Z5984,Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z6779,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,(R Z4156 u78 78),(R Z7645 u92 92),Z166⟩,⟨Z990,(R (R (R Z5275 u62 62) u96 96) u126 126),Z990,Z990⟩,⟨Z1887,Z6174,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z6959,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R (R Z4588 u96 96) u127 127),Z331,Z331⟩,⟨Z1141,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1141,Z1141⟩,⟨(R Z2072 u56 56),(R Z6366 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3015 43),Z7200,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z466,(R Z4859 u96 96),Z466,Z466⟩,⟨Z1342,(R Z5710 u96 96),Z1342,Z1342⟩,⟨(R u43 Z2249 43),(R Z6574 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3464,(R Z7338 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,Z7476,(R u65 Z34 65)⟩,⟨Z767,(R (R Z5080 u78 78) u84 84),Z767,Z767⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6032,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4284 u84 84),(R (R Z7689 u31 31) u92 92),(R u1 Z195 1)⟩,⟨Z1006,(R Z5341 u84 84),Z1006,Z1006⟩,⟨Z1950,(R Z6238 u16 16),Z1950,Z1950⟩,⟨(R u120 Z2773 120),(R Z7004 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z360,(R (R Z4668 u62 62) u126 126),Z360,Z360⟩,⟨(R u23 Z1167 23),(R Z5597 u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6418 u31 31),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3119 45),(R (R Z7248 u30 30) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z501,(R Z4912 u78 78),Z501,Z501⟩,⟨Z1384,(R Z5755 u96 96),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z6612 u31 31),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3540,(R (R Z7363 u16 16) u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7533 u30 30),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z6080,Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,(R Z4430 u96 96),Z7725,Z256⟩,⟨(R Z1094 u87 87),(R (R (R Z5371 u62 62) u84 84) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1988,(R Z6276 u16 16),Z1988,Z1988⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7071,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z387,Z4734,Z387,Z387⟩,⟨Z1255,(R (R Z5636 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2205,(R Z6464 u31 31),Z2205,Z2205⟩,⟨Z3325,(R (R Z7297 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4951 u84 84) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,(R Z5795 u127 127),Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z6676,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3615,Z7399,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4048 u127 127),(R Z7598 u30 30),(R u65 Z125 65)⟩,⟨(R Z930 u84 84),(R Z5200 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,(R Z6132 u92 92),Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R (R Z6923 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z289,(R Z4512 u127 127),(R Z7760 u92 92),Z289⟩,⟨Z1125,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1125,Z1125⟩,⟨Z2043,(R Z6314 u30 30),Z2043,Z2043⟩,⟨(R u113 Z2924 113),(R Z7173 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z404,(R (R Z4789 u84 84) u96 96),Z404,Z404⟩,⟨Z1306,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1306,Z1306⟩,⟨(R u107 Z2230 107),Z6522,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3392,(R Z7318 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z593,(R Z5001 u127 127),Z593,Z593⟩,⟨Z1503,(R (R Z5856 u112 112) u127 127),Z1503,Z1503⟩,⟨(R Z2457 u16 16),Z6742,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3666,Z7423,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7447 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5045 u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z5994 u30 30),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2513 113),(R Z6784 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7650 u92 92),Z176⟩,⟨Z994,(R (R Z5290 u62 62) u126 126),Z994,Z994⟩,⟨(R u45 Z1892 45),Z6190,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R Z6973 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z4600,Z344,Z344⟩,⟨Z1145,Z5481,Z1145,Z1145⟩,⟨(R u120 Z2081 120),Z6374,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7218 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z475,(R Z4875 u127 127),Z475,Z475⟩,⟨Z1352,(R (R Z5723 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u107 Z2272 107),(R Z6582 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3489,(R (R Z7343 u16 16) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R Z7492 u30 30),(R u1 Z38 1)⟩,⟨Z775,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z775,Z775⟩,⟨Z1754,Z6044,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z6842 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7693 u92 92),(R u65 Z221 65)⟩,⟨Z1042,(R (R Z5347 u84 84) u112 112),Z1042,Z1042⟩,⟨Z1962,(R Z6248 u16 16),Z1962,Z1962⟩,⟨(R u23 Z2802 23),(R Z7037 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z369,(R (R Z4688 u62 62) u126 126),Z369,Z369⟩,⟨(R u23 Z1203 23),(R Z5609 u96 96),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2155,Z6428,Z2155,Z2155⟩,⟨(R u109 Z3151 109),(R Z7253 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4932 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R Z5761 u96 96),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z6620 u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3559,(R (R Z7367 u16 16) u30 30),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7554,(R u65 Z70 65)⟩,⟨Z883,(R (R Z5164 u78 78) u127 127),Z883,Z883⟩,⟨Z1807,Z6092,Z1807,Z1807⟩,⟨(R u49 Z2591 49),Z6895,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,(R (R Z4464 u62 62) u126 126),(R (R Z7735 u30 30) u92 92),Z267⟩,⟨Z1099,(R (R Z5375 u84 84) u96 96),Z1099,Z1099⟩,⟨Z1992,(R Z6284 u16 16),Z1992,Z1992⟩,⟨(R u120 Z2878 120),(R Z7086 u30 30),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z391,(R Z4750 u127 127),Z391,Z391⟩,⟨Z1278,(R Z5642 u127 127),Z1278,Z1278⟩,⟨(R u43 Z2213 43),Z6476,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3343,(R Z7301 u16 16),Z3343,Z3343⟩⟩,⟨⟨(R u107 Z556 107),Z4979,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R (R (R Z5809 u62 62) u112 112) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3619,Z7405,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R Z7602 u30 30),(R u65 Z130 65)⟩,⟨Z934,(R (R (R Z5206 u62 62) u84 84) u126 126),Z934,Z934⟩,⟨Z1863,(R Z6140 u31 31),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R Z6928 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z296,(R (R Z4548 u62 62) u126 126),(R Z7776 u30 30),Z296⟩,⟨Z1129,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1129,Z1129⟩,⟨Z2048,Z6330,Z2048,Z2048⟩,⟨Z2946,(R Z7177 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4794 u84 84) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1311,(R (R Z5685 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u107 Z2235 107),(R (R Z6536 u30 30) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3412,(R (R Z7323 u16 16) u30 30),Z3412,Z3412⟩⟩,⟨⟨Z613,(R (R Z5010 u62 62) u126 126),Z613,Z613⟩,⟨Z1513,(R Z5918 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2490 49),Z6762,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3680,Z7427,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R (R Z7453 u30 30) u31 31),(R u65 Z25 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (R Z5056 u62 62) u126 126) u127 127),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z6004,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6797 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,(R (R Z4188 u78 78) u127 127),(R Z7655 u30 30),Z185⟩,⟨Z998,(R (R Z5301 u62 62) u126 126),Z998,Z998⟩,⟨(R u109 Z1925 109),Z6206,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z6987,Z2734,Z2734⟩⟩,⟨⟨(R Z350 u87 87),(R Z4620 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1151 23),(R (R Z5497 u62 62) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2088,Z6390,Z2088,Z2088⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7229 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z483,(R Z4888 u127 127),Z483,Z483⟩,⟨(R Z1356 u92 92),(R Z5738 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6590 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,(R Z7351 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,Z7507,(R u1 Z42 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5117 u78 78) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1770,Z6056,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6850 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4323,(R Z7710 u31 31),(R u65 Z231 65)⟩,⟨(R u23 Z1057 23),(R Z5354 u84 84),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1976,(R (R Z6258 u16 16) u30 30),Z1976,Z1976⟩,⟨(R u120 Z2819 120),(R Z7054 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4702 u62 62) u112 112) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1209 23),(R (R Z5616 u96 96) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2178,Z6438,Z2178,Z2178⟩,⟨(R (R Z3236 u31 31) u64 64),Z7272,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z512,(R Z4940 u84 84),Z512,Z512⟩,⟨(R Z1411 u92 92),(R (R Z5769 u96 96) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z6636,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3575,(R Z7379 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,Z7581,(R u1 Z89 1)⟩,⟨Z905,(R (R (R Z5176 u62 62) u78 78) u126 126),Z905,Z905⟩,⟨(R u107 Z1827 107),Z6110,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z6908 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z271,(R Z4476 u96 96),(R (R Z7739 u30 30) u92 92),Z271⟩,⟨Z1107,(R (R (R Z5381 u84 84) u96 96) u127 127),Z1107,Z1107⟩,⟨Z2006,Z6296,Z2006,Z2006⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7112,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z395,(R Z4759 u78 78),Z395,Z395⟩,⟨Z1286,(R Z5653 u96 96),Z1286,Z1286⟩,⟨(R u43 Z2222 43),(R Z6494 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3357,(R Z7307 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z568,Z4985,Z568,Z568⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R (R Z5830 u62 62) u112 112) u126 126),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨Z2382,(R Z6715 u16 16),Z2382,Z2382⟩,⟨Z3635,(R Z7413 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,(R Z4120 u127 127),Z7625,Z158⟩,⟨(R u23 Z954 23),(R Z5242 u112 112),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1876,Z6152,Z1876,Z1876⟩,⟨Z2681,Z6934,Z2681,Z2681⟩⟩,⟨⟨Z300,(R Z4566 u96 96),(R Z7783 u30 30),Z300⟩,⟨Z1133,(R (R (R (R Z5417 u62 62) u84 84) u126 126) u127 127),Z1133,Z1133⟩,⟨Z2053,Z6340,Z2053,Z2053⟩,⟨(R u124 Z2975 124),(R Z7183 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4836 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R Z5693 u112 112),Z1321,Z1321⟩,⟨(R u107 Z2239 107),(R Z6550 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3433,(R Z7327 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z5016 u96 96) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1517,Z5962,Z1517,Z1517⟩,⟨(R u49 Z2496 49),(R Z6768 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3708,Z7431,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7438,(R u1 Z5 1)⟩,⟨(R u109 Z659 109),(R Z5028 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5978,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),(R Z6774 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,(R Z4142 u78 78),Z7641,Z163⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5257 u127 127),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1884,Z6162,Z1884,Z1884⟩,⟨(R u49 Z2700 49),Z6944,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4583 u62 62) u96 96) u126 126),Z7846,(R u23 Z320 23)⟩,⟨Z1138,(R (R Z5441 u62 62) u126 126),Z1138,Z1138⟩,⟨Z2062,Z6358,Z2062,Z2062⟩,⟨(R Z2997 u126 126),(R Z7192 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z459,(R Z4849 u96 96),Z459,Z459⟩,⟨Z1339,(R (R (R Z5707 u62 62) u126 126) u127 127),Z1339,Z1339⟩,⟨(R u43 Z2244 43),(R Z6564 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3460,(R (R Z7334 u16 16) u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7459 u30 30),(R u65 Z30 65)⟩,⟨Z755,(R (R Z5077 u78 78) u84 84),Z755,Z755⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6016,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6819 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4252 u127 127),Z7678,(R Z192 u84 84)⟩,⟨Z1003,(R Z5321 u84 84),Z1003,Z1003⟩,⟨Z1943,Z6226,Z1943,Z1943⟩,⟨(R u120 Z2764 120),(R (R Z7001 u30 30) u31 31),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z356,(R Z4648 u127 127),Z356,Z356⟩,⟨(R u23 Z1160 23),Z5592,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7242,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z495,(R (R Z4905 u78 78) u84 84),Z495,Z495⟩,⟨(R Z1381 u31 31),(R (R (R Z5752 u62 62) u126 126) u127 127),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2310 45),(R Z6606 u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3524,(R (R Z7358 u16 16) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7525 u92 92),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z6070 u31 31),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,(R (R Z4364 u62 62) u126 126),Z7720,Z244⟩,⟨(R Z1090 u87 87),(R (R Z5362 u84 84) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1985,(R Z6270 u16 16),Z1985,Z1985⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7062 u16 16),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z384,(R (R (R Z4730 u62 62) u126 126) u127 127),Z384,Z384⟩,⟨(R u120 Z1243 120),(R Z5627 u112 112),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2202,(R Z6456 u92 92),Z2202,Z2202⟩,⟨Z3322,(R Z7294 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u43 Z532 43),(R Z4946 u84 84),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1419,(R (R Z5778 u96 96) u127 127),Z1419,Z1419⟩,⟨(R u109 Z2327 109),Z6656,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3595,(R Z7388 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4042 u62 62) u126 126),(R Z7592 u92 92),(R u65 Z116 65)⟩,⟨Z927,(R (R (R (R Z5192 u62 62) u78 78) u126 126) u127 127),Z927,Z927⟩,⟨Z1849,Z6120,Z1849,Z1849⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6920 u16 16),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z283,(R (R Z4506 u62 62) u126 126),(R Z7754 u92 92),Z283⟩,⟨Z1122,(R Z5390 u84 84),Z1122,Z1122⟩,⟨Z2022,Z6308,Z2022,Z2022⟩,⟨(R u49 Z2902 49),(R Z7139 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z401,(R (R Z4782 u62 62) u126 126),Z401,Z401⟩,⟨Z1302,(R Z5664 u96 96),Z1302,Z1302⟩,⟨(R u107 Z2227 107),Z6510,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3375,(R Z7314 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z588 u16 16),Z4996,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1497,(R (R Z5846 u112 112) u127 127),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6729,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3654,Z7419,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7442,(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5040 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5986,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,(R Z4166 u78 78),(R Z7646 u92 92),Z167⟩,⟨Z991,(R Z5280 u112 112),Z991,Z991⟩,⟨Z1888,Z6178,Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R Z6962 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z333,Z4592,Z333,Z333⟩,⟨Z1142,Z5473,Z1142,Z1142⟩,⟨Z2076,(R Z6368 u30 30),Z2076,Z2076⟩,⟨(R u43 Z3016 43),(R Z7205 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z470,(R (R Z4863 u96 96) u112 112),Z470,Z470⟩,⟨Z1343,(R (R Z5712 u96 96) u112 112),Z1343,Z1343⟩,⟨(R u43 Z2251 43),(R Z6576 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3465,(R Z7339 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z7477,Z35⟩,⟨Z772,(R (R Z5081 u78 78) u84 84),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6036,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6833,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4286 u84 84),(R Z7690 u92 92),(R u1 Z200 1)⟩,⟨Z1007,(R (R Z5342 u84 84) u96 96),Z1007,Z1007⟩,⟨Z1955,(R Z6240 u16 16),Z1955,Z1955⟩,⟨(R u120 Z2776 120),(R Z7005 u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z363,(R Z4674 u112 112),Z363,Z363⟩,⟨(R (R u23 Z1173 23) u31 31),(R (R Z5606 u62 62) u126 126),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6420 u31 31),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),(R (R Z7249 u31 31) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z505,(R Z4915 u78 78),Z505,Z505⟩,⟨(R Z1385 u31 31),(R (R Z5756 u96 96) u112 112),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2314 109),(R Z6614 u31 31),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3546,(R (R Z7364 u16 16) u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7535 u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z6084,Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z6885 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z258,(R Z4432 u96 96),Z7728,Z258⟩,⟨Z1095,(R (R Z5372 u84 84) u127 127),Z1095,Z1095⟩,⟨Z1989,(R Z6278 u16 16),Z1989,Z1989⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7072 u92 92),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z388,(R Z4735 u84 84),Z388,Z388⟩,⟨Z1270,(R Z5637 u127 127),Z1270,Z1270⟩,⟨Z2206,Z6466,Z2206,Z2206⟩,⟨Z3326,(R (R Z7298 u16 16) u30 30),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z548 107),Z4953,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1427,(R (R Z5800 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u45 Z2331 45),Z6678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3616,Z7400,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4059 u84 84),(R Z7599 u30 30),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),(R Z5201 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1859,(R Z6134 u30 30),Z1859,Z1859⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6925 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z292,Z4530,(R Z7761 u92 92),Z292⟩,⟨Z1126,(R (R Z5396 u84 84) u127 127),Z1126,Z1126⟩,⟨Z2044,(R Z6316 u30 30),Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z7174 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z405,(R Z4790 u84 84),Z405,Z405⟩,⟨Z1307,(R (R Z5671 u96 96) u127 127),Z1307,Z1307⟩,⟨(R u107 Z2232 107),Z6526,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3395,(R Z7320 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z602,(R Z5002 u96 96),Z602,Z602⟩,⟨Z1505,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1505,Z1505⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6748 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3670,(R Z7424 u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7448 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z5046 u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z5996 u30 30),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2514 113),Z6788,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,(R (R (R Z4183 u62 62) u78 78) u126 126),(R (R Z7652 u30 30) u31 31),Z178⟩,⟨Z995,(R Z5291 u127 127),Z995,Z995⟩,⟨Z1913,(R Z6194 u92 92),Z1913,Z1913⟩,⟨(R u113 Z2725 113),Z6976,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4614 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1146,Z5482,Z1146,Z1146⟩,⟨Z2082,Z6382,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7225,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z476,(R (R Z4881 u62 62) u126 126),Z476,Z476⟩,⟨Z1353,(R (R Z5730 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6584 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3491,(R (R Z7344 u16 16) u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7502 u92 92),(R u1 Z39 1)⟩,⟨Z776,(R (R (R Z5087 u78 78) u84 84) u127 127),Z776,Z776⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6843 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z7695 u92 92),(R u65 Z225 65)⟩,⟨(R u23 Z1044 23),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1965,(R Z6252 u16 16),Z1965,Z1965⟩,⟨(R u23 Z2807 23),(R Z7043 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z372,(R Z4690 u127 127),Z372,Z372⟩,⟨(R u23 Z1204 23),(R Z5611 u96 96),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2175,Z6430,Z2175,Z2175⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7255 u92 92),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z509,(R (R Z4935 u62 62) u126 126),Z509,Z509⟩,⟨Z1404,(R Z5762 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6622 u31 31),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3560,(R (R Z7368 u16 16) u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7569 u30 30),(R u65 Z71 65)⟩,⟨Z894,(R Z5166 u78 78),Z894,Z894⟩,⟨(R u107 Z1815 107),Z6096,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z6901 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z268,(R Z4466 u127 127),(R (R Z7736 u30 30) u92 92),Z268⟩,⟨Z1101,(R (R Z5376 u84 84) u96 96),Z1101,Z1101⟩,⟨Z1993,(R Z6286 u16 16),Z1993,Z1993⟩,⟨(R u120 Z2879 120),(R Z7098 u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z392,(R Z4751 u78 78),Z392,Z392⟩,⟨Z1279,(R (R (R Z5645 u62 62) u112 112) u126 126),Z1279,Z1279⟩,⟨(R u43 Z2214 43),Z6478,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3351,(R Z7302 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z557 107),Z4980,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1487 u30 30) u31 31),(R (R Z5810 u112 112) u127 127),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u45 Z2338 45),Z6702,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3620,Z7406,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4114 u62 62) u126 126),Z7613,Z139⟩,⟨Z936,(R (R Z5207 u84 84) u127 127),Z936,Z936⟩,⟨Z1867,Z6142,Z1867,Z1867⟩,⟨(R u124 Z2662 124),(R Z6929 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4552 u127 127),(R Z7777 u30 30),(R Z297 u78 78)⟩,⟨Z1130,(R (R Z5407 u84 84) u127 127),Z1130,Z1130⟩,⟨Z2049,Z6332,Z2049,Z2049⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7178 u16 16) u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1315,(R Z5686 u127 127),Z1315,Z1315⟩,⟨(R u107 Z2236 107),(R (R Z6538 u31 31) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3417,(R (R Z7324 u16 16) u31 31),Z3417,Z3417⟩⟩,⟨⟨(R Z614 u92 92),(R Z5011 u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1514,Z5956,Z1514,Z1514⟩,⟨(R u49 Z2491 49),(R Z6764 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3684,Z7428,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R Z7455 u30 30),(R u65 Z26 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z5057 u78 78) u84 84),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z6006,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4220,(R Z7656 u30 30),(R Z188 u84 84)⟩,⟨Z999,(R Z5302 u127 127),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6214,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6990,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z351 u87 87),Z4624,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1152 23),(R Z5498 u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u120 Z2091 120),Z6394,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7236,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z484,(R (R Z4892 u62 62) u126 126),Z484,Z484⟩,⟨(R Z1357 u92 92),(R (R Z5741 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6592 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3498,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R Z7512 u92 92),(R u1 Z43 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5122 u78 78) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1771,(R Z6062 u92 92),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6851 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4334,Z7713,(R u65 Z232 65)⟩,⟨Z1067,(R Z5355 u84 84),Z1067,Z1067⟩,⟨Z1979,(R (R Z6260 u16 16) u30 30),Z1979,Z1979⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7055 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z380,(R (R (R Z4703 u62 62) u112 112) u126 126),Z380,Z380⟩,⟨Z1212,Z5619,Z1212,Z1212⟩,⟨Z2197,Z6440,Z2197,Z2197⟩,⟨(R Z3237 u31 31),Z7276,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4941 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1414,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3581,(R Z7381 u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,Z7583,(R u1 Z91 1)⟩,⟨Z906,(R (R (R Z5181 u62 62) u78 78) u126 126),Z906,Z906⟩,⟨(R u107 Z1828 107),Z6112,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6915,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z272,Z4480,(R (R Z7743 u31 31) u92 92),Z272⟩,⟨Z1108,(R Z5382 u84 84),Z1108,Z1108⟩,⟨Z2017,Z6298,Z2017,Z2017⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7126,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨Z396,(R (R (R Z4766 u62 62) u78 78) u126 126),Z396,Z396⟩,⟨Z1287,Z5657,Z1287,Z1287⟩,⟨(R u43 Z2223 43),(R Z6496 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3359,(R Z7308 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z579,(R Z4986 u112 112),Z579,Z579⟩,⟨Z1493,(R (R Z5831 u112 112) u127 127),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6719,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3637,(R Z7414 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z159,(R Z4124 u78 78),(R Z7633 u92 92),Z159⟩,⟨Z960,(R (R Z5245 u62 62) u126 126),Z960,Z960⟩,⟨Z1878,Z6154,Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6935,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4568 u96 96),(R Z7787 u30 30),(R u23 Z303 23)⟩,⟨Z1134,Z5434,Z1134,Z1134⟩,⟨Z2054,Z6344,Z2054,Z2054⟩,⟨(R u124 Z2976 124),(R Z7184 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4837 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5696 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R Z6552 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3434,(R Z7328 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5019 u62 62) u96 96) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1518,(R Z5968 u16 16),Z1518,Z1518⟩,⟨(R u49 Z2499 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3710,Z7432,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7439,(R u1 Z8 1)⟩,⟨(R u109 Z660 109),Z5030,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1570 u78 78) u126 126),Z5980,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2507 113),(R Z6775 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,(R Z4144 u78 78),(R (R Z7643 u30 30) u92 92),Z164⟩,⟨(R Z986 u84 84),Z5259,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1885,(R Z6170 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z6950 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R (R (R Z4584 u62 62) u96 96) u126 126),Z328,Z328⟩,⟨Z1139,(R (R Z5452 u62 62) u126 126),Z1139,Z1139⟩,⟨Z2064,(R Z6362 u92 92),Z2064,Z2064⟩,⟨Z2999,(R Z7193 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z460,(R (R Z4857 u62 62) u126 126),Z460,Z460⟩,⟨Z1340,(R Z5708 u96 96),Z1340,Z1340⟩,⟨(R u43 Z2246 43),(R (R Z6570 u30 30) u31 31),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3462,(R Z7336 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7463 u31 31),(R u65 Z31 65)⟩,⟨Z756,(R (R (R Z5078 u78 78) u84 84) u96 96),Z756,Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6018,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6820 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4266 u84 84),Z7680,(R Z193 u84 84)⟩,⟨Z1004,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1004,Z1004⟩,⟨Z1947,(R Z6234 u16 16),Z1947,Z1947⟩,⟨Z2770,(R Z7002 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z357,Z4650,Z357,Z357⟩,⟨(R u23 Z1161 23),(R Z5593 u112 112),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6414 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3105,Z7244,Z3105,Z3105⟩⟩,⟨⟨Z499,(R Z4908 u78 78),Z499,Z499⟩,⟨(R Z1382 u31 31),(R Z5753 u96 96),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2311 45),(R Z6608 u31 31),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3525,(R (R Z7360 u16 16) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7526 u92 92),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5137 u78 78) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z6072 u31 31),Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z6870,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,(R Z4366 u127 127),Z7721,Z247⟩,⟨(R Z1091 u87 87),(R (R Z5363 u84 84) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,(R Z6272 u16 16),Z1986,Z1986⟩,⟨(R u120 Z2872 120),(R Z7065 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z385,(R (R (R Z4732 u62 62) u126 126) u127 127),Z385,Z385⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z5630 u62 62) u126 126),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2203,(R Z6458 u30 30),Z2203,Z2203⟩,⟨Z3323,(R Z7295 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4947 u84 84) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),Z1421,Z1421⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3613,(R Z7390 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4044 u62 62) u126 126),(R Z7595 u92 92),(R u65 Z117 65)⟩,⟨Z928,(R Z5197 u84 84),Z928,Z928⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6921 u16 16),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z285,(R (R Z4508 u62 62) u126 126),(R Z7756 u92 92),Z285⟩,⟨Z1123,(R Z5391 u84 84),Z1123,Z1123⟩,⟨Z2032,(R Z6310 u92 92),Z2032,Z2032⟩,⟨(R u49 Z2911 49),(R Z7141 u30 30),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z402,(R Z4783 u127 127),Z402,Z402⟩,⟨Z1304,(R Z5666 u96 96),Z1304,Z1304⟩,⟨(R u107 Z2228 107),Z6514,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,(R Z7315 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z590 u16 16),(R Z4997 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1498,(R (R (R Z5852 u62 62) u126 126) u127 127),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6736,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3656,Z7420,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7444 u30 30) u92 92),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R Z5041 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z5990 u92 92),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2511 113),Z6782,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,(R Z4168 u78 78),(R Z7647 u92 92),Z172⟩,⟨Z992,(R (R Z5283 u62 62) u126 126),Z992,Z992⟩,⟨Z1889,Z6182,Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z6966,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z4596,Z335,Z335⟩,⟨Z1143,Z5475,Z1143,Z1143⟩,⟨(R u120 Z2078 120),(R Z6370 u31 31),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u43 Z3018 43),Z7216,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z471,(R (R (R Z4866 u62 62) u96 96) u126 126),Z471,Z471⟩,⟨Z1350,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1350,Z1350⟩,⟨(R u107 Z2270 107),(R Z6578 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3467,(R Z7340 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,Z7480,(R u1 Z36 1)⟩,⟨Z773,(R (R Z5082 u78 78) u84 84),Z773,Z773⟩,⟨Z1731,(R Z6038 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6837,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4290 u84 84),(R Z7691 u92 92),(R u1 Z206 1)⟩,⟨Z1008,(R Z5343 u84 84),Z1008,Z1008⟩,⟨Z1956,(R Z6242 u16 16),Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R Z7006 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z365,(R Z4676 u112 112),Z365,Z365⟩,⟨Z1201,(R Z5607 u127 127),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6422,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3125 45),(R Z7250 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R Z6616 u31 31),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3553,(R (R Z7365 u16 16) u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7549,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z6086,Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z6889,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,(R Z4450 u112 112),Z7730,Z261⟩,⟨Z1096,(R (R Z5373 u84 84) u96 96),Z1096,Z1096⟩,⟨Z1990,(R Z6280 u16 16),Z1990,Z1990⟩,⟨(R u120 Z2876 120),(R Z7073 u30 30),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z389,(R Z4741 u96 96),Z389,Z389⟩,⟨Z1275,(R Z5638 u112 112),Z1275,Z1275⟩,⟨(R u43 Z2210 43),Z6468,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3327,(R (R Z7299 u16 16) u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z551 107),Z4960,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,(R Z5801 u127 127),Z1430,Z1430⟩,⟨(R u45 Z2333 45),Z6690,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3617,(R Z7401 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R Z7600 u30 30),(R u65 Z127 65)⟩,⟨(R Z932 u84 84),(R Z5202 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1861,(R Z6136 u30 30),Z1861,Z1861⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6926 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4532,(R Z7764 u92 92),(R Z294 u78 78)⟩,⟨Z1127,(R (R Z5398 u84 84) u112 112),Z1127,Z1127⟩,⟨Z2046,(R Z6318 u31 31),Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R Z7175 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z406,(R Z4791 u84 84),Z406,Z406⟩,⟨Z1309,(R (R Z5678 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u107 Z2233 107),Z6528,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3399,(R Z7321 u16 16),Z3399,Z3399⟩⟩,⟨⟨Z606,Z5006,Z606,Z606⟩,⟨Z1509,(R (R (R (R Z5868 u62 62) u112 112) u126 126) u127 127),Z1509,Z1509⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6754 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3672,(R Z7425 u30 30),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7450 u92 92),(R u65 Z23 65)⟩,⟨Z724,(R (R (R Z5049 u62 62) u112 112) u126 126),Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z6000 u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2515 113),Z6794,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z7653 u30 30),Z180⟩,⟨Z996,(R (R Z5296 u62 62) u126 126),Z996,Z996⟩,⟨(R u109 Z1918 109),(R Z6198 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z6978,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,(R (R Z4616 u62 62) u126 126),Z348,Z348⟩,⟨Z1147,(R (R Z5486 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u120 Z2085 120),Z6384,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3041 107),Z7227,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z477,(R Z4882 u127 127),Z477,Z477⟩,⟨(R Z1354 u92 92),(R Z5731 u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6586 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3493,(R Z7346 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7503 u30 30),(R u1 Z40 1)⟩,⟨Z808,(R Z5089 u78 78),Z808,Z808⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6846 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4310 u84 84) u127 127),(R Z7701 u30 30),(R u65 Z226 65)⟩,⟨(R u23 Z1045 23),(R (R Z5351 u84 84) u127 127),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1973,(R (R Z6254 u16 16) u92 92),Z1973,Z1973⟩,⟨(R Z2808 u56 56),(R Z7044 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4692 u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1206 23),(R (R Z5612 u96 96) u112 112),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2176,Z6434,Z2176,Z2176⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7259 u30 30),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4936 u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),(R (R (R Z5766 u62 62) u96 96) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z6630,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3561,(R Z7377 u16 16),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7574,Z87⟩,⟨Z895,(R (R (R Z5170 u62 62) u78 78) u126 126),Z895,Z895⟩,⟨(R u107 Z1818 107),Z6102,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6906,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,(R Z4468 u127 127),(R (R Z7737 u30 30) u92 92),Z269⟩,⟨Z1102,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1102,Z1102⟩,⟨Z1994,(R Z6288 u16 16),Z1994,Z1994⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7108 u92 92),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z393,(R (R Z4752 u78 78) u84 84),Z393,Z393⟩,⟨Z1281,(R (R Z5646 u112 112) u127 127),Z1281,Z1281⟩,⟨(R u43 Z2217 43),Z6480,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3352,(R Z7304 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z558 107),(R Z4981 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R (R Z5816 u62 62) u126 126) u127 127),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u109 Z2360 109),Z6713,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3632,Z7411,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u62 62) u126 126),Z7618,Z141⟩,⟨(R u23 Z941 23),(R (R Z5220 u62 62) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6930 u16 16),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4554 u96 96),(R Z7778 u30 30),(R Z298 u78 78)⟩,⟨Z1131,(R (R (R (R Z5410 u62 62) u84 84) u112 112) u126 126),Z1131,Z1131⟩,⟨Z2050,Z6334,Z2050,Z2050⟩,⟨(R Z2970 u60 60),(R (R Z7179 u16 16) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z429,(R (R Z4798 u84 84) u127 127),Z429,Z429⟩,⟨Z1316,(R (R Z5691 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2237 107),(R (R Z6540 u31 31) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3418,(R Z7325 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R Z615 u92 92),(R Z5012 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1515,Z5958,Z1515,Z1515⟩,⟨(R u49 Z2493 49),(R Z6766 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3690,Z7429,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R Z7456 u30 30),(R u65 Z27 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z6010,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z189,Z4224,(R Z7657 u30 30),Z189⟩,⟨Z1000,(R (R (R Z5305 u62 62) u112 112) u126 126),Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z6218,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2757 u56 56),(R (R Z6992 u30 30) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4642 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1154 23),(R (R (R Z5501 u62 62) u112 112) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u120 Z2094 120),Z6402,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7238 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z485,(R (R (R Z4896 u62 62) u112 112) u126 126),Z485,Z485⟩,⟨(R Z1359 u92 92),(R Z5742 u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2301 45),(R Z6594 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3517,(R (R Z7355 u16 16) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7517,(R u1 Z44 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R (R Z5125 u62 62) u78 78) u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1772,(R Z6064 u92 92),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z6852 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4342,Z7715,(R u65 Z233 65)⟩,⟨Z1076,(R Z5357 u84 84),Z1076,Z1076⟩,⟨Z1981,(R (R Z6264 u16 16) u31 31),Z1981,Z1981⟩,⟨(R u120 Z2867 120),(R Z7056 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z381,(R (R (R Z4704 u62 62) u112 112) u126 126),Z381,Z381⟩,⟨Z1215,(R Z5620 u112 112),Z1215,Z1215⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨Z3317,Z7281,Z3317,Z3317⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4942 u84 84) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1415,(R (R Z5773 u96 96) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6640,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3585,(R Z7383 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,Z7586,(R u1 Z100 1)⟩,⟨Z907,(R (R Z5182 u78 78) u127 127),Z907,Z907⟩,⟨(R u107 Z1830 107),Z6114,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R Z6917 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z273,Z4490,(R Z7749 u92 92),Z273⟩,⟨Z1111,(R Z5383 u84 84),Z1111,Z1111⟩,⟨Z2018,Z6300,Z2018,Z2018⟩,⟨(R u120 Z2885 120),(R (R Z7128 u30 30) u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z397,(R Z4768 u84 84),Z397,Z397⟩,⟨Z1292,(R (R Z5661 u62 62) u126 126),Z1292,Z1292⟩,⟨(R u43 Z2224 43),(R Z6498 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3363,(R (R Z7310 u16 16) u92 92),Z3363,Z3363⟩⟩,⟨⟨Z581,(R (R Z4989 u62 62) u126 126),Z581,Z581⟩,⟨Z1494,(R (R (R Z5837 u62 62) u126 126) u127 127),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3639,Z7416,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4126 u78 78) u84 84),(R Z7634 u30 30),Z160⟩,⟨Z982,(R Z5246 u127 127),Z982,Z982⟩,⟨Z1879,Z6156,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z6937 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4570 u96 96) u112 112),(R Z7791 u30 30),(R u23 Z308 23)⟩,⟨Z1135,Z5435,Z1135,Z1135⟩,⟨Z2056,Z6350,Z2056,Z2056⟩,⟨(R u124 Z2986 124),(R Z7186 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R Z5697 u127 127),Z1323,Z1323⟩,⟨(R u107 Z2241 107),(R Z6554 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3451,(R Z7330 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z5020 u96 96) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1550,Z5972,Z1550,Z1550⟩,⟨(R u49 Z2500 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3716,(R Z7434 u92 92),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29234 ok29234)
