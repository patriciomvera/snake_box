import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 756683908678221840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098593321028) (lf 92367433236520) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274535) (lf 9932505108) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309946728580) (lf 918841536031588368) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 59926403964965) (lf 6641602569237720039448) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 102263037624378) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 127554355527716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 107213659013160) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 918828887084204060) (lf 101716973740197) (lf 101716973740197)) (node (lf 778311) (lf 14966423564) (lf 778311) (lf 778311)) (lf 8389615723)) (node (node (lf 1253401) (lf 10939777088) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 7527082316872943042590) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 14161674320) (lf 8389369941) (lf 8389369941)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 918813493921579024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7181295691) (lf 94566456229932) (lf 7181295691) (lf 7181295691)) (node (lf 1621353597059760168) (lf 91270202916902) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 837753102030815256) (lf 11476983951) (lf 11476983951)) (node (lf 44535523123217) (lf 102263038115898) (lf 44535523123217) (lf 44535523123217)) (node (lf 1908945) (lf 11408900138) (lf 1908945) (lf 1908945))) (node (node (lf 10805715085) (lf 98960543318068) (lf 10805715085) (lf 10805715085)) (node (lf 7986421811) (lf 918836583665713180) (lf 7986421811) (lf 7986421811)) (node (lf 1826967) (lf 116010826072120) (lf 1826967) (lf 1826967)) (lf 14093884496544902398014)) (node (node (lf 14564139161) (lf 113262784675918) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 7822320294045380313118) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 8707502790911056789516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 79173159485456) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 837768495193604148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 936849888300892216) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 109964249595932) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 927825094444171288) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 116554675683392) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329169461) (lf 15570108464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 107214866481210) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 109959619084316) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 950363985986175012) (lf 14564270233) (lf 14564270233)) (lf 3162383)) (node (node (lf 10478164980977407000588) (lf 5829855753602429288464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 7527046293573482151976) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 7674674273965792755724) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 10268844167) (lf 3473791) (lf 10268844167) (lf 10268844167)) (node (lf 10994736881380184383522) (lf 6641539518842936737816) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323533) (lf 7822347327737772490804) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 6789149506826970382372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593089371192508422) (lf 900827138461597726) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089973376486105250) (lf 954849988058529820) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 134704738771141) (lf 954875279510765644) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 8560145035292481929272) (lf 2023655) (lf 2023655))) (node (node (lf 954846693886673028) (lf 112155286855744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 6346436652957855711262) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827019) (lf 1826864) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 8191210140077751713934) (lf 927820693310242832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912860231) (lf 837761897989619752) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 93468018163726) (lf 7315693637) (lf 7315693637)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 774698309066784784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012103) (lf 810742499248603180) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652559494) (lf 107212048400400) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 59926672416781) (lf 810731500105793560) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 900822188511789114) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 93469628776486) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398541) (lf 107213659029544) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 94566456066076) (lf 134702322573461) (lf 134702322573461)) (node (lf 974871) (lf 950350790370050062) (lf 974871) (lf 974871)) (lf 8523833403)) (node (node (lf 1261056277933662230) (lf 927851487487967304) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 4228341791) (lf 810734802801426462) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 15839420524) (lf 8389369885) (lf 8389369885)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 79173159223312) (lf 11342766215) (lf 11342766215)) (node (lf 13758980235) (lf 927836089560449068) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 936842191719497770) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559947) (lf 89620399226904) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040419471) (lf 954846689523925016) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395921) (lf 109957605818432) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332147) (lf 114360618450986) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233932) (lf 98966986031156) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228276263) (lf 102263037575196) (lf 4228276263) (lf 4228276263)) (node (lf 9076798002143725928598) (lf 1826976) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162371)) (node (node (lf 1946378259) (lf 116561319559252) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 918821193724297246) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 87970325856268) (lf 942181) (lf 942181)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 756688302966538264) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 954862082686713908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 13154648132) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369121227708629008) (lf 954846692342661144) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 942163) (lf 8456503360) (lf 942163) (lf 942163)) (node (lf 16443662549) (lf 101167015591986) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190509573) (lf 954870335869190202) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953443865) (lf 112158508154908) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 122606686961702) (lf 761883) (lf 761883)) (lf 3440913)) (node (node (lf 1302559) (lf 684626312492679184) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 774711503340535848) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 13490135175) (lf 13087244323) (lf 13490135175) (lf 13490135175)) (node (lf 11611234443) (lf 7822131139562495524888) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 954862083492184116) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590572) (lf 828752495148138532) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113809185431691) (lf 107212987695134) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 774711497837576220) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 112158642765900) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577798329) (lf 114361960628286) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 116559171977280) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 7379454321087469649950) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 1071972721737187378) (lf 2056403) (lf 2056403)) (lf 3522845)) (node (node (lf 10805821584) (lf 6641539514444890226704) (lf 10805821584) (lf 10805821584)) (node (lf 15503794375) (lf 92365419708456) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7010591488410552565774) (lf 6778560549) (lf 6778560549)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 810727104206766096) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270277) (lf 837764097012875308) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 765702107344224292) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 878288798956634136) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 810731504132325400) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 927843784262795322) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 101166210285606) (lf 1958125) (lf 1958125))) (node (node (lf 1225023082331250702) (lf 107213926957100) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 828761849185206420) (lf 918833285130780700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777863) (lf 950350790772703252) (lf 1777863) (lf 1777863)) (lf 68727732084845)) (node (node (lf 101715631349911) (lf 109964250038344) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325087) (lf 837756400565698590) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 16376291444) (lf 778319) (lf 778319)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 900799098767605776) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 94566322274348) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 114359947362352) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217707533) (lf 107212987154460) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 7822320290746845429784) (lf 16040583311) (lf 16040583311)) (node (lf 114912858316945) (lf 954875276826345536) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 11945787440) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 98966986260532) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544570589206) (lf 116553870213148) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385241) (lf 950350791846445092) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 10671579283) (lf 116561319805012) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 954849990743326750) (lf 42336097181701) (lf 42336097181701)) (node (lf 942187) (lf 90169349013516) (lf 942187) (lf 942187)) (lf 3522871))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 83567178907672) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871749) (lf 7600959377255090946100) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 15973220462) (lf 16846282987) (lf 16846282987))) (node (node (lf 918813498284261508) (lf 13087244316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 756691601501437980) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 7822347338732888768584) (lf 1728659) (lf 1728659)) (node (lf 16443547829) (lf 134152364916786) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190675) (lf 102265521143866) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 113258019799068) (lf 12416622745) (lf 12416622745)) (node (lf 614427) (lf 14966636582) (lf 614427) (lf 614427)) (lf 3227925)) (node (node (lf 10551960982613777367054) (lf 711647907975233552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 7527082322370501181480) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 87970460073998) (lf 1597603) (lf 1597603)) (lf 3227973))) (node (node (node (lf 13490069637) (lf 79169333723152) (lf 13490069637) (lf 13490069637)) (node (lf 15772115115) (lf 6346436649659320827928) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 98964503003188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 97867541135396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892722831) (lf 107212987940894) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 113258154393678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1908953) (lf 129755526299716) (lf 1908953) (lf 1908953))) (node (node (lf 253975) (lf 10939531328) (lf 253975) (lf 253975)) (node (lf 1126004372998078634) (lf 756691607138664478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 1004407182856798264) (lf 2056347) (lf 2056347)) (lf 3473695)) (node (node (lf 319523) (lf 711647914417700880) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 918826689403387944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 837748701971038224) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143177) (lf 927836086473326636) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266164902) (lf 11007164452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 89620398735384) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 7527109335172172431384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 954865383906115642) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958097) (lf 104464745218086) (lf 1958097) (lf 1958097))) (node (node (lf 114908697059469) (lf 94566456254508) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 98964368424988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 116009618112550) (lf 2023635) (lf 2023635)) (lf 1711436586065690716)) (node (node (lf 12416393365) (lf 112163273277516) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028280) (lf 954849988058808350) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 1071986467847127148) (lf 1826975) (lf 1826975)) (lf 3178801))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 31339370061863) (lf 927820696531877904) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 7379535397975390371892) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 1098976176351641650) (lf 15638012073) (lf 15638012073))) (node (node (lf 81000833945388945089052676) (lf 107214463729692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130854635782286) (lf 7822338305145354944536) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027432137) (lf 954876376337989696) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 1044936275599491120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 107214464335924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 927851479636181020) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 950360687451242532) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 12550627467) (lf 13087260768) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 86869875327006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 828739301008605196) (lf 1925349) (lf 1925349)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 15637881001) (lf 83569326391320) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 900818889976905780) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1044949473497514064) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401540) (lf 878296495940796446) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 86865713807388) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 109959619280968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 107214866989114) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 116556688949276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 14161362986) (lf 1810643) (lf 1810643)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 837748699420655632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 810740300359565352) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 936836692953399310) (lf 7852597349) (lf 7852597349)) (lf 3424585))) (node (node (node (lf 11342651537) (lf 878304191582781456) (lf 11342651537) (lf 11342651537)) (node (lf 26941055131685) (lf 7822176175558769311768) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139599) (lf 927843783054721082) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307497500845) (lf 8560118002699601379364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 900827139132686376) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 92367432777756) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 8456732768) (lf 729159) (lf 729159)) (node (lf 1108019664322756792) (lf 130857722298476) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10268893319) (lf 10939760704) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 774706005648179230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 14966833214) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 1368227) (lf 756683906530738192) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 954855486422417448) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 828750302298963988) (lf 16443547813) (lf 16443547813)) (lf 3359063))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608610) (lf 756683910557270032) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 92367433465896) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 97866467393556) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803498022584452) (lf 89619862126608) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 59926403964941) (lf 774702703086764056) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 7822320309438543102010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740300103782) (lf 129753378816036) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 26939175854093) (lf 92367432777763) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025331) (lf 927836086473162780) (lf 134702591025331) (lf 134702591025331)) (node (lf 778263) (lf 87970460360718) (lf 778263) (lf 778263)) (lf 8389615675)) (node (node (lf 1261038683667218452) (lf 8456265792) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 14966980688) (lf 6241820701) (lf 6241820701)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 927820693310537744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 900814491796176940) (lf 5302214667) (lf 5302214667)) (node (lf 13282128667113555558440) (lf 11141382182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 900803493190172696) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412305) (lf 918844280247222336) (lf 53331750412305) (lf 53331750412305)) (node (lf 130857723298000) (lf 1044928579018031146) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14026940557) (lf 107214463828020) (lf 14026940557) (lf 14026940557)) (node (lf 4228325415) (lf 954865381221548060) (lf 4228325415) (lf 4228325415)) (node (lf 2023623) (lf 122607895838776) (lf 2023623) (lf 2023623)) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576596) (lf 113262784905294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 900806795214782494) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 81373255860236) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227955))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 79173293703184) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 900818886352961588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 1044936279357980728) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 112161125400604) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416572945) (lf 927825094578389016) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 116556554731584) (lf 1728595) (lf 1728595)) (node (lf 64328208916533) (lf 15838576688) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46731190542357) (lf 900827140340645946) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 927853678659469340) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777817) (lf 1044951123033391140) (lf 1777817) (lf 1777817)) (lf 3244303)) (node (node (lf 1279072873654468628) (lf 6198790635077291409424) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 112713432342661) (lf 7822194198753371848744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 104463000387596) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 11342585991) (lf 3506559) (lf 11342585991) (lf 11342585991)) (node (lf 10994736873683535806474) (lf 711652308303462424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 927840485727911988) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 91270471270436) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961593097067841052682) (lf 918841536971112478) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1089970077883973778) (lf 86867861291036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311307415701) (lf 954875279644983372) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023669) (lf 8560226100085774745656) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 112163272884288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104749883086422042) (lf 6641584558137745408030) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056415) (lf 122608297689136) (lf 2056415) (lf 2056415)) (lf 3440925)) (node (node (lf 88521357598865) (lf 79171279880208) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302181895) (lf 837761898123837480) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 828740400520232974) (lf 7315693605) (lf 7315693605)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 774698309201002512) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 810742499382820908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294652559492) (lf 89619862372368) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 59926403915789) (lf 7379508360984463310872) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 918836586887086138) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 828753594659766310) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225005488064806924) (lf 94562295316515) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 837768490630152220) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038938879508502) (lf 14161133582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315707)) (node (node (lf 1261056277933662228) (lf 954873083104755784) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 8523341883) (lf 837756396404949022) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 15839518828) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 79173293441040) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 927836089694666796) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 101165807632432) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 107212585271320) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819161231) (lf 83569326686232) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 109959484866624) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 127554758180906) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 98962489499700) (lf 1204243) (lf 1204243)) (node (lf 4228276247) (lf 109955995140124) (lf 4228276247) (lf 4228276247)) (node (lf 1777753) (lf 116011228725310) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 1946378251) (lf 116559172304980) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 918821193858514974) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 10738565132) (lf 827459) (lf 827459)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 774702701744455704) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 98962489475124) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 13959954512) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552868493) (lf 10939531292) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381414416) (lf 83571205996568) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1745107) (lf 8456732736) (lf 1745107) (lf 1745107)) (node (lf 16443662517) (lf 104465550524466) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 102265520914490) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056563710483300376) (lf 112158642372636) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1007699) (lf 950357389050527782) (lf 1007699) (lf 1007699)) (lf 3457297)) (node (node (lf 10551960965571011592206) (lf 7822104113566684741648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 6862999535715749363752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 13490266247) (lf 13087260707) (lf 13490266247) (lf 13490266247)) (node (lf 15772000427) (lf 711652310450946072) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 954862085371232308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 11006246948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113809185431687) (lf 107212987924510) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 810740295393411100) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 954876379022393422) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007273) (lf 127556100358206) (lf 2007273) (lf 2007273))) (node (node (lf 2080579607) (lf 116553870237760) (lf 2080579607) (lf 2080579607)) (node (lf 102816351084699) (lf 7527028273677414498334) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 12348710968) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 88521290481808) (lf 711647910256951312) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503843527) (lf 92367298756648) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 7674674275065304383502) (lf 15906709733) (lf 15906709733)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 810727106085814288) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 837764097147093036) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 90170691289124) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 878294296514854936) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 810731504266543128) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 927843786141843514) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 7010591501604692099110) (lf 16040960209) (lf 16040960209))) (node (node (lf 1225023082331250700) (lf 107213927219244) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 1098979476296319140) (lf 927840484519739420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023641) (lf 14161182740) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548)) (node (node (lf 12416393367) (lf 927853686511222860) (lf 12416393367) (lf 12416393367)) (node (lf 12819316894) (lf 900806791725056030) (lf 12819316894) (lf 12819316894)) (node (lf 1040479) (lf 1062965523287736382) (lf 1040479) (lf 1040479)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 918813497142902800) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 94566456492076) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241449) (lf 127554087092272) (lf 15638241449) (lf 15638241449))) (node (node (lf 42333143932933) (lf 92369915805724) (lf 42333143932933) (lf 42333143932933)) (node (lf 104465014505614) (lf 900803494800850968) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448521) (lf 112156629106752) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 12348489776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 98964368547892) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544167936022) (lf 6442975260) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 6510288969) (lf 1004393987374891044) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 10671579275) (lf 10939760736) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 954849990877544478) (lf 55531042054213) (lf 55531042054213)) (node (lf 942147) (lf 6789149493632830849036) (lf 942147) (lf 942147)) (lf 3326265))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 900803493189877784) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 7822320306140008218676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 16375873652) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 10939777052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7718002739) (lf 774706000279355420) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 927851482857455688) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 104465953177656) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235091) (lf 102262903431226) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416524441) (lf 113258154016796) (lf 12416524441) (lf 12416524441)) (node (lf 1007643) (lf 950363986120392742) (lf 1007643) (lf 1007643)) (lf 3277077)) (node (node (lf 88521357615255) (lf 756683904920027152) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412634141899923931268) (lf 7822230227550390878248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 828750301896310798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741))) (node (node (node (lf 11342651525) (lf 107212047613968) (lf 11342651525) (lf 11342651525)) (node (lf 15771984011) (lf 6641584554839210524696) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 98964503232564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 101166076067876) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 954855485616750620) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 116556554829908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1908921) (lf 127557308317776) (lf 1908921) (lf 1908921))) (node (node (lf 188423) (lf 6442999872) (lf 188423) (lf 188423)) (node (lf 1126004372998078618) (lf 756691607272882206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 1044957721445335096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 352291) (lf 6346436645261274316816) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 918826691282436136) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 129751902421006) (lf 15906676933) (lf 15906676933)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 837748703850086416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769540) (lf 954857684640202796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 936838893184614436) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 83567380529176) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 7822257240352062128152) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412365) (lf 954865384040333370) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941737) (lf 127554489745446) (lf 1941737) (lf 1941737))) (node (node (lf 10805715087) (lf 107213927465004) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296204436) (lf 98964502642716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728663) (lf 14161281072) (lf 1728663) (lf 1728663)) (lf 14020088513050675347548)) (node (node (lf 14563877013) (lf 112163273293900) (lf 14563877013) (lf 14563877013)) (node (lf 175926223028272) (lf 86867861569566) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 720654015100207116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 954842292282884112) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 7527109350565335220276) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 12349341752) (lf 15638012073) (lf 15638012073))) (node (node (lf 81000834017446539126980612) (lf 107214866432028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130854635749518) (lf 918817895189413912) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912724066449) (lf 113256140750912) (lf 114912724066449) (lf 114912724066449)) (node (lf 64329148440629) (lf 12751192112) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1220629) (lf 102258876825635) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 954873077803057180) (lf 3825639449) (lf 3825639449)) (node (lf 1777877) (lf 1004403882979688484) (lf 1777877) (lf 1777877)) (lf 3244301)) (node (node (lf 837756402512576650) (lf 10939777148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 6641602578033813061672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9395634188) (lf 1990885) (lf 1990885)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 83571205439512) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724033677) (lf 7600977391653600460852) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1062963872007028816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 878304192522305566) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 900806791724777500) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 109959619510344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040503) (lf 129754720993336) (lf 1040503) (lf 1040503))) (node (node (lf 117110136316053) (lf 109964249595968) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 8322285596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810635) (lf 14966669354) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 79169132396560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 837761893963087912) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1044923084010487822) (lf 7047258181) (lf 7047258181)) (lf 3457353))) (node (node (node (lf 13490135185) (lf 79169132453904) (lf 13490135185) (lf 13490135185)) (node (lf 26941055131661) (lf 756688306724732952) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806791) (lf 954865381221597242) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 104464611000356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13892706439) (lf 92365419511843) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 837764092583575580) (lf 64325255864341) (lf 64325255864341)) (node (lf 974937) (lf 116009483362340) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 134156257230956) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 8322048064) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 774706005782396958) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 14161576004) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 1400995) (lf 7527028265980833103888) (lf 1400995) (lf 1400995)) (node (lf 12101460473106039095364) (lf 954855488301465640) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369543845) (lf 10738630676) (lf 15369543845) (lf 15369543845)) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 756683910691487760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 810742495222071340) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 101165002326036) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294115606660) (lf 107212048171024) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 26941055082509) (lf 774702707113295896) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 900822186498523194) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648378493627318350) (lf 130852890460196) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44531361898509) (lf 92369916510248) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 94564442800156) (lf 99517816152213) (lf 99517816152213)) (node (lf 974919) (lf 122606285078542) (lf 974919) (lf 974919)) (lf 8523833459)) (node (node (lf 1261056275853262868) (lf 13087260736) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8523358271) (lf 810734800788160542) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 15570985064) (lf 8389369933) (lf 8389369933)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954842291477413904) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 918828890305691692) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 828755800662409258) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 918817891968090136) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 927851479636181056) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 101166478721066) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817677) (lf 927848737702264884) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228325399) (lf 102261024309276) (lf 4228325399) (lf 4228325399)) (node (lf 1630359) (lf 1310803) (lf 1630359) (lf 1630359)) (lf 14093884494345342271550)) (node (node (lf 1269787) (lf 113262784921678) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 900806795349000222) (lf 614467) (lf 614467)) (node (lf 843877) (lf 738678309214519308) (lf 843877) (lf 843877)) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 79173293932560) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 918833285130879028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 1071957877122252856) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 113262784528412) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 954846690329395224) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 116556688949312) (lf 696403) (lf 696403)) (node (lf 13724936101522781798452) (lf 16375513136) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801155093) (lf 918841538850160698) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 954875276826345500) (lf 35737953542169) (lf 35737953542169)) (node (lf 761931) (lf 1044957720103157796) (lf 761931) (lf 761931)) (lf 3293455)) (node (node (lf 1279072873654468620) (lf 6641512492847125954576) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377215173) (lf 774711501327269928) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (lf 3440961))) (node (node (node (lf 13490069639) (lf 3539327) (lf 13490069639) (lf 13490069639)) (node (lf 90068884532266470469812234) (lf 7379409281792660979736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 927840487606960180) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429613) (lf 8560036937906308562980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87420906365067) (lf 927848736225869854) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061900174174208146) (lf 86869740339228) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206597) (lf 112158508318796) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023657) (lf 8781587028970692018232) (lf 2023657) (lf 2023657))) (node (node (lf 954862087049461892) (lf 113262784528448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 6862945487022662680606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 127558314950704) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 88521290481808) (lf 79173158928400) (lf 88521290481808) (lf 88521290481808)) (node (lf 6912794631) (lf 918826688061112360) (lf 6912794631) (lf 6912794631)) (node (lf 7852564549) (lf 9529851918) (lf 7852564549) (lf 7852564549)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 810727102059282448) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027399365) (lf 837764092986343468) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 107212048416784) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 7822230218754297856024) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 918836587021303866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958119) (lf 11140464678) (lf 1958119) (lf 1958119))) (node (node (lf 1225023080250851340) (lf 94568939257900) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 98960341893148) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 14966439950) (lf 1777875) (lf 1777875)) (lf 16846250171)) (node (node (lf 10268893333) (lf 954873085252239432) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705567) (lf 7822257243650597011486) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832795852) (lf 15973638254) (lf 14832795852) (lf 14832795852)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 7822320286348798918672) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 954857687324721196) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1310768) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 89620399243288) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 83571205734424) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 109959619084352) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846348531) (lf 129753781469226) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 107214464090164) (lf 3422724115) (lf 3422724115)) (node (lf 7986470951) (lf 112155286831132) (lf 7986470951) (lf 7986470951)) (node (lf 6510288981) (lf 122608298491966) (lf 6510288981) (lf 6510288981)) (lf 3252619)) (node (node (lf 3959660571) (lf 116561319788628) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 927828393113272350) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 936836692819181580) (lf 876647) (lf 876647)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 12416524455) (lf 810731499300290584) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323595) (lf 98964368523316) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 15570567272) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 13087014940) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381381648) (lf 83571340214296) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728707) (lf 7822338331533634011208) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 129754318340146) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83417800140907063963435012) (lf 107214866743354) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973658265) (lf 954876376337989660) (lf 101716973658265) (lf 101716973658265)) (node (lf 679963) (lf 1004403883113906214) (lf 679963) (lf 679963)) (lf 3490065)) (node (node (lf 10551960982613777399830) (lf 684626316519211024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377182341) (lf 810740296198815784) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 130851279847436) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 10268844165) (lf 878285499884830736) (lf 10268844165) (lf 10268844165)) (node (lf 129205167038635) (lf 711652312329994264) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 954862085505450036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 855774093315014692) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671497359) (lf 89620801896478) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 837761893560287260) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406084) (lf 954876379156611150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007257) (lf 129755123646526) (lf 2007257) (lf 2007257))) (node (node (lf 204823) (lf 116561319460928) (lf 204823) (lf 204823)) (node (lf 138001260109995) (lf 7822176178857304195102) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 14161477688) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 10805772432) (lf 711647912404434960) (lf 10805772432) (lf 10805772432)) (node (lf 13893165191) (lf 92367432974376) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 9002839848374808018958) (lf 15638241477) (lf 15638241477)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 810727106220032016) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335817) (lf 900814488306450476) (lf 14564335817) (lf 14564335817)) (node (lf 16577781927) (lf 801730904363253796) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 878304192119652376) (lf 2885804043) (lf 2885804043)) (node (lf 95119165653132) (lf 837753097870065688) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092016033906830) (lf 927843786276061242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958121) (lf 7674674288259443916838) (lf 1958121) (lf 1958121))) (node (node (lf 9731956877) (lf 94568939749420) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 954862082686615580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777815) (lf 950363984912433172) (lf 1777815) (lf 1777815)) (lf 1711436586065756268)) (node (node (lf 10805780629) (lf 954875282128011340) (lf 10805780629) (lf 10805780629)) (node (lf 35738356228145) (lf 918821190502973470) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 1071972722542493758) (lf 778271) (lf 778271)) (lf 3309867))) (node (node (node (lf 1155205) (lf 3342703) (lf 1155205) (lf 1155205)) (node (lf 31338833174565) (lf 918813497277120528) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 94566456721452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908937) (lf 828760198708920370) (lf 1908937) (lf 1908937))) (node (node (lf 42334217805837) (lf 107213658325020) (lf 42334217805837) (lf 42334217805837)) (node (lf 130854635782310) (lf 900803496679899160) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858284177) (lf 112158508154944) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 855785088431358000) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 107214464319540) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8322023452) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 122606552743972) (lf 6510288921) (lf 6510288921)) (lf 3547567)) (node (node (lf 12550660251) (lf 13087244384) (lf 12550660251) (lf 12550660251)) (node (lf 46734143692805) (lf 86869740879902) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 918817891967795224) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 900818887963639860) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 936853186835775550) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401546) (lf 13087260700) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319405306755432466) (lf 810734797835190300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 954873080487510088) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 107764488110136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 107214866972730) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716906541208) (lf 116554675683356) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825608356753915930) (lf 1004407181648838694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326229)) (node (node (lf 88521357615247) (lf 774698303697944592) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 810740298346299432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 10738581518) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 13490135173) (lf 878288798419763216) (lf 13490135173) (lf 13490135173)) (node (lf 8633913990596238000266) (lf 6862945483724127797272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898083468) (lf 900822184887844922) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 7010591500505180471332) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 92369916002344) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 92365419511836) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 116556689047636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1777849) (lf 129756331606096) (lf 1777849) (lf 1777849))) (node (node (lf 10268893331) (lf 13087014976) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998013082) (lf 774706001621647390) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 12751364158) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 417827) (lf 6641584550441164013584) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 918826691416653864) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 738678309751390228) (lf 15906676901) (lf 15906676901)) (lf 3490133)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 837748703984304144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 94564442964012) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1044925284241702948) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13624254603) (lf 107212584779800) (lf 13624254603) (lf 13624254603)) (node (lf 129753983254668) (lf 837753100017549336) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535523155985) (lf 102262903668794) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709713) (lf 129753513033766) (lf 15906709713) (lf 15906709713))) (node (node (lf 14026940559) (lf 98960341893155) (lf 14026940559) (lf 14026940559)) (node (lf 4228325427) (lf 102258876825628) (lf 4228325427) (lf 4228325427)) (node (lf 1827015) (lf 14966587440) (lf 1827015) (lf 1827015)) (lf 1711436585663037532)) (node (node (lf 12416458905) (lf 954876381639639118) (lf 12416458905) (lf 12416458905)) (node (lf 1441187619047669808) (lf 86869740617758) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 6789041407241773760524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 954842294161932304) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 837768493180338228) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 855785095008075832) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 10939269148) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605737) (lf 918817895323631640) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432081) (lf 113258019799104) (lf 14027432081) (lf 14027432081)) (node (lf 68727329300565) (lf 13153894448) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190509587) (lf 102265520652346) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543145) (lf 109957605818396) (lf 4362543145) (lf 4362543145)) (node (lf 14564368537) (lf 14161313828) (lf 14564368537) (lf 14564368537)) (lf 3293453)) (node (node (lf 51129237020685) (lf 13087260796) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 6862963506918730334248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 97865930522636) (lf 1876163) (lf 1876163)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 83571339657240) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 7822338320538517733428) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1098992669026058320) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 89620801388574) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213598867) (lf 918821190502694940) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 927853681880711244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 130854232637496) (lf 974951) (lf 974951))) (node (node (lf 117110136283269) (lf 112155286831139) (lf 117110136283269) (lf 117110136283269)) (node (lf 67623924949035) (lf 8456503324) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056413) (lf 122607894986800) (lf 2056413) (lf 2056413)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 900799095143366672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6912811079) (lf 7527109343968265453608) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 1062937482520002574) (lf 7047258149) (lf 7047258149)) (lf 3539273))) (node (node (node (lf 13490266257) (lf 79169334018064) (lf 13490266257) (lf 13490266257)) (node (lf 59926672416811) (lf 756688308603781144) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 102261024358458) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 107763145932836) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 92365419733032) (lf 13892837519) (lf 13892837519)) (node (lf 64324987297813) (lf 94562295316508) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 950360685840629772) (lf 729111) (lf 729111)) (node (lf 8523849851) (lf 8560226103384309628990) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 13087244352) (lf 10671546503) (lf 10671546503)) (node (lf 4362592315) (lf 810734798640676894) (lf 4362592315) (lf 4362592315)) (node (lf 6510321693) (lf 14966882372) (lf 6510321693) (lf 6510321693)) (lf 3260709)) (node (node (lf 1466531) (lf 7600815242275805528080) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 954855488435683368) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892455) (lf 1098966279941685268) (lf 1892455) (lf 1892455)) (lf 3473751))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 774698305040252944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 810742497369554988) (lf 14027399367) (lf 14027399367)) (node (lf 6912794663) (lf 104463537258516) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294652477572) (lf 89619862355984) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 59926672416805) (lf 774702707247513624) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 900822188377571386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 134151425392676) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398543) (lf 92367432998952) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 94566321848348) (lf 134702322573477) (lf 134702322573477)) (node (lf 581655) (lf 950349690858405902) (lf 581655) (lf 581655)) (lf 8523833451)) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956063) (lf 810734802667208734) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 15571083368) (lf 6241755165) (lf 6241755165)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 79171280175120) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 918828890439909420) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 11409817642) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 107212585041944) (lf 1155085) (lf 1155085)) (node (lf 16040583339) (lf 927825091357048856) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 954873077803057216) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 7674674290458467172394) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14027071633) (lf 98962489376803) (lf 14027071633) (lf 14027071633)) (node (lf 7986470969) (lf 102262903357468) (lf 7986470969) (lf 7986470969)) (node (lf 2023575) (lf 1728672) (lf 2023575) (lf 2023575)) (lf 115457101795695841518534718)) (node (node (lf 2080612379) (lf 116559172075604) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 7822338308443889827870) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 747685508469276684) (lf 876645) (lf 876645)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 711652306021744664) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 927840484519837748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7181262891) (lf 12751994942) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 116559171977244) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381414440) (lf 954846692208443416) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 680003) (lf 8322285632) (lf 680003) (lf 680003)) (node (lf 13724904574675183108148) (lf 936853181466918960) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465157) (lf 954865386523361338) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638497305) (lf 112156629106716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007709) (lf 1071972720797663268) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 1279072873654419468) (lf 6862873421732043227152) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 774711503206318120) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 114358605185036) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 11342651527) (lf 13086752803) (lf 11342651527) (lf 11342651527)) (node (lf 12550774955) (lf 7526983234382605828120) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 927840487741177908) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 93469494558756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956875) (lf 954870333990141982) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 86869874556956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 112158642536524) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023609) (lf 107764890763326) (lf 2023609) (lf 2023609))) (node (node (lf 954862087250813060) (lf 116553870213155) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 756691603112132638) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 14161428530) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 10805821592) (lf 79173293146128) (lf 10805821592) (lf 10805821592)) (node (lf 13893181639) (lf 954855485616947240) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 101164599672846) (lf 7852564517) (lf 7852564517)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 7379508356586416799760) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906181) (lf 837764095133827116) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 810731502253277208) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 7822347331036307374138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958095) (lf 1044926379994775590) (lf 1958095) (lf 1958095))) (node (node (lf 10035389090457605750796) (lf 94562496806956) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 900818886352863260) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 950349691261059092) (lf 1827033) (lf 1827033)) (lf 138004951548090)) (node (node (lf 10805780631) (lf 109964250021960) (lf 10805780631) (lf 10805780631)) (node (lf 8523341855) (lf 837756400431480862) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 15973736558) (lf 794719) (lf 794719)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 900799098633388048) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 954857687458938924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908965) (lf 107762877497392) (lf 1908965) (lf 1908965))) (node (node (lf 42333143965709) (lf 107212585287704) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040386703) (lf 83571339952152) (lf 16040386703) (lf 16040386703)) (node (lf 14027448525) (lf 927853678659469376) (lf 14027448525) (lf 14027448525)) (node (lf 16577880243) (lf 7674701312056231444522) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 98964368424995) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544570687510) (lf 113254932676636) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 5973385289) (lf 127558315409512) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 3959676955) (lf 116559172321364) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 954849988864278558) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 6789140486433576091660) (lf 942183) (lf 942183)) (lf 3506487))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 128105521160359) (lf 837753097467166744) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 98964502741044) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 15839002732) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 10939760668) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 83571340443672) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 918844283602698312) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 130853829984306) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840614172431630340) (lf 102262903357475) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 113256140750876) (lf 12416622761) (lf 12416622761)) (node (lf 1007691) (lf 14161330214) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 10551960982613777399822) (lf 684626316653428752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 7379508369780556333096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 11342585989) (lf 89619861569552) (lf 11342585989) (lf 11342585989)) (node (lf 12550758539) (lf 711652312464211992) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 98964368785460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 1044925280483147812) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124972175) (lf 86869874860062) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 92363272028188) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117540287063797563540) (lf 113258154164302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007225) (lf 134153170223166) (lf 2007225) (lf 2007225))) (node (node (lf 188435) (lf 6442975267) (lf 188435) (lf 188435)) (node (lf 855786745484361882) (lf 756691605259616286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 14966784056) (lf 1663131) (lf 1663131)) (lf 3440927)) (node (node (lf 303139) (lf 711647914283483152) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 7822338313941447966760) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 104463134605326) (lf 15638241445) (lf 15638241445)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 837748699823554576) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 918828887084367916) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 828752502127525924) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 83567178965016) (lf 9597722763) (lf 9597722763)) (node (lf 129753983303844) (lf 7379535382582227583000) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 954865382027067450) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 8560118003799113007142) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520417992845) (lf 107213927448620) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002839869819446395028) (lf 98962489376796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728711) (lf 122606553661476) (lf 1728711) (lf 1728711)) (lf 1711436586065756252)) (node (node (lf 101715631349909) (lf 954875284275494988) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669808) (lf 927828389891932190) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 1071984268823871592) (lf 1827023) (lf 1827023)) (lf 3326251))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 57727112241189) (lf 927820696397660176) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 837768491032854580) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908905) (lf 11946688562) (lf 1908905) (lf 1908905))) (node (node (lf 80999653353768227677749252) (lf 98966985670684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130853293572238) (lf 900803496814116888) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448465) (lf 112158642372672) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 936849882931986480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013756563) (lf 98966986276916) (lf 12013756563) (lf 12013756563)) (node (lf 4362543157) (lf 8456241180) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 950357388916310052) (lf 5973286937) (lf 5973286937)) (lf 3178765)) (node (node (lf 12550627475) (lf 10939777120) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 86869875097630) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 93467883945996) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 15637749925) (lf 954846689523630104) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 900818889842688052) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 1044939577892864062) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891447050372) (lf 878294296917508126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 837756396002066460) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 954873080621727816) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 114361557975096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 102265521160250) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 116556554731548) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 1071972720931880998) (lf 1827037) (lf 1827037)) (lf 3375385)) (node (node (lf 105014166282395) (lf 810727101253779472) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172895966150788) (lf 810740300225347624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 882793497424855054) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 13490266245) (lf 878300893047848976) (lf 13490266245) (lf 13490266245)) (node (lf 1417261) (lf 756688304577249304) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 918836583665762362) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 7674674287159932289060) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892706443) (lf 107213658521640) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 92367298560028) (lf 31339638464533) (lf 31339638464533)) (node (lf 729171) (lf 116556689277012) (lf 729171) (lf 729171)) (node (lf 15638143161) (lf 129757942218856) (lf 15638143161) (lf 15638143161))) (node (node (lf 10671562903) (lf 8322023459) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 774706003769131038) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 14161526846) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 1351843) (lf 6862945479326081286160) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 927833890671411240) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 801728704534691860) (lf 16443547845) (lf 16443547845)) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 900799095143661584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 94566322012204) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760200) (lf 1098968479770247204) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 837753101896597528) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412361) (lf 102263037886522) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 7674701309857208188966) (lf 1941713) (lf 1941713))) (node (node (lf 114909770817679) (lf 98966985769012) (lf 114909770817679) (lf 114909770817679)) (node (lf 3825623079) (lf 900822184887795740) (lf 3825623079) (lf 3825623079)) (node (lf 2023647) (lf 122607493185586) (lf 2023647) (lf 2023647)) (lf 14093884496544902529118)) (node (node (lf 14563942553) (lf 954876383787122766) (lf 14563942553) (lf 14563942553)) (node (lf 175926222979120) (lf 86869874835486) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 78074720927756) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3228021) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 954842294296150032) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551661581) (lf 837768495059386420) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 882806692772347960) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 13086752796) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055115281) (lf 7822347312344609701912) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 113258154016832) (lf 14027399313) (lf 14027399313)) (node (lf 68727329300533) (lf 13959299120) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15944596496389) (lf 102259078201402) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543129) (lf 109959484866588) (lf 4362543129) (lf 4362543129)) (node (lf 1777865) (lf 14966620196) (lf 1777865) (lf 1777865)) (lf 3326221)) (node (node (lf 1279038238836817932) (lf 684626310076760080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 774711499179786280) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 101164465455116) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 10994520700901422022666) (lf 6198817661073102192664) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301325) (lf 918833288486420532) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478797) (lf 747687701318516772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961376916589078724614) (lf 107212987432990) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 837768498751226002) (lf 927828389891653660) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726246480931749908) (lf 954875277631717452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023667) (lf 134152767569976) (lf 2023667) (lf 2023667))) (node (node (lf 810731505810817156) (lf 112161125400640) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909018) (lf 8456732700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 1728560) (lf 1810587) (lf 1810587)) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 918813493921284112) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4899528711) (lf 837761896110571560) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 7231871352502177021966) (lf 7852630117) (lf 7852630117)) (lf 3375437))) (node (node (node (lf 13490266265) (lf 107212047908880) (lf 13490266265) (lf 13490266265)) (node (lf 24741897609229) (lf 756688308737998872) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 102262903406650) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324303) (lf 114360215797796) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600770206283894702214) (lf 107213658783784) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363716797751741530132) (lf 900814488306286620) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 680007) (lf 14161117196) (lf 680007) (lf 680007)) (node (lf 8389615731) (lf 8707800055974254477374) (lf 8389615731) (lf 8389615731))) (node (node (lf 711652314142883974) (lf 8456241187) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244511) (lf 7379508364282998194206) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 13959323728) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 1351717) (lf 7822176171160722800656) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 92367299018792) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449944167) (lf 90169885884436) (lf 7449944167) (lf 7449944167)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p31390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf42c48ffd10b2216c3af903320a22ef2832cff302d620540e687758f961dd2831ce3b1ca60be470c5061865e1eb642287aca0bf15f429a8ff3030e4176406905b908a1d6a81dc6e10dbe174a78ccf191ff53f167e28b6115d240ec5df4fc59f8a2f1282ccbc720af1bf47f7504b8e123fba7e2cae9177e2f2419a83851f8a40dc5384fc58afa2efc5e48fc5066a164c7fb8543032e0e643e38813102227cc785904b1781413e3e087c710b6204c3b58811039a15242cf4fc5977e413c7e250559f760732827d04f17893fbe1c28fef1ff93ee67dc8858a09f2efc574904f20aa29c2789c5991e25415619a8bc920a70e1481b504f8b32414c8278bbc9e270e4478950378b2615f481b505397920e04384859306a22eec16886db06e21edc427885d0e4141462cc904f87223eb280ad0150ed53d7e2658f5ea09b216c3b58f14a0972f0c824c4cb0b1613c2823ced705ee39fa822c4cb09e113b61df84eca08705c47f15041814e071281fc4cb09d93f167e28b60a07b204c408503b866a3ef281cc13305bd40de29a90090b3d40d60b68186a06706b40e15031838640be7df8758a05b069c0b58fb3039940ae78e818681170dec1cd40898112002404550298ed6216c3e0839aa04f13f42cf50258d961b442e9502382863f362628fcca0430cdc71d501f9c760e54716501d8e061c5a7fbcff71791406e2c78f0b1012216c3b58f08a033150c0d1501786760cba809c5932025405642d88089f9f164c7e750138b3e202442d8fcf8ed621647e74feb8b263faa808c5891fcd3f462c48fd0a01f06cc07281d8a01b0b441b84fd38a6213147e947b18f961ec2805cf0b20130e64803c81110261f1a802c8092007216c42c50018dfa3c2c404885b10b23fea7ffc6fd1ffb164c36d83850e4127ce0f189f30b413fee2c986db071e1c827fcc2710ba53fde5e386b515d216247f38bbe9fa30e1c7e84ff58a921c5a7f9c5350b3d3fc63908fef90b2216c3e083989fdb0e1c2ca8feb8af63edc7eb884d09f6213c405859e9fd306bc381859502e20b441c4835f0f6e213c3b681cc9fcf1b6c1c28fd69fcb213c4264fe38b2a0dfc0d781cc9fc321443f884dc9fbf202c7854fdd8fea204c42a87169fb71c5c7968f0a8fe321143f84fd9898a14b426e8f3b1e153f5e2c986fd1f6e1c847eac84d109e21727e9c4dd030e1fbc42787589fa3164c37e8fb7109a213c3b6885d1f9f073428487209f9b13743f888450ec6070a7e5c7170b3e3cb6796884c9f93132c36786510ba527ce25489f29f8f154c38b4fc5866a3ef45744fc38d6a1c5a7e0c8130ee53efe42787609f7b0e0c78a8fbb87321dac7dcc85b0f813ede37e87169f6b069c78a8fb383863ec63b58faf90b61d7a7d6c1771e25081601982049f57162c1df84ee9f53185c30a852880bf07e430b805e826f17242e6813705c93e9e01e80d69f4b09ac2e94fa38136033a3aec75d0eed3e863bc88490f360b227cfc64f01360a4413a40d9814215ca06ac0d5001603627c2c1fd0d5e3e141174f9d83fa3e727cdc6451f353e7609983091ea93e6e04a82629f3314fc31d86f89f2f0e8c21f83bc9f2b15cc04e845301ad3e4e7ae87769f2307f418186ab05c51f5640387d49f1f1e0c3bb4f8d82663e2e01e815e8c4b18043124f8988ca15ca7c3c3a309ae0eea7c2c01505cd3c160fe8f049f07023c08180b69f0314e4294405f80be08ba412c84310493dfe0dc81b700491ce642487388e531ca40034f7d82060b127bdc1b706e520fe41f8f79908620b2166cf6905990f5e1d3846707ad3dde1d185e509ae0ef23d0c46308a215ca3aec8470f411cd60c487350eb93dd62b684709ee71b94294405b80b614a27a6c3a707ad210602f85288fa73d34415472f8fa61cbc42086c69ee31ce47a6c8490f3520be0fb8f4c8e671ccc4174783908e1e0a7b7c1f7008e17ec1104787905219aa396c72d0f0d207e7b686430f2e16d4399881e89170ea402d848b0c220fc27b6c64304c11936325864d0ae53dae1ca82c69ed31e0c42387989ecf20843104f65812209ec12f478f90921e3a3d2c72f0f491cde7ae87369ec70e9c02385fb07a53d861d380470bf60f527afc53b09e53d76423878c88eb0124117446f88ea156c2374f5b885211c239ec8070e793d6639d8f5790861f427aac6ab05c93d4e0fb80470bf6087a7a8c82d0ef7210c3bd4f4f8cb2028c13a4f4d8bf21aac172800d0445206e396881b0b693d2e3c6884710513d262ff86209e8f07cc02682269e8b216c3b54e0b9d020bf470547db906e1f6a7a1c5971e41103e20784030a513d061bb8f3f8e1a1c2c2e94f3d9e2e0784329c1b30049194632986510ae53cee4058f39909e1fba79bc1b301493cd62c184db03823cce3f888450ec53cc62be81c10b3a3cbe3b08f2d909e202a795c41f08853ca621684948a07142428187209e4f165c1f38425095a123a792c26705713c8e13383749e430f9c2494f1f87222a5278ec76b10b61d5a78dc7211e331dcc409886286e306b41af436f86e215c41b746858bfe19143424f1782f606c40f04f158b2a069c7864f13836a076a788c33706fa0b441974f0f85a20bfa786c3831e113c2e2c7852d0aee167a784c17103993c1e2bc84a90885166e29a859a813b026404e85729e0b04cc1714f0383de0812780c03d01a1) (ReplayFast.packedGroup 6 0xfea881cc1f012614ec26590f922032dd40d38a71184143e66948351121a1dcc0bb86f30dce3934294805f1c4608dc70c80390435425e0d1815320e5403e2cc900ea0ff10242944fe19f861be27bcc6c11fc11fbe3b5885b20fd024e60d8773183a024c54181430eb7163c1a0909689b7432c6064093983a307c60d80930a5a16242c7853f0b3e202c427884d121a244431a875b09b604ec0a58c0506a2308437e90f90d6a1be429385190a3e1b647fb807b00ea01a41bd838b03d23cf460681b501e6009416b81388fa33de43e844db8c6a14b42c4858f0a7e167c40a87cb0e9e202c42787ef1012216c42c84c5121a244426e84db0d6a1b041d68c0506a21be4293851f0a461b64610841b1fee2f1c03d807500d2125c25c837b16ea281c79e8c1721ff036c7d6c0af02191d6e0498c1f183614fc3ad813b029630141a881a302ee2dd43b0d00118411d6e60f8c1b0a5a16242c7859f1016213c3b0880910b6216487e8c0d1f5a3082049cc1b183e16243b980930a862a0c60e81430b1e1d6a87ec589206543d636090f48127024c60d50f7834e29c27f9c8550fcb204c3f24fe1898a16247f04093983a024c3b981430b1e307c2c4875b9fe62034422875b0682060a3c6c1a70385024e5418c1d0b1e305429784c5183e1624485859f1012202c42d884f0f6a1ffc3b0884d21ee30340d687030aaa070c38b8719038a04ec0a586b50d7a19040498437180a19ac1a88829062a211c167878d04c60d8a87bcc21183a1dcc60a8a830a5e307c2c4858f0b3e20543e5874f101a21143ec880b109e2134404885b10b21bf487b90fb0d6a3eb487e83350b1e16640bb81b503c6281c25590270c36091437c81110db2036c390837b03c13eb637e858f20021b6c5ba87210b323eb287dc6fd21f3162438b50f7983e1bf460e8c150a5e16242c7859f102a1f2c3a7880d108a1f64404885b10b243dc35a86c1180a0d4487c90fb21fb40045ba50fb8b1e305448687730b3205dc0f181b5140e12ac813861b0df21b64370872106f6078406d908f01f2044411782411cc200e404250278a5e0ffc20083d90a0a0f6c1d7871f1832305c33e84af204d43e61a886fd0b1e348c80086db16ea1c847d6c37b1f5943de60f86fd183a14bc2c48fcb8b1e3f2a7f0c71702963f827e2c58f1f8943d62c48fcca1e7163c2cf50f19e563062877c84f0ec2071a876c84f109a1c5a875c59502d60732874c583028640ca873c49f21692f060fb8bc0a1cb04ec82250e3908a1f62870c16d21bf14dc0c450dda1720e5a86dc81520661da63e58768a1b3069c8534f218d1e3c8286bc85b0b26216439047a390861e8a1a3c347180943562c78fc521a72024868c85b10b2432e38485930716432a867c57d0e1206b41c69013a026433627e84fb1e35432e36d8720a1931c241c5900ca147428c50350c783c643160bb859901da0764861c06100da06c432950c183c605dc2cc80ef096e07642b7868f092142fe05384449e43166479050bd81920092790c0fd1e4142ee26284da9fa7050c7e950b99f7e1f0a85bc583211942d61ed83fea1670e0c85550b183ee0c4a857c14b0385427e189909f06293f360a58fcc8e63001c4038730a15b0cf41ce50ab8afa069c832c59520c942a61c38398a09b413440450a78b2a0e3c78450a5898a04ec26e50a3982e035405784a91b594286405884f0ec2071284fc043043d2a0609d80a703811fd640987f486931f2c3a7434386920d0c54047e790b61f9a0c5c035019d060e0c584fd030542762a9854703851d2e17a81c28e8f128c2be858f083e426c3a3874b10b620dc3f3880f090a13e42ce44ed899613b284dc0af093a043a7d5c4cb1f55426660b80af038d425e0b6905ea12b04ec0d281c2a09714c482540e582ee16640f181d9034603940a890729023204440987c7073d424e161839ea12312cc7a1508f81b608ec08884a301fa3062846c143038541562ca90549f5f132c7d7508b9fca1f0a5e2c58902822f14844d02f030d421e1c68f1b8b263c6a7f8c5931fe142160aa83150d9b1b3436a85d282ab05740aa8024a10706b45e250818ade11ca7fbc58f0af61bf47fb507f8ebe071283ec7671026215278dcf1b039941ee29e81a2a0f315742af83729f733ee41cd50778276070a83ac53d209141ce036806100491ede42787b6a0e300d406947ab90b61eaa837c3db20db216c3fc850a9f770e0c7dd9042a0d70b3c19750698aa63fea3e4c7cb0f911fae41b87eaa0cf3c1c82cc5510389412e0a1818694e316541c78a70a04f10942464ff78e4240142cf4fcf86fa0e627d7c15b09e13c662678572979312dc2494bc78dfa3fea5e2c14103852f0e0b68184978317bc10e4bbf834e1bf41c681c31f5e3f3a5b0cfaf10b12ba60d8802494e31bf478c8f0893e714cc255859c8ee72ba45e48bbf16c21dcc4f98a71067e41623b9cbc9177e1dcc57449f393e62f1a5ddc85b10b23ff24f9cbc50afa150c5e485931fee1bf47fe8fef10b20cdc42d8bbb101227cc7858bc11786056c8244fc58afa3fca71ec0ed03d92ef63e087c710b6204c3b58811204e07325b0cbbf15d23f145e4838520ce29c419f904b1c7a2ef41c88fbd16c1419e5df8ae91792419c3b9cb611e2a1dcc40988631ff61bf45e350678a862efc5748fc5179205dc0d1813b178e)) (q (ReplayFast.packedGroup 6 0xfea428c8510e2d386e70d8a83183a14d457e8fc9210d408e30d86f89c370d1c8168a83027601f460a806f2046306c60e8535046214ec60f857b0b3a20348718afd1eca05042c58c050da613cc1d68f6307a60fec2008e1b0baa0f741018781100e1882811cc1d222215dc54185352045444e212848ca2232a0c0a18afca21f107c242510d8aa21212885c5dd1e0544262ce8f3b09b9441e0bd8138a20b1bbc822510386f60782880c731100543e62c4901ca1e3026c06b50ef808e17ec111508f883e120a816c1272059421e2be8f9ea05b307457e9087150614d47cf880d20b640b48478184a05b2a0c57e902d210e3e7c40690e30a6a14ec1a3813b02823d94602855b0da613cc1d6807d182a0fec1ec83db1832046c24750978a461be2847c16d1505421e2c48c1ea0bf1094247504f8db21be27b2c53b027605047b29044a05b307457e8a831836050c2c1853120473e7c7e4c80d20b62f0a7cbc44d0ae50d1e57e80930a760d1c5038f971f92125c60e84ab2146128c60a83bf183218d47edc3e708353e5e0f6834795fa307c2c4877315063e5c3b98a83177e305457e8c1f0b12024c29d8c1d1f92127c2528c19182e162c2128fdb08da0d1c27780a70eb204ec8774fdb95fa024c60e8bbf182a3f2424f8c19094a305c21283cb010e3f660278055091d3f3609d90489f932bf460e87731506307c2c48f6c9f2f125c60e8f6d86821f621a3c53b207e0d1c2774f658da6301279ec037007613ba79ac0550a513cc61e4903e868f04ec369834703052efe25f8bbe9e1f04ec2794bc987d2174a5dfcafd183e16245418635183a30847e286fd1012202c8018fe5177e19f4351865d0e312efe36d871e977b1b247e449f38a7a425a40fc1f3103d216e2c18fcc909f15ec7ed48498b122efa423c58f20bd21162c7904e8b2b165481648438b06408a41dc58f177911d60fc84749073166479e4837898a3cd241ac58f1e6120ce2bb8fd890630cdc787482b8b2e2f22413c58f13e508162f48204903b17847cb481383e63d923e5c1f31ed9073e2ca81ce8b47163c2d142d583ea0b52113c1f1044d098e0f9826284bf07cc12f426583e60992130c1f304c10ee61d183b887770e8c1dd43b787460eda1dec3a30779080e0f78202841307bc10444858b22121226ec4c509b9136626284d889bf131426f45a18b1e1682390c5930e41072e2ca81ca83a316540e847238b261c8a38fc5930e3d1c9e2c987268913164424444838b22120a243c591090d081e0f78206840307bc10047a98f961ea23ffc8130ffd1d36409874c8ecf204c3b340079086001a3a8c8430ea1200642488008f9f21243e7477990921de240cc84910551f8e41b87e28d4f2114353472b908a1caa3fdc84f0ff51f8642787e0900b216c40247fd90b61ff23dac85b0f691efe3df8834900f1efc41347d78f7e1f5a3a2c8070e891d4e41987528b6b211c2da4729908e1ca240bc84710611d0642387408d4f20ec353480590721a9a2dac8170b69200e40e85b4900320642da4555900a15523ffc8030aa91ff63ff85548ff720042aa450b8ffa142a395c7fb0a15001e3958006a0731c240d790869fc305c40e6c59503993e7e29a859d8b1e1672276c5390b1613b27cdc17703b51c962c987249e1b16547864f2189663c827c2c1fd2071185630a8f849eef00c47bb4f5583e63e6a7a7c1fd1ea920be183882e9e53165c794422383ee088a110c1f704410f3e1d383ce87ab0e9c1ea46b3899e1aca09cc4d10271087e0fb821e843707dc10d422f83f208ba27ac4cb09e913be26584ee89e7132c279442f875610ba1e8c3a707a10f4e1d383d2891f165c24743f187520fc213ac1fb04e912462cb8490891b165c24644938b2e124a24ac59709290b960fe82e485cf07f417342e383fa0b8a16fc1fd05bd0b860fe82e083bf16640ef41d98b3207620edc59903b507762cc81dc9e2f07ec7cf4f0983f63d3a6b5c5991e2d216629f86350df107862cc81e0909b0fa429447f9883e11023ecc16d0b3714d42c7818920ba166a2cfc42508e113c639a8814865b125c25c84b321e2305a10ec0930a76132c2cf84f10ee6024c2cf853b09960cb410e86e3067238ec76f81951c0a13cc7a98556865b307c0bb9100843b0ba42cf832d012614ec265890d0ee60ce46b7852900be3a4431a853b0df23b643678237043a39ca3b5c59707ce14a23a7c6fd0e2e18d435a86f88b3f307c88080930a76132c0ce90f8865b3074049853b099630540c8832d09e33014369815b09e63d4c18d432d983a30542998c1f0b12163c2cf88150f961d3c405884f109a202442d88590f6a0644485890f0ee60ce471d8d6f065a149c36c86e30dca308476f8ed90dfa43245e38ff70d7e1ae430e8719181a2dd41bd881f036a078c75281e1140e0a848478e90865b305460f8773067214cc2c4858f0b3e202442d8859065a05dc5ba8bc718410cb660a81911ad635bc71d8533183e16242c7859f1012216c3fc876b012614ec26584f10a522dd41ec805f034e05c47848e91065a142a2abc2fb05fa39ca278c5330b1e167c40688450fb2202c427884d0b32078c2948a0707b212ac1ff8c210c361bf47f041918a66163c049853b0996307c2c49103032e064437386ef0b3e13c482484f3101a155c60b83ad108a14a425287d907b2) (ReplayFast.packedGroup 6 0x12528bdc6fd1ef145e611282baa2ef3cbc7e24f6d89523db28bac2ed06bd061e19d8186a2e73c2c8b8d0a7101145be2578490a2db0eac2b9516ba07a3c2a8b4c5770b39405680a8f0aa2bf1b0480e506990be41a2892c1af071a1c2480951178bea426601f8222a0b3084c12d50398be2307e32485d2983b200c3ea83b8982b3d641dc47d981ba1f642434c0d84e20dd25e1c0dd03952dd67ab83b88faf1f5c3c04afd834e0732503c3f10a511fce0b89038889313643f98448922306cc07981d8921b1d7c3c3cf450fce190684c81ca865b05c40e5421d885211ca049c641065a024c29e8c1d121a244460f857b043a2f0c60a853315fa416403c807300ce281c25590f31012202c8018fbf1fca1e1c0d1813b02a643f40128c0d1c9606e484e878d0d421c5c5ba86b522bd41661a9832c984340f48794c19812e033a320c641183d1e1e3c38c20982f0eb405790590885190660e857b1786305429990f310163f9440490030fce087419680930a7a132c486891106a618dc61086fd0f0e3f0c37c91250a3e1b8488b837b16ea432c0f18c0d140e06d425581e101b603f460c83db090a190420f8c170b1640fc2b983c91e7d1e1e19681770f0d2f0e5e1821ca2cf0f9c24651159f7e3f9488a51278a9e1112888d03d0b4143fe20f87fca1db1b7c359502d8a4e068a813c56f08e13d9602085f707a906461ed908e812730740c88093183d306e2bb852d094a0ebc81640938276306c2bb852d0126301688884dc81270cb42a18c1b0d6a1b04602835115fa024c31b8f0b0df2202c2938fbf1e72306c2bb813b0a5a137435a832d121a24443608afd180a024c87e815102ae18dc60686f9224a445c1bd8b75036a243e0f0876181e603e4012419183221d8460e490b895e109488d47619836307c19685430ec22dd40bb81a315fa0d4c0494787978e2dd2320c32d02ee10742b79127090906460c88c1e89b716d43c343f58c821ff20c8cc1d1eca30548b38a070956306c7858815069220348718809200614b4196890d1222064410e82310c6e2bf40f4817700ce01cc61083f522d2136c60b90ff10710fd62cc84ab1e16203487188092006163c37e90270dfa0ecc1da832d02ee150c2558f0b102a0d244049003101615dc29684c50b1e243c486890b12220fd426d883901b6043405490ed0d6a1be436c906d0e3e05cc0b785ff0e523d9a8b4c3fb07b214141ed8c19095e10942468c210cfa452a10ec21d065906460c8832ca2cf306c19681e316ea1d8460f515d8d1e20aa10ec21d15f906461a9819115f945660d281e0a2af1b6c70d512f8c66174a891c5fb1e99445e891838f1841428e3f5880ea133141c24250878936423a7b2cafd01262f0e03f832c95070e240d78fe0902f1b7c17047d98aa2072a366d05d210d0cb61968c1e868f208440b8682865b2a0c57e8c1d0a6a459c843880d20b60cb45e18a830d9a281c57e8c1d0afa1f648ab8c1b0a760d1c31b9087102a0d24897911702823d9460b90a3180a156c05784c10da6043437c869901b6148c24a432d95062bf43668a07183a459c843880b0fc23efc2be832d22b24262196d157183614ec57e8c1d0afa44bc3668a07150604ec88b8141182e428c60280af0da60cb41d684f2a2b32a0c57e8c1d210e202c8ab8c1b09da1ad47f28fbf15fa30742be8a83222e44528abcafd1506050c60e857d0a6a307c8b3908710163efc79c90fd22ae13746068c0522b206d48ae8b74a2b345748ac8b74a2cf125c3668a07095612a42518c15182e30641f39165884a458e347848ca2c3025c06951598b0244bc1a386b50c6e0d3c60e859d1012400c8ac915f983a449437c837b0a4e076a894c4b3225145763b08c1ca2b7438c1fd51598a2a136c0ed51578b02051436084dca2ab04ec277515381b607823b2c4450fc61d928a8c04f0105453e041914d802a057a3b8c7eb0ee1429635a90a4a2971bf438f51499ad600928a3c03b006a11ba8a2c03d019d450e21385d2a283153c38f513f8aa61c8289ec26f06e9429e7a2900320d341a4853513b8ba644e62158687091944de7f290f8a26b06d40f05133806e020a898c01b02bd3fee1c78bbf1ff544be36681eca25b0eb4237512b8d6a4392893c0db224d44a61f3848ea24f136c0f051258df2448e36c8ff718414486214846c8fb32a0c19a87d8a23f0f6c242511d8c42200441143d180760f4226dc39109b6308278ec4270ae52efe4318fc103a12ba607884908d9b2ba41a38c1d0d9a305c252807d18291b3660e8ae9092e2a0c5df8c15093e306457e8c1f0afa109429a890d12223c74879813b028605044048c1b180a3d1488e848f092214441f586870d9a412288ec0db01de2dd40b581a70395446e34784909e773cec26c51198afa43cc0d388091e8a072a78ec57b0a6a446406d80ef16ea05ac0d381851e3a072a88cc4910cfa308437e90f310122034801905b0e3e14240c25005a00a43ca88bc1431836162c7b251119e72202c87947f38fc61fca816d0bb1e72202c2ce4fc982f6009270dc6fd0e412ba65418c1d0a6a386c8168347121a24447e49111101a416c031806f023a06140b4816b16ea403c57481d8a22b427438b51118a6a168a7e4cc1d02762a0c29a8e1b15fa421c0a18141101a306c60290e30a761b4c27983ad097e12dc60a8c1907b6))) (q (q (ReplayFast.packedGroup 6 0x14862908d4d116a355492e4d63823649126aac2310b320e4c6b18d710472355292ecd611ade09146c34d498b8a08b40124d458c1e08ba290c5990a42497268ec053009e0ada290cd1d0ac61594133837705ae07f445a82310a4216642878d45060a068c0f492790236352409085c5053608bc6aec691056d35162b1856504ce0ddc16c81fd116a08c46a282971a6617ac307822f003234be33785d29a3b15942b1826706ee22d418083510b32079c68e8d1704821bcc6974d4d8aca158c1bd8f2311f135262b28561024249c247cc59911f234ee9369267173d34d67c982089a6734cc6ae8d35046a3522699cd3b1a6608fc6a64d3b847208cc69d4d559aaa49ce307926b80a608ba931c64304c5494631f866a8d0b11f43424d518b32079a682c1270d451fce36d87f2916b494405388b51a0a0a546a8826711f1354645a9251014e09dc17482951af20a9c1528d8f1a7e34346a88d731f1f3e3c92d5259a4c63582682d259116a4944053827705d2166414a82691a0a491491fc07903cd481e0fe8229240e173c0124d058b2e166468b8d1d1ae61de43cd82c5020248fc6825259916a4944053829504ce49ca8cbc22b04b5329e2998ca691f30e142cc837d07062e4246bc5650ac616648cb8392916b4964105821503ee494405385650ac649ec1bb82d71a5215942b0859903ce07a493c81810202046c03d80a5004a49ac47f88b511ae23e493ec57d0a6647a293dc26724b149e62cc81e700c207a293bc0190ba549d637e9012a4e72f6c5f48bed0b322d9c8678aeea4e3046c83982690149496610592590b320e4c6bc52598b3249642cc927116ce0e345f652718b320dfc1c08b72a4df16641c9526d871e0e2c5c5526b940a29fc4849072a4d306740f3526787123202682c5990202040c0f48d04a4cb02541314d519aa20a7c6bc41eb833a07aa931c3951add474e3228262840717742ff91d3040549862ff8622a4bf0404068525d83ce34a292dc04d24a949665ed8b65070e2f8a92bc04d044d49563028226a46f025491b5253809a18041135251a49a3402927c5a10b46151427c8484a2d314b48b4524d9a52492e0909244a49342842d052478db614b47fb52458b3207a2921c6232483201c3c5523f809e03fa3c7c0950f1e0b126b9c02b040135166a28d731aba090469d4d6585ee3a1a6a2cd451aca090c69a4d45847e09146a24f598a7e150c04340b9805a0ee47ac80b89ea3178c91d8f510cd548f60489236a47700ac7815239881a3d8a91bc64505921e3e3c78262a46b013491a4f7185923dc405d52358c023da61648f69044d16962d285ad0cd548ce0488262a4630f6c24f8484a45f1aac17151ef806a04548f7522d80a20634905468b8d160fac246522b8b1610942578673079211aa914c4130bda00ec1ea44498a5e1122913c533093e16728f3c53323cd489629985a2a4472a8c2768aa4a443218443187eb207a120c27c859ca43f15f480490f2a43b36ec735828b1d85486e31986f8a4331be490bc03b0bda485620983d2a4270a3401f80d6a4230b9c18c520f801a0342906ce811b920a14760520b806e021a904c31b240f04cc17352058016006c0b05203801200540b05201846e08ec73551ff807247f62fa821ea21314b488451fb86922052089c0af022539fe73f8dc7050a3afa42dc1ad10b547e60338024a11305b429a9088a3ef006c0b251f5813a077c06741c7807a05920dfc1bf0a92071a8f9c5790b3947c602091ef812e0342833c80b0fc23efc2be9066a3db026c06851eb8086011c27751e9a2e243ca8f3c57b0b39479681f9045008a057a8f1c55d0abe0dd28f0c267052d477e1158618a3bb14940be848f23b710b40124fab89261244292856f03c1194e29c8faa83bf00f402084ee83bb47240ef81dd02fa194a8ecc06f00c60092366c6cd2095475e29a90f2a3ab16ec17051d38c4647464038780a02b05c40d3838f202a07328e7c56d08d547360da81dca3971b6c7fb51c9836205ec0ed51c78d8220ca602c5771809471636d832ea20f06c488351c384ce0a6a8e0c2d1153d46fe0b6918ea11305042be9088a37b06c42b95089a112420a8ddc03501a146e624d91b7883e121a8dac26706dd3f260be8fc8a057050c29881a7205546ce86487b710ba432a8d8c0ed03bd41be2c8906e9fa7160c0b68fd2a35f069c87551ad815e161c0e2457f8e061c62224c57f075e11228d5c7ff10a93f767ee84dca34f199c38c427fa34e46ac13f8ea0a35709e41428db684ff09fc6dd51a79cd6469c73351a984f20a1c756428185023b0a8d3c27b1b614696097817ea347010c8d0c5f9044540ae0b5902b21d5467e2a390f28c1b18343058528956714b4298852f1565466e8cd8e52a33b1b6c3fbc7f70b39466e71b82f31c3146661338294a32f099c1bb519584da174a3d8c7b110c94186830885e8f1f1e3c3cd5193835a16240e2478d8afa1e328c8c38302e221141cc4bc586762f128c7c141108d4636399866a9e9719ac7a58262a31706b40e241878282061a818d05b20953f7e81881848fef435c40447a98ece1ef20b3cfbf1fbd058e0b3800d02c50bfe26e87f70f520bfa41ac4a9015e20d28c4c143108d3c9e07e8f26a30f14fc31a841aa30b05b442351839f7e43f28c0ca71185d45fe01f80cea2fb027c012449581fa) (ReplayFast.packedGroup 6 0x48ac98e4f198ba63cfc78c4641883e0374320538987ce203a8adc49f22b6489a9c3c225270b19f415b513d9efe44f401244dd828613729c1c1430f194e0604e80d6a6ff1cac406537d8a961caa27ad04509ea14e47b1537b87c644029bcc5f31e99390634c8e40a6cf3fc49b38398a6ef04cc0218164a4270114909537590760e6a9b9c2a90d454dc609d9032a6df30843e3536d8f860e7a95bc151256d4dae13382b2a6d3150479e5077a0ee41129b3c7c31f7e42729b2d04d1e154d8e15e8a7ea2bb07f40fd836e901f03c48ae47db8fb6203a9b0c67705394d7e1ed849907f54d7615c935b80b208ba9acc7ed0eea072a9abc20b23c14d562c4866726864d4e83e8718a0bf12c482f5351818e0a529a7c6b509e541961c49064a69b45dc8c953158cba4c5491341458b0205129a5c4bb077e11b2832c57b20c94b2e9658808a693013c0125347873642e685c81c4906f02bc1d78836a61f321c9878c8aa56f06dc95b53458b6a20f29a1c587016a07129a0c2cf06bd4cfe25e846e8dab1b541e484f4a67b09ec7b8533b897a04a299cc7ff0f794c5698a880aa66f0b542d48208a66b0b041cd5333815a0712217c09d085d40a681481cc832312640c853318a2e15ca997c72d24a9422e381908b0e2d456e8ad880ca65b174c336932b884e09c432d53298af643ca993c4370e314c9633380b1224e4c7a991d07d0389243606e841f121a07123b2c0af0eca46b2990c26723c5443e24d910ea62f107c98b52db851a4b6a98fc585234d42fe14b82950cba42fa32cc659085d3cae24e8f2aa63b3cfc2b9531b9e8a3c3298cc25d06c13fce7b1829c888f3fcc2235317893a121298acfe50e294c4e32e8714a62317cc2f5841aa61f0ebc64c465f8cbe4402794c3e71e513f7634786a28c7318e43514145828a3f72986c6fd0e063202985c6b5066a0c52984c17120a94c1e3988788a60b0fbc30c44b5896a3d0a981c03f25ad4c067398ec905e2381297fcfa9045d448e0239122a5fb0c2c97dc04304414be609d820b063548269048312a5ef3e148cd52f582660b92979c64f04e94bc60fb81fb05294bbe1058294a5db082c14e52eb8bea0882974c6a90e1d4b9e06e8484a5cb013c04052e38e061bf45f14bc382d62f0a970c7030dfa327a96fc49b23e54b762fa8222a5b7026c06952d98cba0a6a96bc5f9044141a63b7906895d312dc3478ae89f03165c1f38f80a5ab099c15a52d38d1e124a968c09f05753ca6794849301f703ec01252cf9e5a4072966c5511e0d4b2e3da8360a593085414e52c78cce02c422252ad89664ab2962c0f105754b0e02980849e7712941d78f3b0b394b060fb8310a57f0e141be8b90a117422c1cd52bd85820e7a95dc38720aa154c7f851278a8e449a95cc3a9099a14a259cd2b909362ce2063c0c1018e009295cc499094a2d3a95bc2d7205b05d409c45138a2640b295acebd1d8a4ace26b8e00a563013c01a8084a55f231c4648024a55b1a3c8b352ab86360c4435582e69e5303dc79451cd87224732101c24104053d461458f50a46b08ec91a52818afa47a20c3c16d030d3fee0b88ffaa4671b044274d4983f23522884c27b246535962bb9108900b0bec6b2428184f20a02264c4c910091a9e26486a69fa3069c7e852138bee4a02102c09b242507be0f78204903b00b440e51a3861e468a954c2cf06c6097414d50138dfa0e1c809529986be1ef43db8fc110ba4a628edc49309220fb48ed4f8189963e02953c055080a0fc287ad0f50aa63de2952c1b503b14a8e0f18177201e41ca950c41f24614a7e77483951dad4a7625e846c9fbb1b047ee529b831a14a294cc1af252f0e3494ac721132714240e6436786ce15ca224c4a7089126264c9849b094a26224c9c993093e261a949c7e3101d4a4625f8080a30f0e9c1d49186a14315dc8509168a51f14ec277528d8296160c7da4ecf9bee0bcc6fa4e859d9e3b741758e8481d303a4216848ea51712cc7ed528984ce0a5c183836ea50313ac1ea512f84ce085c14a48438c5a44ba38ec53110851c5638a85470e390cb64048f45065945c68b89224a4e345c42d052678a8e154c832524d8be20c6a6a6cd612502356a290cd050a42024c6a6924d1a010f5e02085f307ad492e34686890ba535366a692671a5135366a6852124de17e42f792709a0b34a49258d04a50f196c2e94f69809a3da23aec75d05a94a160298080a507048c067528184f234fa93fcd8b1ac20a1c69f51fd807e47f293dc5ef007e087a6b1c12103d134166828d289a1b3e4c6b94d059a0a358c6865279854a0dda93bc64504c135e635282d49a03340493b8d3e9a0b34146a6cd4d1a5123e647c8d78a4ef0a146b052678b3248fc0f452598dd60c5a682cd2924ce036c92c8d050bea49142908599007248fc10f52679a5235bc68092450a42166469f8d61050a08fc91f87729a0b340493385211a0a49b62f7825724dd3416922859924e20c1c1c9926d1a0949c628f850f0df149be01c821ea4cf49142909267024e49c4937836524ee0ab4939c6a304a3094493952779a660adc3b9869504b549c62cc8311032a079a936c5630aca0a9c1bb52679a7e0a2c6c55259a4b235e291ec27b2479497613582691a9249dc1174d7184d200926aac613045d354620b80848a4334a42908d4d86a2354245ac19703cd)) (q (ReplayFast.packedGroup 6 0x47329a5c74d0f8d1dae29f876aa28305d480c40c9819215bc2af8653269601ec8a080c300ca0552064c56f0abe12ec1e180c908d94bee2fc92faa82f18143229416a483089c9208620a8bf162c1df846aa8bb18dc37c545b82ea054489f545984fe0a5404954578ec20a948e440d99e12193c06c8274a8ab40247e254538a6a3f14406905b030d3f1e7e381c4a8a307f40fd837885cb133c172544f82ee0762a26c1791e6910be2178572880f101c02a83f0a35307e40fd82b68c170e1c0d386fd1fe2142482a440f8c1618342078e678a760f52140ce6723520a047504e679cd63a0c13e8e66a89706cc0ec4e05801a0b9a2abc5571c095126a2482ef05f239c2a24ce7305e63b2276fc8050aaf155c76f5447866e3ef2a22c06100f6064c50350af8b0642ba876c5d31e7e1b2c16c90eca11f093c6a245058fce400c84785050e3d289629a8ff69397272c51252998dae1be2610c709035e0e3494c43718e060dc251fc33f206d28f69b7839a947713ec61049ff87020e624e5ca3d147e28ec2bd89ff139614d487994439012400c7ff4a2d8d6a43ea4ffca3d147e1bf451d86db1fde0e147fb833d0a6627fc03f8a2ca88343e409d82cf0d6a0c5aa1fc6fd286950f678e85d2a8771b6c1c29366a8731c24a1a54378af614d49b79414a27f0d4480c48458f82211441d900309f644faa1ac33f1fdd43368669297101150ce28d84d10ace0784235847100821d82a18c535030d50be1c881e0a85b3f949df542b8ce6174a8adc53307b6456aa14c0c5019a0092a13c49b23e643fc4044e3d83b638f40f04c1d8746307280fd01f1c8d1d762d385b10eba0822943c4cd099e159c2b49286a84b37ec72982fb1c75499632192649c3f102c1e7472f89ae1cbc7c34d2d85e20bd470f4d2b9a5a34ac29454239c8e0d6471353378f221dec3d19336a84319dc237541f80be08bc02e85289f1f3e3c103541d9952128465d541b851e49b2768ce191c5a08cc7114e879da237fc74382f51ce13b467688e0305e6383a768c2fd05e23b426d4c1051b51053e096814ea8331e2c3cb9417844e00141315415867e3f3a81ac33f2069504e0348024a82306c40ec46418fce3d140d38640a81f04b40a6540d803e0044069430986123c120ddc1310375502e2bb85790afa2d12196c57d034e0cb42d054098d82216aa03c1a7203538ae2c3858919c9043e8fd810e9c3b38ac70e54059e5e43f29bdc3e126f5500e01c94018bde08829ffc4d1099605929fec6ab05c14fee0bb900f03b206c483952fb861e4bea9fcc19d01014f2625193e085170a2c9e452d1a5a209d27d7c53d1f5d4fde32b8274a7eb3b4474382eb1dbd48ee18f8ecca1af1bf41c381a720520e6c28490d6890f1f9c8018486a43b0c3496b4e79848248ea734ce691cf208ec7304e1d9c26385c1228e1c85170a2c90e82851b950a2e14582871b754f2674193c9243938ae7158241047e390a715ce33048638aa9f9cfa9140d4fc636d83309fb712b47ed53db8af212a42d050ff8b2215e487f51418262057a27fc4cb099e1b5a23fc4ff08fe1fea243c489090e14148a053598a4a0762258c68f09611f6625187d910124f6c9ac53ef8b920b929f6c3851f723ffa9f5c38302e2069c81450c386a2039686180e4a7d313ec7eb53e78afa43ca9f2c1430b2907461c381d0a19b06bc38490cd0b4507468018f4503a11f663f38f450fb14f8e1618110a6b316842d1854526b14f862bd85a0a7bf0e1c886c4a30ee344344048770a34b015c8d24f318d9e14ec79852bf87064afa9ccc52d27314ac608a92b0a4bb07e492e51f5899647d2809c57b2025481e0999206a3bb05ec8ee4bc582da2f129eec57b104d4f5e213865aa59f15ec9679328a7730c1c35586d6a5cf15ec9cd5297835e400c7a28709252d49e60b893b88ee3037425193d70b4615242a284f9039e1dc49734373a4f20dca9acc4fd26b14f6e2a485a0a6b303749ac84868a070cdc1cc41d1839e07442a98502a7b312ac91253d789461684886880899a314cc2968cd0a5770cdc95d53d58c560fa420d53d38a9a41b286bd0d70f814f462fc86d6908b0e1c3e087c7108a400c81e919f0a054f3e19a86f8a79b1bf49e5c3371fdd4f261448db0a78f20242d053c58be21b5a9e1c70b0e1a210c79f86e10df14f061d583a708e54efe37e8718a77b1ad47db534589a2133c17146c5a68a1b128c8c535067e46429ddc42923af09bc05250eb8eae416c7a2880d23ae152487552678a6a05ac1c786db23d2499c2a48f1aa7731b6c78d474f8a7e1d3a9dbc53b209144468888862a09f1ad482753b5868206229d9c6b70d7a200a889c70d0d0e444a886c7e71e8a03740e881cf0a0e4432998c5352651444e2cb8425095e4cc488953b19a8a0aea96dc03f25b54ebe21480a4a2db13348b653ad8af61c629d5cac3093e2ada9d4ca1f274f128c65253a58956127c51153a38af63eda960c1fd258112c607884b127431094248539f8e064e762bd932927373cb438c53998aee13629cbc4d1099e0b9a9cac2bd14154e4e16082c30ee548ae25c86a2a2cb12bc8b2516f884a45ba345c4cb0b2e1094257868b24554e461e584eea71f109495640fb81ee03ea9c6c62307721f3c41147d981ba1f642838488a71710942569166a63b165c3458f1899a7334c3298ceca457) (q (ReplayFast.packedGroup 6 0x25944554f0f913e125c8c349a5893643fc40493e08a57259445183a7134a15ec86888af0702223c7f586b52196472c42e852b0a5a3efc4528f0f206543462bd870306ae173c011854305ce4344404880b102a400c7df8fe50f921c6438b90cb0d6a439c4d8915f12720d4446a837d0af6464c8198fcf07360a2409d833d12360c5c1058908a1cf0e9c279937111a943462bd8703074e3c2c873875f0ed21ed480188570e2e0df486586b513623ca4868900d1271439e2a190d10af6489c2cc817725721b6438183a720664f2409d91090702439a884c88d00f62642873c1771fce3fc435a833509e6068c0f189caa1a315ec1d388d511923f9c35a8f29279a22e24d2c9bd2196218c81e89a51faf15f446849a58b42268e451849f092e461c4c749a1897e461a4b2c965287226f24b2d43f286e26e2462c6d302bd05162988144914723144518965134214d44d288e51345267e15e8eb2924b050c81a47d18a761f42462c8c5134123961c291ca918b150c4b288c50afa4344472859902ee4ae44d286d9070a24944cf852d2396268a492c965070a0e9c4d18fd7279a1ad47948924a1a3259446283a7034e511c1c189252036267c84fc6d31e5141ee09d90538a7a13ba80bc599036a45b27dcc0ad1b553ca629e94c29d73095ca014dcda1a21d7a697c53321cd30d60e2810d034a454a618c6751a5d30b62f885d298531efc3cb4c258bf24ee2611c2532439305e32191089823116c0684c0982b641ea5bcc80b1f7e464a583d32909f6386a542d0b1213d28268ea82208cd30e2c36d8669219527fe8b58862922f3ee48654915870a140a485c0fd121508d611a8eb88d8b137485d85e50d891ec62b7846a8cd31ec43344113960e024c6188c3502262a1419f90528fa31b4c279466982da0b4480b4113812627fc504811318623c2c40a87c9186a0e14a4787731012400c7fe854f219630443f3866916f205dc1c8913501b603f4614923100fe308a334cb07022630c47948f0a877752cc9ed4113986227fc5048c2d160e305c6118917122a044c09d815902a6051c61283bf0b160eec4058fbf037e029c25c912128250eee61889ff141215f460b8c230a7a168425194ac828f02bc9ed8f2f037d044e61680930226051c6044113986227fc5048b07182e308c0ad865300fe30949c984a927b647ec0894147986227fc5048b07185a305c6118653184a035425480af27b6371c6d1880b09661a7c34c86a1028e1f846148dcb1b9a3724795863f0bae19a43e883ba982f27fc5048c3127b253043b98353160e45d45bc8177186227fc50488150f9212aca5881952976302461889ff141215f440587e11f7e14f4a3886d3184a305c27954bb812652ec28154b18a7a068c0ad94b11811530e0ad84f2a98327fc50488150f92024ca4794bb870a30d28bacb071e5320247a28f15012527fe0498b07186a30c42be94c1102a1f244058fbf10121ed4a5d8c091e5230440d6903307021c248ba89fe9e533ca461854c1986243cc299807b184552ee48b891515fa2de46188f29297552b631a94aca97f056ca384f299e522de4a5ec17703c63c4a794c543160e15f448b8915034e0e0c61a90a71e2a406c8f494470db620243ba8c2d0a6630242d0886502b61b4c61192b728e2125c39284f3184a19f41e3849b1e5230a2a5dcc110fe630d2a5cc17701da0762a5bc0fd239946ae8d58718a96b14dc0c253f3a3d6468289dc1f903ee096a3f7c587015e069c3f78f0c9fa7148c36f913a9f6321049f9478d867e3f4a0e6c1a70f1a3ec40e651bd89a246f2a59cf2f23590c263558308a05f40bc0c24f118f563c42844c33b2111453e01b914ea963408404954af867e05b474bd0e9205e412a745ce9704823a2aa56d28b1851432629a816d27691a2e2c5868a8f7b43240d687bd0ece42ba9f2c58327c952ae7df90e8a9530e5c8039168a0bb417481a4f47809a3d1c06f87450f113e560208f94a94f068497f54a586ae0b9aa51c53d207d490e30092431e8d52862dd8f04a93f389c13e8e2c9f0f00c47c3549d80a2064c04052418c0201349204d79825a35e2a4dc601248152667168dab04f6389aa4bc5c90cf5525613b80d4a9270fcc0415491904a1e42a47c2c3215952361cc87c520b640d2a45c7611071522637d8fc2a90f1b4ca42c34f28b9463e1a2918ea6eb069c2be9374a2733d4c2794f818c6a0f9c9458f8122720f1481d52498afa06b405692488faf1f5c0f7548383da07a40bb9134a0570e0c19f902aa9033f242945029835e40a2a3fc3db09421222963c41f258d469e2c491a6821f15f405682c1021d42ee0a190baa8fb0e1c855547b859e51e61058316a8ef4d0c2a9931ea8eb06d42b95199827651c2428c20b233113762c184dc8fe31fc42a98850a8e70efc20d54718da64eda861c0db218551be279813b037d435e250911e9e57161c0578f2aa0fb05a486150138ae207627e8c15520893ece0d390128a1341f487d41cf8b120e1c0d390d70c163f44284810305f63ecc0e7546d8ebe3efc801880b0e4213ec879546b82ee078c952546982ee430e1c8913495fb150c8614509834e0e1c0e2875f1e8a400c57e85091c35519e9918fb6a8cb1b4c7d7410f821e1682045c0db0206022c0f0490d834e02bc24e890ca8c71ad49d14f7380a201547b9546181da) (ReplayFast.packedGroup 6 0x1bf4282867d07c2236496387e310a64c7a282c579083e4884282871f101213ec2ce43e184ce0ae41bd915710c640f49e443a181160f841d0897c89b30e44220d48323990e8604583b509b20f8445184a3074226f44348999083e15e42d088091016205480187e10f921b6c1c28ffd0e4a523c38287070d0224041c886370882395c77e84c100fe07b2220d11d0bb6175c220450b8bb6447226cc52b12aa0f86451852b076a0f842bd84a30b8a00642d088091016400c3f084d912c626148ab841f258e1bf4282837b012619f413382b5045e092485f44d9914614ac1da83e10af6128c2d088090fce203482d880b0fc2400c28592c709b245d437fc53502da1a9e19f81888a8b15eca2185a089b3228c251817721864a848db867d07223ffc26c450b9ffe266a26cc5c50032246c4c8826700fe08bc15a43e18af62514473880b1f7e1f847f288bb074e02bc79591ad037e154c09d87170d6a135c7af8948876b2204451888d10fe126c2bc85a11012400c7ff88888117022c447887f076a21b429a8889074e4ca4406905b02da40d419f813b2306272c8258872876b22241d3888d10fe1b6c1c293cd1fee21dc296909f1395022e452888f011607a445183e101ba022c47888df070a0ed21f0c3e11146128c3b8838f1e190f8600c888f003e022c07f801111e20f8444a808506a6374c19283b487c30064447801f01fe340c451859111e21b6c44a88e107b614cc285906d0fd620249188545104d0ed644a88e111d614cc8e5408b90f2223c451905109463f5c2d088090fce400c04589bd12fa3ff42a78895131e0e4491880db2905022e2518fd70b42202c7f28177036a150c21883b510d623544c286a7136214b487a893901161ad41f080db285d0f861a889850946168440a834910163efc40487e7021e246c44a899124624f8c2a8890925f2070a045c52d0946168440a87c910163f9479c88090fce13646b287170e2a00c42a9854f0e021bfc2f090a1011648c424283e118391a9e1d3858b207e522480b43b589463f5c2d0880b1fca202480185990a8605dc95c86d9074e1bf4390837b2906036c44a83b51ffa25b42c59463207d0ed6251852d098a1bf47eb85a11012400c38f86810cfe1c843f3880d0b220e847fe886712b60f6c918906d08460cac0b7817322b60ecc1da873122024ecc35348a59146128c46088c5114a22ac8b48809200622bc37e8ffd1139230644a88a3118a14d42518fd70b3a203482d88090b220044011801f003205b449a92af118213141ed906d0db6235249ac16d0a6a24d40a1898d21be0cfc4b6493582da52d481a895a90f3223c2958895128621e445d48e7a792255244ac4b9230d21e643c89410afa239c413488f911e14ac4a0888f0a5622ec447852b126a225419f816d118a46244a44935911e14ac451807b128614cc24f8fd712821674473c80920062564448cfff12a9223e4518fd71122239c4b288d5071e1b6c46886fd0fee14cc44748e791223f5c45188e7126a26f2786c383130924d694090a724ce14cc4048f0f00f6263a473c8911146069c7eb90f7219a16844048f451e1a2612448c93511e2237c36d8385112201ec47085331fee23aa448c8b1112223140b6833f2312239a462c3a70022008c29d858b207e23148c1c58b251d24d649a9460911f230429a807b111d45de19f9188a2bf14d482e4935897a0e9c0f18fd70756228c49a8985117e22744be86fd2306202c7df8fe50e32197499f846b014e162c0df814312d924d61d381e31fae228c49a933f22be19748bb9183101620347df8fe520b646c49df8719115e1f4484e51b1915626b429a8924a3073f1478751779fae23444b288d527c21bf49cd493583c63f5c0539175126a2344a1f88d4a2eb22ac7879443115d24d67e2880b1f7e06fc09d814302821f4449a9471287e26b249ad43f12691f460a087d1127145b6299857923d142362be908ca2d704ec35a91089fab3f5438c515f874e0eac2c5929ca2a70df49a35111a2ee43a2884c58921fa1da442b901ca1ff078c8d849a58e062692873c4bd01965082868c4b90cee517a79dc52d1e751f461d3813b02861f444d850cd893e26844c84965893e2684460452b92ca14ac4c2496592ca14ac4ba889d0a6a0e2c8e5897ca0ab202496f5029a8924fd24b2c52b1146259443f898512ea128c7eb8fe3a222432a71ac2f71c692596451852b12c93f5e7eb88cd0b1226d27ebc57b1fad25964be897500f6256c299849f0af61c0c4c2838b233921d649191b313091cde3818589232643f438c8029012202ec39b92628a57259443a852b136a2a0c3ba88651ffe26e24b2c52b12ca0d5c2e7802306fa229c17389b90e123f8c0f188cd110a46cc4968351136a16247ff8fe71fde217443286b5067a3efc3e488ff21fa4cd409d947912253f8e4dc8177119a46cc4968351203204ec4da8fff230621724d1c6c11fcd21d6474852b914614ac868887511d6228c29590d110ea26f41bf88a30a56434443a89a3219921d643a81711fc521d643a90d311e121d62bd92272792238403d88749fc715ec381837f035e41547f190290eda3d143db8fe510120d7c1b08719203a3c2c2d086a505de190c13e85df093620fe363883f0cd543462958965114622440d790d10af63c3c98d88089e1f489c78785a0a1a3))))) (q (q (q (ReplayFast.packedGroup 6 0x174c943867126f2344c6bb8d7b005204b41d18731009224240124265849209ec3b9824524da3612025c27b01220994025831d0c8a474c3c887951ada1cf413d809104ba07cc05384cb061a091c6898d91005204b41ad8d7b22463d4c218829b017611640848d8086b71a941d185e50e62206c2fe8474863b081c1ac82d59aee0ab46c6404b84ca081c1ac835b06ba0d5c0258d0e837b19148e985ff01c71e5c3df8682809734e46a0802919f6089413d809109860ab41558d471a0e19148e981030f2a1e5c39e87450f7e3e0c0de83930392037c07180490096120484787ff1a861ebc2ff93f10d05099669e820706b20d741ab8d6d1a2604b46a7802904ba099433e8d270072094c0ce88e1056d09966bb81f704ba029c26784cd1b1a084410b829b0c9217ac2e98d850bfa08ec04883930562072468581031e8d08466c68d7704f602440f9809307260ac40e48d0b020601341cc80df0f821d0c80180070e462462103c27b0122081c1088d3d1ada0c3468985af1b21084613d809105d200ac108812d1a2508463ae933704c9081e13d809104ba07cc05382e90ad6159c26684d1040e1e4c3bb87a30f4a00a409685a905aa16cc2d8831f063a09943c880070092353c0fc8613055e08bc05282ad004a08446a047a5840e0c7c18e8d11055a34523c9cf5d04bd081e1038d8c8b5f22842d4c7a50f26097a103c27b0122474c3c88f5d0f32081c2d785a91a251e8e015823f040116a63d1877b04f602440f982e9005204b416a831f063a16a42d98209000e0124412823111ed20967be89011a0e34c41558d408b5f09ec04891d31eba1e641038d85048a0b1a103cd13012209ec8e98791104a1e8c3bd8335059e07cc1748029025a0b5418f833d0b5216cc2d78207000e0124310890d24b2350a486cd85120323dc1258d4e91ef35146a7469d9ab207dc936827711ee17ac480869d01223ddc3e68f5d23a6363234ec43b0d3a3602484c2ab0149240647b926d1ab202440fb85eb04ee17941d181f3099e13346898d8d060a19146b382630d4a1e4440d85fd186123de93682771ab223dc6b68d13060a359c12888ff863e353a47bcd8909ae024440e87cd11d73d7493148e98072094c9fc48e784a61be2471c4312245238608d92e484ab0954a0048db8bf21be2312c03b26f118262ee82370c4917ae30484cf099a17ac60f48d98a32143437c4789806a133426880972691038692d87890e8a0382460cec31b760a0c75048059ec64bec81f45578aae20146ff82f91c1d0d9e1b48366908b4b9c2d14501870e211223fc50108fd1d6e296875a90d3161443448bb8b124efa457c5791ed9229e29890ba914b0a1473c45e98af23cea1dec5e90779228e13e926491430bd46bc44dd8a62137244fc5e51f0d22562be8e2a912300e46114659852647f2051c0a30cb1223e2c58f3090a7032c9b043bd80660ef23f1c19d04b51d962c387650aa2153c9a991ac8ecb161c05784450eca1f8c2a988530e3122260d39332910305c40e64879806a306243bc03501364a0a439c0430616086a436c58b27211cbe2f2872e846b21b411a8e69047208f4737486d90da3a2c11f82431d1d21b67308e5f048a399211ac233046e08d2435c4a3249121a624e92c690cf0bc471a47f781da0aea3e8c2450c411f1633b84bd21ce48a435147758a5a3de20e0c583015605240e04771a07e0c3c277475b828630122e5c17721fd1716251810e8a570f6c9bf43a18b02268a045c08b1372022c4ba808b119a022c1d088e921b21dd44328fff13690e86045852b074217144a6888513723f5c4da83850dfa3ffc9e68fef10ba2194496833d1fca1f2447f93bf266a19749ab89128b37166c1cf45c5811625d21d0c08b12ea14ac04583a10b8a078c453943f13691716a30894c8b3740c43e243a19372022e451808b074217142e585790936166c3ad89851342264429994bd115e23547cf87d120b91d6e29589588b37228c04583a10b8a172c2bc852b0b361d6c4d08943244e202480188908eb714ac4a0459b81160e842e285cb11461b6c24d85790ee2166c0da946107221d6a3b8c77110ce14cc1ed849b0af216442ce87f7101220342a587e725421cac06d907c90cf52f44d0889e8b3705b419f859a8ee3126c0da946106f60e143adc579074e078c2d088bf113a202c40685351c7a3ce482d81870a2a149c491877112da521c36988f709e604ec3ad477182da14d40a184dd2096306c3ad86b5066a256c7cc88f68c83121c9e345cb8b9626844c445cb933614ac4a288a31342261c4b1853307b61644912880d297a22840b68fd70db60e149be919c8b8b0e8404588a31342171447188e10a664b7c404900311e2237c7ff88ea8b8b228c04583a1134216442e2895b12c626141ed853302e20e3c36d92df10123d14836854d1fc1171604583a1134226242e2899b132215e4299859d10123d1478a88d48b8b022c1d089a1131217144c3857924e117164d0898922e10f8630d90b4876b14cc0c887e720a90e86045852b1146007c00c83b5074203fc1f0867d1146128c3ec88e311d623c437e850487c30f8447589990af2243446843e187c223c44cd84a3221a4f844048641070622fa1f0c5c50dfa3fec2e585bd11c6236c1f0940d11b219ec33380b11b41171625180dd11c6236c475857911e2) (ReplayFast.packedGroup 6 0x10dc39b41cd839207322d7c66b0e661d520e6c5b1039a2bb457a857b224a2be20e6c1cd17be2fa41c4c3891e2a1db43db8371059e3f942c48fb502761e047de41cd834e29c45f181a70b1205c43818389150607343b6813b0f6e3f941af82cf0f2616bc80e8a770d6a1e561a883148f273eec3c0d30b203916c62d88bd5179615ec8928bd88b631e042d88aec8f03511c7f48bda8eff2bdc5b8944717d508762c5821c8ebb427438c47018afa4ccc99a810f034a1d721fac70107ea1c623aec0db22051d1640593da8e870e6c3e087c70e83400c81e8b06872f42e41cb473fa1ba4cca39ec34d06291c8e2be90db1e151a7604e8fa68d2f1464328903a8d07162488a4649860e4b5a31fc53b0a5118f62c5859e8c2306b42c4932321f117f6a118e368bd707e40fd82b48bcf00248a645e58cee032c23845e3801644c22d9c5b3205117669cd859c8b67065c74345b19fd22b422d7c1af20c916b600680848b5715f441345a98a6a0cfc1be921e868f175c31f83470c41169e87e87a906e1130e30883f088eb065c882440b8b121bec2ae8fbf1fca070c895871687a30cdc769435d8bea17c42ab430385863aca172c7b50f81095674c8ebb046608ec73d8eeb0072095216ac4d105c909962c08fe6847f264c70d42118722243a101c7090702037e1cc8ff114761f1a05dc703035a4ce41b0404b869e486a015c0df03e208fc05d804b1ab2133c268802b0456080c95582e70421080e133877281bf080c06f85170a321864015c1f1017608fc015804b1ab2193c0fd84cd099e174c2f8831b014e0d3c1818772840708fc37586f3063500ae0f8826501be00ac6c482d5040610fc6bd42d58996080c218843d05aa3602101cf510c7e3632015cd8903e202ec11f82e90056099410087810e66037c17485e3099636346c2863f06ba080c7a88d7b07e610c41e842d58bda387a132c23f1a7902ee11f80ba84bf0134983423f81be012c6ac85170a3208fc16a840b04be0992205c2d5047e07c406f804b1ab2145c28c825f08150b5611f81f101be012c6ac82d50ee60a3c205c4cb1b1236346c2863f0bfe175c310882310320d7433588e31af50b5613b91ff04cb0a246c4425fa3be099211fc0a70ab208fc2b382d508e607c426582571b12344c6bd843f17de135c3758d90847f012ca0d8d5883e3012c6ac823103e208fc14791fe847f08fc12f41f184be08cc69e825f047608e40f880df014e344c6b68d891b1a3614180830d0c7e181416a8d671b2235ec35285df09ae0e8c40187d51039097e12f8d4e86bb18fc21f866a86b71784335425f84be0c7430783599a7a09046c2431d846249aa181c4cf09a2099c90881fb099e13341358c2d0539097e118825f24d50b562b384cb0ab2448c7b0840b08e109960fd84cf099a193c2fa85d284bf16dc118804b1ab207ec26684d10072014c6b8821e81bf012c6ac82a901bd0846377831883ff08ec92940df842200ac06f81ff1a7a09dc174823304021de43cd8d0b0413040c16441ff809608246ac40df809635641048211005607fc06f823f846634f206fc2e91a7a342c0268103011e0a1410087770efe1d0439e809301be3ef47c142118096356415382110602012c6ac82a31ace35dc1948d4e842307fc6b642098546353a0ffc04b1ab20a8c0258d59054e353c1918d7681770a1469e404b809607f40ff823f0c26082419a80bb06360b5413d82e91a7a08446c440bb83fe082405d825f009508fe10480bb009607fc11f825f860e143419a85190d2e1be211fc0a704120cd413d825d06360a54375825b046a1dca108c7a31f26305a104c04b041235b41808d3c8413012c0ff827b04ba0ba42b5856904121e443bd8d7304664e5c1ba82ad1a9d0826025827b0122133c2688210805700ac0148d0e8177344c0ff827b012200a41048d811b120424321843d01761cfc34a87331b0a175c33542098d2207fa025c04b1acd07fe0258d6704120c1c180827b012209742658d9103fe361434e92291af5082669e820905d2012c12f823f0466353a11fc2e904f6024426784d11ae608fc3bb425f84f602446b48d4b1a6e474c1198d0c847f3d74108d4a504bd0826689804b04f6024417480291ace082418083031b1a34f46c891d30bce34d2104c04b1ace0ba4104821104f602446c68d6d1a7a474c7c987a284230c1c6c8420983f2097426784cd099608241088d850c1e092c2f7869d250e174c6bd91230ce23d4a108c6b50635082635a85190a1a408a0ffc5d91b1a35b48e9949103fd081e2ff85d90fa107fe2ff87d08097344c025802b04f602440f982e9025a07fc8e987910f2a1dec10082090462090411985ab0e6201246a78d451b0907fe11f804b040e0c741ac835d06ae00ac09681ff04ba029c6a78295042108fe02581ff040e0d64167827b01220ba426784cd066a08fc3d183170eee1e043bc8f5d100e1e6c8e9826503f2498c131863d0b4e16b41ad82ad1b3217c42e9860f0c42365a1adc1f91b2a364c30982d5899e133481c4265812209ec8e9831f1aae354c132810305623422132c27b0591012e69e820706b2099416a88ff0095099602588ff012209ec8e987950cfa081c1ac8265042e08541ad860f04ba029c6c2829b048a48f4084869f1b010d6e0fb809104ba07cc053856b0ace133c26684cb09a2)) (q (ReplayFast.packedGroup 6 0x30c21481b901ce475a0f8c74f174e07c25b4c0fd01160e445b4915d0ec12f46336942a96d319dc48ac0cd259107c62be84b503e2259c0da817720a252f41c894831396036c07e808b122a4adc5b485a121e6128c668899d00ea08425b4d2b7011652f44e58177036a20541a48b69135e33b410884a3022201cc1618bfc96d320543e48809200652f44e58fff070a523c99a8b68974319749ab4b6997f625ae5b48112922b03f4a5e89cb0afa2e8425185a1102a24544b587c918da0cdc1cf4ba198c233b49e68cea92d752f44e582c1058603f406d83910afa12d4404880b0fce3efc48a8c2f19da2ff41338677094625ac31c92d519ae447c2a881c5014e092414c496b81b619f4a3f807f19ad245640a87c91012400c7ff891518d5259e5d88bb3070a1bf47f791cb067a14cc5b6807f174107c62a1896912da259c4b58b99198633142cc81b502ee4144a5e83912906272c06d80f901fa32e425193e11012205424383490cfa2f4462492b70422055c0398111021a2f9c0f880ad25fe4b540494bd189464f8440484870d0219fc40a834910163f947df86fd0afa4e8c38c86b909b602b461a4b8397662e0c9e68bb091b717bc46d4ba7896a1d3c5e883831e2a1db47df81a70afa20ec5d38bef266a0e644e5833d00f22fec7d98bfc974f099c5d34c05834e511c6368a7118d52f460d38bd097df46040894bd1998a29c46614bcfa1ce3dbc4294ba78cee410414d4a739f7e3f940e28719014e4b6231cc4b90c712656338826b05351d3e4ca874f14e6326463d943f19352ae606591c294e714d45398b5716624ca440490031ffe2d62539ca73036a05b429a8fc5101a416c55c83911c7a2e9c3538cc49797030c85e4ba79f8a203482d880b1fca2024801857d1ffe43245f393bd16d7149c28a9484968b14d49da4ab99986201467b4a7382da14d45398b3115c20cfc1c190eb031129ce7e288091e8a400c5398ab9168a2eca5b4c67726ad2d167e288091e8a3c546624ab9a4ce3ffc5cc4a7397623c546614a5788b60a723a7ca57158e2a6c2be8a73036a0e4471e852715922aa41c286fd1ffe3fbc8e5885d066a14cc7f2874f156129ce52b8aa90afa29a478a8383034e4dd47de876d1e8a0cf47df880914f207149f393e10a660424558807d1395265e07e82b8932b265458a8b5716624f345ac4995932a3f14406905b1012400ca188c6b18923ffc6364995958e2a3455493cd1591201619f83850a6a0e644029434932702b40df49898a6a3ff419f816d1057217c82d8188900b151c9b744b5896a32c23ffc33706fa487c7e784fd09f63c443e047d782120e6a3b8cc3126ad12d66718ce119be0e1425a91cb0e8650fc4e5853305862ae4666807f17dd12d625a8ce28b7f1c0c17244b5a79a317425a8ba7132e2654a1f8afd157112d65a28cdf19c63ecc6704491896a124227ac0a306cd12d67b18770892347ac40292d709e90ef63eb83bc845f166417182df268a1ac4a3a401781de24044c78017045e12448ec85bf03f6173409082950d2245bc33d449183ee47621f5c63704b508be00b898f218208bc34784b701de1ffc1aa890122de4244415805f09221a6c25a83eb11e62624539833f23b639dc7718deb1d2a3b9401385dd1f1d0fae1aa8557133248bc980422fa182005c077869b0d2220ac1f683eb06aa08bc25a8bcd14ee2bbc5f48999237d12d611a849180724baa00bc98f21822da45b58016868700fca00401782421ffc75c828b053a1a3c07780170ee6024c1a18eb9120212dc8b78fab0922424441591db06f6156c28886eb1e7a1bcc2ab8993180d005e00b800f010e1a5425a4b6b8c6e2da24d0c99913412da625b8fdc96cb12949124a3f806a04a251dc90123b1268ea0590f293432f645398bcd15d628fc5ea4991872226424ccc337067629da4c9c3990f8e40f4a05900b0b42314c2528c5c93231a3c7d5498f8d1e03bc25b8491105615bc9ac498d8abe0dda0efc4cb03be4e024c4cbd5179e12945e84987834251124b2cd5505650b3611d82cd24a524061d5890092c7156c2af80a492b7092c307935a928b242415a49439c32389c13c8e2c891b0ea41d5848d011524e67598dbf05123b6a49ac2d71ef5246e1d483ab011612dc8b148f7813623da48cc09b04e9244e31a8a8a921b39cc75282791d6524061d4890101152426347808b249523064608909121a09ec6e5490d9d5a2426144827d1b6d240625b848e8043003c010816491ff066c9ff929a80130054004816483bb1d840ee48f7806a035a471c14b02822b22470d3f3207d22862508c90904b429c3af481d9f52183411a4819803600340674803801647da3ffc195006e057a3eac5f921311f4601c821a8f7f006c90746498f5e19248318f9d0f51192632487af9c7638dc17582ef05da394c70c92fb1bf51ea671d8e1905ee37ea3d2c8550ece06fa324c7a5284a3d3c00686488f4b010c97a87a38b76088217cced31cf61e8c17c82f71dde3e7470347a39da639ec1758eca8eff07343bf8bd68f2f0b6435947938b1614ec81f47818242406226dc5df09b507360e68b6f16ca2b443aac75516e50b961be900d05ca140a3aac1ad0af6163c38186db0716386c7f191cb28da217427b85330a5a43f48c987fb16d22db409d84350ca62daa39bc38b23951cce3db83708b63) (ReplayFast.packedGroup 6 0xa5a051cd39072206d42cc8d6901da518448080a313220f3c0b4851b0c0e184c73b859a8c0f01f45b586b51a6e181c9d5875c9cef184c737918926c62a1a737cc33057a3002366c6952761146e28d8ebe8b370e7c2cd87c7159a40f429693288c270cfc19e8a7e8a37146c19a929e8a3705a473782bd0d9a0d3c76b43cf872246d40fe8612814735a428d84d3092e12fc25b84bd0d321a8434f81250b1a0aec15c8267014615cc37d8d370a4e146c0b4851509a61ad45b586f9283e0cd42db83cf1cde0a2c18586cd057a4acc75e46cd94fe1b346004e6f950e1b346194e69889e0352464c1ad0e120e0446490329ccb04ec89f48c982762322730cb7b26ca30ca72fcc71251a2eda72bcc3d1ae2327a71ac2b9057609a49034e2b9296253457e4e1f948626dc4dc92a3176d383e6b88b8497ab05b419f8bd51d2e46241c28c9e9aa719f48bc4c61870a33ea492cd53176e318453749178586245a38ec1c30ec206940ec46c588de11c41e091428d4b429418846078b061c72197c593098a05b429886db124a1d5c8368385067e1eac9f886070f1a0cbc35287591e72400c2c18d710d8a3ff25ddc7c10aa62eea6e9c38517a91fc607e93a08e3b1c743f884dc9a63052c6984db79ae231ba6d0c1b507223c8a6ccc0fd28d12806a3480db022127b61d08a10910b43dc4f64883a56e22144418fef28d21d8419e8073140133461c28cd1034e40ac80d8aca99c350fc87b8ce11a952dc619e8b709b2f05dc80c8021218924c63248931254536566b88c3e9b270cf47f74d8da36631ba3f9c7f3176a434c7854cd7994252bc5674ccd999a3c2c404880b20063efc66b90cb153d335e8748cd685ff0bfc51e4d79994233e48888ace9aef160c36093e922f535ce5c38d7182963592492c531124933461c28bd514d92986a1f8a608d8b1c1c362461384ce06d407694bd072234e46b582b306ea0ae40be8cd10c263cfa6b4ccf90a5a3c2c404880d1e8a416c78a8925177252f45674d65866e50ea6abc1a71aae0e1c80d8a7118dd355e6478c709aa7069c647838327ca2b326a5ca6b14de23945364d439a862a4c5488a8f1a8f0e149234d43867e2f548c4838518e135067e18ace97ab050c2988c5c8ebb1c443ae853115951d763888cf915960e145ea47118dfa2b343ae87110f1934e60da83911c7934de2c18fe70e2e215481e87f51e1613745664d35a696426a698c6c10d05345619e8fbc9a230e6c3e18fe50f821ed4381908b06c21c6435e86431e9520c67df87b71061343e15e90ac9a1b4d7496a4d098706069c4354d07895202bc8504d03a53e3b7434f86a11db63b642ff834699f714b451e4811868a2042676c29706860a6a503c01502ea281a675c33d2015338e19b8a8e999b33345654a75867e0cf453a4a7b867a29ea670c52d0a6229aa5eac14318b920c67f28c528b630cf42d843299d923a441948ed28f4f3acc75d83231d1916c619b8bd485ff09ec2d842d185a220c417f87a709fa13ec78841cd839a2dc266fc14b238d335e6308c9c99ab0df46294cd1818e44ba666d4af193932c6077905e8ebb050c2988583206a1d647df8fe50eb93246a238a8e991f0e0c80d4c6182da45da62ec33f2919314e1b8944121f930b633b86a2984719f47928092983b06b48a9499d84ce4adc4ce4c17867e3ef2602d43f19e92ff6a1f8cf50b52326a3eec26701251cd639a87dc885710ac32d4befa3da0a5a463cbaf118e33ca55fc863207a4f6a399c73310b922be4578bfc950305040a349ad9fca3efca3b499d8416018c9a8498b835a4d0a4b3ccd721ee3352463d0f719e920fe18a8a81053517662bd87030bb1177e08485a08b5f1c243eb41f183e2259c55f84b5107e16bc1be81ad0afa231c2ef89cb0fae30bc435c0ad05824d1a2efc4bd03c6392c48580ed011601ec9fd898b093e26722d7c09312da25a4435414f8bbe0d841af86430b5e053a41fc4b503e22afc4b3883f118e305c0d6857d17de0d444d689cb0fae33dc4858ced2792202440588150f6a3efc7f287c906be40cc87c948f059e04ec35a947917f91f5e0d6857d1ffa3f8ca368865038a1f243eb49ad8cee12f487380cb03c626b25f7c7ff118e305c0d6857d18da31ac5f78fe328da1d0c4e58109038920fe4638c1704ee06b42be8cc3198a46cc865885d0f6e3f941b883611f6e1c6416986430bbe20fa435d0c71216272c4358cb892cf07c44b38abe97cf15742b6846c935b01ec60e89ac92cf307c5f389670712301260fcb99219e331260ec12924524dca60bc38b06fa33125f7c079179d2f9e67b90cf176126b67b08298935726ac4d68afc957f2afc0f88b8da1aa16a46624abf955207c4564837d035a15f425a8709219e080c7fe8fe328da29a419e885d10ca40cc0e2890b0f6e1f240148abf06c20e6c251809126792d360d6933291934d0418a48c78e121c0c67b474f859e0dc22a2c4a30b3907c625a874f03e22c8c4638ae1036a05dca5e8391166207844e580fd169a128c5ac854516ad231e59888c713960e0c5ac90a7221a20245a693d9084a4ab459d48c783722cc446388c916b22e3458a92b720e52e360b886db257507c60f88b8d0e9d2e9e34084da971b326c4a48947174e2e3463d90c7139632641c28fff2396218c299903d19064f247908c8e974f069c5388c988373))) (q (q (ReplayFast.packedGroup 6 0x150c1a889bd01ca29146838ce906fa242c67884a32142029c05681130cee0bfc601833d058652a217fc3510c6e01cc10580670532096c13482a1053e452209cc52d2652202c7df80a30b06131409c831f05fe14b499488150f92202c7f28fbf10121ed4406858f0b0613143b98be31206241c97181ad169a40cc8c5901d1f9e0df41b8871906c20fd40e0813d01521adc35e8321068f498c1f28790863f05dc0f180ed03b2425489f41398a5a028c1a88583098a01e431b807305fe44ec18f80db01fa022c09c8760863f028c26285830a5a01e418f82fe827314b499488090f6a05dc0d88151027201fc167834706fa0dc21a3c52d2652202c7f28fbf10121f9c64a8a0519110c7e039831f06fa255c1a3431f8c6e14b499488150f92202c7df835102ee160c99a831f03860e5c8ac431f8b0614b451e900b2652202c7f287e11f7e20243f387b506a2134c03f83af2316407466a83710206135c7b08249063e377a1d7cc8907fe32544858c8d015e341c1d792cc87ff160c502915b0206135c7e34397a1fa051c0df8c13191a029c105867704b60a7c14c434782ee0dec1be8d6b12b2019ca4542ffa652202c7f28fbf10121ed42c78a1d035a1c0c8c5837d06c21ff417f87188607044467c8c9f014626e44db8afd148606b41be85830606300419e82c30e7e0e5c05780a91a210c0e05189b9136e2bf4521870302ee160c11880730606036c07e876119de06c40a8813900fe0b3c66c85a706e214bc1ed84a10f721eec3da90e30fd6212c1fd83ff28fe135c2ff83470e350c0e0bb80730c6e26e44db8afd148606b41a8858310d630cc105825b045208ac03f883919b20ab414f852f0606242c67380af235a20dc308875f02761ad43da874f062d0c0e0d68afd06a205dc2a1859906061b7c61882990d46029c26081c5018a1d7c01287b5036205443a7813886071be47d886d10d9630c494341119266028c18181110e8e351c43080a328d2366406d8f0b102a1f2440490030fce028c1c28d711ffa523c632854f17ae48c4493c07f18ad21866b88a128e8f1d1c6db8861070a2aca430d4691b32036c2c193cd1fce3ffc9f6892718c624ac35b885d10c20b047f287eb11761e3403f8c548f1b12841ed911f28fe4c5c2108ba68e8f27b452041118e8e28045b4878d18060b0c296858328d2366406d8cf10946167440a834902211e36639852d0b0651a46cc80db19e2128c2ce880910161f9c7df90af00fe1544918878c96d314b466f9329102a1f245b4877317b12da6296932910163f947df88090fce337ca348d9901b6319c03f878d140b128c2c1911f0aa2153c0e1871709ae456a500ca4519be28523a3ca430e8e31c467c833718020b0c698936c8e8f33e463890f50a5e01fc66c43039266028c1818d990e8d220e1c2934717760e6a3a4ce1b209e43ea3a3c08b06a2150c5ea87490e8e3c2c404881520061f247ff8113070a4cd46878a028e9351a407c8391256e05dc2cc91b504ce36848ae82d90ad21d8497f8157042a146c92689448e8f0e441a8874714822ffc9c9833d070a3ad23a3c6fd11064e4c9f643039b321d242c183030a5a280495b946901b617145228ce919e2300c16187468b8b036c045932910163f942e283911b42457437d87610e32197428d4a0181162f52181c08b256e0d440e48e1f17aa300419e83028e93242c3a44773867a424a3a4c08b256e05dc2cc81c90b0651a406d80f901e62da43a4852d17aa17145228cf12726128c50091fb0b39171699488150f92171419e839f05864e522e2ca050ee617145fb4bd5a56e0d440da81770c6e01cc89d82108e93036c04583510a86387c4db8cef1866009405682c100e6300419e807500724ac467e810b19b236bc97f87490a5e12846d990e3046e42d2559d057248e16c2547cc7119d62f62499d4bd01451e3666d8c5919be3362295c6fd1b250cbe31a853f2515028e051852b065e1e34666432f92660cbc5674933926635e4296932919be202ca558c4092672b3467c8c71193e14c4a04492f814e4cfa295c0a30a550f96003881b02e60f94395452b8a5633342c186fd1fce50fc7ff86b51fde217443183351f7e1edc81e8f0b11922a72295ccd70b062f545508acd035a1c0c1be852d2652402c51e880910160cd430987b51f7e3f941b0919318a609ec1058a86865f2a4c66f8acc8147028c2958d710f1a24cc497832f15211e362958d71070a1b6ca1f8d43151e13f47fb452b8a562b3c67c8c730e230d148df452b8a56337c6a1816d152514ae6388acd0e220512051cd39072206d4051852b0f19270e31b86950c5e189c3758d450bd63cfc15a87971ff11e360f681690db60e143c68267236a0b3c1ba901f0df60cd48308ffc8f1b0e142c18dd30f1a27340898acb058233ea3c6d3ed20ae181c19e86372726270a295c52b0145166e3ad859b23111d7631b86cc8a5703b4a308d3902fa0e442c18385024e26446e9852b0d9a181c53e8ceb1595181e29385151fce415c2cdc6b5279d14ae36d859302d2160c262807d16d62acc35a8fe715962b0455a852b1e15028e0518391088203f406d81ed1a7205ec2cd8b6904ce46d480f830123de0a522cdc1690c0e166c19f8acd139e2b0c2e28a868b37166c567918919f1181e0b48e7716d61ad43c689cf05822a1a28dc267042a) (ReplayFast.packedGroup 6 0x1dc654687ff15351d560bb81e302b644fa3a7c48f01151d2615e8747935a4db21e2c3c509e51c1605184310e0a125239fc65322d613b2382c73f0b1614ec07684b112021c1403c81e3218e52fc0fb8715126d1c1638286118b7e1d1c38381410c211d1e55087ff152516fe64f8cf90b7e31c2382d4710da604ec27687050e0e15f45508ac3156e40cc79792268e0b1c14566473f8a761c762c580ed03720e4448091351ad605f438d8f3d00491c6e0fc81fb05651c5632486ef25ee4112172c2e518d11c1e8af8fc48e0b04ec64f8cd90a6e0df462e46a58afa3f148798533156d191e09d86b5276d12ee25d93d48c2316a462045e9811616640fc8fc91f61151609d814128e221b449b8024892b07c467a4327a822005a168c6a5062507361528eec81470c9c05181cd05a24a346ab42d19ae6351c70741cd839a028c24a92bf064e0b440d387f320363272168d0f7064d07360518495064e07341684507894a3f8a168c7f3171d073624a80a30726073495f81e91c8d073619380a3092a0b4403c852b03991356a478bf2892b0c9c05182d1092a0d442c184d521ee40540f48a411a121fbc0898ce50cee38ec19e935717fd135687b90151f7a0cf403c8bfe892b141c2c184d51e16202c7df880920060e14805924717523ff424a85530d6a17a46838ba300f627ba283c58309aa3c2c40a87c910163efc40490030a0e0e1480584950d6a3fac5b889ef266a25aa283c58309aa3c2c4058fbf1012400c1c2900b092a1ad47f5807916e112567ff8ffd16e242745b5813b092913561c28bb522ae3f9c82b833d10ba4fb435a8b6f1f7e3f945b58495277e04ec32e81bf014e0a249768b76864f028c19384d4871328d4a478bf4864f028c1688507064e4afca038327193e0e2467c450785a20d44051832717722edc2c18b910e063c2c4058fe50e323efc8c988090f6a14b495f900b147a314c19e82890eaa082c5bd4327864e0d4426ace5f0a0e2ee466f8b88864f0c9c26a85078a8a141c72f4545a51a31ca283ccdf1aad135619381a709aa323c67c44d5864e1354283852d209a4ca2283cd15180113560d385831e2a3ed43b6813b1f7e3f940e280a7092a2dac35a871527d6197414492ed1cc1125603c81e9227d0c9e5dc8495064e2e2224accdf176d0c9e2c18bb70a5a131426a8327147a0cf45b98637265220543e4880b1fca3efc95b88f111da150c28386b50df201cc24a8b7b0b4e4d5a24ac8f111da4cd44d689f1092a2eaa193c33d16e62edc994880b1012163c47888ed06f60c94193906d0a8a2eac4d68b7b133a07a480f45a78dc21b7c618454587b201fc5d283db22ca2eb226acbb70a5a4ca440a87c910163f9468288f111da150c805839f06f613545b98773057a27c45bd91b504ce35b416c85a70a8a1ad498992888b4f0b6429386e1186247848e183050f01151637c862f0c4e507c4a2450b8cee2ae226acbb70a5a4ca440a87c9073e202c7f28fbf11e223b42a186370a0e1ad437c84d50dc21b7c5d589ad0ee22dea283c5830e2e1c542a9865d038a4d5c1448e6089ab18dc5db852d265220543e492b711e223b42a186f90dc21b7c0398bd126ae398495e89f1092b06e48fc43ffa87e2ed21d0cd1514f90d1e19e8a5e85ff069c1c1861326110b46051892501463384668411192120eac24a808a81a3078c0bb8543034601b40b280231b2d028e051811101a20b4417f8347074214b42c18c731942052c0d68835206633a47df890b1016151467843478a5a4ca440490031ffe14b4994880b1f7e337c2c18c410e062d34605837d06650bfe16882ff068e0e8678588092006432c6ca4347948a26ec4de90c685ff14b499488092006337c7ff8a0100f2172c1bd8a8e85a30b4417f8cf9193a1ef463742ff8b060bfc37e8e57035a0e044358d77180e0ccc42e8ffe866706b43db931914e50bfe2c18c71193e052c360885b206613f427d8f110ebd0b4616889b51366431c52042d185a20bfc1c08d77125a24a48638a1085ff0e8461e42d18b06134c63889b9193e290c0a586c103c6365c19a82d082733efc19940d18272044405180d11e16202480182ff068e432c4a9894f1e1620543e4880d21c6202c3f088092006028c2c184d30db60e147fe8725291e153c383870517c201fc64383ff1926242c9878c8b015e3c1a1ffcd2f0d02142c8ad43479a8e034217fc0d11e16202480183510a86351c8658a1b12aa254407240d181a232742c189b513662bf452083810e1206b443590cb1fde044c42e833d1f7e2ffc8c591ad014e339433b82fe81a3160c1ff80d10a0e37342c18381035a21ac819918b038202a409e8381035a1bf42c98583098a1b6c8658fe720ae217442f86b70d7a135419e87b71fca1fec47d88fd06c222ec32383468a0f0e041a885430c6e141c3af87692006215c3a4450786a20cce8658fe710ba1ad41cb40d182020d442a18583129a252c36d83851fce3ffc82b93ed0d6a217442f833d05823efc7f290e30f5a2f7c60788bb0c6e01cc105865d0df2096c36f807f044a321429785a7062e0bfc16782e7014e0ccc00d81bf0a0e034426b83fb121622822d3c177027605440ca871c87ff160c190c32106a2432c7f3885d0d6a0ebe7df83978f6e2322190ce2b14310c0e2ac856708e504e60518111060604e465081ad1376)) (q (ReplayFast.packedGroup 6 0x15f429d84cb036a16645228a351116223418f888f0b161a2c0bb94bf0e2a28e42948a1507b20cdc31c80db072e127c51884ed0ca60efc9b483e90d92054ca098f3f17a2027410e43978afa16844048397101518e60da888d11161a2c51c817708824a941bd83990f8e40f491386cd14610f3e0688ce719f2290c26c83cf297e31c419b86388e2b1b8481d8f3f1e3918e60bb81b5137226dc3458cef0b16223c29d85990722414423a840b0e2a18e437086df20763cfc5e8932a8c73036c4dc89b70d1633bc2c5853b099614a431c83d9073e1f043e183978fce0e5c242471589423364366c1950ca518e616082c31866300496a807f1f61102e29d869524961a5c36486f8879f13644478cf9148626dc4dc853b03da2b3419f816d072234e407980f923923f242a283cb0f261ad4364868312121f0c3ac8773257a437c6008c3319b219dc31c43c789361b348dc43978996154420e840b0ae50c7e5218a35139e05b4383918f027651c450a40e9878e13ca068c0d11396125467a8ac90b0e02bc25493db02ee202c40a8fbf06920e4461a40d19396125467a8cf7115e2a042548c6d0eca19743339357185d024604880a301d2034418f83970e2a05dc0f1900f00f214ec36d838501da52e42af81b112020f3c49883350dde43949b3471581a20c7c1cb87050e2a2a7c3ff8a908e2b0e149e691cb0e2a14cc03e8a8a872f034418f875505d20f442be83970d4e2a7c53e8747867a080a353c57d070a164c37e93ed20ae3f9c7ff91cb28da29d442e84f72066462c0d68fe30f6e3f943fd802906c222ec21a827b029d0e5e1e8857d070a1b4c1a786a7153e1c24865946d072e2172353c3d1070a0ebc8e5853300fa2a5a1e8c385153a2b2c82b83af14f50f3e82b852b279a0cd447989f2863f0c7c35380ed072252f469c8385079e0d5438a83d115211c561c290570a5626821e7c3850db605a41e78a91066e140c3e087ab20064fc46a98724879f0e142be93cd2396181c299863b15150c7e3aa86d30d4e15f429d83911a72149c0be82e5063e0cd419e86f91126270a18fc3850db634e40be83991fe2415c3e18553115222ac7df81c5063e0f3c55d80b502251a9e35394bd0e0b2b2c67190568d4f1d54565905714f60b9469c40e9812203a435346ff9f8a1b1e406905b0dfd1a9e40284f08aab157c0d2907689e350fca1c8c9c875f1624369834f09e21b6470d83af10b913c61a786d30a765172074c091100a03a2172c6d316d503a604882e506bd005e0748016896b02d43d2931e86bf1b6c1c2833f287e4d9c0a08c6e85cb028c1728090863f41240dc815485cb034436d8385067e50fca1a839926ce26d42a985470f8604ec7df9471038a339405a83cf022503461af84b505ca0c7c3b8817703c652e4068900f03620cd42be8203128e2524839431f83e210c42be838509e20c7c7df946d00f6202c3848c830a66268a278ca9b1fc6080c252833d0d4d0b9625a835f1352269c5628c9715fa1c2417244b5870a0cfca2a835f2872325a1afc35f036a124425a84f1158d12d629593cd17a601e45464491870a0cfca1f903719e50d7e2aa835f13562b1a1afc385092212d42c386fd06be3ffc295946d2396217443185331fca40f438c85a1087a06fc09d86a702ee078c89f46a794f201f45584555a87e201467944f183c652e2248c43103e233cc21881f106be4f34634435f934e26a457e8247980a2b12048c7050146091c048835f09e216fc0f18d2500f214eca5c807b0abe0694248898f0e2a31046398c5f134a319a278c2470c210d7e67a8c6d0ffe326a048c0a30e0a091c2788091112a1d542d486d306be1a9c2c78aa1159e06b4381837d0c263f3c90f87c30f9213dc7df8fe50aaa4c9c8c946a78a761c1c09d90450abe1a9c71e837b0c265152353c1691f8a203482d85350d4d0d7e3aa86d30a7622541a7807d0d4a202c7df866302760d7a331c70720662a821afc4f305a73d8c18d40918e0a2254051824709e21d542d48cf9193e2b340d6870326aa0ba4051837d067e3f3c3e087c30f6a3efc7f2835f06c2464c87c871905a6024433186c711d620f22d4cce7191a16a455e44f199ee26c44d78afd17fa2b22123c4f10e8e52f412346cda1461682123c2470cbe1b346398711159d1b3607683911a72240438d81690a4e05f43a48a93066e1d741aa8a7f0d9a1b24367924b0572099c4cf8a868ebb01f43528ab7101626b45438f250cfa1a3c1da8ac28e933f1440589ad231e302c13382b90566355403e8c0b18b23c9433e868f076a319a32fcc5f0e222af2123c89519f2339ca5e8246868b054c81640b38166197a123cc71159a05041a289b7137214ec07683911a72149c0be824706aa1b3435a86c90d9e1a0c92587c305720e7c1338e6e8d9b14ec36686f8848f050431b807d19b214dc5e281870aa61d647df8fe5135a1a0c0df871918661ad4053865d04ce1be414c824705651d1e67a8c6d297a2b24471870689e31e0436987550e8e1ee43aa86d30a7603b41c88d39120205a4293817d16d60f3c3ae86f9066a13c45678a7f0e922a1a278cfc50a6a13c23dcc99b157a3f1419f88150f9234e41e7839f16d6309c15e8bf48e8f33e46738acd067e26e469c83cf16d630cc73787468f03125467b89b119ea26bc57e8ac91f8a202c4d683cf185d) (q (ReplayFast.packedGroup 6 0x1a9a0a7c10f014602440688139029e0f3c1c282990b121bf47ff93ed279a21741608c3d0666301a14ccd8d1939053e0a786d302b6427ca5f889505320c8419480af11060b0c5ef90cb16c2462a194cce50a562fc2190c35100fe0b4a14cc3211481091e29d86d31fa1053e19484f107a104e64e5813903e24f6c1dd8809035a400c7ff8c98827333cc2c48c972196415c9e6885d066a04e4634410f81a20244051814f048e0a640874397a7b616a40a3880b075a04ec7f28a2d09e50de64318865207a1f249ed84d485330a641c286db0afa06d41c88d9928d20e5c20584c127960cdc28185530df61f043e3886b0f5640f408990f304ce13f483583788983036c1c28c650946168440488150fce400c3e48ffd291e153c5eb911f124d102e06d808b070a15f44438a370796284c9e585030a9e1f043e387e7207a48c42d08a2f0936194c5194299870a1b6c2be8fff0a563f9c9e68ff710c61ad4299903d1b320a641af93db2792316c2768c5086bf27d403f8a0e853336640458177213e4adc1af8fae821f024405180d1048e0a641c281ed0afa0e4469c91cd01fa03cc06d808b0dfe22a44e68ac11f92128c2d0810f1caa2054089869f0f92146c2818a908533028c04880d1048e0e148e58533279a50fc0f6857d072234e48e680fd01f2149c303808b1386244a123c14f048e0e5c1e783850db605dc29d84cb036a16641c88d9928d2022c14c89b318de0f2c9e585030aa6151c3e087c310d6400c7df81130e4a46b433e8ce525aa223c2c586530e2a3ec214ccd99011651a429d85891ffe4fb482b8fe7279a217416085b10d6a24a46038fe50796099c45d93b709e601fc32e91f11ec60a621e7ca41279a28421cbc1770da6427c95b8faf074e0d7e2ae803b043b06d41c8821c86530d7c382424783da0e141c88e46829f272c0a78177048e07c425493db101620547df87c90e0207c49ed88150f92202c3f08809200612a405783851ffa3ffca478503224e044c5fd8ba118d5091e0a78cf3135214ac9e68bf917aa31a20a7c9cb029e07c49ed880920063ffc37f8ac6829f091c67940d1812203441e784c10a8a05dc1cb857d0146053c19481ad0ffe0eec6398c5f08163efc7f290330c8e4072205c80b2792242c6334329814602440a7857d0a7632841948c8d07134f6c0a383bb0b52202c09d8553075a3f949a7871686530e241948be28713102c3b943298b16310419b895712b205dc29d83530b7e0dec1c4856f03623cf4117948b04520ca22dfc50308171f1c81e890b279232521c4c2310b16223c4ab89590b320dec485840b192a3acc2518d02829f06042be82e9213e0d44a5f83ad0b5233a46468703035a0df44358c270b7e2fd41c482c30f821f0c60e908b0f6a3efc7f280ab2066053c38c45bf841601fc4188ccf101616aa2d4c0af20ce4f6a1cbc57d148a287438181ad06fa1ffc50a94bf146a0e5c9aa880b0666282a2a2c09101a20f3c26085450afa1844369831f0b5251c4276813b0d4a3cbc3314545948a2874a1b89ce898303441e780910982290c64f837d19f216240d685bf10d61b4c0ad8351297e30cc67380af235a30743af82c30f6a3004a3d8370898303441e7809114862b3467c8589193e06b42df94150f863efc8d69033091346646734137826e1942221c53b0da6427c1a894bf24310f3e06880910146272c24a8cf519ee326c05784a916f24f82172d00927b50876a28890e837b132c447858b1e7e50f2068c0a3012203440de821d079e12a405782e50b0e10c429d93db028e202c40a813b1f7e1f847f287c9235a1dcc2a88553088a110c32e83ad09e61ad436486cf0e2e26ec6018d99121218dc03f84c10d450f3e17281770b0e29141cb880b135a282ca3480db02ee0e5c40487e70a76132c2cc83911b3228e424d841f078e447c33e8a3125aa01fc7d4935a872f2234445853b21e616842998497093628c47c08a3885cb161c172831f815e161c29d93db028e202c09d8fbf0fc23f948d685510aa63c1c1d684f30d6a1b4c38b8c7302822b3a172c1ed148a273c19f816d0a6a463ca2a82e5142908760de8cf9043a51a406d8a431b3233bc18f8cd900fe30041618d350ee50c7e20f849d015e447c3f683490219087652181ed239a036c56680af136e26e469c80fd01e633bc7e4849d0eca19743338c330a3631c40a081bf0ebe1d8c3f3905b262e13e481a41bd81a20f3c10e831f072e33a4a3480db1336366466e84a32792043c4048815184e1f9c3e482670ee62fd45ea863706a6317c19b807f03790f2e0a981590ec106f666e84a3199e1304918947f1dc63a9c21181bc872f03441e7831f043a51a48288d99072e12ac25183ca872f414406d857d0b42043c40a87c90ee60e5c0fc81f7120a18dc3f143979b32022c079839101b6162c447853b099606d42cc8715072e30ac5fb83531e7a01fc2058544872f14ec265859902ee14a41ec857d0b4220243f38d990722162c0da839709121214089867d083a3cf486885458bd24b521e5c19519a50c7e2be81ed063e33a455e865f067e14d4a2a82e586f634e48e680fd23920b942e2431f83da473469c857d0a76149418f85a10d4a125c31a9472863f202c18f80f302f605f4462853b1f9222b42a28706863f3f947df857d0a7621b41e5813b0f261c1c84e8d40843b) (ReplayFast.packedGroup 6 0x1b7c0de8cb28b5f1b0487d45959b7e3acc1428e728a8b05ec0d88e3c842306d41084513a36a0b6413389450cea146a282c6772455042e056810a8a0709dc13c827b1c32445c6d544f181aa162c8fa44d5896e103a260c22b128912565e8846a892346541ba448d89361412244c0411821111e018872e885712348ed441d81c6431a0a7c0c3029d012e368804a881f03f44c840e38752038a1ffc70b0f2d0f4608a8878879f160c45343af8bba22921d0c53d075d0e7e2ac9432872f16dc2074383a2ba44f21bcc6e11fa50d7e0fd9456868f162444443339e7e492c9964331a7a61d5a190cfa912890c7e42f8ffc843b3f2410e42ff85ae441a14cc15d10d9089625c811128bd053e25e8f5a82731a1c136842a822310a432981532825043e20f829881bf1b6c38487ab0f6a400c198836101be1c9a071c5bd0b9e044206fc22504ba4e12068cf7f0379028e1d089ca8123037c04880a301a2043c0718139029d073e35a8fcc829f511c50a8fb31425043e0718333021e0de40e7888481c7053c0f4835f17060bfc2be80e3170e2ee419b83851aca140c172813b0f8e2ea4329903d104e2e8a071c57d0a860c7c19b87ff279a0c84071839f0f8e40f441393c927b62e945d6938b1755038e5c882c305822dcc5bd83530c6e099c7228e431c4a49dc2ff864501c50c863478bad09464f2440a87c90ee62dcc1a98e40863f2e241c283971fd6472c5c086b50a6613b45bf42ff93e227bc9e689e8827315f40d38f150eda3efc0e28f451012177c9f540d18122037c0f480a30272047c4e5831f01a20bfc46340d197622ebc0688abf1ffd0c7e5d98cf505ff069c1d0413985fe0c8418f86d3027215f47d9947d24e2273427884a909da2aea190c2ff06420d1c36984c1068e14eca1f832109aa2704276839714cd0d1e2488a6885ff0bfc18f83830afa0d1c5228fb50fde04eca388ce8868f1b4c0d3834709da305c4e783bb15790e0e67c8acd0706290c2c487ef0912165218fc1a713960c7c1d0c3bb03e10c7e60b8ac485ff2ecc19089f114de0c7c24a8706823f0d442a186d302b652fc84f85132431037e06f811f01220bfc0a78079070e0e842be8fb30a02140c1ff43a180f216c43058332823f024417f814f01be043c03c857d034e0e0c41d8399066e34545ec410fa88e31c206fc09105fe043c0a7835f0afa037c03c811f170e0e142a2411fa79a0f4206fc09101be15f45c48bb900f20f3c5b983a116e615f45c483370ffe2e441bd844700f62e945c8853321e6202440a87e70f920e7c15e8b7b04ce047c15c80db01e22eb491892a1083a2eac2c5852b897a179208fcb9116f6099c47786910d321a3c5d6849f1cba39647148e5b0d721afc30e881e81bf15f403c811f0a56037c5c385458a061f1c81e90f30a6601ec5d140df8afa0f4437e833701bd14ae1c2811f8afa2e2408f83cf8a061f1c81e90f30a6601ec5d2411f97122ee43ff8b9100f20cdc5b988ed0afa0dec1e786b50d921b3c48486eb023e1bbc295411f84ce0ae408f80f100f61a8c5d69315174914ae4cf8b7a879f0dec5c487ff17220cdc2be84470a8a0dec5c487ff17220cdc5b9857d0a7601ec5d2853321e6202c40a8fbf0f9215541cf83cf0a55151629d819d0df10f3e47688f10a3e1b8436f840b037a19f434783cf076a2eb2223cb730c4e18d45d2853321e620543e4839f057a2dec34a840b84ce34321d0c6ef0dd6387401c92d68533126488f414f87420a640a743a186420e8426093cd14c10e86537871117110bfe08786d305fe056c1a894bf213e01ec16943298cce02d49aa91a70aa2111a17fc10f0122102c19484f100fa0bfc85983a085ff3ecc17f44f1868e42cc567927d15690d1e7d9904d0d490ca61a3832889832014536434789e21514260833f068d15162788545072a4fb43094545a57e13c4369853b06f60e145378b731f8a461440a813b0f9241141cf93210a570af45bd44f180fa1bfc26aca650a66352a260d45520ae29ba24ac13b28e22eaa205c091064204e609c81a71f7a0cfc5388acc87ff34545eb43d1971214ac5b143cf97564f345c043af82b221b21bcd0f718e10d7e5c28bb5279a2eda199d44718dd0a66199829928fa05ac8c78c7286673ecc8c8944715250ca6536880517710c8653583ff176d0a66a238a90829f305c6484139982e2b2a087c0910146231c08781391e2a3d1440493e70a6601ec4b3413997622ecc295807916d9043e087919115923ecc563410f8dfe29a2068c1f1092a43dc5d74091821e034404880a3029e04e429d829906420e1419485af070a15f461f83371aca140c172813b0f8e322c329903d104e321a194c3850dfa0e5c8e593cd20221f5c61d85330d6a13b461c432186420a641948a1b0ffe284a194c385239614ac9e6853306bd0c8614c81390a7607b41908385100a0ca435a93fd1fd638dc8e08a9086430a6440289c52366271a14cc1390a761b4c14c815b213e52fc1908333070a0ebc1bc90cb19162f849ed9007291d0ebe1c286fd072e14ac3eb8bdc86670e142be833314361d1c50143338afa164c37e91cb1ffe14aca3684f710ba27dc4fd9193035a3f8c21a87fa853304e414c86d30a760ca61c28805065216bc54f4329900a0e1437e839723961f5c54c853309da2a5a14cc2e9070a20144e389cd075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6be0d78b1c91572d440488cbc91532e740488ae4914f4afc69d4885834e05ac44248a5a19632da450c70906c122560a8902c9127151c248488d8a62050c81781be91170d045f248898a62221e0a18184910b14c485b8143205d220e95387108bbf1c6c2ef802490f3257c04888c290db2e640488ae090d7024456b4861942e02444ec485b93d602444e8483d9726024456d483b943e02444ee4837979611ba19dc33b161920d62988143205e43f2418c1a7171520966968e3905fa385240fc38b15290e3e1c78b9c8cd3294459b8b0d0cd22c723ffc66914b507768e481dc8feb17042e1870e8fe705ac29a91188fdb16dc3f647ef80a64bfa3f6c5c10cf51e5e3cb84a50936329224ec49d095232ea3efc7df11951f5e04889f88fa74b0481247bd8fa61ef43eb47eb807208823f4c27b1b8d1f7e04889708e9f05eca0843a987520eac3a747d38fa6367a3ebcde5020a3afa3e9cdbb020e371a3e7c00d05bd1ef608481031be11eee1c882ba8f73026c83847b19a7a357c1428cfe805700ac6af47ab9b46371426b8dce8f4b08e411d8ed88f2f32a424c8cba8f03014c0c994a68497092c20b803925851dce0f38e4e8d0b30a43424771824246ea3b2c09b051a45fa37bc0511e691ba60908e4e81131ba437b949d20fe0222067c277019d1d8e2af87b08ebb14ec29f8f608e9315747ba47478abe409a399c17703c11cbe2298f888e4f1c9c73882ed1bfd1c9e17582f71c0518fe265863e8e2f18043104711833e063c29446b386021aca383c0130016021a31ecf630c7a3d82382c1f7204a4c0a380c59929011bfe7e481e08d9b0db435882e6817f1aa41b484b4817b00e4942405b817a000c05f4057813e03fc02b805a805700ac67f4089810a02242a1944c80af015c07f46a79b2235ec26b8d128d4b3d74a0b441580a600d409184148d0f06747274623a3a207ba1e9c3f307a50ee60fd8f3f27ed089e30086231042208c3c187cf044e00041dc46638a8205d497f45e5809e179232fc643231a50622d2c1071ed20b243e985a48c8f06649054639833a07b230ec9d309522bc2304c5dd0c02182441088230f061de411380011e051056a4e8085082a4bfa309c03502463542308c6010c46201ca0c4607811e181a305c02d021210ec60a80be8c0f041405c45e5823a021205cc3f70876176c05c45cb871e3322069c27701a516fe01a92e48b5f16bc1be8385165116be58e838b166d0e362c293be86ff0e3465b837f19190e361c3838d18ed14262eb949a89f702b405a8a32896b195c3874475a1960e2c39943318b12519a0a2d49f1c9d03567168dab050a3862059c0b30122312a059c091016603546648cc70dfa05040a284b5196505160488cc71992051487b8b9a828b03540c080b3028202446638cc90dfa051466084750a7613ec0488cc701aa332437e8145198202cc0c0814108ea13b465485370b7e0cc227dc0910d6a442438e8c7c88eb09dc0488a2703da02b46fd8dab0bc64512117c5bb292d03562f280b301222aac11780d508ea2e6c0488cb3034e20949a14475812211d462540d5816602441178cb3016a09dc06a84fb03d236aa27dc0b304ee08bc06a8091144e32cc05a85e5198e1bf433391a71b96215434f87e51b8e21a42538cbb1e4232a2117c091045e17145cd422f8bca02446638c4b155602cc1178cc1029645ec2d784fb1096215480187671c360dec2e58993144d08be0488aab18961794117847583c646cc8288c7c845f024455583a10a7a05dc0598277144e02b41178dab0b3213c460c9012845f162c0488aab0a7a02cc2f2847512161b3404883a104ee223c1118a27015a162c29e84cb02ee16646638589189625d44b8822f266606fc8c981a51dbe31f438a86eb1f62513412d8084845f162c0488cc70dfa1624625876910ae43ec38c86b5289219743c99049026608bc229828a868f14241a345e9812202b405a8a208bcb02446644225874208922efc26912ca0ae2059c0b30b9f02442e2ccc70b7b43dc66444df81964cea248c38f24f10f7662681aba1ee313a0d4cf3f092102ce26f809101262e6c05980910b7a32cc6258cc9030246cc63e81a9144e34e4076839104ce05f49b582b900fa35520d4c09118960cec0a080af037e1d8c82d8182816702442de8cb3189602446548cc7199225bc4b9853702821bf42c48bc5030e0cc40d481ab0eb20f7c1ee8fbf1fca1a0c0df87190d721afc05945bd812216f466445bf87b20f6c6588cba8b7b02446258cc70dfa0514660888f0a7625d44b885bd09da0efc31a84b921a21b2420d8427179116f633b80911896331c37e81451982162c65485370b7a289c06584bd0b3e16fa2dec091189605040c0810103da16f22dfccbb07b60cc62c9816d0db60cc22ded14f1bf50cc60c383311789137e04884df012516c6048809289bf137c0488c4b199246cc63e44df8122331c6258b9b155633242c494bd1b3251a45138cbb01b616c466086c1029645ec69890fb09f214bc3f48855262e32a43b387f5196606fc26f86770972029c89645b1a8d203e406d80911b3232eca5e8a27198e332437e854302ee06d41c8859912ea25c413383cb0b6202443ef884b21f61ad427993b7075a3cac65945b1899632ec36d854312ea25c43f390030e3e19f415a92ff1f5201fc6548fb1021e) (ReplayFast.packedGroup 6 0x272444c81ed0afa04ec0ed93e11012202c8018fe522ae3edc1bd86b505fa11048e493b709e61d848f88aa5008e02bc6d241db895612a45518653154905a60ae816907220574048826303da28345448fc502d2203482d90c9179a18dc0da816d123e248c0ed85150a4e166c62481dd086e157479e4437836a076c28a85990122368404984f11f710f8e10785d2879b154c4a643298cfe44040b983e30e550c9e0a5872284c70c9ca29815d04c6024419484d5154d0ca60488327155a2abc37e87751552227444c815d04c60d5c2cc853b06522a8c25f8635079a2a942468f1f0cfa03b469c82b90d4614941338271262219ea1e6c4ed077e019403886c909760342194c091155e1bf41ab857d0a66127c1ed92271e3e2024076871d0fce211455290870cce308a193c15d04c615f404889231512313c48f8c4d0a6a3f1437e86db23962024405837b01da34e48018fe50e3e19f415c826704de024c7e491a70e32311432e84bd228d098e0b4945301222abc8d98a9482d302445448c4f21aa30da00bc4b702d214940bd801682d303bc807832682bb05740b4826303da0e440718da104ce47348ae81dd0e160854289851b18620a5411585be84c705740b483911a7203b407185451b42099c8ae817d0e160ae4063912f121105760b4809104c614d47e2880920060ca449e8c7f079a1b4c640930d0db6472c38f837b0cfa10dc0ae8bda886f05b47e2880d20b62d121e6c09102da3f14406905b0a6a221c63d43299f8a202c7f28809200614d40b4857d01220f34381934d21f2241c48186b50e322e3409d853b28e213cc19488a4879b024438a43298cba029c2c7843d086e10546928d7f03da12fc7f9415d869e057214cc34f0635098e0488aad152a2abc40f8703035a15f404889311fc61d04a36852d0a6643e438c81c515521ad421e922282d3098c0da80910126038c1c88d39107e151428a816902fa0ca47e2875b101611ec36982990c06211c09d84f3208a3d4c2ae838300820f3433d828a853334e428a839122ba038c14c447b9f8a202c048847b0c06462447546038122230c4d6888a88f73f14406905b0a6a10c444381f08653098c0488aaf155a024436d8d3902d214541c8915d01c6024c37e847b15521b4c1948aa505330a6438e88ec88f71bf404880931136225c2be858f098a14b478588ef1012202c35b86bd200641b47f289ad0e3e4efc55286030cc2242c4008aa710460f6c23d861f154618d4263c4b91de5098e45d80910126131c6408fc510163f9479c8fbf101214d404880930afa31fc4d693bf1f6e31dc32e86b5121631e41318c7b28e213b409d8c75038615340b686db20dd098e0a18263037e02b443048bb81222abc5568091118e22ec55448c78122024c54a8709035a1b4c9aa8aa5244651c42998904917702444a58a94898f3f144058fbf1012400c2be8091035a262c26381c32332229238ad0d5199505761058313063604cc0ae87611c69182635a82cf062910562c488c68757093420a4237846e1822088c3ab02211c361d491dc8ba3024445d41398e1a04e225dc53f097502f612480bc8b7f04542df40e38ba2038a06fc38b01bd1b1628c8714899b4f04362439f899a0e7a088c3a1022125462688a0691ff00dc47f46978a3e1a5a09bc2d5026d0f1e2bc83c68c930ba4324494f847649024a6c58926651d8607e808b0ec120fe3868c0c86e309fc979828a86c31bf40d683711f6e4efc1b082cf0d6a197412e883e87370e1c1cd494b8a5a25262be8930928f23ec0f181ad02ee15f4879880b1f7e39940e144c79316131a49bc5970962203c25b8ae901e2145c2ad856d025228fc9c04501870e140247ed03d1e164f6c47e8b56926706b42be8931077614b465a94bf19851d6e5b586b50da61d6a498d005219524be33b80cb097a1d1a466c8cd012225d2194c589016a469c1948855075a1d9ca37492b95ce02445cf459d8b3a320236ec4651f29176604980ad02ee15ec3a28cb7297e3314785880b102a3efc1a48d99072232fc2518c348b3b0244594431786a205dc369815b213e0c5c01d890e884352f449e894115f9098e0a183cf037e0eb449740ab966e06b41a88543130a26040728a2b1a0e32dc29684c512fe260c2bd858f121632fc251859d2142202440580a90156231c7df8421038604f4296857b0b3a203440484c50e06163c96785d90d7a1adc26d86dd04c524a62518cae91430ac4351474190961d0442a4283a19621747df87b71fca228414193be8e6f14d439b49078a5a241a493cb9b01222b8a2a3c55f21010e6e1cd85018f8214047a290030a92151c94a4925999602445af4913900a296a483c14312050a0e1419192920b04ec481d40526512406a5e8a2a91fb52fc5a448fb8a5a329a479c5430df21ad496748f183f645f441c48ef8af63f2a18bc1fd03ee0c5a476c1ed03b91d6e7e2875b101623ae66189ad03e1131e0f881ad21190e961d685a918ed0cae1d284c7118d098e3da87fd08420f943c8826306c60d84195937b0e55238e0ad853d1e5241241d68f2b18ed232e9ed8f2d27b612a440587e1264923261608a3c8e8b26b43a240e98a7203a21e2c53907891b562c586d4918f1c0c0d687fc918b3f5486548c386822faa45dc33f066e2932457c70927951cd629b873526bd22b637e8709164d)) (q (ReplayFast.packedGroup 6 0x51a407c80db1b320e442a1801702ee16642be8091027a3134661897712f632f40a58f0b094620cc40586410d861aec7df867d0d0219fc40d89930f221e74049826104ce4b546ac92ff046218dc88e82c71d4504f60ae8d99072205dc2be8091027a32e40f884a327b602bc40588151f7e0d2461a413d8dfa0574a3480db1b3202447858cdf1012248448e8c470946121c340867f0db604f4621863519be0244621891d124214b437e88ef0d7a1adc2da88210c3e05240a384470b51052604884c7188904f6785880b1fca3ce47df88090fce14b4262857d2462043c8378551084605cc0b781c1129a001c398882d27661c4c1ad93988147038c0ae8543002e05dc2cc809118fe30dc66f8c7b099604f49ed85ab18ee028c63a413d802e024466f8c7b02ba150c0bb857d1012202c8018fbf1fca4e8c35a855522ae0dec0f083cb20920e94279410d875a202c2798fe528c5042e918878d0aa22532055c027002e057404880ab12023202055c0e302ba02440559469297a28345148cdf13960f2c0858d991445042e0ae84cb0dfa51a406d94bd0722150c0bb85990afa02440858a1f0ca605a4510849b091a168433e880b135a024c03f840a821714cc91388ef10121ad43f39049021e2882055c01702ba107443040a382d20442013c0270122057400b84210a8605dc2cc80a31902261466592b7015651a41c882111b4203e403985130ad24bfa07ac07500d2009407a842d225102ae00b8091190217640ae40a382ba0d442a181770b3215f404880a30996056c22186d3213e5194a5f81db02d20f1403f86d90dbe0c6c1d38f530ab615742af8c31081a40ec1bc80ab035209b41bd865b0cfa1c94431903d27b624a42d040ab802e05740488c7718f24f6c94988e2814705740bb857d0122028c95b946901c6366410880db00ea00e401a88fb004243cc40a8349021a02b43ee94588147005c0ae8177012231fc63d852d23960dec0518c791e42242c07e8c7518ee078425580af034a4282051cf0b1012400c00b809118fe1bf436d871f0cfa14b48e5837b10163efc2628941127624fc0ae835102ee15f42c786810cfe028c6b581e1034a06cc0e087fd129a509c23f84230902024c63b906d0cee05cc0b78325122a0ae415d873104d635249d990251bd9028e78588092006005c0488c7f0dfa1b6c38f867f0d0214b48e5880b1fca15f49de80f901b60dec00b80911e1620541a48c7f128224ec49f815d06a2150c0bb8599014631d403f885917b6146436f92ff241202ac04982bf021502ae36f8217128a09ac81d40a39e16202c7f28f391f7e20243f3852d098a15f483790d7021e05cc0b78551084607044a687290e6220a49d993990e260ecc92840278122057400b842106a215f42c7887f145228ac43e887b142e1bf495b81b50db6028c8ab871f06f6110406d80fd0ec20c5c511802702ae272c34084c50a5a3c2c03a80391012203441d831106361f9c918915b20de0b3c35a8423076605bc2648328814721fc431903d13fe272c0ad84430da6427ca5f81db078a288420685a109360de4511401782ba024400b80a30a3602a60ad83512581028e051801705a602ac0d6815d02ee16641dd80a9099615040b4809104c604448d98cb6822312e42c583bf09da0444364849481530244626873f1889028e00b82d3015606b40ae815b0ca61b4c1a88315059e0eec0488cb708ea32d200bc01709e20b4c0ae8091014624cc66540a382ba0d440558635002e06b42be858f0e060eec0b380a3027604f40a484c50a5a3c2c96788f31012202c40686b50d7a1adc36c87b506563efc7f28315169a464c38c83f5059e02a43358363105a07cc1f242d3802e057404882d313960b8451483510da6056c5158315059e11d2169c017012215f42968931145502ae0ae801701560b4c170853d0afa0c9c29985ab1012202c8018fbf206604ec048857d08f606b41dd88a520921ad496791b319950c9e048855318850b860488a0d236628aa169c0ab002e0c9a055c0ab02ba076e0ad83510da6427ca5f82d2815702ac04888fb002e06b42be90f31012400c45283bb05c102ae04888fb0afa43cc4058fbf002e202480182e1169a10c40f8815d03b602ac66541db812223ec4a44021a74a4ea200bc15d00f605740f180210eaa005c04581770a7a403c1ab852703b606644f94553a36632b2293c0910a37247c8d989808043149c28d815d03c6005c045809111f60d5c2a180210aa6166c8d98cc48b370244a04859b183632aa2cdc0911969076e0f181db2545154e0f180910276052c0ed8969254500860ae81e3002e10c40f8814b0aa6008420e45538a86022c0f181770b32076c80c8d1325461b9c2e389868a3705740f18527002e15f40488c43188e146c913452782ba02444a3451b9012400c8658c4e89e306b42be809102ce028c296814b08f50c9e0d6857d012223ec23d8327014511ee4988c4e886f07f485841c397de0a720b3c57d0386059c05142e1a19628aa131c09110e9076e0bb85990362441c0ec82e101de170c357895082d31b84426415d82d2514c0488aaf155a02440b491b3152a06d413189c9113a22640f6815d19be2aa429d81db028e2a942c5868b154e128c9f088091016400c34191570d6a0dec8e491e483b702440b4826319be2aa429d91b3152a) (ReplayFast.packedGroup 6 0x24a111c27704450a36146809285230a4404940cd819a024a147c28f012509ae135809284d309a404940c5818a024a105c20b0125087e13b821e843709dc10d466f8cde024a33bc677012519ee13b867a81af09dc06b427584ee09d233cc6790125083e10780928ceb19d404942198432024a10bc21701250a5614a80928183030404942d390924a5c610813b10960b4a065c0cb0125043608680928d6f4b4415a46a5870a471234bc177069a01cc0d1806702a21d84345d44b00491a0e2ec86f884f335646af82791a791a063c186a489af4ad43d582891c1a3bc426b8efa843b393c70c82871c590046008821c821b004408640fb802203ea055c011015519fe0089428804f004401341118022044207ac01101e919ae00888f083bb00440ee45df8022177a330c0110fa5196e0088704877300441dc464180221c02319c0110dfd0896008822481a30044068433380220cca1e5c011079518b6008948a8b4f00442d342478022091a30fc0110d8906f600881bc8c1300445e5460380222f422ecc0112075174e00886968b6b00444874211802208422d8c011186116b600891d886f300441bc40c9802203222d5c0111f910d7e008835e870700441c145a9802243b22cdc011278516360088f188aab004498e40c78022031a2a9c011108515460088f7e8a4f0044812451b802241ca0aac01102a9144e00890848a0700445de40e580220392280c0111e7d13c6008883889b700447a044d98022174a012c01100490c263d7906306121ea2264c27d1d110a76008883685170a74145426784ce024a263c33913311316454866709772e540488adc828f12ec4338146897737dc6fc82eb1be9125619b833915dd12165ac8fed10d910862a186f8881713a42c643a7874e102c46e8979130243dc45e440b874e10843ef43eb86a60faa1d3c3a7081602449e688d2874f0244467432f9302024446942978dde3a1a140c1fb03ee4bc413f809281170a5c1408092804715748e7401f802207ec8be4019a4122a14702821e8023246c011801f00220064041402381160e9c197401f803e008c04888d1279a2352011c97d117e233400b88df034e29c44c2401f874e007c45f892312fa427c4b688cd002e237c8008984803f024446888b90046024400c8011003e0e9c84f92af119a3c2c24288091162429c46a44858022007c00c8023002e23541c283a723964f342968485213e4aba145c28b01250a6e460829b0125121e71d82ef1ca5121649680171171120614890f088ff527c7278e270a0638b223dc50121510086109802082270d3c3199058812716c40498113070a2c22089cb051612044c8e5847f0a6a14cc23d8a4a88ff2c1423f89d509022b4c58490a710124f6c9ec8b01271e2bfa240cb0908fe03f424088092006432c26c8afa89032c1423f89d527b64f645808f2715fd11fe0498b0313aa2c142518b0908fe20248018fff022511fe9f0811288f701ec57f421d84de0872223c7c10f8e1f9c81e924e887b08f438b4435996602445a3442381222d0a210c0171179102e48f8091116d0f9647a809111650f8e5b3809115a10f161e28103020e37021e2cdeb021236721d4c12702360ea48ec43b3901650b459443a58dfa12321c4c28b1f460a021add0ef11c10d2629a853314a50cae29b93b4865312f46164327877e12ea192c6d30f250c5e29e8f6f23d64b5ca5142f18166278a131c263164d0bb62e1862d0dc24a62171d0291f0a155a170c31b02660c4a169c60921f105a629f816885a31f3c504426d802e02ca131cb5f0ffe2c62130c56f0abe11b4149846a82e705cc57a41cf88b2295a0e0cb5f15ca499c52d417395f229249338ad082df14f40b9816e835339ec1788eca82e73dbc97d92d709de0034917907882df14f47b794a309e641e40ac87a31e09059e171902882bb056c29e86d303b601fc18d8315060a44e20a5c6b5226d052621e84352355051e70a82ed1c2d04f696781cf120504e61448ebe821b0a7414d82171f49042e00a85ac81f3050c3b7905b030903a601c80370635038e0fe81f705a102ae618813907c5009e03991f880431b4418d4017802e00841c8915c802f005c048893d0043009c0ae8543002e05dc2cc857d012202ac0108c81130a332c62781b519be33140518cb70d16162c4478cbf0d8a128c31f85a107b2202440594690fce3f9406d83cb090a41242a78fc2814715f41c440218156009c0ae857d0122038c05194691b32036c07c83cb004232f425186410b4219f4404880b102a1f9c7df834901d2194c7d68cb481d305746cc8091197a132ca3480db072206d4071854302ee16642be8cab2462043c2a88cb5266604f2010c15d01c6028ca3480f90796036c6cc85430afa02440a3802107e618d4329810b195e25744b084a30c821684340867f10163f949df93a30d6a1afc35c80e9078a16d426d882104ee187c1118e0a82174f6c08685a8804304042be809100421684404880b0fce3efc7f293bf27461ad435c84f320920eb42d48caf12ba25840858ca2828f057407194690796036c6cc857d0122311c25185a10c82202440588150cfa1f9c7df8349028e194c7d68c44828f05746cc8091188e132ca3480db072206d4071854302ee16646219231021e1544622894d027b162c44780930d8a3ec496a40f982ba))) (q (q (ReplayFast.packedGroup 6 0x21747f28b19162e089432e93ac844b02448658863207a1c241d3898927b64f647858a4d16222c3c1128b148b3710dc2cd449182e21242171c2e105c5142611d85088a570c9c2954683886e1a0a008c1fb0021044617482e2815302a408844c18b8e1302195c16d0655038e07183a68f031ac443b45d183f21742010c34f004105761a8815c8e5709fc14a40a981520e9a21bc437074d197e96083a683fb07f435584d88c3f09f432f461184761842044c2590111164e12687808a9b147c30f439f8ad60e7a2a5c54b1ff912462c9854d0a9612422c9c5930db61cac834489b8aba263244cc041019d225e6ac888b9abe09f46c444cd83f617042e4864f099921fe35e884d08dd13062e185b7098121ee137802490ef0db425a4875854e1a8a143cd3d1b120a1c6af43c5878a36e46f181051d6d19ce027801e8c7b18f43398d9b02123742339c1071b51042e7a1810b0855155621286730aa921ce3e7828e90db005c57745d1812e016401243778aa20dda193c2530fa1032619385d1019206f2433ca27002e276a070c2a90251013602680e090c3345c69182eb1a3d21261a986b6906718e411a4825904a09141218e6c904b39d41208eb48f770fcc04347ab832a07b22d8c6190b611d0e1758e3e8e83482c9168f348c170fdc2ed860a874b2cdc59a8b2d16660e945974737904a3b3c6fe41f1812207c4660445d88ba3e5a38fc0370c8e06649484665900e3d2232ac07d24d518fe34789968c7b38c46d681031bb10c8633a83210b61174636484ec847f08fc99a452b8072236c111423f8f821f0c7a290031fca3fd411f44df8c9a17cc33d44dd82a60092264c09114b90bb62db82ec898716047db4479828613747998992879f1a3c96243b39616024461b43a98caa09d219dcc7d01222c9214ec5d106762942141d443266102ee2d581d88127024419f8a5880ab07dc2cc84bd01da02ec33b878d1066137c06580390bf6015414183a900c601f412b85ab09a218f47b080930b16194426182b280ab03b405d84df03c61e342fd803903ee166414e87071ec2021c2d5858b00aa14ac21382b38bb218fa14ec0bb0cee032c14d826901da02ec065878d077e1eac33b829b007220cc0fb81b3854e18ca05dc3b30cfa03b401c81f70992024400b8cc9198e1bf42c480bb28d62aac36d871f10ba3ce47f293bf0cba06cc69c4283897a07dc009801b029e0a742c588608367005c04884bd0b5605f40bd814f053a162c1d683cf198102ee1d9868f0992005c04884bd01da16240d9825d054e332463e8cbb0716164c6f78ee91aea11e405d41b3899216240fb8017012203b401c81b3199231f40d682b30c660dec14142b383ee12f40768039036616ac39b855f0ade15c40eb88490cca0aca39bc4bd01da00e40fb886703b21af44268762899307dc2648b35083a21dc5ad44c989920ecc25e80ed007207dc15181b30b560ab431984f10abe15bc332c2290d7a213423541b3818606cc9d744c981da1eec1d984c9018606cc9d782a70b5e370c75d869105123bb2264c1f7083a0ecc34487bb01da09d4159837b09922ccc58e8b370e6e2942264c4c910f62962264c4c914ba50dc59444c98af61d0c3a093bf0cca132413e8de10d2a253c75547bb81da00e40fb81b5072206e431943b3897a03b401c8873076609243dd4867897a04a40618866876712f40fb80ed007221cc43688750186219c0f1887f110e197478b807d05720dec1d948878c6e1a8a43ac4bd01da00e4439886d0e0a092403e80790d461974336887508523cdc39f837b076621fe5998a5916b621ee5ae92e128690ece1a483b3166e472c59a43b390ee15ec994939f076521de4898b5e90eb09243e782b690e7213410f85ef0d4521b625e8091002e331c2c48cc90dfa31f431b86a30cba2312433c74f1475218603e8f6090a7186426c48518122005c663484d8bea087c33b48498b3246f40fb80250c12011c236484786160c0488348458bb60fdc2ff938c814b09a405248438d320ada40bd23f02511ade40b842084ef09dc35b437184ee246200cc277003108be13b822e865309dc1b840938652024a1adc27706b50e2613b838884c3098404940ab8156024a0aec27702b919fe33f8092907f2454049452b8a56024a0e1c1c30125073e0e780928fdb09dc3f646dd84ee1b7241cc27722c120de13b893686c30d840494833925e024a0c5c2770315177e2ef8092905f09dc47b47b984ee1ee2416c27724dd20a613b8e68903f09dc8a243b984ee0ee20efc27703bd137e26f80928a0b1414049481ba6d6024a40cc8510125205697780928b4f169c04948019b42024a285c50b01251ffe67680928fa309dc3e847fd932a024a3eecbcf01251a7613b869c8fab09dc3ea43d184ee0f423e9c2771031036613b80d88f9f09dc97947c584ee21ca3d7c27710ed1eae3e280928b6316c404947a384ee2f023c6d0e701251dd613b90ee8edf42fc049475b84ee4fda3aad2d501251cfe13b92d08e63214c049472984ee4682392d32101251c8e8da80928e2f4d5c049471584ee4b72063c0c701251c4e95480928e0b09dc936470184ee49ea37fc8d701251b6692e80928d8b09dc60c46c384ee468a35fc2771f4d1af613b8f528d7709dc78446b984ee20ba338c67101250a4e1498092841b08340494215842a) (ReplayFast.packedGroup 6 0x2aac80187670e9a05dc048830d015a005c66487df10a2464c198833b034a4adc8ab837b121616d461a80750a550ea61a8842084bf40a427f404384be0a2c04580430d460a9c04d83a90552520c10e436b998e28a42558caa84bf0a2c045809b050e49fc40f94950fa620a418c845f0f0215cc1b582e70b9209d2021c6f30033189c317863700861c0442287e9007a1b9493f808b050e026c12f81650d7e006421b83ff0665097e313862f01360ee431b8701108a00f421b87e9004a097c1ee902910b60dac45c86be84bf026c18986bf0f261b741b58018808718bc31b828b043e1e8c12f80430629097e31784370c4e18dc3d1829b117e0b6412f48bf8c6e1e8c2f7821f0016006414d4197832e07b245dc7a126f1190e8518b64887b175c32182450c025064403843c861f00d404b830e8d0b1a147aa47eb84a61faa45cc6dd0f251f8e0f3805503d907860bb8f9b03c20a843f148b783ce1ea23cbc79701222ce21c5c8a70b5e024400b8cc907160cea459caad173a331c9338cca916329dc5b38bed24ce2fa2452c25310591d6e1b3875a91473b141448dce913f393c71682891b5522761829376912f1a6c34893050c05224e57b801717fd222e04d912081c30384351473780ce056238ac0390e29051e0a386ef0e6d214e28b84cf10a521f62bd8fe68e134c343848c7e90e310b4012486f80f21f42436c86d16422c7459486db0b5e2c9c7ff8a251fee218c5278533207a2c7c9ed807b13b121b64368b230a5a2ca42d791cb164d21b658e8b290db616bc59393cd144a0f74a5f8a4e8a9349c42a4889283670aa40d9483194a2005c55541af835e06b441841af835e2b6226ec195025105660ac84dc90b7004c00a93ef04e921660988572865b03741964011836a0e4449a801106e90d6e2c5835a90770d7c3a7483997d2024457a47f98c961c3a367c6d3074e1b2436782b307de13623e6c1f703f6022a3c8c24924d50c3651389db14560c345144789895612a42518b2b165a3f6c59747659a3a02022fcc5e90bf11c9e07d842a8daf00fc41c46938872187e18883dc893b127421a45f993b602c459645e18d1e03f4249438f871e332a0b3c7e902ce0f722acc3dd245e10e2295c46b10cd03d64f280f513cd14368b794948a0b1af423744ff86260f72266c86d17d111aea0e84ab274d10e639393008747233c0488978861f013c01240f5812203d44df81e910b64f3480080a9023e272a07ac30f012221bc4df8385279a3ffc8e580a910c614cc29692b7207a20ec4e593e1297e277c07a849b13c10c3e2bd8091070a27644df820323960cf429989d300fe20ea186c01721ee216a185c87d012221c213dc0670049097e13884d883e7180430f403183e61bac28b830b0062132c89185fb03ee159c26785190ab209ec35e807d0492097c3b284cd08e213643488618861707cc26580310bf6133c36b830f0062132c891845b005507ce0f986f3006207cc13d87750d7a0d3403e87f884f700c42fd84cb224607dc26789090a09097e2658d59112e0f5c13d403189fe00c4187830b03e7146442c40319abe13fc235830d060e0ba41f981f709a214346ac852b0f1207cc44585f904be105c6898d7b1a1636246c080310bc2228c21c8b750f21097e0f981f70f12222c6898d7b1b0a35b46b38d0b1b1200c42eb82451146190c30887911eba353c3a88799017a0b1c0c08091281d07ce0fb878903e60a4c32c87050492344c6bd8d851ace342c6a78031074604b404a825f03fd143627f889d005511ae6c88d5f1af614ac1f98d130d4e227c3e68f5d08d614340928d268a1b07dc26885170a1a106c38285f888d707dc26589cb08d636043c481071a1511ae44e803f08d6229444b88390cb21a4c03f80bd056d22966ac81f70526362445187891a15227623582048bf30194063452b805613fe28c850d0a5622742fc84fe913b3ae401c85190a1a227447392ea913b227401c81f709a20a6c452806904d20092452c5170a1a3ae420d8d27024e07b244ec46b0a2e143475c841b0246525444e820f04a613fc46c489d8a2e143475c841b024611ac01f92db1ab207dc3c483f3044216dc6af926b007e08842ea8d0b1a9e361411d924284f733fc13d8d5e88d712e423547f983da349a235c5670a2e1564286846b08da106c382829289f71fe427d8b488fd32114170813320520f722c3cea90fd23afa2c2c5870b0a2d6a18cc3191d0e0f7243bc22d0c31211618d855707b9006613a85b90b9200623adc75b0ae500ce019824310891fe627d80b113c918fe32785f50cf5167e0548b0c89fb126c3fc43dd81522c34625801707ba2df21cec385073a1f043e39003207a467c7fe44c18982140220ec2a301150ece2cf91130aa90896076874e8153024458b80911636089404883b3149a2b541c3841d101202a431f80db163212369948b0709fa2efa054cf0b162a19f4347868d16262c642bd86fd244e123458780a9162118fe048841d10120ecc5268b190122089456a93290a662c3c8488b1327be01ec4eb441d812208948538ad4876702441d94225812210741128a4c883b024458d83b3900a2c5a112c225074e1072112c09113ae08941608b1927da2c6a112c091163608940488b1b0722200413386fb163218fc7fe8b1310c640f49e48b16844b02441d990cb0e12)) (q (ReplayFast.packedGroup 6 0x1e0178007007e3b0c118867d018600a405e8e9d04763bdc0708764805300a476d81a10462030c0178007007e52747618d891b16022477b823b0fde3a72044c0291db6030c0178007007e36246c58088805300a476140079d86001c76d8029848a08e477b82511d39001e0178039025637cc7618dcb020608c40618173039a1fac97e82e90602383476680070122219c0f58e4e800f04b40fa802902060c2c0478f830e761d44003940f0092060404041cd805e04ac6f98ec31b96040c0b980c30bde3bdc91a8e9d00a606f64748e4e82e722446e58ec30462030c41687c50d7a0af43e884d713961b542fc412b846200bc0fb80c3009e00e4042812b061e3b0c0b98ef7082e00bc118812b1d8607dc18781731dee03840a64173818608c401c92e502ea013c04285411b12362c11d92ff1d39053601780c300724b940fb830f02ea013c04285410cfa36246c585ef06861024209860d02a214a48f78763004640b49eb86af09b104ae01780c3007236246c58ec305360a8474e823b04723bdc0448eda805f00bc095828b029a0994017812b051605cc7418ef7006a030c343915107e60e2411b417384b2053634385be825700bc76d808b05423a74041c323039900be7418ec3005e014c74e8233009249543c2877902e60a2c01a808b0136030c116402f82e60a2c01a808b013637cc76187cd1d06030c012812b0d423bdc12085ff029a020c24481811de21f4c0f787790f360b1c0488e4f005e0654706414d8482177406183f30972103493087b90c463bc2017c02f1b12362c3bb877d0f061d4c92b814d1d3a0bdc1d58eda82e70a2c0458ec31be619f40618ef5020e11f40b993a1037905ce04d8172845b08b40f784891de108b60618388837b288c04889e082cb0fcc909410b821627f2070c7010519030e06181271c9d030e07092730185038606182a30dd20a6a061c6e901863a740708ef1242e3bdc761823b0c020594080828b0d7a3da40de40e19d3a08b477b8ec304f237cc08a811b023a038414d42798bb6253a116ce9d018604041168e831d86022c1458233105e3e840f7422d8d423a740808ec3045a1ba46e5422d8e0a3bd421d802d0d2a3be411682390de63b6a116cf7105920014997879c82cb08b40b24265849a3a72116c6e90536372c76180c3020201f412482571ec63a7477b8ef1045a0b346f982a9023a1a8a116c0911c9e046c0938df30c0e3bd20decdf30236393a0b9c7711c9d030e06181658dd20a2a061c05502e6030c0b2877282e701540b980790ee505ce01c84bd0dd221fa061c0550f1a030c77b92290b1651943b940c39d86032c14d84bd0202186c35182a91be648d4061416590de01e43ee40c980721e4412485b7043d030e1518e9c810f228c77d4033916a0352004c6c300661cac327869f0be219ec0048329013e021c401920509ba0692043c4eb09d2222a004c6c300661cac327869b0d3e17c433d8d010502030c909800909d211b4445856f0dde1b8c36486d3037a16541ee9197045a0e6a004c0090d8600cc37780c30e56193c34d87b11a020a0401b826f0dc61bb429386f7232e009495b8086801300cc36180c30e56193c2f8867b1a02058c9e280090dc6170c0b288ff09620fc2061c0c901860592064c6c300661cac32785f10cf6340414080c902cb1b0c01987ab01a9030e36180330e56193c3d88d01050200dc03d816102c604bc0b48526813b07a406a40338d8600cc6a6827902ca027406141658c9619b4205869c818700cc36185f10cf6115413c84691a9a1a6c01e86ef0186136429386a90d9221640b240c383f244ec11a83e4813b17042e385c30be219ec23484550d8600cc13c8d4d007a1b8c11680c30e1e02742b981310049030e361869b0dde465c019890d0b8e170c371822d0dda030c0d28609025e05ca061c5c300661b0c9e283dd079a030c04b85e328d209921e6c5c7073705642634033807a1b0c2f881fb0c9e0dc404d867b08ce118422a84690d361a4440f80330b861b8c37786ed045a465c012812f02e64f141ee871d02b2079c2638e3a82e7134429092b7103a34e40b98091116100ce218837103f600f419981fd0d861bbc29386c907ba059474281b70b1a360c69f8d7d1b0e00cc6b7422d845a225a1a3c51910a50cc6090894284cb07a44a1423f807e086c3ea81f708fe026c1ee8063004a0c9ca128487026638da0d2c6d30d6a0694132823f124a22a459a89e516b60b041cd423f83d20ffc1988ae313c62d741c386fd047d0cc6198852d09090cc647786fd13ce0b04716426583d2024418680ad1b56525421881f104ca0cc45cd834719910cc6785852d101623bc7df83cc84cb24944549173198d06960d294950da61b8c35a8265012217a400b8851061a33fc6608cb31992130c23c866710aa2aac22487e502ee32a4434876b19750996a4a833104ca17e41868b33165a199c2548dcb0d3e371a132c33104ca21f45a588cb13cd0cc6a4a84fb166a27941608dba834b1b4c0d28331124a2cd44f28b5b16ae0b042bb8c608663069436986b506620ffe5998b3716621bf44274331834a1b4c37786b504ca15ec43e89e716b20b042968a3d259e23bc1bd8b290df606d4220837505421e9a132cb5504ca2d720d2c4310da61ad4048801703e221441868cc90986160423c884b10aa) (q (ReplayFast.packedGroup 6 0x2be47ff8863207a20e49e68f0b015251945794139844a024457b822714922be441c839107c604e457993cd0a9202a4a5f81db00f61872113c8390a6a08940488af911ca2bda112cbed15de13345b390f717d5087e01a80390515081e4288b3483ff3b04759823d04863a340648e6a83c300b474682411cc5058636f86e70dc60b9c12f415f8abe06d406c404b8ae215b42ae872b0516193c3d88d010d221a7c3c081c70012097c37a86e702be2f9c81f87ed0cf648140b1875b0096507c06a87f703d9057e39587810516071c004825f0dce1bd42b8855d0f62340426f804502be0d3c14580090f62340439581e102c213b43a041e18ae215b42ae801b03c1057e2b8856d0aba178c0af81e18eb615120e3c3190dde1a4a0e1c1e701a9064e35886a90631059e904816681eb0a2c1b8808a818f0fbc43b400380920f741d380f504ce0a54045869b0cea1a4433780031a3a47bc01a8551056e0ae41c88d630326031c3f4819904560c220ccc1fd09b5064e1d387bf0612418c917919709b5000e07a8267011619d41d3800306a607bc0ff400381ea099c04586910dea1a6c14a804907ba0d548f7819903260adc14b926b268a3ea46c38d8f1a7e356c0018d6081eb03d410381c30dde0d4c0cc83190efe0e4c45388f905aa164c12a41c381ea0f741c981c681eb081c024821f03c603d41458035038503d613681e301ea1a7c34d82250e561ef415282a103aa07844198aef15f2016c11383811dd1089e30e8838844b078c3df822481eb060418680f505e108960f183dd0c721eac2ac8556843f01241038e2d1c32044410f82910d361a447138e4d1ca2000e1208002843f0a2c8f7828b02ee24441d3874f0a3646ea063c69f0d2228fc09484811a3a031a103c1ff04da0124103821f0516197410dc66904c616bc14e83990f821f0c3e390031fca40f410d8b47071a2d7210fc12103d9086e9988b0714b9081e0ff83dd1c32044410d8dfb040e1ea210dc5e31e0208947c541ff87ba079c10d8e1902223e348cd8e370dde0bac71d41119c3238b41458dab0d361a447268e510bba09041d791d11e9101261ee84310cee1cc4145808b019a099c0ff804903da39347168e190482044410d81631f1a134c8cd8e37077a1bbc27587428437386445b8dfb040f1bbc17e8e52822320ec7c582df028d01261ee87310cee0a2c066808b04ce07fc024817509a200541ee820704da06c441d811107d6082614f81e0822316642a192ff033a16bc08882350d6a224c57c8feb15e9081e0f48e4d1c5a3864120877f07ba0fac1a9829f038f229c17c404987ba1cc433b828b0116099c0ff800104d60e9c33f81c7009208a41f541c782f2491416f85b30dde1b3c0e38438809301242a18d271c9a38b469486490a121b9c0d48e2283ff1bcc3758110800717747a4882110463d743bc91d30006442a0fac41d04b507be1c88267098220020f5c49d095224a20e6c20b053106f65968017086906a60bc884083430e0448b417383ce52620a6c6930012097a09ccaf715f22b448008af4825b19640a2412b889a1aec14d4105820a3bd2085c2890001041609c8dc6818736f41448eb0817b10e40049028816f32a400b8b2a812b06d41c88374811f05d401240898e561184045405d8352381a02dcbdb01222bb2026c3ef0a52017430c402f8b3e02a400b8c4a805b480476082331d0100a695b827a8003000472740078dfa4e72000c001018607b40f4818110ce001604880f513c500060008ef90d32000477c8ec31dea041c6f98e4f05623bb4061863903da07a476d83950d2a3bdc12284cd00fe122c2f0846a800300bc00080290cfa1c14351400180523bd40448dcb000204247614001800200b474e40018112372c003802f01863b0c14d82c90f3a1e6c396873924aa016c000800504a61f5c05b402d809a0224016404d8112372c0148ef5000e00bc33e80c31be6023c23e8105009a3a740fb80390492042a044c0291dea001c017828d1d863ab40448df3020e48da044c02f051a00a433e86a3005e00a412b814c81070d5c1c9402d85420a6a014c02f000e030c0148ead053600b404b80831d3a181404482571dee122477885db012a1a047b34095805e00a414d802d018600e4362408981063a74016804f1d8600a47568645053600bc01c80070186179430983f3081a3bdc77885db044e184421886d6810700bc0fb8029053600b4187804f0072030c6c48d8b049202f433192c2805b00a4756802f0072001c0618df3012a4e1c74e82492586092c1f9840d1dee3bc42ed926110423d7406491d280533b0c003802f005a0a346e580891d3a18140418253025637cc92b8103011e1e1439c80288257030c02781bc811300bc1468dcb00723b0c00380c304924b0c12583f3081a3bdc77885db24c2201c3cf8209054237ca041c02f005a0a346e58ec3000e18140418df302063da2041c02d00b61e0c3cc8ec31db6001c1528f6b1dd9016e76d80070646496c77682a51be500b601780391d861c1477b802d04a6092476d8e9d00b6020c6f9405b805e07fc3c58807040e3bec3948307247500b633e802f0e0a3bdc01c8ec30186087c10d85b90baa00b46f9805b129e3a7202dc0c9005d00b6027801f25ca0a8415292b70e7d00a6003802f018627e404880b700b600b421892391de1) (ReplayFast.packedGroup 6 0x32d203fc92516b601fc4898b3480ff2cd405488a900fe414459390cb115e218c2cf903d1e16047c5ab40a980fe2cd40e48171124a1b6c853880916b607047858b57023e4aec2cf407f924a02a403f88a9214e20245ad81e90a92092c5b2849f169212c4455407f924a02a459a81e3000a2d6c03f8b27115e432c2cf88fd10c501fe0548b5b03c600144928b3507463664a3488ab01b6128c223807f10123c2c9ed93d916ae2d2405b83cb0ca501fea3480db070a1f9c8018ffd0a9e447c05b948f00fe016a054cb3501522c9c1be8a5b02da0cfc5ad8535124a1b6c456882b0e4102a652d816d166a0cfc17888a9072202a440087230df60b3c49286a50f5a0c7a054c2f11152296c5ad81ed124a14d42c7816d166a1b6c05482bd00b6135403e88ab016e0f6c24f85a31012400c2a5906c85e307240f341b79dde39ec1798eca832f09ac11241938326065c0db8ec085d709a4439887485bf18dc89d82670e2e082c166866f232e16a216cc541016d0b3610b86750115015e26c850100ad0896045872b044a0cc43374299869e0c42112c08b0e5617242e685c1044a19ba14bc2790122291a116c25b0459062e145808b0136062c090821c850f0fcc3cb849904f50a0e0198be6805301cc014427f86fe12ea13dccbb01222d3a13cc83114c5099625c80b6847b0404a4a41e1825218f4002412d825a250a0e1d45b000506de3d28e9a834b16ac07a4197848a08f474641939db23acc11d8e90805b00b40f08e9a82d338641208e4c82bf392c72483f71c99056676a8ed707ee3b620a7cebf1d820fdc75e414d86b2357a089c4bf016d03d63a7868a80d701ac05b40d987ce02da002c30d0122279c4f289e305060012063c0a7103102f65cb809115bd028652a8091154902765a98091197d015e16c8376800b0014186405582a6162c0ac867f1eb500ce019855f0ad615942b8804d00aa119c02b872b0142057c06c81b7013a146c0e1405780aa19b42f9804d0eea1af431b875d0bb20b5434886d30a4e3d841f482490c31015601980550e8e0a2c25c87750bf6011c1ea828b02ba1f8c44f405580ae048402a821c80af00cc04c889880ab00cc04c8041019e1af4019809908b60134443868900aa0dc415481b7147501560908144809b1f34233828080870b641b74033806601542f9866d0d36010c3ba875d069e0b543698f6100fa0b32021c03300aa010c02b827f018e0f743c080bd052e0d4c02685e30f9d013601980550be619b4021828100ae09fc06383dd0f0202f414b83530dea176434d87b108b2340434884630aaa14041b4804d01ea04bc0b48fb1057644cc07681c281eb015c3c08297008a0a0443d40c781ea0db406340f58f9e006c36680c7869e053202ac0c70eea01540218033097a115c0188521089615cc2fd87750d420a6c32b875d069e0b3202ac0c70066010c07a80550536205c154888681eb031c2fd87750066010c3ae81a505aa109c238858b1ec201fc0f6889e818f010c145403380861af40198459051500ce02186bd0066015e680828b0f621e82025c53f1ccd00ce01980430d7a03d439582810e9217cc2b685630ad2157402583290eb60ee41d9836d0a9a1a3406381c7029a011437a8025025e3ea40b482bb07aa015c1e5854480971cac3a4826f013e1fe43c08193029a02740cb944f009500ce021803301eb1a6c3a4403380861d242b485630aba19342b68ae90066039c09486bd0e5609bc14087490be6158c2b486bd0bb21fe43fa888303261c1c1df920480671af4021872b05021d242f9856d0ac615a42ae83290eb60ee41b6854d0d1a031c0e3814d008a1bd4012812f1f521fdc019404388ca116c23382650086053c07a86bd0226022c1dc81638d1a09e2089c6bd08ce17dc1e085630ad2022c3c0831904be1b9c37a86f70c8d03d6132846708b609ec2dc85fb0bee17b41e480f501161a8c1b682a306320fac089816284f7010c2328467029e099422d827b01160a1c1dc427b88ce010c232826508b61dd43ae85630ad218dc1a786a30ca21a0c369807d1ec9010e132846708b6119402181f70eea17ec35e827b053214042b18569110e194497482d58c6e0d3c34142998d1a0a62166c1a50d050a6602186bd0c52116c23386a2850f1a34443427b8eba010e132846708b6010c2fb80430d521f34045809b0772242413cc6270d4509962338265050e00c626580311ec10996233845308ca15cc290877524fd098e7298e1905fa37ea11fc47f043a227c11f92da84ab2cdc00b8cc8849701ec05b4243826a04bc0e3423780fe02da11ac20b00b508ce2129167016d08b611a805a844f065442242258c06525209cc7db1a5d03964089330816f039405b883d165632b487b8caa81cb02440728b3f168204e436d83851fee14b41a481db167504e60488b41167e4f342cf40e59952024459e40a9867e0e7202dc22501222be441c805b100a292202dc13900b60894048883915f2432c4318fc120862b4443287c9207a0f944578f0b01522bcc29e8af71f9e08b49f083350b16039430e4139844a024457c88390272089c11983e3214e20247858af302ba2bac24a847a8467089c112809115f204e4a5e89d305824fb457b4227844a024457c86db070a20e45248a2515ed04e6112809104ce089c5248af70272478c116c2250122))))) (q (q (q (ReplayFast.packedGroup 6 0x8c4096869b0ffe022c10f829b0f9a1a5412282b5056e347408a830f010a05d40a892b70382068c423839281c303841228ed08473026c92f40e1848a0b441b580e11a32346c11c8d2086d71bc40b440e1846205a407080391d720b44290836b06e60bd433986a103c10dce0b482311ee61eea1b5c1db02d10bd60a8817503450b463798168851f1bdc3dd424584a205a671681690443091411082d105ea17d44528231051e0daa17ac37305a2088411882f5051a0daa17ac039048a22441688221053638dc6d58e5300a638b4122823105460a843518dd50e3e040c6fd811305ea1eec1bbc35107b90dce1688e2d04620afc09682a3113e026c351803f0666035a168c3731c5908861228231060200e43e892eb048a0c0411882210536099c168422184620914180803f044216dc716823124d60dce711823b1c990dc634f863c848b38b471d82451c990dae0eb82ab1baa075c09686ff1c5a09447268245048238ec12882ad025a0dac1b88d271ca20eac3428e4a86e338446ac865907561a8a1b5c29b1b56040c34f800483af17f41b780f6821b075c08643598e920a0c33b433f80e20194278433b884a07b20b8c053010903de19d835901ee1674453833f02e21b6c0d787091e350da637b8529010a08ca1b0c69b1d720a2a1adc0d925a50d6600b833f16390d26030806d02ee03b407a43438bee0c1219fc33b012221b2086c10d016d0ce606c849283db036424741018202524a042c1010109033e08080ce8103040404040d38202034a07fc10101fd07a608081e883cb04040f6412982020792002c129000901c603880048227044c002407d80fa0012032c0650009092e12580048197032c0024333897a0012198c4b70009046608c8004824b04940024117822e001208ec11d0009049e09380048247048c002406f80de0012078c0f1000903b6076800480c7018c0024115822a0012075c0eb000903be077800481830304002412182420012030c0610009078e0f1800480db01b400240e781ce001208dc11b000906ce0fd81b2825b04b4a4c412b889e04aa196c57909f9001e00b8006864b18fc1474317801a20ea184c5790b0902161f98084860b0fcc1ea40b7883602da16bc4ad016d0b2e25980b6852f103405b4295877e02da123c3c3016d01c603880b68467101405b41df880602da0edc635016d01f603e80b680ef01dc05b41d78c5602da0e0c419016d06e620980b682bb104405b406580ca02da034c069016d01d603a80b6826b14e405b410d87d202da07dc53f016d03e61d384d881ef21ac5c540ab996e02445a540a389922aba03dc58906c101e629880f880b31f3408640438d8e4cc2004c2531c75001e2be807f000e069c02c80090cfa1a3c346804300f201ec24d83c7076a168406d80b71012202c7a289ad1fc20dec32a881a80f3001c004868d00b201fc2c5850b006606e425e807906f6457405181e71a521a443c987630a05028e82981530a3501e60d3857d012242ac93a888120f62aba004c059000e069c03f857d012201e4021800906f642ac93a8fe1155e3d1440492270495002603f800700f2010c02c857d001201ec24d80a3278d0026265858b0a1600cc25e8009056a0aec1e8811b08de0a0c69481d701a9002601982510d461e4c00491828147069c2be841f09361e1c2d080db10160cc415c407b81220cfa03cc059000e069c2cb880f09622ba49c484b701e214442ad856d016e14cc9f388091e8a3f841bd83cf0572017c13381df102d016600381a700fe15f4048800500b20dec93a910d00863f843478f45101216849ed8827092e08cc65b405983d20014003807f00b2010c251832c80b3001403c867d00b202b46d583d10a1901668ae82670e461d548f182b901ee01642cb84cb0a76091c00191eb01f604d416e8fa901564bfa03cc07f0fb2010c3478e508087024487b8cbe800f024446e807f12561b6c29d800704ce01e414b8fc50a6a514c40491cb16fa400c1bd86d3059a452c3918725008640fc822867d05ae251402283050572174414a4079800e01e4051811f03b601ec0f440a384ce0d5c00180a306a61bbc18b8f6f1ebe226ca5092fc8147024471d8eb31d4a07a408082cb0f323d7440987cb1b7e0a4c0004079800e14ec04888dd00fe0cd40ae831f00f2028c002407980f201ec0ed407981222df419c807900b50576133850b111e19dca5f83a103d20a6c045822100ce031433f87372281001e29d892b012223740ae8b7d28a6298c003858b111e00cc1ad8325207e13bc19a86c90dd6065418491970665001e03f831f098a1d1400381c100090c962c58033207e13bc37781951c75057603f815d052e14d400384c500660c9219fd0f7196d0cc64d68266864718ec05b431f812206f425d430d80f20012185c6890d45027e8238e08803f193c04f801f054a24d413a40578aa2193402b41d59b8a39f41428ebc83a7074c0ea42fd8e0a0a2a17bc3f71c5d075e13785f5050200e4416871500c616b42a882d7126a0dcc094845d106e13d20eac1d503ae13c2179c423195d0bc659684a916650af66e2810b1d79081e760810b1b91081625584a7086902a6102814480ff02a4002807f0122081c4548cc7124a22cc94081c18a66092a054c07f012224946638207115204041c78549221a0dac25488ab271e) (ReplayFast.packedGroup 6 0x25c403f80070b0607a40bb82110c5a03dc1bd8cc9219621747df87b71fca2d3403d4027801600bc04880070a5e01fc87a8c4b12e2009495b815101ee0c340f49107059e11d4664400b805e0244003852f00fe43d4625897128b6002c070802700b5002e05680130016021404880070a5e01fc87a8c4b12e200bc2a1869700f102b60178077861a04b2028c2a7011500be003802101222aac13c852d2502028a003c021012200bc55582791552001c07b90cf155d00be048802f1982014403b80798b9e249a03bc09112e205dc136807300ee4adc108407784da024403f815b01ee095423a82cf0da61cf2028c091005e3304028892704da016c84f94bf08860d4490b86e124d6064a028c0910b8a00be2a1802f01ee01fc0038091198a005c87b8b98805f005c0488c1f035a15f403f8703005e01dc87e91930276029c03c80ad1012202c3da8fe521f24eb435a865d0536014412e874b06c502b62c793290b4213dc0a44079863e433c055407780fe1c0c0d683570afa005c2c7875f1f7e1da47a2880b10ae4ca42d093ad09ee1054219831f04fe3f82028c3dd053609741b182cf0f2900be00380f7027a14cc14a879322d6460a010c1810042005c0f3812d00423f144058fbf10123d1400b857d012200bc02880f7035e42240e280a700ee082c5418b7c80ef14d4145865d273e01fa028c07f0042060400b81e7005e099c71380071c5a34941188fc510163f94404857d0b1e024402881f11732069c3f983f507761e3a028cfc510163efc29a80170122050c9c190f5037e031c5be402f8042060400b81e71f8a203482d880b00fe26b401780f7000e07c40b68888805f01fc7e2880b1f7e14d48c9939f051238b2010c0770302008401a802f03ca3ee2017c07700fe008401c803b006e05b403c809100de01c402d832b0eb226b418f91831982050c4468dff050a3802010c07700f2249c0c0802103ca02b46d583d101b9008603b80210242048c00f8e2c804301e4493809101da05b403f807712e2037c29b8051020e06f405a89ad1b5622343ac81271982061c0c481851b8e14ec0178335027618dc14380210da60de437c410780f2249c04889710302041c07b8d39036a4eec2d5410782da01fc2c48079124e02440d68835178a041c7ef405182da01dc03f858900f2249c048818100b61eec19580510eb234e47df89ad01ee43f4841831f106a041e09d802f28e2330206fc07f00ee01e4493807d00b60d04070807d00b603ec09380df020e141414541078d3603f4016805f006602da07ec5f51059037e02d8091037a02d43338dbb1b7e000437987ed1b9249ac11d8db480ef01fc2c48079124e024403b805b01fa03b40838121024e042c0b68341027e04240a18141198200bc29d94710da613cc0de9045075a156c2ae880101ee06b438181450466123c65d8591083e095486580df10ba1d5c3fd84f7031105160c087bb0e6a3f6465d413f80fe00e4038821f0e560cac32e82670eb203dc7f2857e821701e449380fd01da01dc09d80370213016c03f8079124e06041a081830eb23efc87e80f71a720e440be817b0bbd041e03b812c81fb01dc02d8181015f0794070407780f2249c0488181015e079406e80fd1976041c10f807709421a7c7254107809e0794048897103ba040415580b30646082c1a7822c81bb01fc04891cd01ee38b46ea810323261d7c80190cb04a902be03c8927012225c4076806f00fa018c29b80af024203040d240af812201e4493816d00fe16244b880dd03a602bc319839104aa03dc0598475035a3f7c10582cf02760a6206ec09112e21d3c01280af816609a440a4079830207240f380791c5a007c34f810b028a1ebc6d54079830207240f3816b034e038402d807900fa14dc05781eb1fbd02be0c081c903ce03840488e2d00f20b143ce877b00b604fc0a08c4b0402082c70c4079830207240f38e2d01222214660816b034e02bc7258079020e042402781cb1b561db401a91ef1f7e04042c581bf026a0a548aa40af830207240f380e100b638b40488885198203746d580af020632cc6ea858b009e0914106820b02020a5c09a82d709de178c07f424581c238640e783bd1c91037604881a7014e03740f5c58900fd03760e2875f1e8a172c8d740798122125c03c820506b607aa03cc1810392079c24b863d006a038402d816b034e024421882451976128406e8bc3064637446ed80790cee0b1c6608ddd0f3a0a542eb8f57076e375a122c33b084a3f64080423f895609ea109c0410705078622c83d2838300948e480fe83471a3c39341698a2a149405b411584c604cc8cd40d381e20012067c08b08ce1caa054c523016d007e00f894301aa0454096807d00ee026a00fc0a9022a04b4069801f293201f41e88e4b020e375200fc06b00721c5403e809b03c20a0c00f409b8136033a069c115025a227c0a2803f0136033c03e40a9822a04b406981690152227a0b4c12d022a034c1929499047a01f2069c94301aa026c01a80d300f9045609681690346250c10e864f0cf618c408a41a382d204b40e0889f047e068c01f821307a507060b483250bea526401f83d3034505a60b4803303471c140af416981aa0874233869b02bd04b6070805a822b17cc0af40e18462038412281690d361a5414d81150b7e0ada08ac16901c2)) (q (ReplayFast.packedGroup 6 0x10c14b407381160f5c39540479a5214a2021c0310086011c092806c808f00c4023804100db1a7c14540438062010c03680410e5501b6039808a8087099c0214045839a02d2021c0bf001a01140188003062e070c021817d00d902fe01d80450062073c1e985bb0bee0b9c18c40b584c60f72023c073008d01160228073016a011e01881cf008d02d6091804500e601e6018828a80e717cc0f040478516022c020823880871b4c1a14031808600c42fd87eb008e48e40a280730665011e2fd80430fd600c402381451dad011e0218031028a17ec02187eb006201cc2fd80430fd63dbc12482570462011c03e83d3019610c433b829b0d4600047488eb30b4a0aa46f340558a5215cc1b3816a806301e40218f6f02b60154225845708b611642fd8047006207dc199826505360c1403380b503d203440bb81d30f0202fc1a2866a81a307a42cc81d30ae501e60218f6f06a6056c02a845b0bf6011c03c86370ffa1a0a02ac0431ede08dc0218f6f02b604dc06885fb008e07dc182907500ce015209bc67702b503460ad867701a103e62cc856103d2032c23840d18086056c0b18f6f008e17ec0fb835302f20c140b2858b0d92019c0b680f9019619fc8a081e904ae166488386a301a204da0bcc043046e3dba0b6c16308e2109c07c415b80863dbc2fd804707a608da05ac04307ba17ec0238f6f075a0c3412482370fd60f4c05a849708b2056c9ec8533101a438c0c283fb07be38b400085091c45056e810813a816b0c3411b82571c9602b433b8fdc808705b48918043023e17ec02383d3016a07a412540b582da448c021815b0da60d4418a94650aba17ec02383d3026a082c290803103ee05dc40081790a46176436f86e50c2a48e405a830a808705b402380430212038c09d83090a6a05ec07b893101bd05ee105805b02fa02bc0bd40438416016c19e807f0312037402180a2805700ac07680c10e9e01940124189a0ae01fa0c1c17b01ed05f60f380e082f70e4469c80ed0a8a05f42ef416d82da1f8c105812c82f31be40ef852882db082c29080470bf600c40fb807902f605e414b824b00d2060c0ca92fd02a206340b6867f06d210a423886710bb1060e0fb804702f605e403481b904960a5c2fd8079041614840188189052619fc351817506d244fc0c185d2831305e40dc829702f617ec0238079041607dc42684710e8e109c214801d112a0c041838682830f07a4070418587fa13e420041798bf6011c0bc418383a607a20c0d21d0d6505ee22b846508c6162c0bd829b24521a8c15487bc82f717ec0238305049505b62fd804700f20bd40b64179a97e0c120b6c5fb008e01e40fb802502f200741828c09243a4bf4824416b8d5a12d2003c00705e1055e003821a829b001c3c4414b800e182a0a4c0070749051e0038668828b001c14e40b9800e02e20a1c007117905060038b2e827f001c5aa413d800e296209dc0071665042e0038b588213001c5964107800e2cc2071c00714a1037e0038b3681bb001c5ae40c7800e2b6205ac6910d36169c2d840b383d2392a056c4a1047d02460f28e4a80f707940a34075800e01d203cc2d90a7a0c1203ac29d1c7501ce0f28e3a807f00fc92f401d80ea0072036c1cd00b501861058197039a1b2c3308553232d00be03e812c805703b400240278b5601ac278401d80d2009200bc26924bd003e00e800f24be0a02005c26701ed001e0138017005e001c1a8865f0016024412a8075005603dc17f8056805700bc0038351002e01fc23a90cb059e21740a58314800f09b403f8091000e06ac5be400780fe001c66f80b2802f04ec03f802f0122005c4b880b302ae054401580f700e6015e0bb82108057024403f90fd0ebe3d148018a83219609544934017802e009e005802f049607a4010c2370259002e010800b000e3c2c4058f39002e00bc2a1852f00fe43d42c183dd0a420d4407180ad004e016c0c781951ac6015c03c802b0b6e20b440e40578042002c003852f00fe43d41ee8f0b10163ce42c1802f06a2038c056811b00da005c6b18061032a063c01385210a86029402b826725fe357414d4057800e3c2c40487b5002e14bc03f809101ee06bc986939f259e197435a87130629009e186802e8043002c00b80070a5e01fc87a802f0042024425581e91c96038402d83530c6e393471d869f0d320d2c0008e510f66175c332400b801600bc04880070a5e01fc87a8c4b06a214844b88543004e016c0c7819500ae01e42db882d0316207434d814c80f301e438280c9032501e618d818b0a4e193c1124057805e002c0ca818f00f2009c02d8091000e14bc03f90f518960d4429089710a8601ec10a8217010a046c09080a5016a031c14d80dd256e015c4b1802481bb00bc04880070a5e01fc87a8c4b06a2009c005807912e201ec10a808503c6249c07b82d31991031e134826b004a149c26c82db062902d63068fa90325029626885670ad60294012407b832a063c02d83510a42150c18d8311032e1b440fe881d09a201ec012808504d20304395407b832a00d40154079804e016c005802f0122001c297807f21ea312c1a88521005e150c00384d3032a014c0c992291ee61bac35340738b7a249a013c02f00e6019c013407380e600ba013c00b0122001c297807f21ea312c0178027061a006c01783510122) (q (ReplayFast.packedGroup 6 0x1c2c07b40bb86da03da05cc27101ed02d60da80f6812f0dd407b408f86ca03da043c39101ed021631b805a80f3358c070404f84ca004c02780410462033400881710d4200b2027c231009e004c02080cd00220a3413281711085013e0208013019a0044027808504c9010600980410cf20a2c03c80130082083c02d82190bde004413281e502e202060ce819280f30104009820f00b617bc1104041808201e4027801300221a7c257829b04d203fa03cc0790022375471681031b5501060098041050201e400980430cee151c14d826900720d7c05d40798d42004c3fe82810cee0a2c021830304ca12bc00881e503d216642ec819f032a0674388840700f2460c34185c327a101e62a18011107e082c02e406f86a605d48a081530a520bb4203405d8dee021200dc52105d20d3c37386f50035004e34f807f00f20044145821f00260f741118729064e0004043893905f61b0417780c3111e227408382c11c01004e10f8079092e004402e812b04ca00cc34c854708e615d42c5801303ca227a009c28b0e0a081c15e83f9043e0174000807f01ee0a6c12e8281010219cc047801304e60214118824904ee0dec04b813b00de24c412a40978bae0b046f292411d19023e13a80250b72019c416408181ee0a2c0a8902d0d72135c09f810706fa232202ec29b050209bc44f81e903ca017495b876080f31ebc04483d10f5e03244214073828204ec09c91e680230ccc008406f81ee1c0c09d81af2596479a025c14f1b863bac774814b1dcd011633b8044808f05f403e805a8023020403c8359008e00cc237804b011a01f4186806f00761c543f1801100e5023602d80fd241a39fc0ea83f702d2092c69c817c8103011c019807908de012c040808d011e016c07e920d1cfe075405c8dbb048236c2047c079008e00cc237808101ce0014025807d061a1f8c01d408186521f3c07e8249061a1a4415b80ed02e501e602380330096048403c40478cee011a039c073061a03f203cc12d02be01f2039c17d00b6007c725807d05ee38ca02ec391036a1c6c319404da79a042a025c69b008e012c026812104390136382804680970bf4023c0cb008b01e4237403b9cfe07541fb920c805703ec086402787da03ac247401b8dee0ddc0404017807600c400b85210005005e00b801b006200b4021801b024a012c00b82310062065c0fc80530bb2009c02285c300564bfc02380730e56090c01280c10006020436983a8808f08c4025802b00a64bfc018819703f2176413486d90c8205d40be4045863a005a013c5250a2e185c013402b8062134426586d900e5009e294836904664a9c1e980f12741006e0218125002e00ec00d80270062065c02685d9019e09a40258231037248a4265802b09b2011414786f7011e0e5a022c6f31a6500ae2c584cb0d9201242908faf051d009e0188197009a033c134804b0462183c26c8053037248a401287bb02a61b24824401b8076010c0929214802f00c400d8017056a0aec3aa805b004e00ec12c86730dd60b8417183dc804f016c00d8017056a09a415d85eb0086049401881970d4608b401d804f0cee18941e98135046608dc03e85d9068e190407f81290b2e14a437791a50089005e015801b00b6010c0928031032e00ec02384cb004e005c1e982810e5604d411982690bb21902013c4cb0076166402181250062065c067804d0fe209a42d5805d04b2009c30692a70565017602180558cee1a8a023c03b0b32010c0928031032e01cc91483051e9a07ec13486a3068e0574119806b08c611442d5802503620152015c01b00b6010c0928031007600ac145872b054a011c1e9807d046e04a41b84047806200ac020c677051500ae0188017019e099c1c9402789c2138c42240178076010c09283d323de01f400b82b68037010c0928031032e07e4013803b00560a7c039872b019e132c1e981351a3a08cc02d823700fa04a492f801b0bb205fc023402b804e04dc0fc8043024a00c40cb805b045608a426c84cf02b6010402e826904ce0a4401286a3049e00ac0978131012e1cbc232850f0a3e147407c8d2a812f3d3417c815507b9017609281f909b2033c15c80970ba2497c08b81d703fa0b6c08a83dc808300c40cb81f904561364267822905161cac1348267049a00ac0dd920700820be41ee40418a42144c45d402b908a07f402e861e804f04dc0fc8043024a00c40cb805b045608a426c8027053e0e4404580730e56033c32e802b01820104354814480830aac14f872b0082049406783d3067201cc0fc822b09b2133c2cc80bf049a02d20a2c1f904561364358824d04bd00ae02083d30062065c0fc84d90086497c012802b03c605140aa8156828b441c16d8156804f010c0928031032e07e411584d902d60514355803b045207e4018802502c6441c0b28026828b05ac1158043024a00c40cb81f909b2056c400814500760934903884482c707e40ee81d302c505ae07982690571058e0fc863301da0a8492f872a804f07e401880cf048e09a4150802682b700c435886a9028b06dc1ee824d062504de0fc8043024a04dc02d822b071614044004137826e08ac02d413786f607e402181250062065c26c805b0452229c133836f0a020b74109872a824b17cc2f686a28133026492f40bf8082497c04c842e816b139427388448087) (ReplayFast.packedGroup 6 0x3403680d3004900a61258046804b0034036813b0047004c72540218c86043a00fc001113e526419280d4803b126c72540138002004a00dc80b0fc220243f383c7221e19f41ec86a3016e19741d6832c803308d41ee40138212126c0a0401181be031c2a4813a801b04840088013001a1cac14d825301f90036000801300221bcc0ce81210502049c00c87ed045e0c9432784d90be600ec03e800d011900660908127002a0a0408d828b043e081c3518253003e0a9c35e8169067e49a2009c0110de61b9c0ce8121024e046c009826900320a2c10f86a304a61a341aa8059030215c40d981e680330004135800b0de61bd437786910cea0c9400b800d05aa000a006c00d005a016a006c05324d6170c01587bb001a00dca5281c680271cac14d82530d22006a008c11b0242049c00980110d22007400081270242046c00980110cea19bc348869b0502169c192800b04d2042c116829f003203e41ee40198502042c00980170032149c025802a803321143f48683084203a4012853b2405004609381210236004c008828b0536087c00580190d2a0d8431381db0de21b9412b802080330484093829b0016042c135828b00621a8c09b868d00960a0403e824b01f6131c05b83dd0a46149c37c4013802a004c00c828b043e081c00f807d01f620b435e80a911b5007e000828b07ee0af42fd83d280330004348822f00320c94327867b0be217cc12f88450fd204bc01d80bb011e00dc03280ea8033006439540118002048408d80111272165434883250033032415b40118242049c08d801905160a6c10f800b0216007c008869506c2189c0ed86f10dca0086128852100b20aec267808303c60a3a008c29b00160a2c35181370546004200fc00b0c6e092409b8010803b1cac15b82490035006634880170d36049c00c815900f900660008121024e046c02d801b064a002c116810b053e006200dc0170502169c39582b71a3a00e4975879100be02947ac852100561c441474019904a3b8200ac0010b0e39fc192810480233a4c6f48eb51dc20f1491a40018022006400080448023007c00c80150002004433b87cd00421a3c3468689015a03ec00e80af03ca016c035867f00461d3c00d81f5005200c4146820f04c21a0c04181348037006433b87cd0042004400f868f015a0074057805b00d619fc26880cd0036094c02440298032004400e80af00b60794010801f0d1e02b400a867701f607d480f8031029a04ea011c0190042004400f868f015a0074057805b00d6079433b87cd018a033400a80011142070200ec0190042004400f868f015a000400a867701f61a2434687cd019a08dc02d8079003a228415481dd01160674018865b0081007600c86770f9a03140108011003e1a3c056801d046e016c03c817500d2005406680f509e20ab404040218002004400c80150cee024400f80210a86031406687cd016616ac34482b1010e0144018826103b206740ca91830046441c6128117042e1a0a011c0010022006400a86770122031406687cd016616ac00f802105620144018826103b20ab433f80670102016a010c001002200640598599002a19dc04887cd019a150c0ee839f004600a43b181b103a600c409881a9004100a600c86770002004405980150122008c00f80c5019a10c439981b3055e042c7638efd1d5e3bfc74f85d7047607ca011c019016a002c00c8001012e022c018802280430674116401f802a000402a8019803200540108029033a08dc02d801f03fd008600c80210053007c00881e51c59007e000801900220afc02d823703ca007a00cc07f00660054000801100520f740a782c1027612ac9ee80b3101602447f281770032030c081819d032a0f4404f871508dd00a601980150002053c03f800100220afc160805b028604ec25593dd0166202c7f280191c96079408180f30051006603f8011058204ec2bd803300021c0c38c80190cba09f4237809b1d51010684b80b6803300e401a8e7e802b186c0008011002a166431b862f03b6016c057854300323afc25580ad0fbe0de46af869b228e017200cc01100fe0b0c48580ad00e5005600881e901c20212009c69b0dd60062000c001009e016a000c0150082004c04484610f9a113c22f80cd018a010c0088067004a1344000819d03d206540cf80d120a6441c31b87810d62022c9e8820f0252033a000c0150082004c0628461019a022425787cd00ce00941ee806f04ae094c14682491c5a00047138e231c9a10f471d406f89a204541a987a9033604cc43086e300dd0056020801301120f7413280cd002207940808053002a179c03a80f700f63e44131407583ca094c03a40898082004c0088089019a082c132810100a60d3c07bc6a104b50226009820b0112010423087cd019a00441a680f703d2019c0e98637041208b207bc0130082031406684610f9a019ca2d80248087004c021408d811a03da02bc05701ed05162d480f682730b7c07b413786ae0baa09ac19901ed04c61ab8160805300a407b412f86ae059a096c16f01ed04ae0f780f6812b025407b412986ae2122092c357028d045e1ab86b6821b52dc07b410b86ae0e2a083cd9901ed040ea3480f681ff103c07b40f986ae0be2075c38301ed039e3aa80f6819f166c07b40cba39a03da061cf1301ed030695b80f6817f)))) (q (q (ReplayFast.packedGroup 5 0x1fc009800d021650dc00b832f0156028c9ed82e50a86202419a8337067a3d141ee805b2086018449581950d2d005e000807f001a50dc002857b03423f8c02d8205095208dc050400d8002001403f8013001e00341ee800b032e1cac04582cd028a1a7c3488017005608140598e4b010e05ac3b8401380020b0446593ed01550036000807f000a0ba4001823d05821cac465800d0516039405c80a1033a06541ae867a801b000411e801e800b0004002811d0046007421a800d1c9603c41434005803a037400e800d004a032c865885f20b60014089800d00261f7c1a4813d01264382002c001001a1f7c002843500460a1c7254005801a0cc400280350e1a00a40ec856f004d009600e892700020034070805b00fa009413d83310d1e446c002842d006a035c00b863702bd009600680e100b601f400983db092214bc29b813f027a047c03f93cd07b90076000800d003a02ac01782f3004a12ec070805b00fa127c2a44025800200c400e802f05e602ac00680e100b601f424f92251012400c012403181b603b4000801d0156004c25d8387006100be07880010662007443c8013001a001401a80e100b60c3403180a10052464425d40298e1a03d200ec00d003a0cc40708e4b00b6129403e401d8052007405e802f013900c60e88809091a01fa017d16d004500a600e8579001a03b40658029013a141c0114029801a03b43a783310d1e001401a91a90855008e006802e803b00a401180db001a007400281130a662d9440690e326be126c85a801301960df42ed80db001a00140898b6510163f9403f8703275a197421f829b1b76370c14f894f1b4d00a601180db001a007400281130a662d9440690e326be0ec424d90b50bb60f6c20f88090fce120c2ff802902fa007c02d86211042208c40387830ef21e7c9298f030592384c1248e20803b0034091801c8047126c0068021004500b60e480108027004c014c00d00ed004e09d80e30026031c93380de8047044c7254013800204ec0718535002604240068023092e04648f988092006037c012d0cb0195008e000813b01c614d400980a7028604240068023004a0504077874f006a068a012cb65101a438c40587e110121f9c2528579083e0644222867d0cba0f8435140238276003401180130286003407781ed0e9e00d4032887080270094006802d000a004c06d802901a60502014c00102760424010807d049601c40148125030500b6000813b02120034198811302822d94010880901b6400c03f80df178e432c06580c6804b003400f80248027000409d8109000a005400984a501de00a2012c0250416016c00680e0804b) (ReplayFast.packedGroup 4 0x2200ac00108ee0522006c001000604ec08493db000900260008003021204ec2bc841f001a003c16c80050012037c40587e12196040c043800b01ce036c3b7895b0035003e00080050006042409d80b316ca20248018015001e050200ac00301be432c07f400f8002000c084813b16ca202480180050166003406f802101b6432c081400d81220012004c001047a0052001c07f0002005c001800d000a003c00480dd0702391c75d81e50586016c1a993cd07ba065403040178002000c0068009000a037421a8309002e07949e68fe703420f741bb86b500b6082c1134017801203740018017115e0f7200bc00101c2016c0018637001a0014007800904160d3c0308083045a044471d803d05560264a27809280070034001805b000203840058005001e07a40f28599010e040c0bb809501e615a405f80130a860c82009c001011600fc14d400d80020024002823d058236ec058843480070034001834f02710036004820b07ba4f3406e4009800a01fc009800d03ee006400b801d041e002409581e8803b0064006800500fe004c02d800b01c202bc0f4801d010e02541ee812d0df648cc026401d800a02bc0fb82150182001402b81868033005c000807f021615ec002820305ca02aa00bc00d000a01fc0098337067a0062006c001000a)) (q (ReplayFast.packedGroup 2 0x340f28003000e0024165810902762d94404900301be0044865810c801b000400380090596000c084813b16ca202480180df001a432c083400d80060044003c0010006001c0024009800600140078009028203642f080b280130014059800100060424002800910c640f49ed813a8013000c00680150cfa) (q (ReplayFast.packedGroup 1 0x15e47f1800100060424002800d0282001c01680c70276003c33e8009010e01fc9ed880b0fc221a40b5800b0d3e004a007c00100060524006c001000a) (ReplayFast.packedGroup 0 0x10006042406f80070276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31390 : (runProg 6 (evenMask 217) (s31390,get4 s31390 0) p31390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h68 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u23 := (R u87 Z1148 87)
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
  have good : Claims4 f s31390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,(R Z4794 u112 112),Z904,Z904⟩,⟨(R Z1863 u4 4),(R (R Z5411 u112 112) u127 127),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨(R u49 Z2579 49),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u68 Z188 68),Z4020,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1102,Z4953,Z1102,Z1102⟩,⟨Z2012,(R (R Z5716 u96 96) u127 127),Z2012,Z2012⟩,⟨Z2804,(R (R Z7456 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z353,(R Z4308 u126 126),Z353,Z353⟩,⟨Z1335,(R Z5094 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2219 43),(R (R Z6068 u30 30) u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u45 Z3113 45)⟩,⟨⟨Z565,(R (R Z4586 u96 96) u127 127),Z565,Z565⟩,⟨Z1576,Z5239,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z4860 u96 96),Z933,Z933⟩,⟨(R u45 Z1904 45),(R (R Z5472 u96 96) u127 127),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7308 u16 16) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1186 87),(R Z5011 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2056,(R (R Z5752 u126 126) u127 127),Z2056,Z2056⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4431 u96 96),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u27 Z1364 27),(R Z5140 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2237 107),(R Z6254 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z611 68),(R Z4656 u112 112),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1678,Z5279,Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),Z6897,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R (R Z4896 u112 112) u126 126),Z1002,Z1002⟩,⟨Z1964,(R Z5607 u127 127),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z7356 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z276,(R Z4156 u78 78),Z276,Z276⟩,⟨Z1215,(R Z5040 u126 126),Z1215,Z1215⟩,⟨(R Z2097 u112 112),(R (R Z5774 u96 96) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2965,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z471,(R Z4516 u96 96),Z471,Z471⟩,⟨(R u27 Z1421 27),(R (R Z5164 u78 78) u127 127),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2277 107),Z6318,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3382⟩,⟨⟨(R Z693 u16 16),Z4734,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,Z5319,Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z6995,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1064 u23 23),Z4924,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1985,Z5632,Z1985,Z1985⟩,⟨Z2743,Z7401,Z2743,Z2743⟩⟩,⟨⟨(R Z323 u23 23),Z4220,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1302 u91 91),(R Z5067 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2195,(R Z5826 u126 126),Z2195,Z2195⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7743,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4559 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1490 u30 30),Z5193,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2319 109),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z776,(R Z4761 u78 78),Z776,Z776⟩,⟨(R u43 Z1801 43),(R Z5371 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z4811 u126 126),Z908,Z908⟩,⟨(R u68 Z1873 68),(R Z5441 u126 126),(R u68 Z1873 68),(R u68 Z1873 68)⟩,⟨(R u113 Z2602 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u68 Z192 68),(R Z4044 u126 126),(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1111,(R Z4981 u96 96),Z1111,Z1111⟩,⟨Z2021,(R Z5724 u127 127),Z2021,Z2021⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7492 u30 30) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z369,(R Z4312 u127 127),Z369,Z369⟩,⟨Z1343,(R (R Z5101 u78 78) u127 127),Z1343,Z1343⟩,⟨(R u43 Z2224 43),Z6114,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z4596,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u27 Z1584 27),(R Z5246 u127 127),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2339 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z968 87),(R (R Z4866 u96 96) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1925 109),(R Z5492 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2661 120),(R Z7326 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z249,(R Z4114 u126 126),Z249,Z249⟩,⟨(R u87 Z1190 87),(R Z5015 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2064,(R (R Z5756 u96 96) u112 112),Z2064,Z2064⟩,⟨(R u113 Z2924 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4450 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1371 27),(R (R Z5147 u78 78) u127 127),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2241 107),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3317⟩,⟨⟨(R u45 Z625 45),(R Z4676 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5290 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u68 Z1018 68),(R Z4905 u78 78),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1969,(R Z5611 u96 96),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5046 u127 127),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5782 u96 96) u112 112) u127 127),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z2975 124),(R (R Z7688 u30 30) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z477,Z4532,Z477,Z477⟩,⟨Z1430,(R (R Z5170 u78 78) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z6356 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3394⟩,⟨⟨Z724,(R Z4741 u96 96),Z724,Z724⟩,⟨Z1774,(R Z5326 u127 127),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z3966 u126 126),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u87 Z1071 87),Z4931,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1989,(R Z5638 u112 112),Z1989,Z1989⟩,⟨(R Z2756 u56 56),(R Z7424 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z330,(R Z4236 u112 112),Z330,Z330⟩,⟨Z1307,(R Z5073 u78 78),Z1307,Z1307⟩,⟨Z2200,(R (R Z5837 u126 126) u127 127),Z2200,Z2200⟩,⟨(R u124 Z3087 124),(R (R Z7770 u30 30) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z512,(R Z4566 u96 96),Z512,Z512⟩,⟨Z1507,Z5199,Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z6522,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z4771,(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1818 107),(R (R Z5377 u96 96) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z7129,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R Z4833 u112 112),Z923,Z923⟩,⟨(R u68 Z1878 68),(R Z5462 u126 126),(R u68 Z1878 68),(R u68 Z1878 68)⟩,⟨(R u113 Z2613 113),(R Z7294 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4056,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,(R Z4989 u126 126),Z1131,Z1131⟩,⟨Z2046,(R Z5733 u112 112),Z2046,Z2046⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7522 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4332 u96 96),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R Z1354 u94 94),(R Z5119 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2228 107),Z6178,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3163⟩,⟨⟨Z597,(R Z4620 u127 127),Z597,Z597⟩,⟨(R u87 Z1612 87),(R Z5267 u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6594 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z4875 u127 127),Z989,Z989⟩,⟨Z1943,(R (R Z5501 u112 112) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2667 120),(R (R Z7337 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z263,(R Z4124 u78 78),Z263,Z263⟩,⟨(R u87 Z1194 87),Z5023,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2079,(R Z5762 u96 96),Z2079,Z2079⟩,⟨(R u113 Z2937 113),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4462 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1385 27),(R (R Z5151 u78 78) u96 96),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2246 43),Z6294,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩,⟨⟨(R u109 Z657 109),(R Z4692 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1744,(R Z5301 u126 126),Z1744,Z1744⟩,⟨(R u49 Z2499 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1025 68),(R (R Z4911 u78 78) u96 96),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1975,Z5618,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4184 u78 78) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u27 Z1255 27),(R Z5057 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5796,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2987 124),(R (R Z7703 u30 30) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z488,(R Z4546 u126 126),Z488,Z488⟩,⟨(R u124 Z1455 124),(R (R Z5176 u78 78) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2310 45),(R (R Z6368 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3415⟩,⟨⟨(R Z749 u16 16),(R Z4751 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,Z5344,Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z3979 u78 78),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u87 Z1083 87),Z4937,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1993,(R (R Z5646 u112 112) u127 127),Z1993,Z1993⟩,⟨Z2770,(R (R Z7435 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z336 87),(R Z4252 u127 127),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1315,(R Z5080 u78 78),Z1315,Z1315⟩,⟨Z2204,(R (R Z5852 u126 126) u127 127),Z2204,Z2204⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7778 u30 30) u94 94),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4570 u96 96) u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1514 u94 94),(R Z5206 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),Z6540,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4783 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5392 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R Z4854 u112 112),Z928,Z928⟩,⟨(R u68 Z1883 68),(R Z5466 u96 96),(R u68 Z1883 68),(R u68 Z1883 68)⟩,⟨Z2626,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z225 65),(R Z4082 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1144 u88 88),Z5004,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,(R Z5741 u126 126),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7531 u30 30) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z383,(R Z4367 u127 127),Z383,Z383⟩,⟨(R Z1358 u94 94),(R (R Z5125 u78 78) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6238 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u68 Z605 68),(R Z4644 u126 126),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5271 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6690,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z994,(R Z4888 u127 127),Z994,Z994⟩,⟨Z1955,Z5599,Z1955,Z1955⟩,⟨(R u120 Z2673 120),(R Z7351 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z269,(R Z4140 u78 78),Z269,Z269⟩,⟨(R (R u87 Z1198 87) u88 88),Z5030,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2087 120),(R Z5768 u96 96),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2953,(R Z7647 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z455,(R Z4468 u127 127),Z455,Z455⟩,⟨(R u27 Z1415 27),(R Z5158 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2270 107),Z6310,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3373⟩,⟨⟨(R u109 Z664 109),(R (R Z4708 u112 112) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1754,(R (R Z5312 u126 126) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6972 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1035 68),(R (R Z4916 u78 78) u112 112),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1981,(R Z5624 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7383 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4196,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,(R (R Z5063 u78 78) u96 96),Z1287,Z1287⟩,⟨Z2176,(R (R Z5810 u112 112) u127 127),Z2176,Z2176⟩,⟨Z2999,(R (R Z7736 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z500,(R Z4552 u127 127),Z500,Z500⟩,⟨Z1477,(R (R Z5182 u78 78) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3433⟩,⟨⟨Z772,(R Z4757 u78 78),Z772,Z772⟩,⟨Z1784,(R Z5351 u127 127),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R Z7062 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4008,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1096,Z4946,Z1096,Z1096⟩,⟨Z2000,(R Z5710 u96 96),Z2000,Z2000⟩,⟨Z2779,Z7448,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z343 87),Z4280,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,(R (R Z5087 u78 78) u127 127),Z1322,Z1322⟩,⟨(R u43 Z2212 43),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3102 124),(R (R Z7791 u30 30) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4582 u96 96) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,(R Z5220 u126 126),Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R (R Z6572 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4789 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z5403 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z7178 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z4797 u126 126),Z905,Z905⟩,⟨Z1866,(R (R Z5417 u126 126) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2587 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u68 Z189 68),(R Z4030 u112 112),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1105,(R Z4956 u96 96),Z1105,Z1105⟩,⟨Z2017,Z5719,Z2017,Z2017⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7457 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z356,(R Z4309 u127 127),Z356,Z356⟩,⟨Z1337,(R Z5095 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2221 43),(R Z6105 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R (R Z4587 u96 96) u127 127),(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u27 Z1578 27),Z5241,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2336 45),(R (R Z6580 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R Z4861 u96 96),Z934,Z934⟩,⟨(R u45 Z1905 45),(R Z5479 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2651 u56 56),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),(R Z5012 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2058,(R Z5753 u96 96),Z2058,Z2058⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7573 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u68 Z392 68),(R Z4432 u96 96),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u27 Z1365 27),(R Z5142 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2238 107),(R Z6256 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z614,(R Z4668 u126 126),Z614,Z614⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5283 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6908 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z4897 u112 112) u127 127),Z1004,Z1004⟩,⟨Z1965,(R Z5608 u96 96),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7357 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,(R Z4158 u78 78),Z277,Z277⟩,⟨Z1218,(R Z5041 u127 127),Z1218,Z1218⟩,⟨Z2102,(R (R Z5777 u96 96) u126 126),Z2102,Z2102⟩,⟨Z2966,(R (R (R Z7656 u30 30) u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z472,Z4520,Z472,Z472⟩,⟨Z1424,(R Z5165 u78 78),Z1424,Z1424⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6330,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3385⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4735,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1770,Z5321,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1065 u23 23),(R Z4927 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1986,(R Z5633 u112 112),Z1986,Z1986⟩,⟨Z2751,(R (R Z7402 u30 30) u94 94),Z2751,Z2751⟩⟩,⟨⟨(R Z324 u23 23),Z4224,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1304 u91 91),(R (R Z5068 u78 78) u112 112),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2196,(R Z5827 u127 127),Z2196,Z2196⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7754,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4560 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1491 u30 30),Z5195,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2320 109),(R Z6464 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩,⟨⟨Z808,(R (R Z4763 u78 78) u112 112),Z808,Z808⟩,⟨(R u43 Z1802 43),(R Z5372 u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),(R Z7108 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,(R Z4812 u127 127),Z920,Z920⟩,⟨Z1875,(R Z5442 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u68 Z193 68),(R Z4046 u127 127),(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨Z2041,(R Z5730 u126 126),Z2041,Z2041⟩,⟨(R u120 Z2819 120),(R Z7502 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4329 u96 96),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1347,(R Z5116 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2225 43),(R (R Z6134 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z4598,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u27 Z1585 27),(R Z5258 u96 96),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2360 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z969 87),(R (R Z4867 u96 96) u127 127),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1930 109),(R Z5493 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2662 124),(R (R Z7333 u16 16) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z258,(R Z4116 u126 126),Z258,Z258⟩,⟨(R u87 Z1191 87),(R (R Z5016 u96 96) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R (R Z5759 u96 96) u126 126),Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4451 u112 112),Z406,Z406⟩,⟨(R u27 Z1372 27),(R (R Z5148 u78 78) u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2242,(R Z6262 u16 16),Z2242,Z2242⟩,Z3321⟩,⟨⟨(R u45 Z627 45),(R Z4686 u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5291 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2493 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,(R Z4906 u78 78),Z1019,Z1019⟩,⟨Z1970,(R (R Z5612 u96 96) u112 112),Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z289,(R (R Z4170 u78 78) u112 112),Z289,Z289⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5049 u112 112) u126 126),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2976 124),(R (R Z7697 u30 30) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,(R Z4534 u112 112),Z478,Z478⟩,⟨(R Z1439 u60 60),(R (R Z5171 u78 78) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2307 45),Z6358,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩,⟨⟨(R Z746 u16 16),Z4745,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z5341,Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z3970 u127 127),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u87 Z1072 87),(R Z4932 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1990,(R Z5641 u126 126),Z1990,Z1990⟩,⟨(R Z2757 u56 56),(R (R (R Z7425 u30 30) u88 88) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z333,(R Z4248 u126 126),Z333,Z333⟩,⟨Z1309,(R Z5075 u78 78),Z1309,Z1309⟩,⟨Z2201,(R Z5841 u126 126),Z2201,Z2201⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7771 u30 30) u94 94),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4567 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1509,Z5200,Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z6533 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4774 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u107 Z1827 107),(R (R Z5380 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z7131,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z4836 u126 126),Z924,Z924⟩,⟨(R u68 Z1879 68),(R Z5463 u127 127),(R u68 Z1879 68),(R u68 Z1879 68)⟩,⟨(R u113 Z2614 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4060,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1140,(R Z4990 u127 127),Z1140,Z1140⟩,⟨Z2047,(R Z5736 u126 126),Z2047,Z2047⟩,⟨(R u120 Z2869 120),Z7523,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4352 u112 112),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R Z1355 u94 94),(R Z5120 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z6198 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z599 68),Z4624,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),(R Z5268 u96 96),(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6614,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z4881 u126 126),Z990,Z990⟩,⟨Z1946,(R (R Z5502 u112 112) u127 127),Z1946,Z1946⟩,⟨(R u124 Z2669 124),(R (R Z7338 u16 16) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z265,(R Z4126 u78 78),Z265,Z265⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5024 u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2081 120),(R (R Z5763 u96 96) u112 112),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4463 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1386 27),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2247 43),Z6296,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3328⟩,⟨⟨(R u109 Z659 109),(R (R Z4702 u112 112) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1745,(R Z5302 u127 127),Z1745,Z1745⟩,⟨(R u49 Z2502 49),Z6949,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1029 68),(R Z4912 u78 78),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1976,Z5619,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,(R (R Z4186 u78 78) u127 127),Z296,Z296⟩,⟨(R u27 Z1267 27),(R Z5058 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2155,(R Z5801 u127 127),Z2155,Z2155⟩,⟨(R u124 Z2988 124),(R (R Z7733 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z489,(R Z4547 u126 126),Z489,Z489⟩,⟨(R u124 Z1459 124),(R (R Z5177 u78 78) u127 127),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2311 45),Z6370,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3417⟩,⟨⟨Z751,(R Z4752 u78 78),Z751,Z751⟩,⟨Z1780,Z5346,Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z7058 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z3980 u78 78),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u87 Z1084 87),Z4939,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1994,(R (R Z5652 u126 126) u127 127),Z1994,Z1994⟩,⟨(R u120 Z2772 120),(R (R Z7444 u30 30) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4262,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1316,(R Z5082 u78 78),Z1316,Z1316⟩,⟨Z2205,(R (R Z5855 u112 112) u126 126),Z2205,Z2205⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7782 u30 30) u94 94),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4571 u96 96) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1515 u94 94),(R Z5207 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4784,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R Z5395 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R Z4857 u126 126),Z930,Z930⟩,⟨Z1884,(R Z5467 u96 96),Z1884,Z1884⟩,⟨Z2628,(R Z7301 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R Z4083 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5006,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2051,(R Z5742 u127 127),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z7534 u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u68 Z384 68),(R Z4368 u127 127),(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R Z1359 u94 94),(R (R Z5126 u78 78) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z6246 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u68 Z606 68),(R Z4648 u127 127),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5272 u96 96) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6885 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z996,(R Z4889 u112 112),Z996,Z996⟩,⟨Z1956,Z5600,Z1956,Z1956⟩,⟨(R u124 Z2674 124),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z270,(R Z4148 u78 78),Z270,Z270⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5034 u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2088,(R (R Z5769 u96 96) u112 112),Z2088,Z2088⟩,⟨Z2956,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2956,Z2956⟩⟩,⟨⟨Z459,(R Z4513 u96 96),Z459,Z459⟩,⟨(R u27 Z1416 27),(R Z5159 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6312,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3375⟩,⟨⟨(R Z665 u78 78),(R (R Z4730 u126 126) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1755,Z5314,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),(R (R Z4919 u78 78) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1982,Z5625,Z1982,Z1982⟩,⟨Z2731,(R Z7384 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1290,(R Z5064 u78 78),Z1290,Z1290⟩,⟨Z2177,(R (R Z5816 u126 126) u127 127),Z2177,Z2177⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7737 u30 30) u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z501,(R Z4556 u96 96),Z501,Z501⟩,⟨Z1483,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1483,Z1483⟩,⟨(R u109 Z2315 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨Z773,(R (R Z4758 u78 78) u96 96),Z773,Z773⟩,⟨(R u43 Z1789 43),(R Z5363 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z7063 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4009 u96 96),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1098,(R Z4947 u112 112),Z1098,Z1098⟩,⟨Z2002,(R Z5711 u96 96),Z2002,Z2002⟩,⟨(R Z2785 u126 126),(R (R Z7453 u30 30) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4293 u112 112),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1323,(R Z5091 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2213 43),Z5895,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,(R (R Z7792 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4583 u96 96) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R Z5221 u127 127),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4791,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1859 u4 4),(R Z5406 u126 126),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨(R u113 Z2558 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z906,(R Z4798 u127 127),Z906,Z906⟩,⟨(R u68 Z1867 68),(R Z5433 u96 96),(R u68 Z1867 68),(R u68 Z1867 68)⟩,⟨(R u49 Z2588 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u68 Z190 68),(R Z4032 u112 112),(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1107,(R Z4964 u126 126),Z1107,Z1107⟩,⟨Z2018,(R Z5720 u112 112),Z2018,Z2018⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7458 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z357,(R Z4310 u127 127),Z357,Z357⟩,⟨Z1341,(R (R Z5097 u78 78) u112 112),Z1341,Z1341⟩,⟨(R u43 Z2222 43),(R Z6108 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R Z4588 u96 96) u127 127),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R u27 Z1579 27),(R Z5242 u112 112),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2337 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z4862 u96 96),Z936,Z936⟩,⟨(R u109 Z1918 109),(R Z5486 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u60 60),(R Z7322 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨(R u87 Z1188 87),(R Z5013 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(R Z5754 u96 96),Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R (R Z7588 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z394,Z4444,Z394,Z394⟩,⟨(R u27 Z1366 27),(R (R Z5143 u78 78) u112 112),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2239 107),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z618,(R Z4672 u127 127),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5284 u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6917 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R (R Z4903 u126 126) u127 127),Z1007,Z1007⟩,⟨Z1967,(R Z5609 u96 96),Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R Z7359 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,(R Z4164 u78 78),Z283,Z283⟩,⟨(R Z1222 u23 23),(R Z5042 u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5778 u96 96) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2968 u60 60),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z475,Z4524,Z475,Z475⟩,⟨Z1425,(R Z5166 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2299 45),Z6332,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3388⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4738,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1771,(R Z5322 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1067,Z4928,Z1067,Z1067⟩,⟨Z1987,(R Z5636 u126 126),Z1987,Z1987⟩,⟨Z2752,Z7406,Z2752,Z2752⟩⟩,⟨⟨Z328,Z4228,Z328,Z328⟩,⟨Z1305,(R (R Z5071 u78 78) u126 126),Z1305,Z1305⟩,⟨Z2198,(R (R Z5830 u112 112) u126 126),Z2198,Z2198⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7756,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4564 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1503,Z5197,Z1503,Z1503⟩,⟨(R u109 Z2321 109),(R Z6476 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z4766 u78 78) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u43 Z1804 43),(R Z5374 u96 96),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2530 49),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4828 u96 96),Z921,Z921⟩,⟨(R u68 Z1876 68),(R Z5454 u96 96),(R u68 Z1876 68),(R u68 Z1876 68)⟩,⟨(R u113 Z2604 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,(R Z4048 u127 127),Z194,Z194⟩,⟨Z1127,Z4985,Z1127,Z1127⟩,⟨Z2043,(R Z5731 u127 127),Z2043,Z2043⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4330 u96 96),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1348,(R (R Z5117 u78 78) u96 96),Z1348,Z1348⟩,⟨(R u107 Z2226 107),(R (R Z6136 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u68 Z593 68),Z4600,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1588,Z5262,Z1588,Z1588⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z6590 u30 30) u94 94),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z981 87),Z4870,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),(R Z5497 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2663 124),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z261,(R Z4118 u127 127),Z261,Z261⟩,⟨(R u87 Z1192 87),(R (R Z5019 u96 96) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R (R Z5760 u96 96) u127 127),Z2076,Z2076⟩,⟨(R u113 Z2930 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4452 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1378 27),(R (R Z5149 u78 78) u96 96),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u43 Z2243 43),(R Z6264 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩,⟨⟨(R u45 Z628 45),(R Z4688 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R Z5297 u127 127),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z6926 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u68 Z1023 68),(R Z4908 u78 78),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1972,(R (R Z5615 u96 96) u126 126),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R (R Z4172 u78 78) u112 112),Z292,Z292⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5050 u112 112) u127 127),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5790,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,(R (R Z7701 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z480,(R Z4536 u112 112),Z480,Z480⟩,⟨Z1453,(R Z5172 u78 78),Z1453,Z1453⟩,⟨(R u45 Z2308 45),Z6364,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3397⟩,⟨⟨(R Z747 u16 16),(R Z4749 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1777,(R Z5342 u96 96),Z1777,Z1777⟩,⟨(R u113 Z2517 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3976,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1077,(R Z4935 u126 126),Z1077,Z1077⟩,⟨Z1991,(R Z5642 u127 127),Z1991,Z1991⟩,⟨(R u120 Z2763 120),(R Z7426 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4250 u127 127),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1310,(R Z5077 u78 78),Z1310,Z1310⟩,⟨Z2202,(R Z5842 u127 127),Z2202,Z2202⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7772 u30 30) u94 94),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4568 u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1510,Z5202,Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R (R Z6534 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4779 u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1828 107),(R (R Z5381 u96 96) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z7135,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z4837 u127 127),Z926,Z926⟩,⟨(R u68 Z1881 68),(R Z5464 u96 96),(R u68 Z1881 68),(R u68 Z1881 68)⟩,⟨(R u113 Z2616 113),(R Z7296 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4080,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5002 u96 96),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2048,(R Z5737 u127 127),Z2048,Z2048⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7525,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4362 u126 126),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1356 u94 94),(R Z5121 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2230 107),Z6202,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u68 Z602 68),Z4626,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1630,(R Z5269 u96 96),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6618,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3825,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z991,(R Z4882 u127 127),Z991,Z991⟩,⟨Z1947,(R (R Z5508 u126 126) u127 127),Z1947,Z1947⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7343 u16 16),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z267,(R Z4128 u78 78),Z267,Z267⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5027 u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2082,(R (R Z5766 u96 96) u126 126),Z2082,Z2082⟩,⟨Z2946,(R Z7644 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4464 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2249 43),(R Z6304 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩,⟨⟨(R u109 Z660 109),(R (R Z4704 u112 112) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1746,(R (R Z5305 u112 112) u126 126),Z1746,Z1746⟩,⟨(R u49 Z2505 49),(R (R Z6950 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1030,(R Z4913 u78 78),Z1030,Z1030⟩,⟨Z1979,(R Z5620 u112 112),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R Z7371 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4188 u78 78) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1279,(R Z5060 u78 78),Z1279,Z1279⟩,⟨Z2171,(R Z5805 u126 126),Z2171,Z2171⟩,⟨Z2992,(R (R Z7734 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z495,(R Z4548 u126 126),Z495,Z495⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5178 u78 78) u112 112),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2312 45),Z6372,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3420⟩,⟨⟨Z752,(R Z4753 u78 78),Z752,Z752⟩,⟨Z1781,(R Z5347 u112 112),Z1781,Z1781⟩,⟨Z2522,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2522,Z2522⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3984,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1093,Z4941,Z1093,Z1093⟩,⟨Z1995,(R Z5708 u96 96),Z1995,Z1995⟩,⟨(R u120 Z2773 120),Z7445,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z341,(R Z4274 u96 96),Z341,Z341⟩,⟨Z1317,(R (R Z5083 u78 78) u112 112),Z1317,Z1317⟩,⟨Z2206,(R (R Z5856 u112 112) u127 127),Z2206,Z2206⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7783 u30 30) u94 94),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4572 u96 96) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1516 u94 94),(R Z5212 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R (R Z6569 u30 30) u94 94),Z2329,Z2329⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4786,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R Z5396 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z7173 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R Z4858 u127 127),Z931,Z931⟩,⟨Z1890,(R (R Z5468 u96 96) u112 112),Z1890,Z1890⟩,⟨Z2638,(R Z7302 u16 16),Z2638,Z2638⟩⟩,⟨⟨(R u65 Z227 65),(R Z4084 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5007 u112 112),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2053,(R (R Z5745 u112 112) u126 126),Z2053,Z2053⟩,⟨(R u120 Z2878 120),(R (R Z7535 u30 30) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u68 Z386 68),(R Z4429 u96 96),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u27 Z1361 27),(R (R Z5138 u78 78) u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2235 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u68 Z608 68),Z4650,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5275 u96 96) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6891,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R Z4892 u126 126),Z998,Z998⟩,⟨Z1959,(R Z5603 u112 112),Z1959,Z1959⟩,⟨Z2681,(R Z7354 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z271,(R (R Z4150 u78 78) u96 96),Z271,Z271⟩,⟨Z1212,(R Z5035 u127 127),Z1212,Z1212⟩,⟨(R u120 Z2091 120),(R (R Z5772 u96 96) u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2963,(R (R (R Z7653 u30 30) u88 88) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z466,(R Z4514 u96 96),Z466,Z466⟩,⟨(R u27 Z1418 27),(R (R Z5160 u78 78) u112 112),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2272 107),(R (R Z6314 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3378⟩,⟨⟨Z689,(R (R Z4732 u126 126) u127 127),Z689,Z689⟩,⟨Z1756,Z5316,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z4920 u78 78) u127 127),Z1042,Z1042⟩,⟨Z1983,Z5626,Z1983,Z1983⟩,⟨Z2734,(R Z7386 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z309,(R Z4214 u96 96),Z309,Z309⟩,⟨Z1299,(R Z5065 u78 78),Z1299,Z1299⟩,⟨Z2178,(R Z5822 u127 127),Z2178,Z2178⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7738 u30 30) u94 94),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z505,(R Z4557 u96 96),Z505,Z505⟩,⟨Z1484,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1484,Z1484⟩,⟨(R u109 Z2316 109),(R Z6456 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩,⟨⟨Z774,(R Z4759 u78 78),Z774,Z774⟩,⟨(R u43 Z1792 43),Z5365,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z7064 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 Z186 68),(R Z4011 u96 96),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1099,(R Z4950 u126 126),Z1099,Z1099⟩,⟨Z2006,(R (R Z5712 u96 96) u112 112),Z2006,Z2006⟩,⟨Z2787,(R (R Z7454 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R Z4295 u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1327,(R (R Z5092 u78 78) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2214 43),Z6062,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3108 45),Z7803,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4584 u96 96) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1573 27),(R Z5237 u96 96),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2333 45),(R (R Z6576 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4792,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1860 u4 4),(R Z5407 u127 127),(R Z1860 u4 4),(R Z1860 u4 4)⟩,⟨Z2575,(R Z7186 u16 16),Z2575,Z2575⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z4803 u96 96),Z907,Z907⟩,⟨(R u68 Z1870 68),(R Z5438 u112 112),(R u68 Z1870 68),(R u68 Z1870 68)⟩,⟨(R u49 Z2591 49),(R (R Z7257 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u68 Z191 68),(R Z4042 u126 126),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1108,(R Z4965 u127 127),Z1108,Z1108⟩,⟨Z2020,(R Z5723 u126 126),Z2020,Z2020⟩,⟨(R u120 Z2816 120),(R (R Z7459 u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z363,(R Z4311 u127 127),Z363,Z363⟩,⟨Z1342,(R (R Z5100 u78 78) u126 126),Z1342,Z1342⟩,⟨(R u43 Z2223 43),Z6110,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z588 u16 16),Z4592,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1582,(R Z5245 u126 126),Z1582,Z1582⟩,⟨(R u45 Z2338 45),(R (R Z6584 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R Z959 u23 23),(R (R Z4863 u96 96) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5487 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z247,(R Z4104 u112 112),Z247,Z247⟩,⟨(R u87 Z1189 87),(R Z5014 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,(R Z5755 u96 96),Z2062,Z2062⟩,⟨Z2916,Z7591,Z2916,Z2916⟩⟩,⟨⟨(R u68 Z397 68),(R Z4449 u112 112),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u27 Z1367 27),(R (R Z5146 u78 78) u126 126),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2240 107),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3237⟩,⟨⟨(R u45 Z622 45),(R Z4674 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5286,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6918 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z4904 u78 78),Z1017,Z1017⟩,⟨Z1968,(R Z5610 u96 96),Z1968,Z1968⟩,⟨(R u49 Z2700 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z285,(R Z4166 u78 78),Z285,Z285⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5045 u126 126),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2970 u60 60),(R Z7661 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z476,Z4530,Z476,Z476⟩,⟨Z1427,(R (R Z5167 u78 78) u112 112),Z1427,Z1427⟩,⟨(R u45 Z2300 45),Z6338,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4740,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,(R Z5325 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z3934 u96 96),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u87 Z1070 87),Z4929,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1988,(R Z5637 u127 127),Z1988,Z1988⟩,⟨Z2754,(R (R Z7414 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z329 87),Z4232,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1306 u91 91),(R (R Z5072 u78 78) u127 127),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2199,(R (R Z5831 u112 112) u127 127),Z2199,Z2199⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7769 u30 30) u94 94),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4565 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1506,(R Z5198 u96 96),Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R (R Z6498 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z4767 u78 78) u127 127),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1815 107),(R Z5376 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R Z7128 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4829,Z922,Z922⟩,⟨Z1877,(R Z5459 u112 112),Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R Z4986 u112 112),Z1128,Z1128⟩,⟨Z2044,Z5732,Z2044,Z2044⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7507 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4331 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,(R Z5118 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2227 107),Z6174,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R u68 Z596 68),(R Z4616 u126 126),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1591 27),(R Z5266 u126 126),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6592 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z986 u91 91),(R Z4874 u126 126),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1939,(R Z5498 u127 127),Z1939,Z1939⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7336 u16 16) u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z262,(R Z4120 u127 127),Z262,Z262⟩,⟨(R u87 Z1193 87),(R (R Z5020 u96 96) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2078 120),(R Z5761 u96 96),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2934 113),Z7606,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4461 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1383 27),(R (R Z5150 u78 78) u96 96),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2244 43),(R Z6276 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩,⟨⟨(R u45 Z634 45),(R Z4690 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R Z5298 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6936,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1024,(R Z4910 u78 78),Z1024,Z1024⟩,⟨Z1973,(R (R Z5616 u96 96) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4182 u78 78) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z5056 u126 126) u127 127),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5795 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2986 124),(R (R Z7702 u30 30) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z483,(R Z4545 u126 126),Z483,Z483⟩,⟨(R u124 Z1454 124),(R (R Z5173 u78 78) u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2309 45),(R (R Z6366 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨(R Z748 u16 16),(R Z4750 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,Z5343,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z3978 u78 78),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u87 Z1082 87),(R Z4936 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1992,(R (R Z5645 u112 112) u126 126),Z1992,Z1992⟩,⟨(R u120 Z2764 120),(R Z7429 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z335,(R Z4251 u127 127),Z335,Z335⟩,⟨Z1311,(R (R Z5078 u78 78) u96 96),Z1311,Z1311⟩,⟨Z2203,(R (R Z5846 u112 112) u127 127),Z2203,Z2203⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7774 u30 30) u94 94),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4569 u96 96) u112 112),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1513 u94 94),(R Z5203 u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6536 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4782 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),Z5391,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R (R Z7137 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z4849 u96 96),Z927,Z927⟩,⟨(R u68 Z1882 68),(R Z5465 u96 96),(R u68 Z1882 68),(R u68 Z1882 68)⟩,⟨(R u113 Z2617 113),(R Z7297 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4081 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5003,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2049,(R Z5738 u112 112),Z2049,Z2049⟩,⟨(R u120 Z2872 120),Z7526,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z381,(R Z4364 u126 126),Z381,Z381⟩,⟨Z1357,(R (R Z5122 u78 78) u112 112),Z1357,Z1357⟩,⟨(R u107 Z2232 107),(R Z6236 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5270 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6678,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z993,(R Z4887 u126 126),Z993,Z993⟩,⟨Z1953,(R Z5598 u96 96),Z1953,Z1953⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z268,(R Z4138 u78 78),Z268,Z268⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5028 u127 127),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2085 120),(R (R Z5767 u96 96) u127 127),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2952,(R Z7646 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z449 65),(R Z4466 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1414 27),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2251 43),Z6306,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3372⟩,⟨⟨(R u109 Z663 109),(R (R Z4706 u112 112) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1752,(R (R Z5306 u112 112) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1031 68),(R Z4915 u78 78),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1980,(R Z5623 u126 126),Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R Z7372 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4192,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,(R Z5062 u78 78),Z1286,Z1286⟩,⟨Z2175,(R Z5806 u127 127),Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R (R Z7735 u30 30) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z499,(R Z4550 u127 127),Z499,Z499⟩,⟨Z1466,(R (R Z5181 u78 78) u126 126),Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z6390,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3432⟩,⟨⟨Z753,(R Z4755 u78 78),Z753,Z753⟩,⟨Z1782,(R Z5350 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z7061 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4000,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1095,(R Z4942 u96 96),Z1095,Z1095⟩,⟨Z1996,(R Z5709 u96 96),Z1996,Z1996⟩,⟨(R u120 Z2776 120),Z7447,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4276 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1321,(R (R Z5086 u78 78) u126 126),Z1321,Z1321⟩,⟨(R u43 Z2210 43),(R (R Z5862 u126 126) u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3098 124),(R (R Z7787 u30 30) u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4581 u96 96) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1517 u94 94),(R Z5217 u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6570 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4788,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5402 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z7177 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R Z4859 u96 96),Z932,Z932⟩,⟨(R u45 Z1892 45),(R (R Z5471 u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7305 u16 16),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),(R Z5010 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2054,(R (R Z5746 u112 112) u127 127),Z2054,Z2054⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7540,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z388,(R Z4430 u96 96),Z388,Z388⟩,⟨(R u27 Z1362 27),(R Z5139 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2236 107),(R Z6252 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z609 68),Z4652,(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5276 u96 96) u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6892 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R Z4893 u127 127),Z1000,Z1000⟩,⟨Z1962,(R Z5606 u126 126),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7355 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z273,(R (R Z4152 u78 78) u96 96),Z273,Z273⟩,⟨Z1213,Z5036,Z1213,Z1213⟩,⟨(R u120 Z2094 120),(R (R Z5773 u96 96) u127 127),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2964,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2964,Z2964⟩⟩,⟨⟨Z470,(R Z4515 u96 96),Z470,Z470⟩,⟨(R u27 Z1419 27),(R (R Z5163 u78 78) u126 126),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6316 u30 30) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3380⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4733 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1768,(R Z5317 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1063 u23 23),Z4921,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1984,(R Z5631 u127 127),Z1984,Z1984⟩,⟨Z2742,(R Z7399 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z321 u23 23),(R Z4216 u96 96),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1301 u91 91),(R Z5066 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2180,(R Z5823 u112 112),Z2180,Z2180⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7739 u30 30) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4558 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1489 u30 30),(R (R (R Z5192 u78 78) u126 126) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2317 109),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩,⟨⟨Z775,(R Z4760 u78 78),Z775,Z775⟩,⟨(R u43 Z1793 43),(R Z5368 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),Z7088,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z4012 u96 96),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1101,(R Z4951 u127 127),Z1101,Z1101⟩,⟨Z2008,(R (R Z5715 u96 96) u126 126),Z2008,Z2008⟩,⟨Z2801,(R (R Z7455 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z348,(R Z4296 u112 112),Z348,Z348⟩,⟨(R Z1330 u30 30),(R Z5093 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2216 43),(R (R Z6066 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3111 45),Z7804,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4585 u96 96) u127 127),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1575,Z5238,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R Z6577 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3495⟩,⟨⟨Z883,Z4793,Z883,Z883⟩,⟨(R Z1862 u4 4),(R (R Z5410 u112 112) u126 126),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨(R u49 Z2576 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31390 ok31390)
