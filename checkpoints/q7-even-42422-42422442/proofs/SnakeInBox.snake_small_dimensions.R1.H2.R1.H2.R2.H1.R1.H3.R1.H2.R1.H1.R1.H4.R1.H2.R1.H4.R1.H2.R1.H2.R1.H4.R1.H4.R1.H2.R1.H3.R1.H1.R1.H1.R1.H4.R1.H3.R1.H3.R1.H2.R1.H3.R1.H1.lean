import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 57349) (lf 57349)) (node (lf 15101075609) (lf 8264825971336519286800) (lf 15101075609) (lf 15101075609)) (node (lf 1564735) (lf 1008919572671741982) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 8560226073697495678984) (lf 680011) (lf 680011))) (node (node (lf 79790579942186610048679940) (lf 3408201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 83564897206296) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 9297978767246163886132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 7674701296663068655630) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288653839) (lf 9298167903037351002136) (lf 3288653839) (lf 3288653839)) (node (lf 121510062301381) (lf 9298167931624653324364) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824868412175078228012) (lf 792724797640802342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840614172431630340) (lf 116561319460894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 1008918473160097820) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 15571083368) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974903) (lf 1071971072335282224) (lf 974903) (lf 974903)))) (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 774698303697960976) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 7822239234749645635624) (lf 4228341791) (lf 4228341791)) (node (lf 2056395) (lf 1071947980174835724) (lf 2056395) (lf 2056395))) (node (node (lf 92919001391241) (lf 3473749) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 819738698689265688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 7822257256844736544822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 9932570644) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 837753097467224088) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 837761893560287260) (lf 532529) (lf 532529)) (node (lf 1695823) (lf 950356287928270862) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 15973269542) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 927848737702264884) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 1008898681950502942) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 76974940848136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 13153894456) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8264898028930557345808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028272) (lf 7084360466799689891884) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 127552744914956) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 7527046284777389129752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769480) (lf 9298167919530025418806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258185) (lf 747687701855387684) (lf 7047258185) (lf 7047258185))) (node (node (lf 97316511015053) (lf 102259078152220) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944592) (lf 837768490630152220) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412365) (lf 122606687027238) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 15973302314) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 864793387533336634) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 954862082686615582) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023641) (lf 8560027915313891016712) (lf 2023641) (lf 2023641)) (node (lf 16980599021) (lf 107764890763326) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 9297996761853464100880) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 7379562415175108132908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 93468018163726) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7822257240352062128152) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 8265042170506912530496) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 936838887815708708) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638247921714299016) (lf 98960543219742) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213631667) (lf 927843783054671900) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 1062965522348212272) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 107763951239216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 1135014321366990912) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 1008908577555300382) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 7010555456314998652936) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 134156257230956) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (node (lf 15033958552) (lf 774698303697944592) (lf 15033958552) (lf 15033958552)) (node (lf 4362592315) (lf 1135030259721961502) (lf 4362592315) (lf 4362592315)) (node (lf 12765696388744587329562) (lf 1071986462813945864) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 79791760605869320014209030) (lf 3375437) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 819738698689249304) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 7379562419573154644020) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1071971070053580814) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 4228210703) (lf 100059182252060) (lf 4228210703) (lf 4228210703)) (node (lf 121510062301325) (lf 1004399483054063624) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8560081975002093977638) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190661) (lf 138551552344094) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 1135020364117164060) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 1949919) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 11945836594) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 864770297587548176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516127) (lf 7527136365566029725736) (lf 516127) (lf 516127)) (node (lf 1810525) (lf 96766418878476) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959791659) (lf 918817891967811608) (lf 3959791659) (lf 3959791659)) (node (lf 128107132035271) (lf 7600923349557583544374) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 104463537258516) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 927848735823216664) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 954855485616750620) (lf 35737416605713) (lf 35737416605713)) (node (lf 1504246261309030414) (lf 14161182740) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7315726417) (lf 1071984265803923494) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691241495) (lf 878307492667850806) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 837764092583575582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 6493893499862860808200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 1949752) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 8264916043329066860560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 8264952087519248678956) (lf 12953575601) (lf 12953575601)) (node (lf 16980353229) (lf 7674701295563557027852) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 6715425574329711493144) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181295691) (lf 7822284280641524072506) (lf 7181295691) (lf 7181295691)) (node (lf 15638257833) (lf 1071947981785448484) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456911) (lf 113262784528412) (lf 11879456911) (lf 11879456911)) (node (lf 32439284441139) (lf 927840484519739420) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 14966669354) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 1071984266072358954) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 954870335869190202) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558553) (lf 864791188308672542) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 6494001586253917896712) (lf 1728663) (lf 1728663)) (node (lf 1139548161054703836) (lf 134153170223166) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 7822284257551779889168) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 8265006130714777223212) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 7010555459613533536270) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 7527136356769936703512) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 104464611000356) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 100060054863902) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 900825483422728220) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085573325) (lf 14161428530) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 15973351472) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164980977407000588) (lf 954876383787122766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276715) (lf 927847081589604382) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1071953477464621064) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 1071971073274806334) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 864770297587531792) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7084324435803647606824) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325703) (lf 3359055) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 918817891967795224) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8707601874500905631764) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431691) (lf 107212047630352) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 112155286552604) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1004417075240370184) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 11140530214) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 810731505810817156) (lf 810742501865848876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517749035156) (lf 774711497837576222) (lf 99517749035156) (lf 99517749035156)) (node (lf 64327135043605) (lf 950373883738456132) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007273) (lf 127555295051826) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 954842291477135376) (lf 99517145063557) (lf 99517145063557)) (node (lf 105565935583414) (lf 9298023796645367906344) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321693) (lf 97865930522636) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793767399558) (lf 3473755) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 1134990677302820888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906181) (lf 7822320307239519846454) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 4496539676) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 819749693805658140) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 122606552809508) (lf 113813078204559) (lf 113813078204559)) (node (lf 202317388120144) (lf 1071953479746322474) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12282159251) (lf 954863182198366262) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 927836086473162782) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (node (lf 1135045111048913082) (lf 1062957271447273528) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 8264952072126085890064) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 1071971069919363084) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 15944059559941) (lf 3178861) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9298077849736501100602) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 7010555471708161441828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 123156241842204) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 837769590141796380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465169) (lf 14966718512) (lf 5436465169) (lf 5436465169)) (node (lf 68727329300533) (lf 1071954579660619824) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 972861642219094152) (lf 918841539252813888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 954863182198259742) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 8560036922513145774088) (lf 2023623) (lf 2023623)) (node (lf 25636552766) (lf 127557308317776) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7600977371862391160848) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 9298077842039919706156) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 9529917454) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907620) (lf 9298023787849274884120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 129753378816036) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 107214866432030) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1008911876090232860) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 127558314950712) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664461525) (lf 8560145030894435418160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072873654419468) (lf 1135030262339436640) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138001528610987) (lf 918844280247222302) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843417) (lf 130851010969608) (lf 1843417) (lf 1843417)) (node (lf 3260681) (lf 1071984267817189444) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 954842291477118992) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 9297969753449839362088) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 7231862344203410636812) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454789) (lf 3539279) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289417) (lf 1134990677302804504) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 9298086853637220974644) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 792714902036152340) (lf 15638241477) (lf 15638241477))) (node (node (lf 927820697673220230) (lf 1008913528579162128) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 138546786844700) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 950356287794053132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 104464745218086) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813060) (lf 1135001675037114412) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 900812289282998302) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726246480931749908) (lf 130857454690408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 1071961176864702514) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 6715371526736136437776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9298113868637915480104) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1062926485121597452) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 837764100167843978) (lf 9297915701458217795608) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 7822347328837284118582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1071971070456234004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605750792) (lf 100066497314844) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 954857684640038940) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297806) (lf 1044957720103157796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657384043480219696) (lf 107763548586026) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 31337759285257) (lf 1135007169977540662) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 819754091852234782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104419557378146326) (lf 6493992579054663139336) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1711436586065756252) (lf 1098992666072973368) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 8264961079325340647440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 7527109346167288709164) (lf 1663171) (lf 1663171)) (node (lf 193520556769360) (lf 90169483231246) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 24740957888517) (lf 3408241) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532859376786292772) (lf 8264961083723387158552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1071953479343669284) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879456905) (lf 138551552344092) (lf 11879456905) (lf 11879456905)) (node (lf 102816485367955) (lf 1008906378532012060) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223437) (lf 1004410480854859824) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 1044931877552980016) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946378251) (lf 954870336271843392) (lf 1946378251) (lf 1946378251)) (node (lf 11511056563710617616408) (lf 900822184887795742) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777753) (lf 7010528434717234380808) (lf 1777753) (lf 1777753)) (node (lf 16980385985) (lf 129757942218856) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 9298086833846011674640) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686631) (lf 9298077831044803428376) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082829) (lf 9298167929425630068808) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 8560226089090658467876) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801155093) (lf 107215269134366) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 1008916274136809500) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 14966882372) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298262528114529304756) (lf 8560172052492199690288) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1288063580368977934) (lf 6198790635077291409424) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1126004372998078634) (lf 954875276826345502) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777817) (lf 127552476479496) (lf 1777817) (lf 1777817)) (node (lf 3195149) (lf 1071986469256396904) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 90117) (lf 90117)) (node (lf 15101075601) (lf 9297843639466133225488) (lf 15101075601) (lf 15101075601)) (node (lf 35738356244535) (lf 1135020364117164062) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 1071971069650927624) (lf 1007691) (lf 1007691))) (node (node (lf 79791760533807327459983364) (lf 3424585) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 756688302966538264) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 7084387492795500675124) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1071961174448783374) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 4228259855) (lf 92361661333532) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323589) (lf 8265096221399022469198) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 96768163708966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 123156241842206) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 1135019264605519900) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 15839420524) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 8707908134668730171440) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 810727101253795856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 8264961092519480180776) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 765688906225369100) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881915957384) (lf 837753097467183128) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485861384) (lf 8264979114614571089974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 855765297222058004) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 878304192119652376) (lf 9346855575561) (lf 9346855575561)) (node (lf 401425) (lf 864783491727163420) (lf 401425) (lf 401425)) (node (lf 1504246261309063238) (lf 14161133582) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 16040935630) (lf 7674701309857208188966) (lf 16040935630) (lf 16040935630))) (node (node (lf 3691192343) (lf 837769597188259894) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 1134999473395925022) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 7010393326728413020168) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007675) (lf 13959299128) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9297915697060171284496) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 7379508371979579588652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 129751768203276) (lf 16980386013) (lf 16980386013))) (node (node (lf 10403045515) (lf 3162467) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 7379562422871689527354) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 91270471270436) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059469) (lf 107214866432028) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995911824) (lf 864790088797028380) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465229) (lf 14161330214) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 134151828045866) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 878307492936286266) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 1008905279020367902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777815) (lf 8707601867903835865096) (lf 1777815) (lf 1777815)) (node (lf 16980549869) (lf 114361960628286) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 7379562399781945344016) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 7527136367765052981292) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7674611224670521081870) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098442) (lf 3391859) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 8264979098121896673304) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9298059838636526469184) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1044925280483213348) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 107214463729694) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 954865381221548060) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436416017) (lf 130856045117488) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 114361021104176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627467) (lf 927851487487967304) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 1135009369000722462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288921) (lf 7231916385199915925512) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 7674728344649111994430) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 155659) (lf 155659)) (node (lf 15033958544) (lf 810727101253779472) (lf 15033958544) (lf 15033958544)) (node (lf 4362592311) (lf 6641602578033813061672) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 6493893502061884063756) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209028) (lf 3391821) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 837753097467166744) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 7527136372163099492404) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1071984264193310734) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3539327) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228177935) (lf 102258473943068) (lf 4228177935) (lf 4228177935)) (node (lf 130306155323533) (lf 122604673761288) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 8707655927592038826022) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235077) (lf 774711505823563816) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 1008922871206674460) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 16376291444) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 104465550524466) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 900799095143383056) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405495) (lf 7600923341861002149928) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270539) (lf 927825091356770328) (lf 32438613270539) (lf 32438613270539)) (node (lf 128106595147913) (lf 7822284278442500816950) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 1008913529116033048) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477613) (lf 1008898681950502940) (lf 4362477613) (lf 4362477613)) (node (lf 1504245711217672206) (lf 1004393987374891044) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7315726385) (lf 1071986464827211814) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268893331) (lf 918841538581725238) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 864785690750451742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729171) (lf 78074452492296) (lf 729171) (lf 729171)) (node (lf 16980598971) (lf 16375513144) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 9297933711458680799248) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 7674728317161321299980) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 7084360455804573614104) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 8265006138411358617658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 93469494558756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 116559171977244) (lf 14026940559) (lf 14026940559)) (node (lf 63225610018867) (lf 954862082686615580) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523123217) (lf 116010288349232) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329415253) (lf 1071986465095647274) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268876937) (lf 1135009371618508858) (lf 10268876937) (lf 10268876937)) (node (lf 31339772715033) (lf 900819985864507422) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 747672308692598792) (lf 1827015) (lf 1827015)) (node (lf 25636585590) (lf 114362363281476) (lf 25636585590) (lf 25636585590)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 8265006115321614434320) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 9298023798844391161900) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 7674638246268285353998) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577741) (lf 7600923333064909127704) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 9298077853035035983936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 107214597963806) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 918839882200645660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858316945) (lf 14966734898) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547861) (lf 134152230699056) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279072873654468628) (lf 1008919579315667022) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105015911276699) (lf 954868679756480542) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777877) (lf 97865662087176) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 1071984267414536254) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 532543) (lf 7822194198753371848744) (lf 532543) (lf 532543)) (node (lf 1810587) (lf 1071934786035105804) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3408207) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121808009) (lf 927825091356753944) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 91269397528596) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 878301992559493136) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477613) (lf 113254932398108) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629901) (lf 1044957718224109576) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598572) (lf 936839987327336486) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954846693886673028) (lf 864785697394393132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566751396) (lf 819747494782369822) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632900) (lf 1062965523690389572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007257) (lf 129754318340146) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 1008885487810887696) (lf 125906229469349) (lf 125906229469349)) (node (lf 12886466746) (lf 8265042157312772997160) (lf 12886466746) (lf 12886466746)) (node (lf 6241820749) (lf 9395699724) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 6346436649659320827928) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 9298059833138968330294) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 15973122068) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398541) (lf 13086474268) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 864785690750451740) (lf 4362477585) (lf 4362477585)) (node (lf 131405532684431) (lf 14161313828) (lf 131405532684431) (lf 131405532684431)) (node (lf 202317388120112) (lf 97867943788586) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 954857684640038942) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 1071934785766670344) (lf 974919) (lf 974919)) (node (lf 2072701) (lf 1044949469739221048) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 9297969740255699828752) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 614467) (lf 9297978762848117375020) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 1071984264059093004) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 9297969744653746339864) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 9298086856935755857978) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 7674638258362913259556) (lf 15638012073) (lf 15638012073))) (node (node (lf 11879456909) (lf 123151745310748) (lf 11879456909) (lf 11879456909)) (node (lf 102816619602099) (lf 864791188308672540) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 950363986791481392) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 11811618864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 927847087293972544) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 1008906378532012062) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1071947979906400264) (lf 1630359) (lf 1630359)) (node (lf 210014909153342) (lf 129756331606096) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339370061861) (lf 8265060158517142978576) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 9298086849239174463532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 104463134605326) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 7600959361861928157208) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 9298113881832055013440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501029) (lf 15973253156) (lf 8389501029) (lf 8389501029))) (node (node (lf 46731190509587) (lf 105557411520542) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 1135012667535654940) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 12751364158) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 8707718983484380266544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288046537603203086) (lf 1135030264486920288) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 102816351084699) (lf 954873077803057182) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 104462731952136) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 1008885487810871312) (lf 1400995) (lf 1400995)) (node (lf 4228341815) (lf 6863008542915004121128) (lf 4228341815) (lf 4228341815)) (node (lf 1728715) (lf 8707601870102859120652) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (node (lf 792726454291169416) (lf 756688302966554648) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874249) (lf 9298113875234985246772) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 96766955749396) (lf 15638241445) (lf 15638241445))) (node (node (lf 113259362508938) (lf 1135014318145765392) (lf 113259362508938) (lf 113259362508938)) (node (lf 3288670225) (lf 774711497837576220) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 14161117196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 114360350015526) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 918826688060915742) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771141) (lf 130857723125868) (lf 134704738771141) (lf 134704738771141)) (node (lf 1024123) (lf 1071984266609229874) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7084306408210998558736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669808) (lf 9298167911833444024360) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 104463000387596) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 6862963498122637312024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7969930299079227113608) (lf 8265069186607118663734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1071984264595963924) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605734408) (lf 107214597963804) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751733905) (lf 1008900880973791260) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092566125265038) (lf 1062965521542905892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 114360618450986) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428896601853558792) (lf 1135014320695902262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974220161174) (lf 837768490630152222) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 738665109437841416) (lf 1777875) (lf 1777875)) (node (lf 1711436586065690716) (lf 1062977062656868408) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2617368583) (lf 3326265) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 9297978747454954586128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7822257251347178405932) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 7674584203072756809742) (lf 1843421) (lf 1843421))) (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 9297978751853001097240) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 7527172407557188288576) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 97867541135396) (lf 16846266603) (lf 16846266603))) (node (node (lf 14026940553) (lf 94568939094046) (lf 14026940553) (lf 14026940553)) (node (lf 133603213615283) (lf 1135007169977434140) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 950373882396278832) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 1062946276330897456) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 1008911880586788928) (lf 3959660571) (lf 3959660571)) (node (lf 11511025036863824265240) (lf 918836583665713182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288981) (lf 1071950178929688584) (lf 6510288981) (lf 6510288981)) (node (lf 1843393) (lf 15973810280) (lf 1843393) (lf 1843393)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 8265096187314162008080) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 7084369478396991160372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 129751902421006) (lf 1925283) (lf 1925283))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259883) (lf 8265069170114444247064) (lf 4228259883) (lf 4228259883)) (node (lf 130305886871749) (lf 8265069198701746569292) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389500973) (lf 8707800041680603316260) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190509573) (lf 109964249595934) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 1135017065582231580) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 14161674320) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 1071964475265417264) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 6862873421732043227152) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126004372998078618) (lf 1008918473160097822) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 129751499767816) (lf 761931) (lf 761931)) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 155653) (lf 155653)) (node (lf 12886147216) (lf 79166850695184) (lf 12886147216) (lf 12886147216)) (node (lf 4362592315) (lf 1008922871206674462) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 8707908112678497615880) (lf 614427) (lf 614427))) (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 774702701744455704) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 8264979113515059462196) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 7674728318260832927758) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080514063) (lf 3441023) (lf 2080514063) (lf 2080514063)) (node (lf 4228210727) (lf 94560953024540) (lf 4228210727) (lf 4228210727)) (node (lf 114912724033677) (lf 9298167936022699835476) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 7010555472807673069606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 123158389325854) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 954876376337989660) (lf 64324987297813) (lf 64324987297813)) (node (lf 942163) (lf 15839518828) (lf 942163) (lf 942163)) (node (lf 2023655) (lf 1071984266475012144) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 819734300642754576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516151) (lf 9297978760649094119464) (lf 516151) (lf 516151)) (node (lf 2056347) (lf 93467883945996) (lf 2056347) (lf 2056347))) (node (node (lf 110512261177481) (lf 3539285) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915941000) (lf 864774695634059288) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595147973) (lf 9297996782744185028662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1062930883168108564) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 864780748853870616) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 900812289282998300) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322785372643846045710) (lf 950363984509779982) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040902862) (lf 1071961176059396134) (lf 16040902862) (lf 16040902862))) (node (node (lf 2080563219) (lf 878304194132918326) (lf 2080563219) (lf 2080563219)) (node (lf 34638307680295) (lf 810742494416699422) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 7231754255613330292744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255266875) (lf 15570108472) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 13221568645) (lf 13221568645)) (node (lf 3691323431) (lf 6715389541134645952528) (lf 3691323431) (lf 3691323431)) (node (lf 175926222979120) (lf 7527082324569524437036) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 15973056524) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 8264916047727113371672) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7527136375461634375738) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 7674593222366639472676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956873) (lf 105564055535644) (lf 9731956873) (lf 9731956873)) (node (lf 864788446778294416) (lf 900818886352863260) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523155985) (lf 1044951123167608870) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 7674701312056231444522) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893333) (lf 900827140340645946) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 1135006070465789982) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728711) (lf 1071946880394756104) (lf 1728711) (lf 1728711)) (node (lf 16980549853) (lf 129755123646526) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 7527136352371890192400) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 7600923344060025405484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1071950179332341774) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 9297996766251510611992) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 7600977398250670227520) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1062939679261130788) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 100059182293022) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 1008908577555300380) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223377) (lf 130856850423856) (lf 6510223377) (lf 6510223377)) (node (lf 16980549861) (lf 127555160834096) (lf 16980549861) (lf 16980549861))) (node (node (lf 102264984453258) (lf 1135017070347386952) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957843482) (lf 900825483422728222) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 7674638242969750470664) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 8560226103384309628990) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123158188458128) (lf 819734300642738192) (lf 123158188458128) (lf 123158188458128)) (node (lf 35738356211743) (lf 6715389554328785485864) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454791) (lf 3457357) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824393) (lf 864774695634042904) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 7600923348458071916596) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 1071986463216599054) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301854223) (lf 878285499884830736) (lf 5301854223) (lf 5301854223)) (node (lf 1360121175547920398) (lf 105557411479580) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 130306960629957) (lf 14161084424) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1071953479477887014) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 864783498371137576) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 1135023662652096540) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 16376389748) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 107764085456946) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 918813493921300496) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565935583414) (lf 7822284270745919422504) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321741) (lf 8707655913298387664908) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3959775243) (lf 954846689523646488) (lf 3959775243) (lf 3959775243)) (node (lf 128107132035269) (lf 8265006136212335362102) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 114359142055956) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398543) (lf 2349056028) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 1134999473395925020) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 950356289404665892) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315529777) (lf 96768432144426) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893319) (lf 927848737836482614) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 900814488306286622) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 7010402333927667777544) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 130854634897464) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 6862999522521609830416) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581233) (lf 7527091331768779194412) (lf 1581233) (lf 1581233)) (node (lf 1827023) (lf 8560226075896518934540) (lf 1827023) (lf 1827023))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7527082313574408159256) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 9298023806540972556346) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 792723698129174564) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940489) (lf 116561319460892) (lf 9731940489) (lf 9731940489)) (node (lf 92484965266054652776169490) (lf 1008905279020367900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223439) (lf 122607358115888) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415221) (lf 97868346441776) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14563877013) (lf 900825489529700416) (lf 14563877013) (lf 14563877013)) (node (lf 35737953542185) (lf 918834384642424862) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023647) (lf 91268592222216) (lf 2023647) (lf 2023647)) (node (lf 210014909153342) (lf 127556503011396) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 9298023783451228373008) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 9298059827641410191404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 8707655914397899292686) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 8265069192104676802624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 114360215797796) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 102258473984030) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 927847081589604380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 1728568) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547829) (lf 7231979457584931782704) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279072873654468620) (lf 1135020368882270286) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001528610995) (lf 1008911876090232862) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 9127264264) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 918813493921284112) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 8264916056523206393896) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 81373255860236) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111943) (lf 3457359) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289445) (lf 954846689523630104) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 9298059832039456702516) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 765693304271880212) (lf 15906709733) (lf 15906709733))) (node (node (lf 79174434898054) (lf 864780748316999696) (lf 79174434898054) (lf 79174434898054)) (node (lf 3288702993) (lf 116553869934620) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 950337596096102412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1044926379994841126) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087250813074) (lf 878307491996762156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134152566751380) (lf 837761893560287262) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762089264516544363790356) (lf 1044957723055947856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1908953) (lf 15973367858) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 1134986279256309776) (lf 99517413499013) (lf 99517413499013)) (node (lf 12886466742) (lf 8265060171711282511912) (lf 12886466742) (lf 12886466742)) (node (lf 8389369941) (lf 882782497342423052) (lf 8389369941) (lf 8389369941))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 7084306412609045069848) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 7822338321638029361206) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 92369915805724) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 900814488306286620) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317387923504) (lf 11408965674) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 819738705199775878) (lf 1008913531129298998) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322663) (lf 1008900880973791262) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 81372987424776) (lf 581655) (lf 581655)) (node (lf 14020088513050675347548) (lf 1062963868517138488) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 7084369458605781860368) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 7084387488397454164012) (lf 1614019) (lf 1614019)) (node (lf 193520556802136) (lf 1071986463082381324) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 8265096210403906191418) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 8560081973902582349860) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940557) (lf 123158389325852) (lf 14026940557) (lf 14026940557)) (node (lf 100617462112403) (lf 918834384642424860) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448841) (lf 1004407182319927344) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781798452) (lf 855780690384846896) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080612379) (lf 927848738507571264) (lf 2080612379) (lf 2080612379)) (node (lf 94298575369917379513745432) (lf 1135007169977434142) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023575) (lf 6494019600652427411464) (lf 2023575) (lf 2023575)) (node (lf 2072801) (lf 15973613648) (lf 2072801) (lf 2072801)))) (node (node (node (lf 40133852209159) (lf 3195205) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786647049) (lf 9298077826646756917264) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8265096202707324796972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 107761669537806) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8265042148516679974936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 134151425392676) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004497941) (lf 105564055535646) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 918844280247222300) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 14161526846) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664330421) (lf 1071961176730484784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288063580369010710) (lf 684626310076760080) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 138001260109995) (lf 1008916274136809502) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 107761266884616) (lf 1777865) (lf 1777865)) (node (lf 3326217) (lf 1071984268622495824) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 1134986279256293392) (lf 1466531) (lf 1466531)) (node (lf 4228341791) (lf 7084369471799921393704) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 91268860657676) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957412) (lf 774702701744472088) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877828) (lf 9298167918430513791028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1071953478269927444) (lf 16443613413) (lf 16443613413))) (node (node (lf 113259362508934) (lf 89620398440472) (lf 113259362508934) (lf 113259362508934)) (node (lf 401449) (lf 810740295393411100) (lf 401449) (lf 401449)) (node (lf 8707854107422429315212) (lf 14966423564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877774) (lf 127554489745446) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910035) (lf 837768497676632116) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 927833887449874462) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 5239505895649074839560) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 1071986465632518194) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 7527028265980833103888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 6715425585324827770924) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 107761535320076) (lf 8389369885) (lf 8389369885))) (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 7084324427007554584600) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 9298086854736732602422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 1071986463619252244) (lf 7047274569) (lf 7047274569))) (node (node (lf 79724190736521) (lf 102258473984028) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944616) (lf 1135001672419213340) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092016033906830) (lf 950356289538883622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395719213236274) (lf 127554758180906) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330573011789929414664) (lf 864793387331960867) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107986125593821334) (lf 864790088797028382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 90169080578056) (lf 1827033) (lf 1827033)) (node (lf 1711436585663037532) (lf 130857453813816) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7084387473004291375120) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 8264979109117012951084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843417) (lf 1071946880797409294) (lf 1843417) (lf 1843417))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 7084387477402337886232) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 7600959383852160712768) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 11006312484) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 107213926793246) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602810945683) (lf 864793387331960860) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436448785) (lf 1044951123838697520) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 130853695324208) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080595979) (lf 1008913531800387648) (lf 2080595979) (lf 2080595979)) (node (lf 11511056563710617518104) (lf 927843783054671902) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385289) (lf 792708304966385672) (lf 5973385289) (lf 5973385289)) (node (lf 16913268928) (lf 134155988795496) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 40134926016521) (lf 3162439) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 9298113855443775946768) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7822239241346715402292) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 15973072910) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288686607) (lf 8265096191712208519192) (lf 3288686607) (lf 3288686607)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1071984265669705764) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 112163272884254) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 927853678659469340) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322190992) (lf 14966980688) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974963) (lf 8560226095687728234544) (lf 974963) (lf 974963))) (node (node (lf 12953264273) (lf 7084234350616960499728) (lf 12953264273) (lf 12953264273)) (node (lf 1126004372998013082) (lf 1135019264605519902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 15973023752) (lf 1007709) (lf 1007709)) (lf 3293453))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 90119) (lf 90119)) (node (lf 15033630864) (lf 756683904920027152) (lf 15033630864) (lf 15033630864)) (node (lf 35738356244511) (lf 1135023662652096542) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 1071984263790657544) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 810731499300290584) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 9297996781644673400884) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 8560226076996030562318) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 2886000655) (lf 98959536406556) (lf 2886000655) (lf 2886000655)) (node (lf 130306960662733) (lf 1004392885984198664) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 7674638259462424887334) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 138549404860446) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716796102272647188) (lf 1008919572671741980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 1949907) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 1071986465498300464) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 837748699420672016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 1071950179198124044) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 900803493189894168) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7527136373262611120182) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 130851816275988) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 878307490654584856) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288703017) (lf 918826688060915740) (lf 3288703017) (lf 3288703017)) (node (lf 1504246261309063182) (lf 130856850145294) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 131407344877774) (lf 8560226090190170095654) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080563207) (lf 864791194952532022) (lf 2080563207) (lf 2080563207)) (node (lf 93696104730989123407855638) (lf 819749693805658142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1071933686255026184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599027) (lf 15838576696) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 10000375941) (lf 10000375941)) (node (lf 6912663591) (lf 7084324422609508073488) (lf 6912663591) (lf 6912663591)) (node (lf 12953575601) (lf 7822230229749414133804) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 134149814779916) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 9297933715856727310360) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 7600923351756606799930) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 8560036937906308562980) (lf 15638257865) (lf 15638257865))) (node (node (lf 97316511015049) (lf 107215269134364) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 918833285130780700) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 14161362986) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 1071961176327831594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 927848738104918074) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 837769590141796382) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635)) (node (lf 16980484317) (lf 15973466174) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 7600923328666862616592) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 7822284272944942678060) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 96766553096206) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3228021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 130852890017828) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 100066497314846) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1135009369000722460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 1098994319367241776) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549845) (lf 129754184122416) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279038238836817932) (lf 1135019269370642508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 918839882200645662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272277) (lf 8560081958509419560968) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 8707800055974254477374) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 837748699420655632) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 6862963506918730334248) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 7010402336126691033100) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499207) (lf 3490125) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289447) (lf 900803493189877784) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 7822284277342989189172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370651179753903570950) (lf 89619861569552) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1360121175547887630) (lf 109955994861596) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 121509793800333) (lf 14966390792) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 97867675353126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 927848736896958504) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 1135030259721961500) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 950373883335802942) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 114361155321906) (lf 2023657) (lf 2023657)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 927820693310259216) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565935583414) (lf 8265006128515753967656) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389402717) (lf 1071953477733056524) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181131819) (lf 1008889885857398808) (lf 7181131819) (lf 7181131819)) (node (lf 114912455598217) (lf 9298023804341949300790) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 10938990620) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477609) (lf 810742494416699420) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 1004399484933111844) (lf 131405666967695) (lf 131405666967695)) (node (lf 7047094321) (lf 7674638261661448142890) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282175639) (lf 954863182198259747) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 918828887084204062) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 7231763262812585050120) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 936856480001851448) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 7084360451406527102992) (lf 127004935774343) (lf 127004935774343)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7822230218754297856024) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 9298059835337991585850) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 96768029491236) (lf 15638241449) (lf 15638241449))) (node (node (lf 97316510998665) (lf 123151745048604) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319406406334308386) (lf 1135006070465789980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412305) (lf 14161412144) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329300565) (lf 8707664940288851722288) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14563877001) (lf 900827140743299136) (lf 14563877001) (lf 14563877001)) (node (lf 35737953542169) (lf 927841584031383582) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826967) (lf 7010510420318724866056) (lf 1826967) (lf 1826967)) (node (lf 25636585534) (lf 129755526299716) (lf 25636585534) (lf 25636585534)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 9298059812248247402512) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1071953477867274254) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 8265006119719660945432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 9298086860234290741312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501035) (lf 127554355527716) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 102265520603166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 954868679756480540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 122609505796152) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443416757) (lf 7674701315354766327856) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 1135012667535654942) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 1044909887320424456) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 1071971073677459524) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 927820693310242832) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 9297933724652820332584) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 90169349013516) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 1008889885857382424) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 7822347327737772490804) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 93468420816916) (lf 16443580645) (lf 16443580645))) (node (node (lf 927820697673220230) (lf 878307490117713936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401453) (lf 123151745007644) (lf 401453) (lf 401453)) (node (lf 8117504253868195217548) (lf 950350790235832332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 130853024235558) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954862087049461892) (lf 1008900885470511148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 864783491727163422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 1062965524495695952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135256306680024) (lf 134152364916786) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 6346436645261274316816) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819316918) (lf 9298077839840896450600) (lf 12819316918) (lf 12819316918)) (node (lf 6241820701) (lf 936825693676175372) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 7379454317788934766616) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668971721) (lf 9298077847537477845046) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 8707800032884510294036) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750796) (lf 98966985670684) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318390276241) (lf 918828887084204060) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 1004417077119418404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 202317119488048) (lf 104465013653546) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1253401) (lf 1135007169977434147) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 1135001672419213342) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 6125057697579801018376) (lf 974871) (lf 974871)) (node (lf 1711436586065756268) (lf 130855843004472) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2617319431) (lf 3227961) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 7822239221555506102288) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 7379535393577343860780) (lf 1630403) (lf 1630403)) (node (lf 193520556802128) (lf 81373390077966) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 7822239225953552613400) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 9298113878533520130106) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 8707655926492527198244) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559501) (lf 138549404860444) (lf 114910844559501) (lf 114910844559501)) (node (lf 133602945179827) (lf 954863182198259740) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388905489) (lf 950367285326413872) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724904574675183108148) (lf 936845484885475376) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946378259) (lf 954868685058244672) (lf 1946378259) (lf 1946378259)) (node (lf 11511056563710617616424) (lf 864793387331960862) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798002143725928598) (lf 93467615510536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072769) (lf 134154378182736) (lf 2072769) (lf 2072769)))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128485) (lf 8265069165716397735952) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 9298059816646293913624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 7822347338732888768584) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 7674701308757696561188) (lf 7315693613) (lf 7315693613))) (node (node (lf 46731190542357) (lf 105557613084702) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 927851479636181020) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556881) (lf 14161576004) (lf 123709085556881) (lf 123709085556881)) (node (lf 134705544077493) (lf 7674728336952530599984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1288063580369010702) (lf 684626310210977808) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 855786745484361882) (lf 1135017065582231582) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 114358336749576) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 1071986467645784144) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 756683904920043536) (lf 1351717) (lf 1351717)) (node (lf 516155) (lf 7527091329569755938856) (lf 516155) (lf 516155)) (node (lf 1728667) (lf 8707610877302113878028) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 810731499300306968) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 7084387493895012302902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 97866467393556) (lf 15906676933) (lf 15906676933))) (node (node (lf 113259295359110) (lf 107212584501272) (lf 113259295359110) (lf 113259295359110)) (node (lf 4362477585) (lf 819747494782369820) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 1062965519932293132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935654) (lf 129753513033766) (lf 16040935654) (lf 16040935654))) (node (node (lf 2080579607) (lf 864790095440904244) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930803) (lf 954855485616750622) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 6493884492663606050824) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007731) (lf 12751192120) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 7822176171160722800656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028280) (lf 6862999537914772619308) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 114358605185036) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 7379472332187444281368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 9298113876334496874550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274537) (lf 6494001601647080685604) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731956877) (lf 102265520603164) (lf 9731956877) (lf 9731956877)) (node (lf 97318323159184) (lf 819754091852234780) (lf 97318323159184) (lf 97318323159184)) (node (lf 1712209) (lf 1004399485067329574) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 129753781469226) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988180) (lf 864793393975787578) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107989974220062870) (lf 918833285130780702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 7231862342004387381256) (lf 1777863) (lf 1777863)) (node (lf 16980599029) (lf 130857722282040) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 8264979093723850162192) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 9297996777246626889772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843409) (lf 91268994875406) (lf 1843409) (lf 1843409))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 7527109335172172431384) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 7822320312737077985344) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 855774093315080228) (lf 15906726059) (lf 15906726059))) (node (node (lf 14027202705) (lf 98959536447518) (lf 14027202705) (lf 14027202705)) (node (lf 102816619585683) (lf 918836583665713180) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 1044957720908464176) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 104465416306736) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959676955) (lf 1135012670153392192) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 954865381221548062) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 96766150443016) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 15973843052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 9298167898639304491024) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 8264961099116549947444) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 134149948997646) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259879) (lf 9298113859841822457880) (lf 4228259879) (lf 4228259879)) (node (lf 130305886871693) (lf 9298113888429124780108) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 93469628776486) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83417800140907063963435012) (lf 113262784528414) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 954875276826345500) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322158224) (lf 15570985064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974951) (lf 8707800048277673082928) (lf 974951) (lf 974951))) (node (node (lf 15100747921) (lf 7526956208386795044880) (lf 15100747921) (lf 15100747921)) (node (lf 1126002723126591642) (lf 954876376337989662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 7674701293364533772296) (lf 761883) (lf 761883)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p36832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e88c8c0f03b61d243b38c17172218f488b5115a232303c58d81db0f461d248958c130ece305c31e8b9108424452895d119181e2c6c8928c0b0f461d2431b817d225622fc47d914b0fae305a8a5cb1b0c6e1ee2892d119181e2c6c3d187490ed21dbc60b8c130c6a449460887db221e3052895c5831146165c2ed9134a24b1dbc8958c12a237177c2c1911a90a321cc428511997224494608914b1826446458d5161887e22f48afc8bf10dd44968928b1aa2bb1e6c804915122b722d48acc90111fd44965c8914b18261d248ac9125182d45663ed8c150bb618dc2c1879b201222d445b890111ea23fc44e91510b2e30340bb817d08561e1c5598c0b22af06bc8aa5125a296304c89a8769181605f431b85830e9244928aac3530775454e3c0840f0f99453645a9008a2971d9c60b914d182a18bc3cd8749229545463c084270f99453e21481f4a29b1d9c60b874916361f6c608863d1722075488bc415222d452e3dc88f311ea22dc4818655229316bc3e551478bc619528a2c7cd228723fc4808869087d45061908440a27f120c260513d91ea23ca89dc40703be07d289cc8f7225a165a89bc8b7201144d63ed8c14a267228c45f88fb0f71220644e88f5110144c68179008a25f227447a88b70ca944b6475889ea2572e4488cc415223144a631b91278b0644962ed8597224740dc80451218f3643dc3e6911f91e6447647a8902a237165c0df889d11ea203a88cc6370b061d240ea9117182e1da4605817d03d6205c40c88f511d6208c44f81f50b62165a88bc79b222b43dc47988f51046240c889d02903e944462cb889f11d620640f5510f8bb644363dc8655205f40bc479510b8b0e1dac81d8680a2131d243dc51078eb21d943405105917e209a881c40103e9440681881eaa1ff23d440b5011881a404487ec43f21f7208487cc90110d143de3cd87b8a1eb0e5c3cb80430d3608f2879c1eb21e32084877c901102943b60f184d70c4d089601e8224a1d7191423185a2a1d3135481050e7817e1c6a419c085106623b43f650e58dca1c7a855c2190d6e42aa854c7852151438e02380fe902722fc40950e1817e03da86fc8431055437634a8714800b083c1a680050451436e0a080f6a1b31b7c05f82e5057d428e35890a28203032431340fd81fa004408050d78bea175a61ecc41187a0f1c605451f8d6a1b9428f825aa1ab1b7c15d50cb843a432a869c6d905e94346358828f210d433e35a871e8a63031c2988115219b01942eb50cb82d20e3482d50c988920d0a863c63f0b4943163c390c38bea1b4c3cb50c1818a0af285fc6271ffa13f407f4879916621e285ec0ff217713fc2898626a173121426050b782d2011c0c850b5890e00aa859c0b701c942c62f485d6a15f013c2cf8196a15b12c436a50ab80da0962854c6b70bad40f6027903ca14f1b6438950a583c6078401550a380ce096a3fcc8ef0ff1428633b871ea13f07841fd509d8dca426e355871ea1331a8438950978dce189a23dc4550a2211ea84ac5e90b49424e28684fb0c4d210e4768842a123188428d48d18cc6234447688c2a11f1e3c2eb508d88aa11ea845c06d0bad422635586d4a10f019c12b48c7842e231a842c663106a23bc46250838a66175a840c8ed1065232e10b80510d4e08fa3f4c6630fd2232a83fc45700d214cc359848ea0fb1c4483dc6db0dba189a83cc6d90e3d41de340802b04a21a04015878b20eb06cc1df507380420acc1b65071842e1a943a0824100260daa837c28720c3085c836823d0cca199c830506d801e004412b866f057941ae36f82bca0d3210c4768852a0cf115402886a708ed419622a80510d4e11e2405c5eb0b4d1f9e0c087e71015418e36f8714a0c3095c28fc0190579146628f860f0a31417e268851aa0bb17dc26047fd91661ff243bc7fb11d221da82dc74106d9416610b80510d4e08f2416c8e91059376637480cb057d231e352874106da004c12047e18fc2231c331471b8dca0af238bc7170cce1c6a6eac801023b2404410411b8236006408e4dcf9dde0e147574dc79b9e371c6ea82ff1bb1373e82c8dcf05f6372282cc30505f2378282bc0cb0c4d41560619053818e189a828c0c50dbe0b02827c6d90e4d413632585870bce175a825c26b04be3702824c64b0ad2133429b50238c9a408a823c0bf05ba03da258c4b1094a175a822c6e50e4135666ac8d570bad410e37382bc9f77410c397872d1f75410e7ac87291eb5410681d871ca07f0ffc261c7af0f5a1a0225ec4c30b7e12f281ec4550b3e1a8c23d503b8dc61b8431350398bee074281bc8b7206b23d444e50338c6207a43299031902e40be47a88b6912f085c10c82a08fd71fac44b502d84022c32815c18d03a140a62db87cca04f193424184cd0ace14da812c64b0ada408e241853aa043120c325856d0a6d407e3d587c8a03b133428a501b9b9237741378de68e4b1b9416047238e4a19bc39150198f9a405e41388bf12110fe60ed83e287ef0fe431283f6a02b1c0c3848680a0270ccc2ae80d5026d40460ea900aa01f1c143858680a01b0f042018349074d402e2069006a013176c3158654a00f06a40fa50058c5a156c27550038aca40062f186589fff178c3284ffd817a03043134e1982d20daa6dfc20f044936966df8039006636926dfce19005e36fa7fdc04701f1) (ReplayFast.packedGroup 6 0x31248da8c51078e402c206832f21f530f62fc9233079a075420a924921fa21ac2db88f5228a205c91a49918bf2488c4ad898b236e176c2f0925124ba30f492d8787035e26446238c430f2e161c32391c3230e062c2d08c45047212b425a84b10ab234dc68882791add30f68db85db1316256c911925124ba18c42fc81d5082a459c61e91cb189e497e1e39210987b262c61e9210a4bb1da43b38c46a36f256c8db9222a4b70d4c8da9259842e0e4a888c17d222146de3188655116a240447f882103aa10548db525788ba1272928c63103aa10548b39248a447256c0ea898b132a31a44c9863124a22af40cf85e3228e493445a88b9080224044758821102247549118c4b07a21e1c620876924760d4c0f081e307760e4c1ca81b32402494e0268192a4a3256c63485f924a2240441088ff0852494a92ac17d03d5494e4ad81d5236d494631888b50caa195c80485e118ce31843b38647230e1564631523f872648fc1ca524f86fa07aa3f2c00d11661f92926c63103aa46b2925c775239549261e6843e8e37086c38d5247833e06fa2d2c5870c8e1692922c1e309a2189a881c77b0b6e440c1dd524382e207aa920c58302e2165a91fc04d0479256e3ea895a914722fc451480590e6201291ece071b8a09946e948919202224291dc7ab224141ae01f80f68387086c83541bb838616c40dd5239884a484a91bc3d3232948d630385fd03d548ce0b8817d238631d2918c1bf245f4674436522d90d221bc48088bf11fe22f432a85af2457104c3e851c38b0e470a8c3c587230d48a606a8545026d43ae2c390ea91b7237446d52278346468a912c4690b41488e0df81c102e205d40bb807f1882319c63090958b0e191c3ba909492b7262c5d58bb50c62256c54e83d3228e45ce45e88bf10de48524adc98b176a45cc5d3895b236a2e941e68413244546d62fc878706a61da41ca8393236a1e5a8b9c3c7081e488c8b98a9ca44718c42fc832f088621bc45f88bd0cae4024328855917662eb45d785870ece191c8c351c38ece470a910c8690885487e2ef91d6a43b464422151cb8b0e191c8e5521b8b5e195290cc909242f45dc32b501b9e120a1480d484190e6210290ac3190889484e12283a8a4230c64221520f920e483646e883ea41705dc0f552098b0e472a903c31f020a46068c08440a40b44f44355203884247c2900c18f030e00aa8ffc7a3083e1f328fec1db181d47ee2e985d1077547e632387c8a3ef133431351d38c5e1e6c8e951f5904223fc0fa83b98c0e1f321dbc3b70baa0ee28f9c81d117e23ea88dc19f223547c680c81f4982f1e8c60b51ef8c22184c1fd51ed83ea43ee87d8442a3d743e422051e98bda46328f3c8f510bd47962c1845d0b25478e480884a914f240445385b8a3c3181c8a845a58bda16928efc87310e14776483889591ba22528edc07b03814766205843ea3af05dc0df51c7884e471a8eac423200d474e3e691d1a2b619528e7c403087d28de48088ff146d47361a483f8a39706342d251a588521f3a89ac3530729305e21081df222919462f0855f0ca130561a983bc9823162c3134b918d621b5258dcffd0055262e608898b22692ace3cd91509317262c5598c11163618c43eb9147182e22d43cd8901172207542149114982701340154c0f82ea07aa606c5b50379302e03d81bc946f1e048d2498b98222c6c609898b0bf21f6c3eb8c15182e18c43cd844b03fa2e4451b81d50aca195c45a88b7120223d447f9115102e23cc8a88421181a303c3c381af07761e5c1a98c0b03d61ee41c183851dba472634d823aa333109c8cc50ef83aa1e6c21081eb21de44528e3c79b2333466480351c58bc2158432951c38c8e1692413c827117e24243e851c1920223fc8a951bf833e07d441388bf12121f3a8dec631228d46ee3d191ae9823304458d8b91237307548dc516790d221bc48088bf104222f48b381f4a3731054190844110d2240441088ff236f07d42db87d0a36b1a6c0c4823ca36722f445f88df0e6d46c62f890c78b0e431a8d7c409235146b68a3819f118207d4414c873105146ae8a391a9916a469e48088ff0f9d469621287cc909b23ac42651a38c62178c8a391a1837e467e45c919d91d620428cdc7850f061a028ccd01722a1465e47a88f30f7546562099172a32721a44378901117e208445e81f50bfe195287ed0fd03e9450e207914322a543e687c88fe91cf23a4473519190d2240447f87d0a2e718c48b95119a23220828c7c0470322008407f480b8b0e202a8afc82722be11028c6c5870c8a16928c5cfa306fe3bb28c4c5870b49461e23185a0a30b15ac2668516a30718bc43488b511e2110432b872d0f754606437910503ed45fe34a8712a2fb033c0f6517b8df21ef28bcc5870b4145de45f88bca2eb1b6486e436782d20d9a8b9c5e322c3458432a517183b607aa879c1d5033e43cc0fa516f833e44ea8b6c40522d502ce24385d6816302c400780b2a2d70ccc2205169820a07e28b3c5b10ca9459646686c4a2c71d743b68680a2970c84221512b82ee44462c19110a2530d4c1fb51258f3a1ee2890c35307f50e9e1e283a6a233240445a51178caa22d44809115904223fc8894c13963644646078749224a302c88a8c110812445c60985830c6e05f48948c150faa305c87b912111f616bc45f88a30b2d)) (q (ReplayFast.packedGroup 6 0x20f6480883c90cf219c43d47f391661fca42cc8d510b1202646a88088cc723b4331448191da12023ffc8ed0ffd1cf6471873c8cc7230c33148ab9192198a454c8c50cc518264588608910f22b4304487d915e18222dcc8a90b711f8e45585b88997221c265448190fa1202006c7e300191f7e3ef800ca4071e8c0ef920284931aa4108c2110491461e2f48645230d227e323889e86cf08741b350a38432428a860c21b2181421e10c9086a1cf086c87350518436414282dc21d20b5231e1c588c6a0e30e2c838526f8d6a4112821c21b20851c9610d87248483085c120423f842e08fa239c45508e511e622a84788e8f162c3a3416f8b1a05ba11dc217047508f610b823c8473085c11c42598432096212dc21904b50ae610d82b884af086412b425584320952129c21904a516a62c385a88b47161c2d145a78b0e169a23ac45508e911de22a84768a6f193429b448f88ae123a160c21b05810aee10d82ba857f086c15f42bd84360af229cc64d0a7114d632685348a77193429d453d8c9a14f21b6c21d06d90dbe10e836e86d708741b54369843a0da270cc21d1c31436610d90d8a1a308648684dd984363762837c2db20dd49b602280aea4d701140545261890a175a912c6050a49475e241856f0981316e266851a988b15d425d489f8b0e1dc4912489d8c9a120c2eb484b8e921e5a40cc42523a5205e1c183851db916863cd8c5a8b3318fc2f585870f221e3c2d0904d0d3231122cac43b18d618f44c58c670b0622742fa92610b322af42ef81770f3644e4620865f1096312c5d581d5033e43bc62a835321e607ac2008817103247ec47a88eb101e227c0de859500e2116c25d4d598956175a425c5df0796068c3c091d7101a24044259238982f1314067851a91e7471c625459988762274930864b0bea319c635863d131607fc5d58a47068a0754198879b238e312c3c381af0b3205c40be90391882305c48088f111e6316e884879691e717d43c884b50956316c6ac4599887631ac9308bab03aa22742fa81ff2222471c62587870f3615cc63385830c7a49ac3cb874911e6305c4808815113623c40f485990f6a033c22d86ed0a3123ce63588f3188149ae930843b03fe262c5238331068a319c635879124d631043a98f6aa4d710ec635863d1756075460b8901229320540f551398ea644e2888c43b2222262a88ec903229123ce3cd863d22721ee42d788f3223a1f2a913c3cb244d49a62118c4aa22b07540f5495b8c7a45c244ecc6718c217742c1843b18d618f44c5926112b62af40bb807f222a23d440b889d115e165422d845d18c6190432f879b24d207545d552698c1207a426280cf0a2d445640781bd033e2eaa4adcc6724c231842ee843b18d6262c36181ff1756291c0ea83310ac601f44ad8901222a310487ac75321e944565d58c178f36471c60b9115189631542009156a4cf07548e3526591f6223e45f888ea273160c31e91389147228c47d526188761f72925c69b0da948de3cd863d0f71455e3c39156a39306bc0e851398f7205f489c488191021272888ca47068a0cc45238c6b18c61c5c07e86f901aa38b287ac63d2221359e0ea91d49583133432085690a2913762c1879b0f9a4454481890111ea226c47888af0b261ed4304845b09ba1bb4262851518c52aee0cf81f4917b18dc0bb91709023085c8e445d9880a110221dc98b0bb246d445e8abb08760f4c3ea8ac4887746d445e898b0bb2359c55d87a308121f54562832f0876451443685b70b5e23ac4088ac09acf498455dcd67246e2aea4cbc171231122f62fc88bd236a17644c5926124ca0f1c1e687d503b6262c4cb8c5118920cbc3d184090f0e06bc3b4924b18ea18dc220886910d6240447a885d102e0f8c8b8834702e243d40e85265931646d445e85d924c210243d1832f24c710f48d38868a4c31f5462e5173a1f210f245ec5f9236a17644c59173079a359c45e51af90d211026b3c32f0f4610248d784410b5e21c643887cd10e6242a62dc5911ace175a45ec98b187e0cbc9258c5b201222f445f886f088210545d452518f521e9c3405173a36a17644c5917324a218c4197844510de22fc45e90090cae316c2ac87670c8e461c62c5173a36a17644c592510c62315c8b98650a4bb184c31287c8910723ac441519fa33e06ea917c43b245e070292dc5e50381494620487a3235e16bc8a2481f90e6207a924c5e3235d23fe48088ff0f9946be31887a3235e1952422c8e9108948ce8de9223916a484648088ff23eb1e8c8fa51b5a36a47fe3ea8c68a36b17648da8c54a3eb107c3e751cd8f46106c3c087cca36b472c5d5485f8f0246d48ff911d10bd472e31887a32387076c2109117a22e46de2d885af23e146d63d1841b239943ee0aa8514a01717b49254d6f81e200aa69bc5830b29344606a81ec8bb31f542ec4c4780fa04ea622c6af0da9310e87f886a9323235c39b483f91ba20fc187495b90fe20042508139027611f423f810301aa31948248c629043224440045d992b6262c91189910bb22b141e9819f188620844808869082a4842621c1d5082a07d2560d1d7037e31d40b88abf8bd6470a2ecc99112b6488c4c5863124a246dc2ec85b10b5e176c2f185e124ba2b0c55f8647230e2b0420a91f50ab2240461ec8b50cad26464ad922303aa262c4c88997187a) (q (ReplayFast.packedGroup 6 0x2eac59988dd0a7e264c4ca8c6b254a033c09f80eb01e241242e9848b005618f40ea8abd181e07a440a879b238e230c08e91590f96312c62a835f22054a9663584cd17562ccc320851b0a2e1a7c38986d90a724a9488292a99212435291cc8dd0a9231845d58b3303aa2af40cf810d03e6208c81a929f09ae029446e853f157a48e460790ef0faa319c22d8c6b0bbe18d469b52a788524932952c1031756067c0ea81f2a06f40dc2c952a38c6219540ea92a1916a04740f9529f98d2237426b855f0a9a3184632929d814a17d494dc6d323ad303e0bb8c670c8a303a94cd12f1a6d4a5e29491dd0f9d4a5669b9035116e194a440c63308ba220469b47eb8fd6237a949c79b0f994a4691a87b8a51f1be439a528d91ee1ee2945c07103794a263518476a50f133429a52858f4610648f85283898e1492940c68b1b7d49fe32990370b2d49f635a825a8fcb1f94455527b904e2aea93bc63d224941d61259074a3ff01443538240a223131c291507387120a2c1de48dda4ee237275bd0ff115d237675b90731666135c55e91ff221631a431f8c0f17561f540cf8c6b0f36237463085e5222206f293cc353076d23762f580a50da6237275bceb724ef442c32f8c68a29345e48c4818f08ed3fb63cb845b0d76127275bceb7221631a275bd14918c62ccc83991ff0bd6135c55e863f181e2eac3ea81d518d61c5c37c91c71d6e312c3c38fed0da61e44367927522f13fb663186f900e217ac7f988dd0f2e318481e84991fd949d60278476a2932ccc8a491ff8c7a18c48ff8c6aa2932af48398b330c8a303c8858c6917561f540ea8c6b0f36443c8a447df8fbe0382939c4250fa148e623190ee981f17ac0b88175181e4622839d07316662af463381770bbe442c6348bab0faa067c63581bd0f364446887880ca0e72ccc55e8c6702ee18dc2ef80712222318c91c815f20e6194c63485790ae23184632845d08fe131c69b889b1122148a839cc63157a319c0bb86370bbe135c45b90351a6e165c839845d0e923184938c5f50da649b625f85d10f2d48e65998abd02ee18dc2ef84d7247234dc44d811d175607548a7c19f229d48e622d845d21de3182888d1110aee08228dac4f70c4d44ae30281eaa22301c45998abd18ce05dc31b85df0b06135c8858c690c822eac3ea81d518d61e6c888845b21de318424984990c12145c28a80cf0dda07a440d88db0e61182626284cd0c123194893c8950a45444631b8d371136443e8ac91a4a217193c10450ef8da612f286ac79b234941ce63384d7157a116c69b8179188241cc15286d30d3211ca839c233046242323efc7df0ff523ae3c3879691c7120c25c44d789ae291c59985950bd6238c29f91110ac615446308c6508c6461c24187910971238e26b820d0cbe2ccc2ca863f13162af426b8a4700f217ac88888e3016223ac23190eb0972010403180a8a0db1e448bc4d9580ba018c29b44d789ae2ccc8da865f0fb9303e3b78c408b331d243da44d793162af426b8c6100fe2ccc2ca8c0f028a05342cc85490aaa157c6328c6318d2412432284cd00c649b428b45999666135c4c58abd18c201fc60785950bd646d46ca87910b3202bc02080450b4d166602f85990fb936564c584d718c21b0c59991b518d616546ca864518c61c5c37c8ff29b2b262c26b8c610d862ccc55e807f181e36542ca85870bd646d46358bab03aa471c62587871ffe02bc825c041008a168a7ffc1b31c0b018c2eb4c0f9316318436185950bd646d463588e30a9215542af8c6518c631a45d581d5181e381432285eb132626548e38c4b0f2216648bc85d3036606c42379049022200aa702c6451bce1cb47038e050db21c4c34e8f7f88da45e2607c645099a054c0a4851b0a2e14e423690a691c7238c4c544d7966646d4635863d0b2a17ac55e84d70a7e15bc2ba857918ca318c63484c70df23ffc45b90ff110e44f4274845b0f761ef491a8749120305c42d348f5809a169a477c6ed0f7523a637687b489af2ccc2ca85870bd646d4635898b1326265426b8145029a0564047809b11ca318c38b86f9041218fc5d581d5238e312c3c388eb11d2150c63290e9113a23b60d8802a91d33dfc4748ff291d717ac3c884b522f123a61408fb491cb191423191870a32145c34e84cf0e25135e26b820891c70cf418e8de489af2ccc8da8c6b0c7a16542c385eb13262654325863f175607548e38c4b0f0e237436686c70f2246248bc817108d612c446181b3036231540c8802b09860d4c0f187470c4e135c34048dd898212f48eb847d08b6118c6328c63098e150c37c84e90a46224444448d58eb6442a464c6d90e292316317910e918718f487748bf8c6e44aa459c781247122c63159126915f18f460742258d260892456c21b21a9147e10d851e90e709a48254351804641ca1a7c21b20d9085610a8350869b08541a742b1842a0d32109c2130561117e227845e88c3113c2304229841e08a22cbc5830b2d164e2c18592844f083c1134223841e088a432c87310c91f8e45f87e2903b22fc40e4885917e22123efc8e90fbd215e4748856915323bc454488d91de239243ac8ef10e9201e477880691172374446483b91ba20ea401c8dd100516e647585b88e7b23d439e487d91ea21f2443c8f51115212647a8848907323d441c487b9202221a42ec90110b9) (ReplayFast.packedGroup 6 0x4a9c63a44dfa5e6081c0ea89950c6e137c5628ac718af1e6c43dc429222d137e99d839d02ee18dc0ea843b089a112c725887b237a137c45b90f521fe47f462f487b98f2215e4618c5c89bf067c0bb86370b0604840ea91bd234622d445b88b9023a43fc81a919d03e607a469b81bd0206033c05a802f00e205849428c5f0f3621ec26f8c5901c215d43fd885718ad392e21d81770c6e07548808c7921ea312499f87491c96165a880c1770c6e075488091bc90af215c03f83d6a67f1e1c94d83530f2e0edc1ca8393009a1a6c145823ca6774cec9538c50a67b40c48de533b83aa471c213924d18f14ce61e281bea66f02fc15e5335a56e22d2999c04521194cc622c8626a65f116c28b4c57a50a315a8b4c42922d14cb63158652a657446480452f388761f6c21d87d725e54ca68fa8ba8a5e74bcc59d48198f022062993c4cd0a394bce59e8b39201222d48ac90d516094bae35586970d014b9e2119168a5bf1ba406582bca537170c2e0842b22a9494e20e81f6a3c3213c4269105120a478291dc35324760e541c9816724a54a160ef84210f46445a8bdc04904811b4636586d10d01440e34e8fd78db21a0243cc8ab10f2117a727d0d5202e2eaa725c89b18d7456486a4c67820e4bac2934c618c0a13ba62ac10703e5312e03881b925ce49c2620c28b076d2eae0ef92de96671be459b4a478346067c5d34995932a2b0c2f18c74932b177c2ed8ac49063219c41849938d3e11da47bc1d503e923ce24785d691d306a494248e5a25a23dc8bd459591e21ed226bd2f303e510ee21d87d509ad137622e8e4a89af135c21d8bab1666075463591c7189606bc3cd84dd0c7e18f40ff8a470be6197c7278787209a11f4474910911f6221440e81ed03d6033c0b888e50b460744630845b00e2158c2ca849e91d310ec31f84d703fe291c2f9918922f2461c0c6818b08da318462082410ac621967768fd707023e8a26ec8f30e9231ac26b843b1666319c31e8bab03aa17cc3cd91c7189606bc26e81d102e2165487a85971882226c1c68429023a456488187cc8b2b135c21d8bab03fe291c2d885af2031137626b843b17562ccc0ea8c6b18ce165447981ff148e029c04e8c610bba158c87a8c410eda11e432f865b09b918261f1886511f9137626b843b16662eac0ea8c6b18ce10a43cd88f30e92160c31e81ff1c9e13742db85b303ea18244118515227a23a2479c43b0cb6135c99381c502e231ac21d8b330b2a319c5d581d503fe291c2f9864b1326265447986d30d921b3c63085dd21ea31040c1818908f2471c4618c4b18aa1e1c1a984c3077a197c147824b1c9e4a6c01580bb064604146908ffca64f31ac26b8b330b2a319c5d581d5264e4be40538c610bba43d462088f3052e0e6a479c4d708762ccc5d581d50be61e5c3c388f2a64f135c5998bab03aa06bc479532589a21472983d11518d340c432a4c63a2ee195255ec0bb01ed13ae241853488774c946348b330c6210ec6308651116e43fc0b893068877135c55e85ed0fba191c3b3917908b64c94599843b18d218c40c581712016227c3698463014e09043cb82a518c617442ac84c102be195c52384eb116d4c9655e8abf0fb94c8e45b9291a1fe44f494853218c0613ba98fc53d029614d290bd21711f54c7604881ad25f14c6e263887aa6331e0c3a353178c46146a98ac6a308f14c4e23f9110a62318ac2ed855308ba4a52987c113005544be8978596a61b11e434f851aa617019c12d5309a5aa1f22934c6ed0e7123464688700957b319c55e8c6118d2176c2af862b0ca622dc9348171166643fc983d11517554c161b08746a4d3135c599859524d2028410553038cca199c38f53018b7e174c0e852ff8f024a4a934cb3309ae319c63485db1756075455e8c610abe18ac32988b5023a49a497c52fd8d9e1a0297dd1070f2d4be62fc81d0a5ef1a9c84652f5912a22ea979c5b50a494bc62a09110957b31a46338b33157a1652934c19b035e49a40fa4abd89ae029c31585db0da6195445b9035157a05c42cb8d370e92116c93852ef8832077c80352ed8f060da2975c60503e54ba6241857ca5cf116c69b52e5a2b222443cd87cb0b6614a255ecabd20714b8e87f81e889d7035427552e18c421f2296fc42115754b7602584769147228c3da47e383461e043f189090f954b6e29191dd0f954b6682582a4981b128c250859118192af62fa85d30baa12fc55e8796a5af18d40bc87530b2d4b56310851ca5a7197c10644698bd21dac2349178a5a31b4c3678476a50b077c94252cf80360642966c895104902ce03280b2a597494431352c98e924902963c3230e6d4b163cd87caa5871aec25052c18a2a012c23c44eb8c7643fc44381e90c0a13aa95fc04701ed4af62678680a5771e241ab8746a573180c3e552b7823a45648f0d1e123a94ad61fa8626a0330414214901903f1135e26b82049c9f291c631855d166631ac5238c6301fa1c5c06a86f91c9d4ace0108190a563031438d52af8de61ed2956c5b5093d265e3a48996a557120c29b4abd8e922af2952c4d10a2d4a7e0228474a537145c28c84cf0e261b3c34e879698cb1a743894abd88b6164a46ec4cf0c4d135e55e8c63253e237426b85550a86318463285ef014a4a6a476c1b311d948e64848c0fa20a07e255ed29f0faa2af491c8c65253e)))) (q (q (ReplayFast.packedGroup 6 0x51de333823ca8eb02fc15c54738d3651c6024823ca8df0534105546d8292046aa35c6b104a9519e68e94671a6951a600c82bca8cf0b446a854658d360a5ca31c043047951861a98434900f201c3f75121810a34e63f9882e9a2719bc38a4d079a0e344c13a8d389a0f09dc6834d2f898e1e6ca044d099a5e342413e8d5e84b31ac412c50df8842327a6b8c06104b1341e1418d0684530ac486f82289a7f107c69f4d4d8d6a09526a0c06704a534fe209842917ad34c630c8617224134ae35894489a1735c46958d0b1a9a098413c8d3e9a5735c412e8d2f1a62099c13f8d2b28b6341a685c25d04be09cc13a8d4128b6342a69fc25d1ae234fca2d8d08a8bf018412b545d80c2094aa2dc06128b31ac412b5457821a349aa2ac429084a2e4a474c78111d1514e937829ea8a318bc942544f882a103c2048bc6a89b1f0c3ee544b8c96082aa24c257003e1a02a23c79b222d094612883bca88b18ac9425443884e106c5eb544188660eea8e1c63d0f3a470aa1fc64b0fb950f6146806128771ad412b434d87c20e7c1a654398c9a1c8c6c4543780ae0842a1ac121023550ce38386808e4b0314392543183aa18c40f454018aca1962996c76f280145762ed932c947f1da43e44a39943e290451c8a3f22ba290aa17c64d0e4550ae35a90869ae350ac6b88d4d04ee34c2a16c37f1de950aea158d5f04f634baa15c273050234e2a14c27704fa3772a13c3930b3e0e4206fc03b08be21dc06f5425806636faa11c06d00ce14daa10c6df05be4302a0fc0391b7d5076042941b90ce1fd28d1c17507a2468aa0cc74106d54ece01f813d2765505e36c8710a7d7017c0e393eaa82b17ac323876722f1504e2368514a59719249655411896a1a640228478a80317e40c6918d2802169a936c5f524d9503e2f085470ca550360b380c30055502e2f08658a8131534a0387cb0b5e16cc32992f50a45501e4838909112a45dc29185ad0ca54586318916091ff17842af88fea80b38a476782d71ecd500e3678796a8031e1c0d7879703a24ffe0228699096a11da9fecfb51eae1cac7d953fb8dbe1a841718714a7f30b8402480fea7ef05340ad8516a7eb0b041774dc1a7ea3b8c763826d1b814fd69fa826104f237429facdef04c63c529f9c8db11754fc6323864921194f2600a802301ed37266e4827704d60a0c6db4dc9a79209f41328dc8a7934f246dc53ef9e7a3bbc1628f64a7db3bbc72082d11ec94fae02080ae9e1f3ccc7c583051e1d4fa677682cb1c7d4f9e1cd816906dd4f469f393d11c4a0b3470b53d1859e4f429f3ce431de20b2c79f53e5859e3f4a9f1c0110042064a9f0c00f0036064a9efc0c302294f767af8ee905a63f129edc6a1047949fe2ed927ea7b3201446053d781aa04ea9eac6a504754f4e7768e3f05a23d8a9e8c2d71d954f3e0248238a79b3ff495f53cb8dca0aea9e4c2711d7d4f1e99e91fca78b0a4c11c53c38042065a9e0cffd272a03da9dfc6a104754ef60238196a77718ec06d81eea6171ad498541f181a6297a0f3c1e70bfe07c29dcc5270bf6194a9dbc62d0ca54ed631685590ca54ece05d80f8a76302fc07c53af809a16a29d6c04d00a2168a9d5c6670e414cd699a8654933b087410d83f713394b8e9718822a753180c29153a7a4ce2a7a9d2c5e70c7e4e868bc93a123114e8e8c4917902d24e860278190a73f184430983fca73b109c4138d66a737120c29784c0a73342a412d539789aa00aa875c5e921d54e56023804b0b454e4e04c808d00554d560249354a72302ec08c538f8c4214529c6c11d1acd4cae2e185d3097d401e9959006a717122c0898536a7131e048e953878ea622c2897c62b225d20c6418845ea70b00fc07c53838a824e062638526a6ff04141918136a6fb1d141b553138aaa4c4a9bdc47f0a454de62aa9110a6ef068c0cf8b08a6eb17bc2bc84c0a6e7075455d53718df21e743dd536f8cee1c52427d105109d446e31a911aa26744cc2cb536d85724d8a3fdc82d0ff54dae37f87baa6d30bbc82882f6a6c74d8c9b593691e594dae16282d11c494da61658e28a6c73b3c9b18ecaa6cf0b141698f3ea6cb0b347b35363858e385a9b0c16503694d7e026935d8d4a09029adc4250852107c5e353598bfa19529abc6af0d5a175a57ac5db0bbe177457a48ff91fe194a9aac6a105da09029a9c45d1a6d363600882bc9ad7363469a837b1ad54d4617281c2a69f17fc2fe91f0a69b0cd417b534b856a1a02428c85112153e3674f85911f194d260ed863d03d94d1e2b28656a68b10340d49193087d4cce99984b8a68705d48d1533982ea4ce29a0c42b06a647ba973c1a925cd23fe47f88b4a26f20744314199a1fe44da0cac1990026065299fc17723454cee97a8528a5e71ac412d527b885249ea89cc36106a61de2880c0110155137e26f90f58fb610ea84ccd67220a242421387810fa131d602480f6948f031401544df88761f5c26f49958dde1f9226fc4df1766137c54e84df132a4bcc5238c751769392e3cd913898eb10ec8de88b70c6e05dc81a85970e9243fc5db895b25ae2ea45d28c5f88564cfa523c4df132a4bcc5238bb4989745643e54a37946e22d2523c63702ee46f445b90350b2e1d2469b88b9233a22d42c18a47174e468c0de92271316312c5d687810926229a62cc6df2131137e97984df1586) (q (ReplayFast.packedGroup 6 0xaa621c441188607b2ad3ca7d14de117453a54d783c2535aad2c15d06854c369868516a3db10340d491ecab4718ec06d81eca8ef012405f82e128ee0af2ad0c56b09a937566ea81f6ab3f077c1f147e782c61f9aacec46d0b51566e266856b0a3556661978b28908f0acc1ff47e78fce211aacbc0d303d9565637d87b6ab27019c08a5567a72a03e2235c4e92ace1ed2029c46b20964e549d68052a2bf457c0fa55918df218f406a855d03da4c8640d881f111623f4990558f882204341909180ab1b232c28c558b88c617a485a808f0975562631786548fd71cdc3f585288a5b14b42eb5587882207daac2d1f303d9560e46d88f8ab03075490352838a824a0a452c805114949863c5926081f70b8407d557fa0960742a67c4830ade533aabec0a7207155ee3b987610d01537619594dca4af155492b5579863e04da278d56709e155de2f784830ada12ea85ac457216955d615a903eaae7033c2765571900204e2ab7c65f1d1155b60828323100204da999c56d090617bc99994f0aa8b23b4aa2889caad71aec1504dd59baa04daab4c5712715559e22d8749296d44ce0bc9132aacb21ac3039196a8c30ffca3083fc8ee31dc438587c8aac715bc8115561814a1302aafc421082a332aaaec0492a15556e76e8f8906f23a82304c6092249096e12d84890d6a14f2a93c6652a4d52ce33e867908b252ca851c29b21460a92aacc67304ad52a633984570cf21164a5455578176554aaaac1af077d554e02e8114aaa30efc1db878906d94bde02892f6aa9f013411f554d809a544aaa5c22b07354f9e9f38392aa93199c33487b0aa8f05a41b655458f161e2480755438cda19ec38a5541833e4062a9fc25304aa01ac85450c78bce431c9449498aa7b095c03583baaa771bf419680d71c5954e68ac9272aa6f032c160536f8cd24dbaa9ac6df057d13ce10b821b05dd13b627685fb09e554ce210842719454d36115934caa630c8c734552f82d20feaa96c69f0dba1c42a95c6a1047d54a636f8710aa4f19bc38855258b82170c1dd5523890e025425f5521820e1492a7ec29d29fa0a92a8fc6a3009642321d7c3b1075e175aa8ec5bd0c4d546e34e869f0b51546633486770e21501e2638541280e1f42a8bc487098154562a093b6aa271a8412040fb817e03ea987c111261d544615983fcaa1f1bb4179550d849a0a8aa85c6a5047d5426245853caa0f193424190b0aa0b40bc8925503846a0bda974c4bf25d212f2a80c48309a940de2a9845d206e194aa7fc4d511d953f6030825aa9f7085c1c854f985520f92a7bc62d228d53d630381f6a40b481422054f3801e004408a54f18bde15b489f4fc38cbe3f0a990d3210f7553be46b88d922b2221c3e693218bfa4c82a76c78b0912413237ac6f50de222a2a75c65f1ec553a632f8fd2a9cf197c7d154e584560a6aa71cfc51e7e0f847c954e1857e199c12054df88ae16242eb54dd8dfa1cd2a6dc62d0ca1536607480ef0055535e1ac94d5835605baa69c21d04320ef2a68cf611ed6164474d4fc19d523f042c88fc8a99f130425d94cd8d32423253bc55d0ab2150c53b54cb8b0618cc43e54c992962534015408b927624e40154089a7021fac39b400181120004045496b87360e443a0836e92cf259c4b5802aa93f261c4c4802aa89315bc95553538c664d4aa16c219289134ae10c8d2aa7fb18c499a4fbb9f764ff29b8c63926e1344631d8d10a673068c99c48818bba2202462c7531189481e2089206a8531b7ca4f536584f650a2939c78124e549fe315927ea22b0e0ca16473d858a4d922c2c6312229132e2c2873c8903114c265445188a21202a4bc6a3292d4fe63cd9152a78b02fc9fc52d780864f12112c5df25ad083e1078224a52b176c3159294a933179ca4c535f871e4d7a44fc5e9113d0f9e1a383e7054e0bca9d4d3a90f9d530e0be94c2a9631e6c20a911687c70f8c43191e7220a240ca5853978a7614e42459396a98f19442af88bb11b61ce2a4ec353046608c4a4e50b18b0e42c2a62c54726f5530e31585db260d53067d38e3309ce3e82a5fcfa71fc20e0477851338ea644caa5ec78111fd52ee48194b9a27a1ed2a5bc5e70c7e45e291ec45508b219042bb85149b93372491e827104fa3b22a5ac575295552ce3d88626a9531c7c29e4efd852608f26e4ce071e52098c77e48739b9252a44398ec704ea37429f4d3e91e7552c60ef94af8842444aa56c5b703e90fbe1f78626a957115422b80a30bee12eaa54cdc91bce3b541318f08a94f0a5491f54a5852a51caa51c5eb0b4552862fc858908ae1e1c0d785d6a93f0b7c38a4f959f2a3ea41b98ef2a93b0edc125824d214a130c1fd549b84560e4a26ac11109aa14da9bcc47f0c76179422e81771a6e226c4489378914718d44518596a51f157494754998c7e168aa4bc59f08f14bf636492fc917f177c45f47bd8d561b8434047b78f6e17f43de5495a2b64732a49c0a729231b4c152548f83aa445aa46c1d5288d446632b911903ed46b62fe8607235951f66a8947d1a91341ea358d0688f7012c34f847aa91719e415e54898a06419a693c1071a4d521e038813aa90b003c008811ea907087410d83fea6a302fc9a84d098dd61a02683cd071a11520633782bca8ff464c221547d858a34d2a3dc01501fd51e66c28d5105a634d29edc04927b5) (ReplayFast.packedGroup 6 0x8e2b6fd03112b55b7602196db8d3608fab6cc58d0b0e065ab6bc1df035210640fd554f871e553ab6ac055005e048c04256d3818a0b02b68c54f2599598e90091b0a80b5014b3144a18b6216d425052098bda4822029c5e900a55b3e47e90f68ec710aca4e835307ee0edc1c88393049a092c90087770ec60adc340549d88565272b66c6e7057d5b2e7cb8ef506e63eaa438c79b082a07548af84410b6e21c2b64c89122b25a9ab63c415237f1e6c8df56c58c6a5a5aae4c81511e2256c93b81712b915b0e122830ead831b7c36d83fcad7f14d429c848b02295af638d801904ad5aeea518778ad73018414480aead6f3b34771826b1d815016b5b940505a2390ab5bc2d705a638a2b31cef12cc65012479d0a911e55ad63c083a8ad671b9c15d56b182ea43ca471c56711c55abe316855b0cad4c6e46b88df112245dc32b86590bf616b429152298c5a4c6a410c4c70a8a0424293882124515ab60b38190ad57161c2c58778ad531b4c05394f0ad4f14a429385b3257147763e891dd0a551f4e0fc81f70b6a16dc30286070a5647743e9530b8932117a1d6c3ad26155a961719512ad47486493956a1824258842b18ce0ad3f05f470a569d879e10fab4dc6df21815a663188654aa7b0edc33887892a795a5e0bb90f2ad2b077c20381f6a05310548145693934e5a460d7878729a546de0ef87a3236e1962814d159023a40a29dcc1f903ee16c49dc568f912204746335307904a4c1c44a85ad0a514b363178656a44b489445a92ccad1b01949b0568b8c5e58327bfc76b0bd63dfa9c0c5432701586e0f0961aac1f176cb0753058f124c12a96c4fb2a594d4e2ee9352aa6f1ba4a9b4c0d8bca3032a4ec21729394f062c393c0a96318bca5856898b661f4a375c4cf0dd5541631795052b115a1e3b39186ad0b0e2c3a08778ad0722d4a7ac42929e95a062d987caace318bcb0854af83be456408e87a3295d59a62149668accb1054a5655218d6a43929a7c565268e4d3c32c54f5823a53d4b3252cd820e153cb3886590bfe17ec2d681f7259a5482b3fc0c52b2559f621491a529eb0414a7a483f820a0c6c122883f104959ee2b29679a56e30f2b3bc28f068559d6a08804508f21a8c3cb534f8b6216bc9a7502983ee07e43039028ace71584a0556718a9e195c91288b4acdf1b1cb36c485097146868d08658acd7153432b5669916a52b608e91590f9e1f4430394acaccf1a943bc5359882a21a4437919322b245dc9ac9028a98f1b0ca635665a2b20474214902922d1598e16a8e16acc31d4caca565f824e195ab2ed2fd0549596e0268240acb31b7c3895657a6be55343e456558d3a1de2aced35d2b3a0902b29c7ad0f5e4bf426187850f2d594622c84550a39593e3cd87baac9b1224943564b9c2204bc73556478852591ab24c74921ed2e4634d828b172158960869624ac8f1e6c3e78c0f121216c48bb9588981f303c3e753458bc60f249a24c0f9212043460756458f361f3ab18c80d233a047445c9630ac8701c49384525a5ea1492b20c4890a6d58fe40681c0ac7b40ec38f563b879622caa84c4cd2a1158e68138c8c982741d46099634abef157cafb56378bea1e5ab1ad2fd066e0a92b16c0792c5946b621491ad0f9e2424b19d177220a58c68a385ff157547c62f1819f084e1e0499a91ad0bfe47c2b17c5eb231958b61e581c0ac57007c0128457022a14da912c891023a041c0fc81f70b6a4892b14c19f03f1589e2f19588aaf30414abc55018ade540207dc04901f5589620881f8992f153464b40cd89a20332b11d5cf0ec21a043b995cea66316249985487819e521ab10c55f0aca298ab0fcfe11e860b247b55441835e5102b0ec62f21ed586e1af94d4a9f70874a7d5619812640e2b0bc4cd0a71585638787c8ac27146428d859f25c1584681787baac1f18ac2c9560d8f3a582e37d87baa3ef19348fb560988de168a53cc10d14f1581e191810508520c32b02c44d0549580e2e8806eac03133c15e4c67820a319c2da8528abff0cc4afec07d1bcd494e0ef9252abf713342b384eaabf307dc186920d1049304634084c318214ee62ff865289af131c08384d6a60f209408e8895116a4ee2929c10524a53c9e318930682df0d7c0b74ef99c023be41318f268fd733b42a487ea98d318c46349430abef153466e4b1b8b9206b458d55f58912175aa03c62d280d165e0bb8596abe7033c0f355b98e1e03ccadc55f182e21612af7c015004e0642af6cffd01fd57ae8c485a90bd2419a3f5c3170fd557a62af855919b5579e34f908cabcb21ac21f55e382d257860268196a92f013ca4b55df86561102aecc55f2bb157768b38440abb7157c32c55d9916a502aaebc5a325124622aeac47f281622d444892f0aba7318c43755d18c9203cc387959aab9f4aec80a87c8a9af060ca6b55cd8bee062c02955cba4864622435c86b21fe48d2ae4c749236105ee0bd87e48ebf1d7c98255c7846a0bbaae2c21d04360fda8fcc77523f1452e208914a87ab214c1ea55c3a7164292ae0c42903ed56fe06781eea42706a42119212ab7b1a7c34e91788fd711fc08687eaab77011c0c955b984560cdc17b55b78e92169aadad33d269156ce337871299ef157c2a68cf6ab6319ec38955af88de145a899c635226556b62ba84630a2d433603490ccab571d8c95d55a980ba))) (q (ReplayFast.packedGroup 6 0x23ce84588f2914b22949eb50f183aa0414bd54f1383aa161487881f49dc31e1c2eb4ed3a0623442148c29128b50e363a0838c9d8b3b147ab8f1304be3b82762d63b1da6099c762563b84c209cc78351e3834658ea806d1e32019529ea5383929ff702ec7fd4ef9806a3be2bd5c32301aa3752bd4cf1504ee3c026e6cfab1b995e9e2d88652af4b15d428d525b80fe496abd1cf031cce0c1c79657a18bc64ce2b16c1a32c59213e0d1963b109e45a2998c0250052079499856978c6e5a5a85fc04b217d4b7634c92dcaf3f1fb4040579d837200c4043408380aa00d434684972e0604ac041579b8bda45e2a1bc163286d5e6602b86a904e208429d7c645275d5e5e00c80f6a1b702ec86d57958b1e1d5a77ec0431df95e4e0228992af2300bc2718ef8af1f19dc3bc578daf1a2dfa4ffc9ff01ae036c4fa49ff93fe034c548578d81ae2862bc5c2c30e2d5e2616180fc8157124405555dd83aa18c4aee5787a0b2169abc2d1f312b5380e70184991fdd5a9e414890b104a225408396a6af075d6cbc0d017234959f648188232cf95dfe20a94ad244104660338118abe705c4af9488b91164d4a9d7c051275d46be20a94af235d5df623f854b0a515dee3d187ceae275c4c8ae57798c5618bc64d5777908222626ccc72b1b315dd63d392baa6d718f49b552b9a81e22d4448915925725312bb9c1771a6d4cf620a924ca4cb17d425d488b91362244989481ba4ca1eea278c81b103e222c47e87bb0f6e180c27852b5a67a1612946c3f32569165e31b8596a25b44b4303928c80a7063c02957718bd645e2bb7c76f2c5d5db601f80ab003203e2bb5c17103cd07a631b817703d15da6369974caecf48048c457658c8e189abb1c4390fb9486e8f992368f9b205487f9159116e486c3e657618ed208a2bafc1092d915616ac290f6988f0c94623575d813a0742badc1052b815d663b79208a9f3240c8f394f8aeaf4d5c36a575580e24be29ecd3d90cad5d4e22d87492c1d1f7e18987deaea3104ca035579a9ea2004abc574f8bea2272ac5d74f0c46184c2ba90eb2b5a57340b396ad01d6562c900574f8c46184c2ba846701e2145a984c6490e1e4c22ba6c5f509815d2e2978722aa9f1a94aa783f7273e0e2c3a088cb2d7557e608295f8ae931a94aa7530b843a08641db4ef98d124c2a73ccf3d1e3a0c1c73c4e859d0a3b141388ef89d0b087c13e8ef89b633a1c6d884991d09369601a8da4ae375c6c8a557478d2a1c42005c37700155d1621491a5202e23daba1c31b2d855d0618e830ea33f467c32a573f9bb21b7c08082be8cc71bbc331573d8b160db2b9dc67706dd020e43387f501055ce643b80e4ab671994ad95737835e10b258dc1ab163543f620a81d50f3645142db90fcae6b1ab49ab84b12e6717ac23c50d78daa1e1c86b57318d3e140c38b857b132611cc02787c323614d9e7ea8fdb0e523f7a39ed73126ce1cf479657319d9e3bc41648ecaae4b43c4422568f81fa19247fe4fab84f209b47614817902e3a821bdc37b06ee0e0476d437b9dba0dec7c44817902e3eaa92ac295102141a601590a52a2140461e09010908b18dc92a482d8aa25a3a114c6490e1e407a109c68109861d741ad931880170f6c8348214800b001441b82130006002c1144005905a21140024c618c7a0354b2788fb103a223c63081ecad0322448ac96812221315e3c383ba94fb06bc1dd4a7b8c7a582a534cc6b116928c62ac865694335c945188a6914f6286431881d518ae29f2909c6650d621de43cb43c38786484ab88c28b1d5d29a6b8887db14d15cbe8fa972da23e4dc2b91c90323ce5c8a9dbc85d2e4540be81793b687c71e8c0ef842107c55caeb19890923e95ca612b800f00360184b93c19703a153e60ed94f8ae4b5c443eb8a68ae471e74a7c43f98f3a0fe2b90c3c1087d5c7e8de9539aa7222d2916d22d08815c76ae9844098c716bc63151ab88261e6c31791aaae3752b4434571991ba1a02b8bc5692c2d5c4619084132e2145563c391548bb347d448591df0bb15c5603682568bb30c842ec46098f3a18228c1c11d23055c4eb6488b4a6b321a49ac916722b20ee62d783b8a2870f248a151b7a36e52bc45a5711888221a4437915922ee1f443e785af0bfa1e6c32a8a7d0faa29eab87c415295a46bab86d04b2bad5c2e31f904b218d5c2607680f5005548a62a093b7245222d243cc44f10f1546ea8d85a9231214442f492dcae0f1ac48434d098b12162c30d861d1a115c1634c8478ae07138424b845eae030b0c38a56ff8dae084a7cbcf971d1e3bd41be8eda9f2f3e5c74f837b1d693e5e1c283791f2d085639d8214adfb1a2c1135437874250dab7dc65f1fd1476e2f291daadf317dc85a802b012612eab7bc05d2721465e37c863d0f364c4c8cb889289af224408e81d509ad573605185f70c8a118c87585752b9a12ec0c290b501d64a92b79c41529ea0c7c910417f82c605fa974d6f325d21602b7ac485097d0e361c68e18ade717d42f88580ade3059c0f256ef8c5618b43188b7ea54307549508656addb085c10c829aadd70bc43e4901f0f520b02b74c63b0c7a3402b73c63128625b9687f88b70cad341e683953ea233075488c55f983aa10a4afc53d9a7b204da884d109236150de8408843286e198410a56e38d121264000941ba836117ab70d52b05e6) (q (ReplayFast.packedGroup 6 0x26024bfc455002e00a42f5864522f225fca51c64529455756966879b2c21563e22a84590aee190428b54df884a5efaa59ceb7116d52ae2c88eb0a41718c4905549f82e21d248dd53318cbe3ae2912c0f30e25486688f87baa3775e1493b516f8f4610248f551338a9a575245ed49926be52da33ec7d7131114a633e8529117a43f6090820687cf11341f350378bb640da4f5c76f230d24364ee87d713e519f633e890d12f222f433e890d124e257621081df157620a4485977a921b243433986790e4e0094494841f003e047c73e867907be0094160810d12ba112c7a3495d85520bf44ae83391ed124364888529123222f448688e9883e5caa45ec529135a27ac45e892921fa23a44f550fd930a24442a789ee9e4b3c941d08faca0230decb6549efa43247324f5c9290a5222f4beb89b51226153c00b8029004a007c4b384212449275622a80170052009400f8981282a527a4d6c9d512aa18f431b89ac917b14a433e81fd1179275631789d4917b277422a88bd13c250544ec862b250a25e245ec9dd128e470c4bc45298cfa24a445e87db0a5207fc48b452992f214a43ea89e08a531e7432594a11352041cb6b85510a5122f633e88bd0fb625e245ec67d125222f43ea87db13c2077c263892713d6208c5d549eb8f3a532c4f4c98f13b122f633e87d5117a1f6c4e848bd8c960f7c2c48029004a22f2294c8291216209444a84212d1214a245ec64103ca52ca33ec67d1252077cac7467d93d626143ea89eb117a247c00f8025002e00a4a4f89850c9652844b3840307be19e433e89ef26e21ec44f449ef91fa477c220833303fe24424f5c92913de404422a89eb131250544c091bb201140463ce862f2022101c0ef9116a023005c0148025003e404445a9159239a5f5c4b350118c5e503c32b96d112f614fca55891093df22f448f89eb880e27ac8db49d58c6218ac4ea49edacd624a24f5c54d125122f645e89e3a2de20a448584072ef526b622a89e2917b26b422a80170052009400f8933293e1e8c2049415130222f48d38814935b06dc4f58933135a260445b898f237a26124f5c9330f3a22f440a915908121f3a4f4c97d130a50e43209330935b115487f913d117a256c93b89ad1301278e4f9941513dd275622a80170052009400f94c9282a25624d6c1710e92202a4c7c455002e00a4a4c94b712ff1dbc0c8492993d624a44f649498f0e278a494c929131e27544a490fd12fd26862ef9132925327ac4d68929131e275422a83cf134240444f4876f296d40464d68929131e27544bf84152d8a2522803c5eb0f0e537a4f5c9ad1252263c4ea89eb12924cf44bf49ad929240444d6897f200e27ac4c789d51ace20a448593f913db1f544f65011a00e27ac32594a0a00f25fcbeb89ad131e27544a4845503aa404420689a1200e27a4be0c76f2f815f5ea1c94a0af8317b4be056dd8c6e5ac621496b093c7192c2f894de931f1f5c4c749c7852e5b724c7d7d713d2263c4d089ed0fb627ac2ed8e4b1291263e4bf8949131e271cbeb89e90c6e1f6c94289ea931f263c3eb89ec931f25244c789e3135a10ac69894a093c7499c4bf498f92925f5c4f48017005224a40c9898f0fb627aa4c7c5df02ee18dc2c18455237a44bc45a88b711721d2481a919d072a5dcc1a989ad0f02068c91388a7037a263c038849324e2278abebc97f08aa50544f687db13d618bcbeb487b83aa21eabebc9492fab10a4a4657d38c3a185c2eb57d18c8e45e2be7c15501f94c8e8de817526455a163529684af9b0b6c77e5495a92a400abe5c04d04795f268bb92ccaf8f56242d79292af7f178c9c4523fa4b248fabdec7d709ad4bce14d92f305495ebe32491f6aeeb503c23f933aae271f5c21d51d987924762903c54d2e2543c619091ea874f106c3c083a7239931e63c08425280d31de2ae90f098e745649154c71898212f423390b498db09847ac4c538ec25dd25dbc7a32b3d2cf63ea84d694971e8c8f544d789ae292a563c6230a29135e26b8ac7176e4a9c59e43a790a20e9a525d20718f10e9e0d18349074d135e26b8bb693371e241b083ba89af135c9038c792f7a292c4ccd6832011135ebde8a4b240e31e45db899918e2156cb5788b5133631cc26b8b3c9337481c63c97bd14962edc4cc8c712d5e22d463b97bf18da17b42c392b718a606bcbd74999976e31dcbdf8c6d167a481c63c863121d606140c581710c8a118cbde8a4b13362664be486572dce22d4067811d11225f1c2b38c6718e55f26bde8a4b240e159463c4ed39da65ababe3d2a52df15f163189346af870354b579031a062079abdfd7bd1496481c63c96732f7e2edabe0c18d0b4d5efebde968314954536b32914caf7b07f421d8b3d240e31e431897bf2f7a22d2bdfd20718f2266480486550cae31dc2f08c6d2b9a156463857bd976e104459e811d22b223dc2db922aaf770634bb751e183524784b5a5221881e4adc1e49220a40f1f6c21d83210fb610ec9038a4b03fe2b1c59e8bb7082207540cf915ea40f1f6c59e8bb703aa481c21d57b78aa25edabdcc76f23615ede20a97b2af6b150c37c879b2c9e5a0447857b3ad4e041c3e94c618df2157463057b1a22216cc96251eba3d61f3abd7c78711395dfe19083d32efd5eb60bb93529817179460557aba75a4d72b1dc219042e0a729ebc6372415) (ReplayFast.packedGroup 6 0x364a75ac01f004a045271cc5dd23c9336e66d8b6917ca31dc5314e378bee029c89f4e358c3614d2270ce3709c238e240bc817222a3a3c1c08eb489c3138471a50378036008408a4c158e3e439486949ab888e05241a1829505320d04a368205041617cc60a81d10b9201949ef81150176031406382f50d2a406c4d54c15a06e111c0a48343052a0d04a79946d182a02ec06280c3018e0bd434a901b13561874a3096d8982b111c0a48205038a40dc10590d120ee43042e38c15086943060a4811500d2111c102820b0be651b43268f150bad021e69c8086a0ef0454034801b29e6065c78a904ca06f111c21949ab8416193481b87070ad219044d585352d7e12240118c11086540de105864d0cb6189c83e87ab0865406e36c909a9eff12444c94f158f0e10d21f7c3f107dd3c263ee87910f913c060b481929d8f59c432c4a79820a29e2760c4152e353afe18f94f5020a55c2230c49908c1046605d81430a5e0462741c41526b137be01a96e29ba318c49504db9880e46da4a3c03d128d14a62ed85289b4b177cbb94d2f8bce5c2a693c68d2e0532e6316903698b30b8c62c4cb58db245fa658c0711b4931b609e95568b2f177c2cb4c6780865ae2610c6312dd126ae22c89aa8ebf1eb43af4c0fa952005a52bc2e7294927b617693da93d319147bf49e7a10e19bc86049e58c92588a4f0c6492b9d2766985907693a3191cb0949cf8aa2319a044c543011126ee322959c935758ac00b47898bc2576a3afc7890ebd25f632295ac83030ccc8f684430bfe06024b3c03f157925263d69304928f1a4c418820e92773b8c1388ec092671914b04426984d224cc80d828104fe3742499c2691b963c041418f1484d324cc49d826904d637ba49dc9331bba09c47ac493384ce09bc1368de684bf24cc12f96b704ce09bc76a493392665ea4139827b1e1124ce7608ebf05023b1a12fc25f04ca31b2495c6672f1d24a611d82390cce004415f491b883652f2404cf2b06023a323fbc2d51c420c04709448f8ffe1fda202c491091d069e3189118834b104cb22400da492003452b863122da06064379177268d003656b81db0c6226bc4d88bd1080e459c21f8405116a22dc08e90ff22765a548b881ed033606940d380b502e200dc006880903020f34610891781424be2202c6310cae076c2a685590abe32e465a8cb1204e040c190840523022f42489c5d12e9924460869586912710a460747278c624c8a38ed179071e168a335c389071616a2294c177225d005e29487db0e3a14a449489330cd6005c3ea8988802f25e448883330c96005c0148025003e1e6c8f5840f12ce5284102466b8cf219ac3ea89890c7a5ed44be923d244a563a38ec5290fb614a438e86410e4e24a44e885430e4e14a438e863f13b2251c0ea89290c8627843cd864113a2131ca65890311265ec238ec7270a5224a433c80250ce6007c48d871d1226045c48b81070aa255ba489c5f1122607fc495491388aa116422b853f0a8615244e88913139d24ae4f48927128e163c00b802902ee064c998491b8fb614a2393c4150a521c9c4a4819b12525edc49587d512361e6c607492b9252105429487271292066cb1285f108aa116422b88251052225448587d10f9e16cc3cd93a90a7e150c2a487d513ce27943208913a7ee12ea393c52912521c9c3ea89bb127618f448949198aa25eca489c4150f361f3c481913d2c9e5edcbda86ed122648f44d5490d83aa07da393c929021a009400f811f081a10e433c86730e4e10d474145298a522464495898512aa24344eec79b136b067cba249198a5226144aa81d5121a27b44ee86790ce61c7448c91c71369246629489851252009400f81fd2942045c6938918921b14a44f6890c987b1544b5349ed8a5225544c28439125219e40128673003e08244f689b52942047c393945693db14a44c284151ace1e0441349c9ad9230f233ec5410c5a16bc2d9865325ea4442294c5290cfa24a44b1c54d12c5248e05190388cfb24a44be867d12f215044a1892313a919f649489430cf92716140827b1b71270ea059665116926b606a8e50934b17d425f4963821a10a498387d2928718b46974923a2ba22d444892f10b665d42294c9230a5211544a1891b282a28644888929021a481a4a1c62f0a5224443cd89ed221e22d2491c64f1252153c4d686572ebe22d2294c9630a5226944918929002e19e401486730a9a270c4e28575128625fc0c989c902ee1c7475c49c38a52258c4a189290a52258c4d289230c6259ac4bf88b5116e272444890ff02ee44aca6249a592c6193c2948929296a271423f85e10a8e250c4d681fd1386194c45a88b71122456487f933f2b82269299fd33f2be225c2ae0c40f27514cfea50860b035e17e422a845927ee07424d9c10d2b81258e3278963135a24a42a689a9acd2195a4bdc4292959258e4bd89a9126625ec00b80290cfa07f448f897f0bc626040c98e4b02ee44bc4b18749226926a632797d7041125ee4bd8929267e193c4d684552d8a26ecb449415135245344d956c5a56e22d4b3556898fae26ea99fc97b2c8e24a24bdc64f135a24a400b8029004a007c49989670f024cfc4bc867d258a24248bb91bd0ca2247ca5a897aa67f193c4d6840f267e52d44bd847f0a8e503c45a889122b24ea299fc933123e25fc0d183c9267e))))) (q (q (q (ReplayFast.packedGroup 6 0x499c59081df238d1066977879d0832460aa36c4770b4d475e2fb91d689df157437c84eea8af003c19d823125e5311e0698c46a89f029493854438c5e582aa09c5eb11d5502e4008803023a22ecbd381f2a7ef45648bb97c69a2318f42ae80d50df213bc68853db832a3c041c953c7857a4b7c15d81e30c4d437ea27944321be2f229dbc7090a394e462e3903b23354a4631e9290a6b352dc93a91b0a68f1a3401d845ea67f1a841748efd0a060ba48329059052a13026dfc68b04fa36fa998c559152d4c861658d329a27199468947598eb21d1a986c6490a354c160a09390a5e319148fb52eb8bd6175a967c64518b54b0634d82950da905be85288ed02dd4ace3248516903718c4b7281e689df1814303881b09dd37ce3108611282537ae6f98dd707c237aa950c8172a8e4042924cabd001e4e42921c00f259d490687f9242a05f15648179370a47b58349db88f0a18f5d24863520b849a0efa0ccc199241548960be817515d9481600892b2a3db085c353906524c21a028f2c63d1a221be406a9320a36f118c4715181ae6a1b528b6c17916dd0d265ab834916c5459e34c869722f144ee31893c68fcf159452d421582c600dc3f38214a26f256c89b83f8a26b1e5c0e889c7102d44be97e88caa233019c9cc49978c7a1e6430890ff227a07ac4cb87b8a18f232c35296ba9b2f0134b6d4d9385de4d8c26b4d4b9e9a0f847964d3d8b1a5cf2631c569099a4b0462d486f9a7a352c1308d2c88131e8c204843f228a318c4374d919b2636446cb50518b8e17241dd4def89ce35da692c3df20a127e6257929e93170b546c145898c36161c30692f720ca12b428d43ad8436162c2c486df0d421a021cbcd871ada0eb46a386e5218e087c4c582c305aa4ac44fc93cb057a0fa400c8d831a460e5c89749f9875a351c863898b0586187c30e89f907160fec9e549f9875a351c4c582c3256234941ca8d4327960d4c28f498ba18e0eb46a386e50436162c2c4898b0d6a1a0411982370d4a353489a93ca9317431c1d68d470dca086c2c5858913f21a0411982370d3644644c549f99a8644ec35590c7075a351c4fc92b122cd27e688c83ad1a8e086c2c4858d05c608ac11a82b30056459c02e85bb0b920744067861b0b0e18346bf8d831a1a16540978def13f235dc0a5851b25ed44ee1d6913b1a8d459e1808d229a4b0bfc1808d24a233099c1408d44a18f0eb46a3821b0622033c88c839b05ee431c35a916707220eb46a383e91a860bfc6ba516786220eb46a3821b0736446406782f7218e1ad489dc7251a4644be1808d42a257500c3405119875a351c372821b06220e441cd93cb06a6147c895911905a234ca895c58b0b124baa88cc29d04be262a69dc6d90d3a1f0c38943ad85f634ec6c382f905fa35d46a183ad1a45440e6bd872d1b05364e2718d929a7735a469d821f068e0e42863c58b0b12440a69dcd3b1a650e5e37686d9072d34ee69d90c6a22b0a24a2f4d3b868e0bf410b858b0b120e546c38d230d4a1ad4a15868105161b646bf872b1b050e5e2c5858904321ad412b868104660e5c34e8d3aa21f057c25d50db8242404a869c4910da9431e17c8d42a183085c486c90d1b0d41de0ac9013889a0d0a7ebc5c70f2d37be2738dee99b705dc5724c618b0e16342e485bb2e4d2d562c3858d2bc129d6352879694df0114af349ab892202c2486c6ab0b16162434a8fd691cb171c2dd87968c77161c2c680410c75228630d85870c1a4c3423a4897807e16242c680bb2b5118ee0e581928b2b34a40dc8d0c8b2716eca8e45319ece38a41678f2c89bb05242238435073a13741a0c2c30681137626e853128da13342238435029208140d7820b29da161c219865b0be63ad43268f152d2227a426190768a63111c21a8149040a0d0c0d7946d041653b42c384331356197c860865b0be63ad4a79864d218e072c44b8f150a621e5c83b876b0985137622381491356081410585f309ba3c543cb44dd888e052410587d5029251b44d58447040a082c32f90c1086a17cc2008a7529e64c543a4831102060d041a190d3017613742ca8a19171a2c5431c879b0b2516563198595143a2c645bd967d206a38e22cac6330f36239471c8b0f1426164ea7a86f90b29137631d84d909ba336c2c98e39143231dc5f545939136228408e88db121a28a49478bee89bb2d5426e9205246d13762c9890d146a2fdc06a855d09b9164e31d84d91046209481a8803202629bcad385dd0b252d5650c8c6118ee301a53ac14929e651b44d58447040a082c32f90c1086a196c2f9831116aa0d041a190d30176031c986840114ea2f9c6758a65219307543cd978294eb43245fe958114e943263cd91ea96ab05242238b55203b09741a14b55a8da0524a7984470416196c32f89ab040a430486d93150e9217cc864910f0dda40745888b7f142a2d545c18b6b0bba18d42b18ebf2cfa01c481a92412391443e2238149221e0d0a86dd0db166e1334986510f888e052410582050be626ac88790d30869443e0a4946d1356111c102820b0cbe430432d94f30176031c9868b1116fe28545c1967d0f3618d4a5c50d3a06e53ccaa9959323920a841158196a19353cc5ba8b25166a133498680bb18da0b9cac982a0a18338dc86450778bae189c03493de8a63193430d85309b23139c6c84d9389ca) (ReplayFast.packedGroup 6 0x2e323d0c32108261f440d295df0f9e1cdc39a877d0efe1e8434288d08817477c190840b088116862d088f718f9328619693d8993703d4a814c7d97d631ce3188321082648b261cc40b2bbe43e49394bff8a9a4a745ff4a758d3629d24f0c5f921fe44f44f04b7fafae41ca2d0c5a10339253608285650646034c9ec45a1929a18c40fe8a1916fe159432b88b7117644f446d8a190bf21e1c96387d70d7616846034b7f83fa28642b281af03aa17e43188323020a502c09c865700e222dc92081d083db43fc89e81ed0f76033ca874aff8c622dfa4f0c1eb21ee05c43a49134930303d4ae3494d929a2f4431896a30aca07f450c494d8fae07543188429222e1e6c84c8cbe92975f2447d419d90e206744c08a9516c6252c57f8b8c929730e44a5894d13c22d2c54a8b6f0bc62c540cf8415232631ca4f0c7ab0c920d4c3b4901f045227841c98709247d31ceb4e8b6e98731f5c5c68a9515ff2c54534c5e314d256224c0c9b115fe260466491bd1182477c5e0c413228126060ce89b115fe26045e0933d2356301a5e0d2a717d52606438864917820d4c62987692c56407c114923b07261c24200923f249a260480a4bc18c6231cc61c83cf267a2f02639c631232a30e664796b117d52bfe61c8aff1361313e45b9698987306743eb89b118722d5e215930b06a60edc1fb929b22aa066c1a991bd1172467445b913d0bc64a9c60389810f3629ec5d982b5056623b411a83930722458c0b8804f0082093435881bd2dea2d5c03f8bf2987326c40ce87d708562e7e0ca91bd116a45645cf8c9b21aa2f025cfd1bd116e44f43188175173e2d5c9538c070f364c8c3dd94431d521d245d9881718720cd474d4c3985fe1cacb888e92973f05d41e88ea096af2e7c5618c3895ff4a9c5ef4ad7889a3a6a556caff155a2b0e31897d493632ab447bc429295a22d4b4c81a18b6216bc41388f6833b06740d0487b81d635ba0d0c1a1197e18bc5ab879b10f62f420d0c1a11362537c5c649b1ae3e06824d7d5970c0e29ea3efc50505ed11166b38c0683432b5c54a90991559067643887d7033a06842228b6f16ae1f7c197832b06662ca459c95b914311f7e20783c90bc6454a222c1a12e3e32848de88c123be32ac3b48229189e104caef41a195ae2b845768781081e4644aef9761158506763eb8c73033a2d2c5b78b57078a103c2f1843f22c2450a0cec7d718e633fc8de88c123be22dc87f86310bc626c465589af18fa0f3c0ba9343088a467c0f381eb033a0684017812f03b21f7a67fd1bd1182477c45c919d2f4247646474c7395ae2bb45678781081e5c84639886899fb1594b514ce7a54e2f425fcd22320052dfe2b296830cad21c65bf887119cd2dfe3eb8cff0f36403467e96ef16fe21ec5fc4c47918220146235153a2a6110c8b0c5fd2ba54036b8187db19cd100e1e0840322c2473c2d885af201a21a2438c87117f15776190970ea3af028c8eb50738f0e17e40d787ab06a61da41de839507261e5c35881890d3641cc109823d0e0a0ad43e4861328c121c64388cfd08220c84aee8b7e90e31f544388cfeae075ba43ea8cfe842b076c1fc863d24ee256c9a4924f042921c6190887116fd454e8a983c922e55ba63cd90f1882643c261bc6fd186d372e1328dcaadc70bdc17795bd2a514b66a3a9404a52f4eb496c52118f3648648a8488988fe10a408692968fc748444784601a5b618043f1446b8f3618e437c84c72d022224478846aa6cb19048fb52259f4a4d9476e516da44a45b454656d19c2a3ac41678e96ad9f139427056c5a7161334b6256cb9ed60b147a156c98b0e4e54af656b9ad723bb2b62c00f003203fab5fc7ab07fd5aee1638f3cad733cec1628f6288b3115c22c8535002d5ade7a98e3305aa3e9ab53cb17021a2e1ab4ac359213d5a263d596b2ac3302fcb0c5671817e0afa71ccd8d047918ce3198e38acd7463ca8d562b802a009c0c994faa8f7008ca3d5613883e584a91fc78b247e0e54118824d032606c41de56259ed6391c1638f42ac473d4c74d83751e9938966a88d49058e3472298c5311c4a588c1638e42ac473cfc712c2d505923892b0cc03f01fd31261808efe987f161cbb24b2f98922cbc61f91cb1749585600d800f032d584e2148be0ac1708841938eccac1317b4af044ed8aaa117427655e18c8e47fcbd597d0a56b05d495a55dbaf5645e2ae7c4212d2d57060b681e4a17b004c0b690bcab5b42a49ab825eab53008400980f6a78700449e155a7839601040c8559d8d4a45eaac9c0430471563e8fd853cab0f0c4409a81292c9556162b28738aae31c8c9819332935b15744d655578f3606a480c50a18ce24282a9cd53920055476a7a88d70e694df61fb937d07f953ce3249614a99718f4ac254b9903e5b3aa5ac0cf295323ec40e81e6947b15942ac8a3ca94b19a411f52ef9052242c9394fc98f465e0a7c5cf9f1dd23e2c1c0837f1f92432c7544f8b9f3e3ba41b98f8a8c13076c3045217835a58628c1c35b0e8d3d6632297709dc715d438785189dab3b8c13c827f1da93b8e7ac82751dc5306e08492968f9b5cb48e644db98362e845ca8b0309b62e4a2d5c62f26e2156490b44db83b618bc3ce878108364a4c4f793890f9a240c2d585e10bb6256c9a4887d17322e7c0b884db21d62e6a60dd183163e308c8e18c1aa307)) (q (ReplayFast.packedGroup 6 0x44ae209916a9f830f4c90a4a4b909614a209cc1390faa292a734c04d05ed292e31b8a4b0642104c90193b116ff57745e14a4b9496176c31b923e94fb1e1c53e4a4b827239a45bf96130642292c61cd5dd17c10a463c381af05212dfe21c8b7f086a104c3b4858f10d605c41cd8c3904524bdc7e04c39887230e45bfd69116fd39a621c82089b8f4ed41de4cbda4c2403a659c6b3208126e60c489b8987330e4659832b2e1d32ce84c8c5098732f4c61c8bb494f32f6422e8bda937308d41cd45d98c92461209cc13925465ba42ec8a612b022f8a4dbd2190f43146428d8465257910260ea82b7ae4a5d6a09cd6e9027246e49d88bc482734a8cbb1927b2dd2510c19985f10c9610e409c83432322102420a97b70f421e1c0d78353077a4ed42e2861b0cbe29e415b85348f4307543258c25086a32f47aa8d5316ae0414bc1953f2bf232dc73487991e0a0a9c9b2826d03c6554c6e344098be2192c5ea8787035e0d4c1de93b50b8a186c6b1865f0e460adea1585368273510c2f8864b0c6e04e415b81d5082a10243d08787035e5a44a50835323e60ef4a4d824d04961db48b190a52ae91e86bdb81d5136e26e465e975b16ae53d4b54882910d2235c659890b0ac61e8215bd4d70be22f544c489870f0e06bc1a991f3077a0934125912b0056429433382b7207d04e6a2183330c6e10e41ce840f0f02470421a822b273a163c93989071006483446d813918065aa45fb85632df61cd498186ed18c62ff4239845d0cbe3f8a631c64118c546463c0939d0f02103c5d1919124bd10262048b3ca88746e451a54338ad21334a11825709121ad49434a7994f21c8c08d8e6ea81708aca4d92c9a5920e42a00c569250d4f662d7890325894ed62eb90a92e294ec60be886aa6ff15a439148bf8c6e22fa56dcadb0f024e7455851c1881e2cf4220840910d2181c8e0512d81a652a453d48bf917e44b42cb523b82fa48ea99eca5924ce28ca991c85f19394bee36a825ea5475d8c0ff927a8d6f42940d7835329ae0ef4015945f05661adcbe983fea4f746e493d4847836623b48528846a4f75ba4558817710d70c8420990f110d61102920c24d0539102e939840b121548fe19084132e3948f6190971ca4771d4c948522d9aa60914a9f8f04a4331c34a1952038bb65c728f9c1892eb9479632091d98ad2316a8e7c69f097913e627c85090c4d465633891949f1335ec6bf87291b050e967c48f11074a3e7a8d5c1712ea904e60848551061e04e439b824300e255aa8cfc17d270d222e6698ccf111633428cac6770e4145be15a92fca2c31b0c39b515b8d6a0efa895d163129244aa8a9c3210ab21cda682c5590e69305e37c873290430424bbe452785de0ad4b2e44458646208209bc55102121cd429381370dda305a0cecd05162a1f5c6828b8d088a28640ce88710aba450e37c8c429a0b1f5c6824d118bee028ca674d059a0a06744388445143203542ad96af116e230487f880526fe34446035141835e10ac8aa444583fa1112682c7d7088a0674438820103fa30146828a190aba07548f24ec7a7620bc2695c6fd09ad339eb4196ae98d731ac4784cd5a1aa32fe37c921898870c8ca8e4b9f86461094a77873496af10a463b4ae1856a34aa222c7db08892ab63d189b4888b1f5c2228b8b033a21c454a85e3171a1be42ac879b1d8d26c612690e4888b1f5c2228aad15c111164d88ae1088a537c6734afd8c42188c1fd49b1936210ac5708b9f15c22d5c4d84445a37a22d408e8445197d2b8657e8c05033e310a4d8c9b117162a542f18b63171606744389223276926c63eb89b119ae2b8466a91bd1176236c2f1819d10e22f7c926819f2546156437c9116936345044d88cd4a28348cc66ac7d71a0a335457e819d10e24dc4478811d1756301288bc3030e6936e63cd8b84992f075493d419d8fb61f5c64b81fd143213640ce8b8b180a43246824cf79f4e0b4c76e4c9789b2067457e8b8b180a067c3eb8c439a0a2ffe3cd974497e70e5417981712b7d168622585a097a3076c31e923c970b18f453d91f32b2d28fe153950e91a31f6c10344db83be5e0a0cec871033a003458a81df084227bc50c84db16de52c4a578db9171a21a42a695df11a127bea5788b5280216c42d7920289b71f5c26d48d1970a574459c44dba8a22e3220cc7a3083e53e48fa42918bf21e5c0e88291077d085620c90ff23ce44f420f8214883322dc481841f2f8d1026069832918850036438819d11a2445c00644038c22188428b400d801a450c8e58bb3065645ba006c64f001a082c32787dd0f0e5a442fc80f3035e192438795d12ca2100c2ba8ee3261a186c30a84cf24c212c497d44038f0e17e40d7863119ee195c45b90ff22e205c40e8815b2cea1462006c631001a28648e58bd0801b450c00689ef0c6210241e3840307be193c5f98a3f228210645ff84da947f03cc29f86490e1e57449868c970c4228fa5f9c9ef19ee57448a0855f17e527be31889eea287472c5f54bf399be10645f95141a396301a89ac55f1d8d445e0ce88d103fa2864839c6310aca403691186569adf271c17b4bd197a215944f74cff846a23b2655c1db2b2d23460ce9233136116862268f5e801b0034655419d833a16844684c7da2b64b32468cb1511a257745b748d1962a10a40fe94ad143222d42b287d7259a) (q (ReplayFast.packedGroup 6 0x4a745cb83d1037601c49ba95770f1e1e442588ea502ca4e8203bc13908d62fa42b886f90c7a2ef40ba85e50aaa13a422d94b70f223fcc24c81bd0b6e4b1203ac139177a203c514879b13422fac4ba89790c9606dc03a8be524c2562c4c78bd680eb04e43cd89a117d6203c51489e90aee03cc31f85870c7a25d44bc85f10c9617946258bc900ea2fa426691d90a2e1bb423787bb11f620748fe88af17ae074c9ce85d329fd01d62f2879b0c7a05d409c897712e6152423f8eb70b6e1df43bf8523037e06f41e8807100ee01d45cb833702c2040c972881511e222bc91b87bb03ae07643a88994901f06dc406c121040918062f287810c01148e406880f112243fc69785229d6f1e6c96d87cb0c0a3adc481446b8a8611aa300c47f0c01312e3cd87812672312c40652f58bbe392a262c4c50fae13143ea813917d9493e18e96c2980b04e43eb8aee90971d4c91b44c5898a212c6028aaf249e2f0c6048be12c264a4e0d7844b18ae3e7c1a3913707061822927c139199604e467a8c910f0e076c31e81af13c2447648191f4980b2abc3ee8bc318124474602923b82fa1d4c725929127b1447621581af18ae0d843c383bf2b8a161c2fc863d130a07f4519832309de2feca58844d1aa2175c854806d2761212e88e923b10961f6c09c8bbc90971f6c0d785f30c9604e45eb8bef0866107c6ba8c570f0e0d1c1df8f8b0c124ed4145884aa47704e491d87db159548ee88e87db02722b7457881db0c7a107c8fa890321fe479c89e83f9249e43da88ec139252644743ed8bbca23b1f6c09c8bef223a07fc514511d8f3618f409c897512f213bc5f3840b17d6392c91d911c88171e1c3cd863d035e17cc3258587077610043e7890321fe44f487b874912924bd49c1879687771e1c0d7904d0b0e17cc32583bb077e0d84854806d08154a4e3ed904b82722a92262d04b098a2abc5e9842503fa16841918a32a09713143ee4b9f8f021be42ae80d5173d13163ed864b02722f245528bef177a1e042f9863d084a1e6c9498903120e43fc89e923b112a1eec87b8beb0dda1d2431f904b25ea033c26286f917ce07fc8c391d914522f949bd8be8a4173d4c1688edc997b1e2c9054c5386a6314c8fc80530bd232f2a05c3532815264611782f6905b20b42a88990a00b4014660516b81a645aa9e0c0fd0c8a4f023d2c99305ed0abe3d282af07c955ae8c69066a1f31e6c53d4bc1a45643e45e055638af212e2aa9d34b07f954762668fff2595478621391e0a72f11649cb550f8eda500a9dbc649276d3b8e0798ee2aa0704fc55e44618d121182a1bc375286d36fe0198dbea68f139c9a351838f5a460a3acc7830eb1259e09e89669b4b18dc6d24d27806a349a5b7c19d16dd52c62f694b098274e4c60944f18c7213c2909c671242553e63329734a9df5bb4b2e4b1b8b9e2c6aa1bc26d286d3a160388e84a16b42d426054cf8f5a56aaa36c1e309a23042a20d1ff117950b61c491b0a72b0fcc31351b9831e24ca8a2d36509164292884c5770c7e161c26693652ad2078443d95af2149412e31e90ff227a5dac8844cbd8f56211c65e4fff8c9a1e2cafa49c98a9e2722697c605115d101e203915e98e75b94ad1443fac5e51b2205c5f10c9650b209ccc730272102c8dc843e8a4f4e5482593ad0a4d23564a491b1296e013c3c385f10c9623543cb48f38f32469226ac5d309a9235636493b125a121ae0d9824b077910fe3c3843f035e413432594a12d224cb431f85870be210e48a2876b10d605c4a4c81d103fe412c7ff84a71a5e02b4a67865f086651041df905b049a23cc0b6903711aa585aa67c5f10f0e192c0d781d11ffe5284b48961b214a00ac9ce84d111e6189c1de83ed077d50b693d94b12149182631e8608887f5ba4a1691450ece2ac421f8bc4881731cc8dc840aa763429493d440b88165ba43ea8bd4a6f7158c9bd5231ab164ec2603c0a521dd04e663987d5027246e4b748c0698e75d8c09c923118e549d63d1959f068e51023afc5eb0c8e1d9c3c3879722ce5a44a0a8455157e1d7c114901f24ea1b1c8074c7398e646e460252a3a61e558a206d19b254506062068180a00f005c3269006a963062c499549f8b0e19142b584cd1eb247dc9c58455214931fe9338c7ea8bf178455353f58bd61914b1793a12746059462b4c4f8b0a3c4c87f85b1189d48763c0840f079248724c7c98f27e9510e2449048a85b1dbc8a2d14523614fd687595ef276317c42b98463230e1d6c3c8966d24f54c8e20087cea00b4c8c66c4ed38bd61dbcbb347b9ad5e5f0c7699005116e05c4303845b227a56dc3dc500581aa5abc76988b70c0a221c8025383a6ae49ee2c389e90c8a130cb8c48dd8f0a466c26188dc932f150493d9382898b161c30284c5132e189a9ced1f70f5e130c8cd95f489df03542779590a2931dbc8a4916711d54bd630981d32b9548c68a28abe887f05d41e784132bca10fa8a2c17110d510fe8a2843f0b6e16bc91852c98cfa5d4295ec5872b7a41f2951c6c70f2d49ee97a865691eb47fc47a490188b62402682c6f91a094986875949f230d48fe38393f4a42b15d4b375203a0f61c4a8f9d2c9072547061a99129076e549482882b5215250b2128c2b505661a04015878b04a10c4e2088312a323062411a8390a30b4ed41df516b81b629ca189c3132e39) (ReplayFast.packedGroup 6 0x2114678440980ea04e457785f904162fb44c78c9113b6002c16195e12962573455f876719c205c42048cad0f0e1e5c35d87eb1996557c5db834720211fae4ed87670f56527c3f54a3f8ad61334ae191f6904f10a441389b293c310a408691dc931f1f7403ac7db00e925e637d86fd15f1203654f8e4b15611806448882080eb002c4bc87d500e90ade0ea92b7233220542fe959680eb0b0c09c82b70c021c5c4c1807503fe2032409cef106e63e4a406c139159606548b68eb080eb18040ff82c303aa1c5c09c898328823bc45658af115d2036c03a93bb06fe3e9a300c2c30272263a15bc139056e07fc57883bb8f3629ec4bd88f0856f075409c880d07760adc527881314d90ade0ea8139056e36e464942b783aa04e46dc82b719e5102e0b493bc877704e41dd8a6d0c7a1e6c37d8a7b242223c452a840b295e29721ddc995077618024cac1d51b71203609c880d13f925e6005904b0faa25e409c8bbd17de48ec5f5498f81fa223c38b8e4313071bec37e8cea92f31f5409c8bef0f3604e45f7863d03fe28a44bc84ef17cd25e609c8bef0c7e161c32582c313d21bec8968b8502e2074c875920317ca158ca7449258e2e3ac2447c13901a6036c53247159de639141658f4089e350149b195bd20c50df683d871480eb1bfc278400b911e0df403a800b0fb610a49b9882912161f5c86a8c9c86fb01d41be800a83db4e8c0f693a0911f01d4005888f02720df4648488f82720df44ee87d51925203e3ea81392dba33ca1bec17503df067c21497450bfa43ca0f6c1b118ad002e03a81ef101e002c56281d503fa2924bad882912161f5c86a84d682c7314493397bc8017203c0f7807503da0df44bc96130fae07540058cd90f4607f4bc18a7e8017260c1ce929303fa16844478bb71186294418d8163001624924c1c1af0f0e321431e81d503fa27844c18a5e92f301d40f781ed15a23014571898f1601249621087a3246e469c478437d83da203c0f780750fae4014a99892524ce0df465141ed901e07bc03a899512f207b24e7d4b1276125e63eb81fd12f2249e0d7878703aa249c53f863d21aa278448141ed80ea07bc407899508563014580820706721e6c31e878703aa10a486a97451f8e240c0cd915b21ca07b24cac80f03de01d44ca81fd0fae426452c90c9198126c699e8a7e932b01d40f78c0515b2499c580498f88420df24bcca51124f10a4293492598fe327248cd0a50056130ca88488f88963e7a407c1ef00ea04e421d8aef101e04e46788c9103aa2116422888992f62052407c80f0fb90f0e3c0927310a20f0a407cabf02e204e42048cad0f0e1d7c665955f24e910260ea9199256e205491a437d918652bc5db88f106fa48da0f7c7d500ea1f6c09c81ef159610240ff8a4e881304e48648c9283df04e421d81ef1112203c4bc81390776102467943bb83aa04e40ff8a6d131e0eec7e48ccc877752c43c381af209a161cb48864b29420eec20089192f0633bc3cc9144901f203c0ea81ff2192204e4098a18901f04e449281ff101e249c31e8139111e13bc662480f83fe1e6c31e8139101e3354532480f8f0e06bc826863f0b0e18f4b48864b294217c40ea880f132a541ca76848b13621d243b5875b246e130c34088fb09a6207431381eb214a05c4abf49b18c7e17c49ac91670f2d265631e813909de3392407c1d5101d249609c81ff08162494493c88f14b9249631e81af0f0e07544f0967c8817192ca5096910815222609c8af111122bb43a98c6b246d222609c8af11112223c56e488982722bc440689fd0f3618f44448cd515d1222609c8925124e192c079899515d622249188ae6932b27a42bb863f0b0e17c43259109099a18942618517273a122423794fe911304e4578879b0a9222224c7cb5719d5260e411975a911f52bcae441ef83de180409c888f12f307fc536488f8c0204e40ea91c703fe2952409c75324362112407cc3d18aa273c2db8895120e4b12300c1392192426465741ef82722bc49338ad480eb01d43eb81ee8a4f0c8c2d045238faa32420f7c13900ea1f545f6407580ea1f6c0f78bc289d34c0c262c4c32aa512c60b881772c5e06720f7c0750fb6302426280750fb607bc5da42ff920a213445941ef896228cc19c879b134206742f5863d02ea06dc274878705fe2f840f7895b2376207c3a488fd0f2e1eec9b886ed17f603cc3228f5905ee4e8c62088ca83df1e6c0ba8401223a076c31e90ff23ce44f40f783e50f76033c51f42ff89d212c451983390f3626840ce8175036e10ac2918ba10f0e17ac4c2898305fe18042938f6906060bec73e8f4102960ad47ea872f1fb61e444a492fc8a4f48143c385eb0b0e1c8c8508527056a439460981b11ffd149e9cf83f706be149c0c846018f3618f43e78fc71206428487f913d2522079c3dd8749019e1bb43cb916f05e50bfe7548e9b1d660bec17f8e9713623a4a291c33907a20c747a944e9896228cc19c879b0c7a05d40db8bd3078a3a847a9924324e63ea4481927d227a3c443dd83010e5a39c4ba58fa2896306dc87e41bf87a20f1461141bba55a302a03ac4c500ea1f7203bc5490c0101d609c843b036e192c2f88bbd17de05d431e879b13422fac2c3863f101e28a403a8be70df211ac3dd8be911e223ec8ac881d1026223c45781d30c0a4af403b8be50906)))) (q (q (ReplayFast.packedGroup 6 0x37d67498fcd093637d2184c3091ce53a4e24a84971bf1397e7498fd886130c2472f83051cc10c2618583091dfd3a7e74f8edb06ea3a3a74fc37306fe3a7a739ce731e320c1c79b4df39be63f4a750cea11dde36f41428edc9d433a8413c827b1bf13a867d2827d1bd9095673d8e0d05ae3962129c25304aa0064a404e939dde0b3479e4e7d8b0e4baa738cfd31dda0b5c71f4df39e760b347764db98256399a6dac1cf0392175a6c5c6e5208a54041604d6b803200440574c49a0ce4b3c83242bb85860aea17ccc491cc20be472f4c4985fa3122094c1291bee04b46d54d2f853a1ad4a7e40e791da0ef2071c04900a21472001c0e30006039a695c02f010934061cb8d1a99ab362c6bb85911a51324e6498df904fe3e92649c283050237b2642cf4105fa39f263fc2d31fb131be6378dbd05063bba637c27704ea37e262ac49108ed04a609a81291ced0456090811482ff06e40bf4c4b8dca312a3fdcc550ff6507a62ac0392165312e16e933698830b848734c3d85da054407e4c138d420ba477e4bb7816a049c5db4c0580765ce422f4bdf80760b54273934710ee039a5dbc49509c61a2406f4b858e225d1c8e74b33816a048c06e4aef8746092256bc6b1249529e61918a288a5f14bc8224a5999d233c422e8ce0868b0b0c1a249278826249a528c32306422842247c48f021d2926082810d142d101e0ef8406934329e45ef49958dbe54dc08082c0931f1054493c41f16b9203e4078cf4924b18e4b2748fd97ce1be45f748af915e2cf437e8b82915f1bec5994889aa6e425a291c5231a56340240ecb8f0df22e02407c6f919d1148e37d86f918dd0df633486770e250dee9c785190a2a186c9e641bb8a865a0206cc07b0bca220c8ce81ba8017002c0df81390a4501d6161901f0f925b3439e400b801601d40df888901b20dec0db81950c8e0b0c1be87c10f86203cb3580470a2213fcb5685932fa1203e06c800b0586222403a81bf06f60df4aa681b7240a203a3f5c1912d5a54ba1bec1bf00ea06dc0ca8647240a002c161881d231e011cb56837d2cae596c0aa8df286fb0b0ca3c873d2c021fac61f437b836e06543238587240a0b0ca0a87670bd647fc02793a32d5a35ac0a9837b0f821a7c1be437b8586407c3e496cd27a10366005807502ea0dec09c800b00ea06fc0ba88890faa2afc16187d719e203643e1881723fe495496b93bf1d563abc6da849924e2338206cc12102ea054c161969f124e5b4406c80db23fe495496b906f1d563abc6da8e9309323be402b82712839222603a81bf036e21163ea87d7041920761618531280a595c3f5c7ab2d990df6849837c83df4c0c85341bf801601d40f781bf193a1e6c4da8bc2837f2074005807502ea06fc0db8195089a0dee18b8e9a837f01d40db8845240a17ac40e800b0586112c22681bf0e2e463c45794050a6219a43b58a7523fe0134a70878722f238648f741bf8fd62074226844b00ea06dc42295ef2486002c0f782c312fe27a4b2d88af029a21ec0b2816918ae40441bd8791054a22240df9224908b207403a817500160b0c2268e9b108a1c5c75882d305aa0b247478e15278a3a5a422c07502ea207475083d1089a3a6c3f585eb001607bc16189e92c5e24cc12087490f223a3c44482d1054a053470a47eb903a01d40ba800b03de06dc4228195033a4bd43f58a7e908b207403a8175001607bc0db88450586481495f844d115e1dac4f4871722d65adca028e47009a0ddc0c881691c6122be161965b280a59649b148458586113474d884501fa45ac70a48458bd60b0ca5191ff1d1e22bc16885111c29207603a800b03de1f72407c1c326c507be3ed81ef0272324c3cd8139136a2ef20f7c7db03dd1fae1968ad683df06dc0f7819502ea192c09c89250c82263c2bb87eb019e079c40f88fd21f2203c5f747eb924a34a416187eb23fe268435085188fd738541618e8f124e0b2c74b86df18ca205a0f7c7db058605d40db81390fd6260c38b8925231e390c06d81ef17cd1fae4c781b70586510431f81750c9604e44f485770fd62654422881c9343146428b8623240526562f382c3288218fc9d19010908b05d43a48845296a48da3f5c9e90c7e161c0ba864b027246c43a487eb103b07bc5f747eb82ea3a3c161879b0fd620740e98e9b2406054c493498f836e0812422c5870e92167c3f588450a31249616189831249249e7478eb105ae385247ac7231fbd22be7478eb112660b4c16b82cd1d3638548238e968a471f5c291488998762e840ea87ea90971e6c4d0481d8c7a0b4c16894a90f751fae90d88ae88133e2c2248ece856f4f5447a823880eb0adc20481fd00e913c668593b480eb102403a800b155e1f5c1dd8b0089df0b0c27842b788121f5c0058075081213bc15b83bb14fd0ade00587eb081201d440e84ef056e33044938c9c903b002c2048075132a13be5e18a331812034c31e881d033a212c2778bfa909728cc604879b0b0e19144f48c090586113437d832d170a3d9c6a8884583a6480a3f5c0751402102400587eb132a1f5c580481d82fa52a442547eb80ea2aba204c075001604e4648840919d22fb43f5813919e205f40ea881c8fd704e467487eb19ea04e467481d5157e05c440ec88927751fae09c879b26d623ec40e8bed03aa568a204c07502722fb40ea8c910812) (q (ReplayFast.packedGroup 6 0x42e9ec91c313ed02e60ce80b927762b7c9538bda8173067431893bb2b224e643cd82c3201222dc89e90ff116a4564318854d240e502496280b90c0a114c264877f0efa4abc0cc89211546042c45587fd02e650c494a803b01c14abe3a792aeab2318c4ac5939997c64e64572558b833a402445b913d116a456487c90d51751334e80488b522b2483c5ee90d519a5483e80488b5241e4f64a578aaaa41f52bc6014ca18aca328233cc17d262119ce33986790e3e11624e4d20f24e51ee631887b882f704244e4417382e605eaac0c18d29f555fe0c6876f2f825eec833839aaaeb15642a689d32b9a339292cc21d24b135663c78d589d8f3b1c17b556583b618c40f551c58ca2157c36191b2988f18c42b08c472389557e159937ca5e3161c978494b92964a4a9b5d36b077d085642f82149f33056c25c4af38a9a157c5794f259e4a3e623d2d0670f49527e079949eaaa717d498b4763a8161d8c0ce54ff8e9253faa97c22b0c625874b2787490dda0e6caf9934c87cb43fc8f3913d07c954460b894ff868e0e52a76c74902e20e6a990c5ed2641495e2ee9256a68f04e49a34259a8ca0962599c02f166530f62858c3ca42b17d490a54b5ad8a456a58ac19d162951b680596088eb31e9c3ac4251843609429cec64d273904de191813691bb171c46e51ed88aa47b28a2c02328d9115e22b91448f4359443d050bd804242f29c8c5cd2721484e3c29212932f18b44cb51498bd6452299fd33f25ed52868c192fd0f2d527e90c82f6a9231594191946a87cb1e6c0ed83e507f143de0b8817707362fce3b7819c87cb43dcb2783e5068e1d2437682a717e5521e19a822b28d552060529490a8d71cdc39a86bb0dda0a94a4382f6a41f483c92754698e921dbc294819c9767107c5d954598bb6178c54a4f0582b23c12a2bc58302ee36944538493037921ee266856b2b364e2c43d4e83882a3a0a652d1cb194947468e891cca8834a9c5724cdb99b62d9a656ccad02722d626eec07f1bb9328e9338ca2a83f2b0c55140998132515a9fbc8f127ee23ea9ecc5db27b1447e88f87b6a83b2fb409c8b16a2272f4c9b98ad89d0721a4741811d22b217fc2fe9112a7d759a48044ca5a7fa32929f2d28516314f660bb9382a7af488c32853c9833a4eee9119008a73307548a388b721fe4f5c9cc8584a763176c40c539982e25dbc006538d83fa2882258c74909614e0eb6f9588a47b104491e5331a6622a424d7ca27135e2f8a491c92304154dee2fc87970e92541257dc10d15f54dd631586fb2c224022898d1312d154436317910c981b01fc2af86c318194dae2c385eb27694d663b79412a5771d7495d4fed8df60c5c3994b218bd63fb47ac4901894624040de49af8c7a5f1445b90ff227a26ba276c3191641035606a86f909d94d1e9a38a8707822a220bfc03102fd4d1e1e483cf167d4cf63cd87a316cd3f362c7813902ee3f32990c1cb2e1933be3c381af0779077e0ef8b5c97df2e2409c8cee8c034c845f7449f893e180443f4cd780c64122445c88b19ad2ece3d183e490972e9454e884b17654cde02f806320994cbe9cc829ca64304e458c53178d7623aa982c5770a314bd62ef817703794bae327800a97d718fcbac4b1597d604e458a52e582722c2a96dca290272281296bcbe502722c3a96aca630272284a3f1c7e32c194af69978da4a55b07545eb52aba71a205293acc6b2c9d457e37d832b2bbe457c2ff956494a35ba493a444194a21102949c6f9124949f637c913d124949d63ea81392bba2c62890d365023d367609681331b39382e0988e0a9f9753d4434912a9ca3394470981311d1136fe24d91211b7d394609581231ca137d66fa8fcaa19f1b6486751dda01e4772925c6df05c61a8471c497d92fa0672730ce61059639624d2d24b1b41118601a84608af726942bd49db93b6254209ec13d2ded3d0e79c8e970b223d0a7e5cfd11bee12647e55255a4a21d1c807524b9bae0b2c6de4125a496049492a5271858e38fa4edc13913b5492e9258e0ca4ab399c0938f62a4631b7c91888aca49738a40968e3ea203006488048a1827233b236ac4b5008a1b5445093eb29f1049609981251ced48ee6998d4f05a2346a918c7ab278d48966808d4e9c2b385471e85911c8d486e133826b1f4947f66a393211a3547769e4901501f93cf67778e4105963cf28eccee91e6e0b2c71d51cf85161a6c78ccf1928d536e61709474990b32147b44c9399263d947a982851bbd31be6378ecf1bbe09f47b24129825236e46ef42598d360a2c11e800f009a472412c51a7ac2a4c7278cc6b128b201b478c516f8d6a5af28b6c6650cce51a412b516b8a0a3f3a8adc00f2f2d0af616182bca25b1754b0150f3829a4e12859c0bf05c231d26dccdb91ec5425e173917aa1233cec9f28e3e9c0b017c70243d5874250dc1ea42f985f25e8a844c0432a15418e16180f6958f184c5634d2b80ae34aa825ce1d1c6609b46d05047a5be1c8c87292b11d55363611d82390cce3632822c5eb0bea4192802c61121213fce30892d49f9b45b45654fab8c264c5a78cc06b21ad3ade6eb8dfb059e36822cac5951ad93abe370871e8dc71aac391871f26061b8c95590889d571acc29b4ea5860e3cfa6e6cea51b9a3c42752cea504c63eac76e4ea59b7a09846f64e93899a508a739c0672609) (ReplayFast.packedGroup 6 0x1bb4a04959b17b912c62f5876f237250e44b8896f0f0e2c8423e847f1cfa2f74ad088ec842b12c410a81fd1469085608586452eb206dc2c781fd042a288a278cd0b09e256b497d44b1896248cc55844b18216163c3a584b1042a2a7a258c5e3270612c4a82475588c6461c90a85750eb626da3a5c10b0ede5dbc8c38171270617842f18aa680e701cc0ecc1d902151afe2f1910c87b352cc8de41d9a3964a9c0ec86bf07b243ac8c381712196313c2008a7d26b51afe3188661acd219421eccac3199d01ce085863100e6289c5f1896f175243e447d9177237a194455195cd17b101ce039864f08322884597913b03fa2a72039c10b2f761dbcbb7918702e201cc8e592a703b3507c572407380e6207cab28be317522a8c5ec879b0df6178c89a4073921623048de807282171f5c02c40d1a366195202cc19d01a2530c0ce863101a205f42ed80590caa467c45d88db11621d242b281210c9e06f496387870d761e5c2fc820681a301640ce85db0c62042c32a80d12d062f12068c19d0bb618c432a966900b2042c191856512be25840ce85db0c62034432a88bb11b622dc89e88b522b207640db81390f3633f496392af0f9e2ee43e587350d7610043bd877f0efa1bbc2fc8a7d0f2e1fa4226913910b64c0c1ec8f5c821706742ed805902161984318852903791a460bd8c028cc307648a080d085f70cc48e2410b85f6076406885f90c62067402c91410cc2042c19185650bb6195445d88db116e40d445a91590f3633f40bd92c7179e1aec3e5928f0ef62f343cb975311c51986318819d0bb6016432a88b7228222ec46d88c1100a44f42b088190cc1096e26695090a7a4bcc12d847d00e24b0c14e4661a1f24b1c1918ba70d86521c5c9410b99fa2f2a068c059033a176c3188655116a0474068810b190e494c5e2410b85f603440ce85db0c62016432a88b7227a43fc45a915903b2042c9c1879d19564d240b887bb174a033c37685f9239a2ee40d7878703a211346b7937a81a30bec0684529ad0619520b7c6312cd21952068c0d117c606742ed863124461952068c1d90a5201640ce85db0c62195445b90ff02de22d48ac93290f3606742ed86310caa22d48ac9323033a176c3188655116e44f406881712c920a42294c19d0bb618c432a8451916a4564227c79b26b61f3a17dc19d133201620ecc64f21fa01620ebccfd177106f667e8bd481a301640ce88b10c62176c32a88b7206a34dc34888bb11b644f487f97c303d6079c0ed80d117c625b43a5964f2a5e159496386ef172a1b0c35f887882df04843188cab135d01ce8fa8aa280b306749f5819d00b201cc51185db1c96114205cc0ef01d205bca6c4073833a4fac3eb8059033a01cc0fe85db0c62195440688b9233a02e45e2933917a902e68cf879b0fca2ee2039c19d00b202e40fe842b0bb62034039844d032a176c40685290e922f1440b89890c62195445b90351b4a116c0bb930b0f0e06f41bb83d11d663aa43308e9b1f1a2e8c391830306be08b49878e56837b4d0c7518e991d4e066c17d83bf2a423a52039c5290bb618c432a88b7206a3694348844f02ee22e48ce913d116a45641ce8139233e1d2c4af819903b2075c96285b70efe487c0de803500e61bbcb2746618bb618c432a88bb11b622e48ce88b7206a43fc45a9159101a05dc0cc8da5246a079c302845b019e19845e284d728120c5c06d8c0317fa1f2c2b585190b6e1bb40de91a30e6a1ccc038849b174643bc5fb4661a6ea212a229d24b222a407c1c791c887af0d4c8f9842b2252502ca4e80252915016602c80b9033a4fac1eb84518fae28d21ebc5db07ae450440c8a2487af193c103405980b24fac0ce405983fa0f5c05c845306e2067442a88a9237a22dc81a8da5117246740bb85db034606f401a92270a521a4445a85830f02515c4538059010a1fb43f78875111a117c3aa866118f21142454c7d717a921563eb8ab08fcb176c3188a370ca90f5e0ce93b107ad1d3e780839a87af06742ed86310172114c32a88b7206a222c6d290ff02ee48d445c919d227a22d48ac896521f22e9c3e792c50b6e1dfc0de80350e9d01ce45487e510aa01cc1eb474f8a521d2c3a785db0c62195445b90351b4a22e48ce8883227a43fcb27952f25261bbca2a8c0d10f1222e40c8aa088a706742ed863106a610ac98583f722aa455c3eb8655116e40d489e91f31116114c558488b88560d4c8288d310f0e49e494d91cf1495114e48f90f9153a0acc67f417383260e42085cbbb233e2f8a05cc0b92792042c0ce85db0fae06740fe8a4d1c962982085d3c9017206740b99009116a4a9c0854173a01222dc81a8aa3177608943eb8be28173067405c93c903fa4fac51340b98fae02e2085c97b154502e60ce93bb017251045f140b9833a042c05c93bb2b16507ca3492a7201222dc81a962b283e369422d81771172467432685db12e205cc26c89a10bea120ca80944f0ade499404d84b9172a01c4047802b0d8e1b3491381bd0b1a2f1c0cd90d682e7402445b9035283e369422d879b227a18c45ed856b01e623bc28c40b9833a176c0b99009116e22ec81a88db19a602e426c854112862f8c5728cdb03aa3294a348da52066222c27395530e6105ce0ce85db0b06076c90780b90f4648a2085c10b13f64a9c513410b8216280c51a84212499))) (q (ReplayFast.packedGroup 6 0x1b4c11582a31416090c1d48377075503e63ed80f9107e290c5968c3b15fe2e8a41fc7db10b620fc07c8207035e262421589ca9313262456f863d02162b0c3e6864d02f62e724e5c07315c126265208ac3143d216e07c8b2b140e159496688b522b24354581483f81f220fc6128a43165a1e0442d8c3b0402296c55c485b8c621594b3c8ba2907f1f6c41f80f90c7a216c5c98ba119fa287a42dc63d01f2075442e9455288d20fe07c8a07163e2cac317967b160503e63ed80f885f753fc93b40f9840e0bec07c883f10b6584c4b8c31d0b41247e8648be090b710ac8ab800a907f03e410385f905f611344d8885b181220fc660485ba8720c74480844b10b524068648bd290b7109491640f9840e17e417d80730216103407c81af0856207c42587cd0c16431c2268d0a81f3081c22680f883af10a40eb40f985f601cc085844b081a161c2fc885b1202342c07c852904be27a4a5886450f224624bcd9187038a460243cc41d1811213e4c4953317c10bee3ed8207109e113417d44b18aca4b3217dc31d096206bc2fc878710f22c5c58c862f02f6159458982fb259a2c3c45d889d11b6356c9478567162121e63c385f9035e10a422583bf1aaa354c9da44b1835e281450e8a1b153610acb238a170c9a17e43c391570f9a0efc9099728803f10ac40f801f06a612c48f9819c909f247c100884f16b62934544484f92e21e0443c8851109e2c6248fc91f13962c5c5848b1913f718bc67e49cb93962d6c08289c8923f287448f89fa95c3290456fd0c917412ace60481db1f912a8e8fa8b0a9537283c5028a1d28a2286a530ca05143a29a450d4a5b992e2e8a526c79b141a4ddc584978122d1292e9c48b9294932a6c5618ab8939310944e44a37a7025ddcba04a2f94be04145f04a27943a2c644f78b6686ef0ddcb0e483f884a20fc6b347e797aa296c3f38105034f10a40d341bdacf606f2511cd592ead27ee3cd831d140a283450d8781156618bc47f89071426483446d924f1a0a040c52490271429272e214810521aa241c484920d22ee4414ba18b590aca4ee24d7cc0902162c62238c62b08e126a66518be0934301cc0054989882e10745e9496f92de2caa20dc42108362c224b8ca1d10a227d24b7cb8f16b2214454b496d99b2105c66049618c46184c28b82ed0a290f0e1e18a8692bf14dc29c848921c9252e9398b3e92872a3c490c31d238922a64548b2a8fbf140c3ef43c395120f0c540491f940a109c506490183c60084aaf48ef88522892471c8ef16310bfe17f8a8111c62c6217fc2ff11df2d6c8f88a9885ff0bfc2148a892c664aa2471cb0910a3478c212885125fd0bfe0d482ff156522ae2128aa091532a0c58191f1163d21765d08c231656499c61d4529a8ba341a238c529266a296a012c02508e1216e2f685a310b511c600c801100421dda07cc85d01f211c2453c54d0aca285a43cca812aae2a6242fd3a3213e4e8242ed5672dc503e632291ef273e5064159801301f23b1c34e874a8b47232cba4950b0b46004ca0c91ee88e317b432291ef08e2169c0c58e192a323b1a238c85d08e2012c3a5485d81f23b1c34f874a90b717b4465979b0b4e47bc0c594a51c31215675a8c0e9097207c3e687870c16185c30c8797077e0ff48b38ae0903f0d84a9e480dab8a0bcc17b82b3056a08b434087e991da32f23f2c7290e5a3d923e6c78726d51f2e0c685ed0ede55fc330957d0baa430a330c39b0cc20e52206c18d0ede5d641cd839508961134206939e8eef5714834474b85de0bdc15a87108ce70e24ab585a688ab303c0a58672881b0ad41f9835b0ede49642f58389046a08dc170962f0b4e1e9422a840d098919861c497868b57499c626401f86a60edc2d5801f2ab116ae89482b505660d4ca6784b107220e4c0c781870eee2762258d129056634c4ae28235046e23b48e043e78a2a4d4428b41d988560d4c1db8d310b0e1dbc9ac91cf072501ce0ec83e717c601cc668863108a315644d4444f8ab2252a1f3c07303b22b0c1f341eb8bc6157c0f543e7821617ac5ed87b9144e07f455183d9a37a49f445b41d9a39607620f5c07f120107660ec807317fa18c42ac900c83b3472c839807303d60f640ec885f089e5cb45e641d983d60f6489d81d90f0e042c2f5863127ae06bc085858707ce07f444e8a2d128628ba1f3d72f17e10f665df8a23205e178c0fe8a9e83d707ac1ec81d903fa28b43e68a2487b311448de41eb82161dbc3ce81db0bd618c4996935903b2178c8de95b5270622d445b80cf02e243dc42e913d0b4e0e5434d87bb20ce014437690c507ce08f20ecc5ab155103660ea86310f365874a65910d11e223ec2d8811d22ee597c0f9407383b212c45f183d9177601cc08580d92f8a22e444188b7227a43fc45a91590aca18c43cd961d0e92461cb178bd902e217840f5860528122f74326844f035e1e1c73e847d1641036655181750e4e1d248c38f5908b60362258d07300e50f6608597bb00e6193c87e40d995462f64801856501b222e210ac2d51ec501ce085863100e6472c10a8ac314c2272cae68661199d085603991cb042a51020f6c5eb03d90856561807380e608545138be303fa03cc08586451546178c8de88b511724564441844f07b22eec3b7918717b2157c25843d9954646f445b913d0f3618c41ec964f0c0a) (q (ReplayFast.packedGroup 6 0x562445a915914d21d369398b0889e32a0454c897b0c5e591c45a8a930ca24a74547445981aa080c0fe819d1236402212dc0d503fa080c12d89a106ee2cac5b2874d162d0dde17f862f11d10bfe17f85e30caa22d48ac83c315450bfe54592851501096e17f825b13d2191406a81fd12fe17ac2c3833901e613cc1bb87870856207c0f68749218e0bdca4f86ed0ea6002c06a81fd067214a422c85a309e24a9c5d144f189e2066c8d145a3a54e2f1222cc6311492116457b45298c6203540fe8ac30f361ed447d9177237a517cac4437785fe002c17f825b01aa07f41bb8adb237a22d408e852928aa4dcc5d1437785fe096c56183770bc6168c294c0d5067203cc27981fd089614a22d1d455149514a62f5858710021e442d1852904bd20064f4864512fe17ac2c3918d1eb24e8442f88cb02ca185cad684c286ef03540fe8a49115625c217fc25b0c8a03540fe897f067203cc279820305fe10ac40f81ed0e92431c17b949f0dda1d4c4548801169a2cac54b8377162d22a65a78b1915320ddc59648018c5e1e6c3da88fb22ee56242f188008ea7118c90a42ff92de0bfc454425b81aa080c0fe825b033a246c8048b4d16562a5c5c78b170ea60f440bc911a9237067445a891b12f626ba48dc8b7206a22d48ac879b234a2c1c1128a80909f213c6044193a7c2064c78093610b1a246a444d2271745216e3188ac30f36222442d491ba87208aca4d87930f224cba014c013005205a40734919903a2e3c58b8b8118d62492474cb6711d22a62480d23f05ed23fe31e94bb2c8923be318948e91d323a458c4889a35246f242dcaa7297a2a82429c9a907ca208c48191cd2225213e66c8aad160120fe31b879b101a20de1f2911c901b2b8c4da8be09003250c54147eb8b1a06c41aa8dc68fcf0674315807316ce4a144d743c3acd2451a17fc3c305fe0f441e58b3e8eef2abc3a8cbd310a22e8222cc31d298d005e95180170ade11623a6c41d12e102e698586ef017212c23a5cbb915863202377c7eb01de39a2331c6c92a19182636482a289d304140848b1288e3187430b935724a103563eb80d4881b002c54b437788520f4418e8f54869717b446593ad2a165e6a19ac5fd2331091e97792e683af1d247ac41bd8f3631f48d240f98c6653b498840d58fb6035407c81d7037a0ddc0398cd9156629fa0dec7db037903e63ed80d506962d9c50e81d7171e03e41238b8f265a0674a228b1881f303545c7834b16ce28740eb80f916b60cd4a4a8a98866b08ac19a94932afe2dec0ce862b16ce4cf448d434b8fb6075c1bb80d5171e28745ad834b2a722a621a5c1d701aa10340ce8471135d075e3ed81d6848f2fe454c41d783ae035427441d7840e03e419a81bd085603540d78cbd0f0e29f483a885506be075c12389af29260d2c53f8cf9064625ec2b1880111ae51aa2eec99903390d2e0ce80d501f20cd4085900912b2287446088bb048e0d2a274c4e90a4f01cc51341bd81aa06f45c78c09213233020dec5270fce18c40de90991469149e50e8b5b163215943c09679035217f480c44718bb611c2274c00b171d136e5a78059193910de44482c0884f3a3c77585911de90d9e8088367102d03563ed80d487cf53f4367874a87bb2bf41f383f686cb2cfc2138b0685230254a8b41dd8986429401583fb06ca131206ac1dd01aa01cc07c9613134208ac14884cb02e2552c1c88749068e1822148c91f14bd035606a829106ef4504103429181aa03e40ee8207066a10ac42a81d704b7016400541d7835e32f43c3907514fa0d7c12385f92b8a075c1528797013a1dac48c41d794fa0d7cae286cf0f22130c148818b0eed035607c81d70456077406a8073066a213c21b89a906ee05c426541d783ba268406ac20701f20f7411581d703ba0cd42069493033a0cd411589b11202109497f8903120a241c48488871106225446d91051ace2fd4191856301aa177441087370e6a2fec60086bb0dda34bc14e82f12cfe096a1eec1d7001607720ebc1dd0216075c206820683af07740eb8527021618f43cd93f7246e523cb27874907ba1be48c38a2c87bb2894a5e8a2a83af077407c833504ba10e410381b709b618f42128ac312d225940eb97c5064622d445b8f5322b244f41ee92c52c3a593c429877f0efa1d4433144db884a23ba265d13723760d1c3a4839286ef213c115954b072225ac3a48347206e18241bb8a2f2a6112c64c8880c86ef28cc52f841d0c1107ee1cd8169072507760ee8a9b03f62c5c5b2879b09b507ee2b292cd116a4564a7a8aa283bb077407c83350856571442a8207035e29f465e836103f62c5c50d83230f365e0c2148f7503a613a20fdc33508561e1c83a8855035e32f453e835f048e0d840fd84b1118222ec1a5c80511b65242123d5c5045e08b448c41fb8c5e2154ae28a05085225eca2388b503a619442628a13045e524a0eec1dd162e2c244fd8a0483bb1e6c42a80f9066a0b0c214837707522d644a7895312a206a43c092ff020a55041918903120e242454b920d11b64414b03830f251e5b5c0fd82a70486091c5c08b650bfe07741a58b4d29ae08aca7282ef01225c221a5c7810f36484437786f32dfe20dc3f0834b0e9a132a1d4c5652d064b321bbc4290f36286c5068a610c5e06a43c092ff13ea23fc4818905142644f442680a72926) (ReplayFast.packedGroup 6 0x1e5c22d8bad0d76157c24e43b78f0e0edc3a487970d760f9487c43b7ab2a23c447d915922ee4b142d795888757007cbe2938c87532e9454e8727089e1d249fa8bae83db1ecc039842b03da191487c88fb22ee46f42278aa8867318bc00f833907522c1437d83172c9e23e446d87350aca07f450243a986720eac00f83a903fa282219cc01f07b21d241db833887b317ac3c3862f003e1e5c35d83d9160a1becb2783e5ab063fb21ecc01f076f0ddc1d5c6fb0c5e49d21bbd1ad15090ce6540879b0d7d096e1e8960a844b1ecc0ec8073265a0dda0dec5a315a5007e3eb801e83771f0c1c941b3951647c45a841b181e619143aa41938c8a5e6a06ac55916bd02e618e9160813307549719372803f02e406a8203036207f400f884f003e02e404c80d5040606c40fe89a103262fecb978be08327308406a83392c26064c9b988230f360f944064193906e2b8a00fc0b90362035410181fd003e27c460489f31602064c0de401f81720354101825b0f3602645fd86f9130a07f40d881b3184206fc1d5878703b208940ce8c010bbe05dc9bc81bb11462fd444d87492186007a1d5c0d5040607f40d880b90366096c0df879b01322fec37c83390c122f4c11581a3084a49cc3c088ff120a1d24426949b068e0eac121829d05361b240a683e684b706c406a81fd040602e44ee81b2844b03542158353225249e48fd8afd2a424c7a0dec1b10172002a0d9c00b155e14a43cd842b22aa066cba240b983620164039809901aa080c61081fd037a08948de88b522b2096c05c81d924e62f5205cc099037a096c5fe8559130e06c402c858f13aa03540fe8203184201cc11291bd1176236c45c919d0bc617ac19c8bc502ea4ce45ea8787085602e437695272a321cc439a86bb063a1e5c5d1876b20ea13143099297214902e62158787178a261c2c789d501aa07f419c83b70ed61d6c0d99075096202e407780e90fd2130a0d9c0d503fa163c4ea8987178a0edc19c81b317460bdc18e83d12e923a621dbc42b0f0e17ac06a8339129207b43cb8611273e1bbc15a85a7225e205a12dc1b101aa07f41018099184206f4953822595f2114455841bd836201640398099158606f412d81d90bc60f64112425b836206f403980d5158602641018c210672115412d842b237a22dc89e9293237a22dc89e90ff116a45645df872702ea4b14b27874903ce16dc3768949019e468c2588b9a84b746f445b913d0bc62b0c949822590322f320dec1b101aa07f456180990406308455485590df257520d8c1b101aa080c04c89188363026406a81fd03622c6454c8b832cd253da0d8c0d5040602640fe81b10bc6562445b913d14d24a4c58841b38bd610ac98580d503fa03bc074814d02aa23b462b884b0f9a0d7c3c8860b0b960644ba695d683632a0499881bc8133035410181fd04b613c404c884f044a096c2788099036203541019613287207f40d985872ede4d640b8844b0f36203489b84cb068e473c1db41b3ac26035419c883f033906c606a82032c2618f40fe833910a50266278825b044a035419c80f309e6080c0fe845501323024580819388524dcc414890b104640d40cf974524e6325c2fe8cc10b5e1d8c00f409981aa089422a833901e613cc10181fd013210ac1a981d922aa44a40ce81b303620acc015823519360e4c1c886ed0e921e440b88041009e4cac57a879b1145026606a822508aa13c412d833901e613cc0fe860904564d3404c82ef0e0e0acc206839307221dbc0c9460981aa07f410186088a5314a455746098eee2774294d26715b113c612d822501aa03cc0fe807300b2161c2f5976f0ede25fc32289e903b2461c7ac81710a5213c456d85e30e964ff44444529a872035419c84f304564d34a4d965305de54b49ca44f181aa07f4561863110b65154455922712422f2a12dc22501aa080c0fe825b162e2a5c0cf8b8f01aa03cc19c879b085243544498909170e44142b584cd2c524e2c081902712be05841778981045602ba12dc0d503fa0ddc06a81fd04b60f0e58c91ad1531096e31780d5044a0ce407984f303fa115412d85e32b1222d445b9159206a0f0c115934d05de1c1c159840d072647cc5f9440d84560d6c1ac93932c690f0e2f1801f07861d3212dc62f150213c454189432c8e25ec54988b5099a40244be422581aa080c0fe82251342096c2068b6512ba2c5a12dc0d5044a26840fe8376844b0894005822504b6035419c80f309e607f402c897f0c8a11643a985e3237a22e48ce85290b4605d499c874b085607b43ad84b1243232f4126819b251618223a5d2a717a914a606a81fd044a0164322825b08b21d4c4bf80f306721d2c21581ed0e921d6c29486ed09611d2e56191bd1172220c45a91590bc60164939874b17964b14393855f0ef616cc3a48b208ea71d4c5588af70f6b25ecaec475380b22b0c553879b0bc244344458749085607b222cc4630aea301a112c0d5067203cc279820303fa11644aa8b4d152e2e3c58b879b033e08940ce864513d24354214889312122e1c882864d0ad61334acd962915761c1c08181d32c823042112c22512f6226a22cc0d504b607f422c84f10ea646b458c47538bc619144bf85eb01aa0ce407984f30c5e562445b913d0ea610ac0f687490f221d6c94b84b10dda48643da8cbd0f32009447647538bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5e3eb83d687cb374c78b82791d910f5e3ea8b7f19210f46226873c8787115442a43998216002a1c0c53105e70bcc06c437b827e02ec95f8c7507310bd617a93d101b10d3e3b68a750735080e97b951f0735079e741914a82c710543cd816283af14e429d84d30ba212248b194a082c711fc3e796c7120e181489340d9840604e421d83d101b2002c3eb84d70f362ed40ea81630ede46646288c5f18ba230ca8883e282c70f4406c820300162ed41a781e718a2058c62e95cf03ad079e10183d101b204e421d87d70786135a0ebcac507a2036410181390876002c3eb84d7176a18f41e1837b18a1058e10181390876450426f40d9840604e421d87d709ae18c40eb8401291a080c09c843b02161f5c26b816303ae0f9420080d923fe18c402c8ba70f024bfc481890921fe44f48bb961d2c9e1d2440b817123a64b340f385e109ca2eb42318bae83af080c09c843b0fae135c0b181d7174a01645d380d923fe10949fb8f9f2c3a0e0477441d7840604e421d87d71586135a0b1c203027210ec08587d709ae01640eb40d9840604e421d80d90216058c1eb820302725c4a0b1c3d1040604e421d80d902160d3c31b84df176a058c1bdc203027210ec1e891410fae317426b94af118623c40b883e329fe44920ebc7cb06f503661019415027210ec0eb805901b207f426b837b95862a74a6f8ba683af080c09c843b282a135c2f583d1176a0f5c933876f18a2169c8bc934102e2215a06cc3d101b21f2c10340d9a82a135c2f5820307ae075c06c8baf0f7228820ebd41507ae135c32294a31eb21d241bd40d984060754a0a84d707ae04e421d80590bd6471c52287b901b2075c2d5437b82e2080c94888b7259a14fc1f3864d099a0dec28b86ed019e52a43db43e7a52222dc96683e71442153c5d843e78c7a52e42c243d7837e080a1e1d2671769080e1e183d703fa2a141018b3b00b22cc48f88b0487af10ecaee8b04878728241e188b529ea2c121e1c3d1167628242b283c287a343d4b748b3c8787457496696732d5e0d3c26b8b352d0e2cda1c3d1a5202e1f4a1bbc54b08fe104c3cd8c1a869f067421d8139167103f607e817285ff1bf415542b7835e248a12dc25b0556150c4508b86855733a409c8b8084b71534aba8559047704e45be42218c8e1dc210fc99f027224da0f6c98d027224d20f5c21b269507665cb8139160506f685483bc82f73e140bacf810e523e1a0b9cff50e5a3fe207ec72f1fed037e7428df681a7385c77884e51dd901e62148b0c80b31f5c069807901be07b402c807316322a642f18b670c9e1f9c94294af0c5a22d45c1865908b2157c5bd40df83da016429340d380b201cc0f68b6703da2c640fe89ef143901e603c819d0c5607b402c807327ca2d9a03cc05900e607b45b38079265a2a6459685eb0ede4d6435d8b19250a067c21094af0c5218b4b18887f22f22e0c0f5846316f501e65968b67003e135c5a7822101a62a641e88edd20b224a4ac9823904764efc7d08f351bda012434182ab00f201fc71994c101bd034e00f84d716ce2d3c59682210bda0adc58c8421064e102202cc7d701a6016407e817308aa52720b9c0fd06a607b40bd839307861dbc08540fd82e601640f680d302f60f0c3c3801f23fe087c19d84d70856042c2f5822514ea596c2d38749037a03f48f791bd02ea0d1c45b8849070d05ce0bd81ed0786034c02c833b03da05ec00f84d7085606f407e91bd02ea22dc87f81e7019e0c5ca028d9302e63da207ec0fd156105cead990e480b311340bd80590f0e10ac00f8353253644a493c8d3103b245b41a787eb047a05ca02cc78702f6007c0f684d70c9e096c8ff93d52b2608ec408926d14ea17ac02c84db15322cb45bd83d1064e377212dc17b003e07b426b82ff169e2a6412d8b2c85ff135c0de82ff17464ad455c417b83fa034e32780d302f6081c215835320a24d04698927922524a6c80581af033a42a42ed862b201222dc81a83d708a647ca0bdc64f040e007c06981ed085644a493c967f06a647eca908afd0a7a1f2c02c819d143a2e24315817a81a71f5c06981ed143a007c26b832d1632041e21485a081a7193c10387d7089a042c00f81ed035e401c3c3842b13364c2c2f6810720ea32f426b80d301fb0c5c2148f5e81a7135c3188a3501a61a441968e290c9a273c07e410789ae18c415b837714a62f1460c80d3188e328464a81072a0e32621bbc63105fe290c4a68ba285ff08841938ece83db007c3d981ed00b20bfc582840d00b2007c0fe837685ff1ecc1f3844f03da016431782fe87cf10ac0f6819d0bb618bc00f9009116e40d41f38353225249e41eb906123e5113e0fe840d8f6607b402c801f081a282458281ed0bb91036327820703da067480488bb11b622dc89e83e70f660164317864f0bf2450454d86fb065a561435d879b0b3223aa1f3c1ed033a1ecc02c9009116a22dc89e966112f62c1a1f2cac317490f6667b8f52876f5014870873c87573e6425f43a9871619ca19cd2d90e7908968ff95da83db0ce456183ab044a0ce43d980730856007c1d485eb0c5e1bec0f687492b2a23ec47c917711b646f43288aa7062e1cd47f68d050a9a1aec55491b715550eae19c8ac3067217ac3c3801f076e0eac45a88b71172456489e8883258a4a4cb0e85af0b662ebc3a48f59230e) (ReplayFast.packedGroup 6 0xb0c07f42bf85860afa17bc2f701b11c3638680d88e171c2c06c422f845e036211bc23701b10bbe17780d88e270b0c3894337866e0362074c0e901b103be07780d885670acc06c475d86a61e1ca87949b10d609343ae85dd10b50bee46194af07c605c447882fa90bf53cc06c470f8e1e0362277c4ef2dc6036242dc1eb0b09215e81a92bc81e703cc06c4855803e03642d387e281ef456c07b85dd017e0ff2429c673109f1d8c3cb484b9a8e353c1628d32909301d405f82f0908f190c3e4483ba9a23d0c16494ab1f9d1c7638e8224901b0d4c1c947e38e7a06723a8d62529a238541638e970b223ce239ed4d11c2a0b547588fcf0b223f8220cc42917850f666c68238844f3f4c77682d31ec500b600f80d90e7a501405f81fd2c32438c07f802d009604fc0aa822707b2007c06c8eed1cb236f474787511dd50f6600f80d9280a1cf4b0c80cf0832370c77d8ee503722b442ac8acc844f1f8c00f80d91bf63ac473d8fd31ece3f3c13a8055092e1a4c1ec82271a725e723f1c01f01b20b4c7338e9b1ec2377c7b18751810606e41ec4733950e2b4c9d38ac888571b9429844199c36463c74841ef8f0e19fc1df410783de007c06c8317020d0f0e3ed81fd003e036420c83c3171d1066215801f08320362215c79b0f46336220cc41910190f0e5b287e3083e47d42ff972283df07bc3ed8b1683df1f6c0fe81ef07862aba0f7c01f01b21f6c19d8c090df60c5c7b381ef1ed10f0e3ed8ba10fb60f0c6048751003e036400587db21f21bec193841911f22f8441d88db085644a439982a704f60b621e1c44d003e03641938f5283af0f0c0eb4471878611c20f5c3c303d520fe1e189b683630f0c0d841dd8786077241bc3c32e1120c61e194a0903f0f0ca4f481d878621ea408c3c324a9203e1e191dc90030f0c51f40e78786039a262c3c309891fae1e18c528fd30f0c46a47e7878645123e9c3c32a391f361e1910884a30f0c12846b787861ada3dec3c324311ee61e188468ef70f0c7694777878623723b8c3c324f51dae1e1939c8ec70f0c8cd475587864e423a9c3c327251d361e1930e8e970f0cabd473187862c6a109c3c304251c9e1e1949c8e2f0f0cb7c46ef8786598a368c3c32ca51afe1e189e48d230f0c608468387865512340c3c329b119fe1e188ec8ceb0f0c3de467387864bf2305c3c3259518261e1940c8bbb0f0c85245c187861b422d5c3c324a116961e191628b470f0c883459987864802261c3c3098516161e1903e8a9f0f0c80a454b8786403a298c3c30d0100ae1e1802a8a532c94ae68b268a4f0c5c7b345238cda56c2279ca752f9513c67778c7f1ec913967ad8f8304de3c2a19cc01f0672036226fc191032a013cbe844db8ba6170c62244d786e2002a258c371102e40440b484b10321132e38d82f48963071440b445597ce04e458844538a46207400f8139101d11461e185cf0b92019485290530055113eafb8ce10a9233b2224d6212d4229aa21dc5f90f2d00f6349803d04f6125441896fc8847007c18b80d8874b1bf437d8cb6859b0a3c78c42a9803e51d210fc01f0fae1c5a0d9c1b3161506a653b81a90a9a154453941a994ee29c42b28cfa830317042e884bf0a06130200ac21f0552442c16682a9002a06044ef899f043e2514b49862f042e08744ba81a903aa108cb3d91d51e26245408e8171116a3e5c328879123ae2732166c2a9002a5a4c10f89d30a9a25d40d48945021a37420c0c01505520b344d3821f0302275c4a285db27fa25d20c0c3a5055200544a2821f12ea0b344d38767255606021d2c2a92216087a166c2a9043e193cb488208830357c42d2408b827224fa00ec41322e6069200ac2cd0272087c1548027002a008c00e892f1d0610540c0808b2d225a7448e41818786105474181390cfe19ec10b83c1030247c492f8443121e24740f68311014253ba10fc2a9043e251422487d5037d087e21d8449074a0aa410b8027002a087409c821f089e064448e83cf2ab5113e154821f06221f5409c892f12ae1e6cb488939078245cc8a844478f0e0ef221dc21b043a10041fb82a90826107c4df43a58552085c10e843b043e0e94aad443b8552087c22783a5874a10ecaf784472d2204e449c444f842e087474f43a58552087c10b821d074a4042224c2a913b510ee166821b042e087480882f108761f0c223c2a9037e251221dc21704360bc4376821d20221d2409c83a512ae447c9fc43a5842e086c3e182f086e7086c10b84f326c60362178c2f10e7a0362166c21f0553007c06c82a90892086c10e843b0cf6085c33683a506e6111c76d82cd0e26538a1d2c3c3043608741fb867f0cf6085c01380150046086433684511f1627644d1839f074910ee224801f01b219ec10d82170cda10ea224c4530552112400f80d90436085c39e8217043a113a229c21b0cf619d438f8f410cf6086433a871f1f8e0c1479044518436087410c8f0e889f1f0c808444786e60aa410d821d07ee085c1f08f8a86e70aa410d8217043a3ccc76583731e690aa600f80d9088e267433d821b0cea1c7c154841f1e8d111e00f80d90cf6086c10b866d0fae10ee38984470e7908a611480d8877321b48ce886922b2047455d83b9248d108633293aa881b18449c744098786086c5234239a77e08e4024838087cf432caa387450f91)) (q (ReplayFast.packedGroup 6 0x22448bb85fa946318b451846d196721b421b1c1fb06c5294e3338a5282e72ce40b947fb85961fea427cb39109d10fe2f5843e805300840144b7f86e24a8203cc41300f126be4d7860096ef5b8459e4aef8d9249021bac26f15dd05fe1ba817e915722ac00f4b59827e3fea215c21b08552d2eb158014967b4d8c1774b3bab02005259cd25900292496a7d80148fd7161c3f547d38c9a1f4a03ac075124920463858810898b571426244578b8a115a3bbc5cd0eed261e2c68986928749644a14387821a0e1a17bd40505ed0ee61dc8442966f3cbc1838f06959f2b3c1c94b359a8e353c1648d828f43086c33786770dbe1e8253fca7f11152cc61b881be965f2dec09c8ce2965701bc0154b218712246257cc817202206540b493a4959b34cc6c182d31a9d0d9e1b38df715f22b346d44ac5950e07fc5054a7f86a62bf21b3ca7f15890d8e950836706c6404258dcdfb1bbe0b4c6de4b1982da0e5258bc95d05c52c463878518961f0a640a38342960b17741ff4af995f2561c6fb4b019246189a57fcd5d1abe189a57cd5871b392bde1be94a32ca910ae355842a95eb1da41cd4ae586a60e42571c1af0f0e17e48c24ae18f0e10ea56fc9230a352b6e4aa81608dab1a6436a4ad980ba335a569c11d116a209444a95150b5a4a0a568cad11ea23d741ba8e9c95a32b443958ebb1f360dd47de4ad19f7e3e741ba8ebc959f1d143d8427784ee0a0413d8ed084ef3b7c13b8f54815f12440574a63839608322adca1914c61174532454590e228642ad85451a052b3609681271b3d29fe0958a7e958b592c09a8e0a85073b54141827d1d992af698c8530801b04e40068cf08a5b19342964ab98a0e46d2559c37f070a3ee2141c2831da92aae2ac855d14d508ee2ac854d04762aaa558cba12bba30ba556c44f02721962555c5590a9a3392554c04314ea090238cd07b0d3e1c62553c13916a12a8e0c2802a9543251428e4a9d8e921aec21d4a9ba0122d2a547c5db0bc62b3a542cb410272320a53fd5872c96048c7154a779872332a539c6a10e2529c67e28f3705923d7a534c32116d9297e52f8f6e878b4d1c5468b43078a2d4a530d76f20c9297e3948f7094b715dc32088528c5f1a8451341b18c5e1944b138a8f2b12577c0d8945890a7146428b86a1099e1c4a2fdc6510bf6531232cc659170e15245bc46598abe15345bb417b8e724fcc32c41738b76162c42940fd82f603f4395817294a719bc267860a949b1d8c73e43a796a62a345a183a716b9292e17e8f3e94931ae42984a479ebe38ec1638f36948b56f438c4a4388b628fe891960e946b09b4781476d94ea1db41c94a33a2520acc33f4a2f8f061e143aec5ab0a961f22330c5f9087623ac97642c38bd61dbc330839507361b4c1d440d98eba036207bc2c301ed1c76161871c945b0b0cb3843d985860f62265c2c3099528ae1619688944f0b0c85345238586148a1bdc2c306f508e61618238944b0b0c9e744f3858613ca510d76101b1088611080d8943f0b0c9b641eb83d6036241fc83f01b106c60d880d89203240406c4225858608921dbc2c3076d07760ee80d892c3258406c4a17a6d203623e5c2c30f9520de41b80d894273b1c06c4661858619823efc7df01b1009601280d8803f007c06c47a58f4a036240fc81f01b1283616195b294130b0c8354a058586411a4fdc2c322dd204640880d884b30b0c12c49f38586456a4f8c2c3246127be161946293d30b0ca3842538586094a4f3c2c322e90df6161837c93cb0b0cb2d49db858651b24ecc2c3257d22be16188ae93af0b0cb6449d585864f02262c4c501b11fae3f580d893a7464406c49cfa81603624e5d54b01b11d7e3af80d884a3094406c46b78d6e03623dec7bd01b11ee63dc80d893770b0c90149b9937203620e1c2c3038526de1618e3893630b0caf649a9858651ea4d3c2c32969268e1618d1293430b0cb47499f85864f3245ec2c311792676161959c93370b0c63a499985864f1a4b3c2c312cd2646ae880d8931b3b8c06c4989858656a24c3c2c321792616161973e93030b0c8bf497f858651d24becc1501b125c6161950292df0b0c69d4969858649224b2c2c313cd2576161953492b30b0cbe7495585865a6a4a9c2c321b925461618cb4929f0b0c77e494d858642fa4a2c2c323fd250e16194a6927f4c2406c493985865cc249bc2c327a924d6161917a925f0b0cb66492985865aca492d6eb01b1248e16192de92430b0c4dd491f85864d7248ec2c318c91a0e34180d892370b0ca89491985865532456c2c31159243e161936e91ff0b0caa148fba9ca0362340c68101b123b616194e091d30b0ca3248dd858651ca46ac2c32795232616192b08e370b0c38d48c785862af2461c2c326bd22ae1618c5e91530b0c8c748a38586438a28fc2c30a3d228616190e691270b0c82c435186a20362445c2c31bb1222616188c890f70b0c463486d858641c242dc2c32085152e2a580d88e0f1c1c06c47058e0a0362176c2ed01b10ba617480d8845b08b406c4235846a0362120c2c304810b8617080d885cf0b9c06c42eb85d60362172c2e501b103d607a80d885c70b8c06c42db85b6036216fc2df01b10b7616e80d8856b0ad406c40ed81da0362115c22b01b108f6161823c867b0b0c19e433f85860cfa15cc2c305711c66161871881ff) (q (ReplayFast.packedGroup 6 0xbcc0a1859501f608ac00f89b701b61be461440db892226dc06d80fb028604e46bb82fd1a360ccc5ef42fd85c22d6417e8d4685e7165406d80fb04560bcc6b6801f075a30c409c8b2c875b09fc31d8d0c85e718742ca80db01f60e3c30687c9042e162c2a586c711c9050e07d82f31a8e050c1768d8285e703ec1718d828287085c2ca80db071e03ec05b85c70b761e5c153890d05e502de2ca80fb046e08ac00f80db071226dc248821705ce0b6c1748d4702860eb405b8d82875b17142dd86b11a1250f48878342816f007c2e385c9077a35dc6b68d691a36350c34680b709ce0e846028139194d050e2e285bb097212fc0ae859501f608ac57640fb81f616ec2ca80db071e0e247eb869b128503ee07d80db02862d1c1cbc3971a35050e2e385bb0b2a036c0a185c5097e03ec5df8d47009a26dc2c682332a460a242048bc3072e2aa41d643979316353a0a1c59501b60e3c02685c70d36430c11e40fb81b601344db82170b8a16ec1cb86ff166a03ec05f8681028605442e184bf13ff0a2c46e46ff936e17142dd8a57097e12e40a89788872f085c48685c50b7612fc61e84b881b71bfc2e480db207216ec2e284bb072e26dc6a7815f13fd1bfe2e480db207216ec2e284bb072e007c6a7815f25a5036e1cb80db0d4a1bfc4a78d4e8dff0e5c2ca822b003e353c0ac8342872f0e5c37f8d4716aa085c44b82fc96ab34042ca46ff8b2a0c4437f92249553222435c439781b616ec2e28791097d036e1cb80db136e17142dd8a5705ce12fc0a79788872f353c06d8cd5072e0554340c2170b1a17142dd84bb097223a434043978b0e286418a85950b0e007c11583968dff26dc9e24681811e1a021cbc331066630b206dc595244a33542c3819d0b76171406d84bb097e0a545dd40db8b2a036c609922481b716544db80db0456007c2c38cd510e21bfc68f83971b2256946b046ff9bde346a06dc61d0c1a1f2406d8cd50b0e21c45c686ff1b05036e2c38cd510e2036c68d45958b8e16ec2ca8aa90b76165402185c716aa029c53a823e96ab007c2e285bb0b2a271c25c815b25a516562dd85c5097e1e445aa85c92072161c66a859515292f56104857904092f1eacc8b6e9777057c1a14aed803e0d0a17ec2fd1a4526de5dd8aed0ace15d430d85c50b8e18342dd8bc70a3a1a844db84bf182627bc5df82891a8e0eb45e7c7230d7126de4db8295067d26de3508bbf1a8e0eb436f86cb136d2f1e5dd8aed0aea142c5e388dd052a2f368598b34978f2bb42858049177615d410b858d0b8a16ec25f8bcb166a02fc5e3802a97970a4c19f4bc7aa4651da5e2cbbf1a8d2f0e68c8d17060234525dfcd1b058e353a5ddcaed0ae615d45dac01f04152bb630d85c50c1a16ec28a8517097612e447482ec952b0674576813915292b2e0b18aca976322b400f4a158ab2159450a4bafa7c6070a5d6d20b1c652ea679d92711ec52e9e3a8819c963317740618609163207925c9c9bb144e358a57dc66f0cca2e4a4e2c2851389109e57d8427089a2cf43e1801f2f16142cb5c896f11a31e449f7876b8e5e3da2213cafb003e1134425876b28fa234459e8427169a1a54bc4850b089626243849063017a2eac7fe8ba70736072cb0293ef2d722b843978f5f1d4251525d3d54915c24df2213c44d003e2cf45d58047084d23463b588d0951f2eac83d89bb2e021f0485d476b8ed60e6c2268b3d03fa011c9ed87d7003e2bec2268b3d151e5e2a3b5c1fd089a2bec00f8ba915f62e9c3b54bab8f8e144cbc54ba9967a22a40ca8a8f8a223d62213cb3d2a362cf400f819d08f653447a182c5084d1dae0fe87db003e1f5cbc585412c5e01640858a8f2ef21daa5d3c1fd089a2cf41b89011216e205a57dc44d05e12abe57d8aae974313345d04b9da04e2e748114ba58cf61c7a5d1c5370a72122438f4ba18a6e585c3599078973b4c0c4444b9b814e11e250dcfa7059e38ca453ca1b114e15445c34b958b1a059c8494aa19246282c5504b938bd6213a520c5930eee1e5a51eca3d186a15745204a1b914e286a595c7d718b1170e2e485c50b1a2caa037c5bf0b8601ba5c4c2851f4d2d3e7308e0c969b5e248318513017a3ff45a4c7c113752d1e3508b45809a08f25a1c92307de04024ffd7891a3616544ff4b418df630da080c9231252040415c4b3f82c62d0a569c19d191d2b1609090629537142cbc449e593ca19a470c4a0b83860044b5249c38bb61dae5839335167d15060058b4c898f0f4c92d41b1898e1504208810d15a607e49dc85b50a49058e09c8b0702c606c45a2855f138506c60b18139160e06c45059669082a4d3a0d8c16302721dac45a8a9b0272058c3b588b514622d1c5838e83082a0054b4395cd03622d3a3b5c1392cca2c1a0b1c139160e3f2c09c816317122d3c3cd8b4d160e10545058ac50ed60e1c5a4476b82722c1c94e977f1639058e0b18139169a2c1c50597b716921dac5a2856316821bb48f280cf2af12d0609c8c43160d1dae09c8b0702c6282c5c48b4f168a158c8a18b4682c704e45a28b4d02c607fc543416382722e245a7879b160e10543e78909220a240c89e8b4d002a067cb638bab2c52457c0e98b4102064a4c5a380f30ed62d242a481628ed719042f8904923ca174c2e2870d0ed52e2609c87d516992e06ac497c70b6248e22fdc8d711be) (ReplayFast.packedGroup 6 0x1f660ce810b201222d408e87d91032453c5844819833a402445a811d0bb6475440c87d7135d1f6654091d515111cce0b6835303c91c66016801f043e0dbc28986a1089a1f5c3178d89062e2e4a1b7c7d7012b007c01687d911261ccc1c4821f05060254bb790c520c902560168733089a007c3ec889300a2087c281850d07120874539837d18b21b6c7128bc50e3205b41b781e30bba0144822976f20ca025436990b48fb31ccc0168389003e087c14187d9089a007c0ce8c590ea11f66322866a8e67087c016801f0506246c9d78919128a11345d385bd9416007a141c8c30e820e2c3e19667128a528a016c44d003e00b414184f9967a0bdc1fac6df0f8624721ccc7290e5e3d9a141c01f0732113410f82f1017e03fc025978912b200b43c88282873300b4226801f07320bc4a3c8acd017e16f41fa83f309f20af2141c01f089a13c411380cf0fb607f40a68b1b2c0a12f424d8283164a30cc55b8b991f76178c0dc8c6889f31b9427c45bd889a0e6415482f089f3113427c879101f90e661cc90d9084d0e6600f83990b52109a1ccc02d0f86112c00f96c1123900b61cc802d084e16f400f85a9043e19142c3844d0a2213eca33862707ea2ec22dec427003e21241cc802d043e19148bc85bd003e109c36f858713310e66399802d0fb21f6c314885d102e0e6c551839890bb113410f8513003e2ebc59e47d98fb600b410f844d003e1ccc31487c70a26191459e819d0dbe26049f68ae1175a0e640e582a5138a217408585db16064cd458f4399833a205c1cd85410732270a399c44d003e1ccc59e87d910930fd449447d9805a1ccc2268b3d0dbe007ca33923b13311cce0169351084d16a631286190c3e184c1f98984870b02fc9524339870a3a6a016c44d05e20bdc05f801f06721f64424864911465e2440b839b00590ce622682f106720fa41f983f505ee02fc00f8acd28f216a402389d9114607f49ed8645160116a6226801f159a51e417b87330c1e25342d487db102e0e6c00f844d27ba2a8c1cc83648e670e6c40b801f089a4f74566947905ee189c314865b1546150439981fd0bf25e241b2918d02151cce2a087330bc6195445a91591296042cb17802d040d2a8e02c85408673113419c4a6da40a064c9e14a6b8086246a533c4c30d665f4a52ec4e109c65b3c7d840d78d12035a52ac5e3234129262e2858b14910a166e0827b05091c668498718946b134461f4a0f8fae0d02000c8670fea0002419c05710665e620d9c7db16ca01645a881b3141e0cd62b28b0b2cf217fc19a41b38fb62d9402c81fd0365077e0ef81db2559077e0ef8b0c8317062c5514a2981424e12131c2631be1286e024869b0481286634c90ac940328044654a1182ce4ef2501d41d0ab21152500c6d320c927f61228b528507271414140d78932035a4fbc0c920ad27d697c88e907351ec636d87b085df0bbc4ca82f693bf01b40358ee12a7d021e0198087284926de196832b070d262e1978331070d0f9e80f83e692df085c10d82f0922b142cbc548af851235c22e4c983027222ba2adcbef0a922cba1ddc5510ac633721c3c20b01b31f5406c83bb070e28621ddc64f0faa28445368b31149e28a49338a55265a0eec536879b0d0228444da8a2887771a043ea896f14d50e1e3408a2908525a5c508418988520e1a06cca110c9e29b45988a4f1452499c52a82fb14ba0d4c0d785f30c7a1e6c32589150b9245545f5878719de05c40c48401143225ec1dd83872e8a226c06c8a670b6234dc6e3943323e602dc2ad496fa35a28a24abc57321d6118c8c381cb0f2212f24a7ce7f1cea164472b492f8f5624ba4a1c7bf0f61233e03e8df6919b004411e428584de0a146db46c58d8a3e9a3f9c12105f91b1636282cf1e691b1650d8e2281af1aa43628499119a233c43a87f31df2035c69548e59d3e556a3d0cddf146a3d4a295c8950a551bfe37286d905e11ae64ab813913bd0de66b48d3306f234a235bc8b514611a0634086b70fb6280235bc6b714061e6c4fb842911de27d235bc9f502721f5c4fe468193fa04e44fa463b80ba00aa2e4c5f90f0e0d3c0d792f92d220d4c5728cef0512010c4f780610d6d10e621c95dd25b516ee048802a8b2b0a1c1a14589852a0cf21d6c15306810e3e0a482fc85e711340af834084cf267417340db833a332205bc0db0f22036c05b858725ee085c30d858d0b7616241c782670e1e4c3441b82910ed25572133c5c50b76130405b858725ee1a9c30d860d1126253c13382f321661f0c28d438f8b8a16ec2c484c101b602dc2c392f70d4e085c30d858b0b8e18341c78893129e099c14482f321661e8428d853112de1ae21c7c0b70b0e16241c7847b1f110e3e06d80b70d4e162c2c38779071e0eb42c4c0db016e12bc2e48589071e40e405b858725ee14142b98575244a11341064589816e163485780b7128a007c2c392f70ae615d425785c9207208321d6d2250b0e4bdc30d85c50c1a16ec99f82e70a350bf6226834085e7161c6a38b3508f62efa133c5c50b7615d4ab040db8b76036c8608fd681b702dc2e385bb01b6161c05b92f70a0a440c05b85c705e6353c2c385c50b8e16ec99f826685e7430c449426785ce036e2c48796816f02dc06d8d4e828733ac07dc1391705036e6b680db050209fc1338d7f1a861ac488a8d0c81b7)))) (q (q (ReplayFast.packedGroup 6 0x4663ea87d700da046459e82f10a165ae40b18c910abe15346448c8d027e409a08cc1530fae01b40a4815f02324fa2108c3d100d9083e4c381671f2d04661eb81630abe1534b1c8c8881cb0d0403640e19646426460e40dd81e62bb206ccfb71f7a1ca47df40878e52001a036c7d50e1e0bd402dc0f3176900f6a08976f27fd00e6a6b85ba805f38741678efe800f00cc003802f0a4e036409c87d5143a104cb22890b23be1102019c527005e082a004c04901ea23241784007800e0c8c7b34007889a00cc73d80091bf62c3c0038fd880133f7c0198e7b0232390c098974b1fa5001e0198e7b1fbe5d2c0198e7b00ba021c78f80e11fbe01b408c8e431fa613747e2805b1de20bd401c92810e4a20ac41783df2102210c3fe8fa7074603741ba803d000e00247e782b1008a3e4c204835906be31ec2ae813901c9016e017820e806701b408c8e43010e3c7c017805b024637ec019820f85260d0a019ce43005e3bc417a803901c20d0c14c8fd91f4e00cc415908106ea09247e2839d07423e4c1f4842e82333f7c6258f3f010e3c7c1828fc509ba0c1c73d403d8aba00f2070c02f2039021e7ef802f287a37ec22680e1041e165408c8e7b0246390c7ef943d1bf600bc2ca81191cf6015477896771fb21a2c1a1825d042208340db8087092212648b58580842314fca7441198d6a046429782f4841f11347ef943d1bf61ad40178d831b0a3f4c098812b1c8639ec7398067210e43449ef8fd90936083c32d963c841f3f4c017820d1c6e1594b50810f82722de2070c44d00d9037602e8ef106e2204c1bf80151d6201040b484090c760bd2019cfa71de2083c94082231f9e3f64a5f837f096a00ca06bc04b118d01b60178340806f1244a4b4033a92e3ac2017c301006e057c9b38b751bf60c0403680371fb200bc77883991cf60154090815f1fa600cc5978a0505e901b601b8fd9005e3bc4180827d16b101ae24b84e328365b5201bcb2f005e0bd484e8fde805f360c6c2802f0d36473c0358f1e805f3f7c391806d165e390c5ba8dfb005e0e6473d8055006e3ac40268b55042e0c040908fd901ae01ac78f828720de50ec6a69749047a08fc79f801b073a3f841b883891f4e1a1c7c9873b04223f3c06e808509222c0462485011039037639d80b50fda1fbc3f887ff10861fe44468859021e0d3406e80e10ead08460178055016a1264b6a87ed0fde1fc43ff88430ff221d442c810f069a037423080e1ad2e0f6a06bc3991cf62dd46fd8b55165e390c18086a71f9e1264b6a87ef10ea5e4459a406d8a4223d2035c30110322cbc7218b751bf600bc1cc8e7b00aa00dc758804d16aa0c04090823d1186090414a8fe106e20e247d38fd91f26035c354868707421cec7e78211106620d4248888d2f2a419201bc30106160a1c5a6803702ba50f49b3403786020c2c1438b4d1fb22cbc721803716aa0e6473d80b5024236146fd844d02be0cf47e9849b1fbe5b54a1d87ef00d601b43fc887501c25e4426c8b031f9d0c2e78f83010616206619b8b6486173c7c5ba8dfb073205c45aa8e7b02423e9c0dc8819060e0c2c79f8fdf1f8a0fa446a4b7582b20c025b2c52706020e6473d833d05b63a925aac30116aa2d660ac8dfa96ab0c045aa8f3f20de3c7c1368fa696ab2e247ec83991cf609745a683071e3d2d3634d8d831b0a3c6259ac15f1fa52cbe0a9830186023f7a525c8dd05c10c0659783011e3e3d9c52595210701292e1cc8e7b1882292a597c3011e3e54841784301873239ec1808f668733052c7e9813f02920e041cc8fdf213a3f62585c13916e92c0e83392f7122642c2580c491093211dc7e74855889a0bdc34d801f051608f43ca8791009a2152293c01f089a149a48dd1e51f564102468c91b1fc10fd646188d107ea2cf204ac095089647ba4cfd47d1096267a572c0bf017a51f442590ba91a31f0c461869d26a2289c48a88d12d712adea1c8c3e8577171c52442b985720aec010973a955f10d41fb493b889a0cf2142c2851b8224ec6e58dba927709f449d4aa9a126579a51ac3370549064e0c88193032d18ee01f80bb0c752616008898491db222c4a280e30a3a02fc47649d78c922a822d2c6710cd216ac42f43578b4a0d5c1c94033806636fa2c4c58905d1275695d85308cdb19b433d871112dd271636f89c3130223aa4e1c69d12b1216e01089230202216c0f08626930b24ac15e49598dbe1c4a49cc959130a15e42b88938930b256459e863f0bce56f44c281492f16289cb8b89ae930b18fc2f395bd0c961f0c8d894b7009e261459e8149135e2e7423b84fb0e062e8a4d7c7230e29261628889d692b3179c32589d5129f0d0459e494d9686007a4a5c32709c924a61328f0a9013366c6cc8d628fef20243fb8f68901320247c3491b9ed60b54723485d95fa222a424c66713d10f5612e828b11d20f5240ccfa71d623e4c78f8dfb286e00c402b979e87ab3d347a98f031d360f546ef47e58fca3f443958f62902b1f043e18395163228d42cc47d99c825aec7b247339c8a0b1c7a0471980921a845a6436f8f8e27c2141c3892bc507d638c816d005a0dbc024821d017a00ac00f81d3043e0a0c59085132a36142c2889355019e06744f989a70fb607f4399813f129e1f6455796a703d2205408e915903ea49cc5e941f5833e07d4212810d1975) (q (ReplayFast.packedGroup 6 0x81c00f833f0bf201b4019801f01ee06a417b86df089600b43eb809514fa06ec38989c3130256f41c993ed0572150413b810b163906a607b85f90066007cbc480bf1412276483181d1126606bc9a8844b003e4f74016839111ca0ae207bc4270067113407b801f00661a6c11e82cf033b1f6c3c882328067067407b83390066007c4498b2b08961f6c0f8806d10ba47bc28e4033864a0ce40ce80f7003e00cc13489fb04a6259410f819d01ee0b3c00f844b0fb607c453f958f0351094e07b801f033a0c94019825304d100ce10f8325067203dc00f88930fb64ba451e8032864b0ce40ce80f7059e007c44987d713de199435086a52d6e112c3ed81f100da21748f78395115614740e588af016211a41928a39065a2d04a9d8f4f1ee60e7c60f432586820f2c3408979064a13921a0c3a512950ce60ce80f728ed09f61349454833b007c07b87d708961f6c19c89e9089a0b3c03683f7071227b413e954f2c3e224c9cf866b033a164421193031ef50ce603681f107ed0c1622583f6859f007c3ed8a2500b108ce024804d03e20e5207bc44b01ed080610b862f0e464284a21854e81ef03dc3ed806c81ef0c143938233059e012410b801f12e242cc4f989892f1203dc1fb861d0c2e130c0fa8339089a080432f865d036a055c9ab833d8e4603f219cc01f059e42cc1fb83050e4e21b40248233042e03dc3d687af040e0c2e339876308750c161678049089a007c4a29355133a42cc4cd97892c3e29b4490830190760672167c7db00da07c41fb82490dce007c3eb8059089a29cc11982170ec61eb43398727040e17e4111851f14ce07241514223889a088a124c44d03e201b41fb801f07f6078c38d81c30447088c7ef42258a3a4c54bd29217040d088e112801e835315f40d441f180b20e2c1c4801f089a07d41c081f10466088c16185eb109e1b9429382259ed20b54722422380b20e241c5844d03ea01b41c083f303e208c41198217003e067439e92f708f2430c36987770ec6140437280fc83e3007c449880b0fc5016622687d703e201640ce801f128a5a14af187510b7a1cf202cc01f0fae01640f8819d128a088c0368527089647bc57e851d08a501660f8819d0fae007c4a2806d00b20894167844b23de2bf428e8248859f088c00f4225803e2514b4289e50ea2282c39e4223928a246462c8a7312561d420f8c2cf0fae007c293822500b207c411184d7171d0896112801f13ca089400f894510da202a112c01f089601b48f785eb0449092600f96b70896149c0fd8249073e0e92167c01f128a087c48c94a285730d94085841885630b5400342a994e6316436d86dd1c4a2f14313427d800e3a5c1648e9a835306a4019c033042b085471f417f82fe201cbce41b38df6001a039c849145901b6036844b00e606cc15481fb00b2584a108ce4105aa3d920d9c7d700e60164036844d0896007c538822310f23362039c7d700da09f400f844d00da08442258a710fae06cc039822312d906ce00f844d00da08442258a71082e06ca108c01f12fe08443eb844b089a01b400f96b70a4e07ec124839f04fb088c5ad80731981092671882d51e99088e00f86fb0a4d084615c801e83f7007c29385a105aa38ea0f8c6fb193906ee47283f5202101b63eb81bb0d42113410f801f00da0fd40f889352ede06740fd862b0bb601cc02c81b3226247445ad41fb83e2007c31783c31b12361c38c41f1803e1a844ac862f03ea07ec039844d003e112c52383c30e6638a47a68f2d07c207c20fdc44d03ea1a8400f89590896291c31781b30e66352a036c1f5089a07ec03686a1003e256410f8395128a528c5d3406d803e18bc350895914e61b6c0fd8b47044601b4039844d0896584c523406d803e11340fa844b148e2ea45e28e25043e0844849806d250e1964a2788a680db47ec0364223889a007c5e28e25043e2ae4108c44d2de2030c64241fb803e1a844ac862f03ea24d41bd844d190906ee21381f5089a1f5c10f801f0dbe43644ae81bb0c8a141c28693d313024fb448e819d07264f0c39794d08377007c4ae80c9089a4364a33923b1116189c1be87b080db106c0d94047808e0394036811983ea06ea036c211008f03943b481fb00da011c08c82230bb226ba111c06d008e253a08cc06d008e2cf41a080e50ed20e6c027806d008e47f411187c10a062ce4381864904921d340ab88010d7e0462124c06d135e011e0728769167201b407282230492142c3ea87c10ed250e41cd804704fa27640158153134e2ab4b5c427d8e121c0c57280eb134205cc1a242498e061c243b18511282a142c3e0876928721924b1b86c70736153cadd80470b163ff438b422385e20bd41d6806c841f17d436390b882af1334b204119a1be10c48ec40e58faa03940368157167a04640c9c15f27d104660ab82f50f821f0c381806d23fa039408c80150a7e205c0c984cd27161764bd7804f0c122e8a0c9c06d135e055e08c81570f561e9c3df8b7e82af064c03680e505e2055c6f987d70c923c240438e5e83270394078811900da1c243e187c10a22088ca3e884b151e083c0c988168447054c072c1190fae01b432482230f861f040728249136e3b3c19c96ca8493267c59e422385e203963eb80e482331f5c0368119068204643ea87d700da2cf4178850b2d72058c6488565149d) (ReplayFast.packedGroup 6 0x50fa297c01f12ed14ae00f89728a53007c4ba4205803e0812293c01f195d149600f8ce48a3f007c64544f9803e329a272c01f19d1138600f8a6489af007c5b64469803e3232230c01f15d5114e00f8be8889f007c654444d803e33b2225c01f19e1112600f8cf48883007c679443f803e33aa21ec01f15d110d600f8af08867007c56a4431803e2d72217c01f138110b600f89bc884f007c6414423803e327a20dc01f1989106600f8adc882f007c4df43fb803e2dc21fac01f16a50f8600f8b6a87b7007c54643d7803e2dca1eac01f0fb90f4600f84328787007c58643ad803e2fb21d2c01f17910e8e00f8bd6873f007c5de4399803e2a921cbc01f08690e0e00f8ccc86ff377c6de82c51bad0a7e439829f01c10df60c28645031620dc82f437b82ce56ea1bac8a105e10dae4b7851106e50d961a1943921250d5e2cf8778869b17d4b994345843254fc33f93b48687161c05b90648683028c087433b8e7e1d141ca433984da09fc78343259bea0c1625e810e8603007c86f843114e10b3e00f8b610272331a15cc0a7021d09f69a98633070610f20fcc411021a153498381f912224ee42da86050a4909de2a3977483130624303825283e70754318930703e616c42da933b0ca5094e08681891366209c30188250b6614aa128c4cd09d6043a124c25f01c108ce11582a4844b0c7407042238206075a10fc21506a60fc495d87b904a108565199154841b0d5c298410f841a08540878413178243c419085af0bfa5c7210ac7d5041a04e4b748b7a80b3171430d8d8f00b2356a106c01f043e4b54106821503fe2b9a10ac01f25ae067c5b4821517fe338a10fc01f17ca007c5b481d52eb620a4485821521aa338a10ac7d5041b007c96b810f16d21f748e58cc30f56007c08792d716d2472c6618631139a4a9c4bd8ae7116a195c804853f089e11240ce8cdf099a4bc4a58938b0bb9043e00f810f19c107b64bd956c83b3007c10640e1842a007c55880e10272104c0ec81ed140e53d46738105116a2c9c5c090092ce6087c59641ed803e076410a80e102722ac40f691ad12f62a0c45a914d14621e242948b28843f2c94b438b2881c3007c10f8ab5164608545cb8ab101c2007c21488ef0c0618c40d7878712f622d48048655185a16b42d785e113c2309ca838c2a843f007c10a8ab1235a2e5a10ac01f042a04e43ea8c31003e085409c821f147643245cb421f8faa007c10a813903fe2e5c55a801f042a04e44ee8c30842b1f5400f8b232dd22cb2105cf631bbe125c7b04209807e010c17b4207803e15445b64203803e51ba0fed537070107ee20a8e83088507d600f8b1f027230720bfc1af03560daa041ce9b1ea6377c0dc8f612932020ca688a9481073a6c7a98ddf037204fc0aa8e671ec601540418497000e0bb49aa89ed06e20e2c12e83d51e9a04e40bf41f1842a001a0ddc1ad211506a60d5818303a1067600f95e90ab2157c585410b803e2ab207bc01f01ee042a08cc9230a3903de27c86a501ee08f400883170e363da207bc01f01ee042ea268380820f007c1044101803e082a07bc01f0fba041c49180f72872230c3b7823106e61f0c3df83970c4e040411285dc820f007c3e287dc81ef230c4a280f7020e191455041079186251407b89d7130a247a07bc3810f862bda04ac01f085901b67d78fb509ce138202cc4dd0a6d00ce8088e19102d007e225801e805b1e6c0c4401f8fb601b4016809503e20fdc3eb8c590fb600b404a80590066007c03681f123de2bf407b851d11261a9cbd290650ede4114368824881ef00b400f80f71126087c3ed806d012a07c457e83f700b200cc0fe844d020e49e494d91fb12ca21544fd83ab0216319c0ce41078fb601b4226821f012a07ec016801f01ee224c0f88afd07ee00cc083810b02b6052c08c819d21561fda0cec53d0af5046600f851f04f9042e10f87db00da00b404a81f107ee007c50280fc820f1f6c016809500b2007c34d819d047903de07b821f012a00cc3ed802d00b2007c19d806d0e4e07c41fb82230a3e0a8c0ad8a0481ef1f6c0168095043e07c403683f7213a088a04ac02d00660254a3b8c4126a20cec0aa80fd005a007c04a80bf057a199c49a9351009251dc620803302aa04fc3eb87db00da248c29c8727019e07f436980f7020e196447186fb1fed041e085876f087e05c4318803303fa40c48de8af30cad03de0838032812b02540168033003e11340aa80f7143624d498180fc81ef113404a801f08961f6c036939f07ee00b41c583892c3e03dcaf58203060103de3ed806d08960fdc1ad835907164e7c0198155089a085c00f881d0e4603f434d88dd0f2a19cc36886ea812b1f6c03681f5060900b63ed844d0896025407b811900da025407b87ab2d2a00cc0fe82f723f256ec016839081ef00cc07b82f702aa007c56682f1012a02fc0369439006607f400f802d23de2bf41c888a30a2a509c42d95ba81ef025400f8427138600b41c94095889601b404a803303fa007c01691ef15fa06ec80888e505ee06542cf90fb1151025601981fd1546150404a8b0717725c7c54f4095806607f48d68ac921322a1a019c7db089a06a43eb80f700da00cc04a844b005a0fda04ac01f141a1b7c9a889812476519c04a894d005a08cca7e41a98066113417b81a9040d08cea9289c481ef))) (q (ReplayFast.packedGroup 6 0xe1c000812901ae5e2446380092bf625a206bc001018e0e1c09480bb021e035c4cd822681af031c06b8387000204a405d813513362c6a06bc3870252000406b820a81e3158c7b140c7800e00040fa825904ea1f940a180f101d6031c34c97050a1e0afc50d8374857f001c3f282750d561bec4b7877b0ede269c11c855b062e3d8a063c259018d050e12c810f03ea001c00081430422419c396820a84b307d4003800104e61b4c3f242398b5603ea108c0071ec6089c16493c51e75050e08780011636089c0a1849b25ba13c20fac1550001050e58d800705a6082a063c00102aa043c003820b018e1cb46fb40c78002043c003820b059200d4450827480cf24bc1ea40359e72125c79d4001806a019c06380011fe603dc1ea80fb8c921f22000c067000e1bec37e80c9000200d417f810f0bc2031c17b8455020e276c43880fb07c2530c793851f02e21da439e40fb806a019c00382ff0dfa000408382f70df603244ed96ef08aa043c2f08312819303ec2d04035818e019c0038819260a1f542e4400180ce2064000816107020324003400180ce0bdc00083d900ce001c40c83810ade1b4c12c4001903215d403380070dfa050c43885790ade14fc24880c705aa0bdc1c080352d6e000439e804d071208f434d821126562004395926f03e9000603396b7000e1bf437b82d5103204843a480010f22324a000c001186900d600386fd0dee15e42ba853f0922048412e944f0e925adc17f8001947e49fc01a845f037200020a1c067000e1bf437d88190aea031c2f4876f2fa2050a063c067000e0bdc1c088191126031c11c856f095a0966400926f054508e60338381000e20640b080c9919209d2063c06705ee001c40c906720ca1914acd80c70aee1c8c13a40c780ce0bdc83390650c8a251407b9209020d019e0648b3d00ce0964a448259021e032411c87d90d3a031c24c82c684b3032403388190aea2cf435088890e663da211cc0670472032459e86d3096e1b940708259057d08e603388190296032459e8b9105f102ce866811e80cf032459e881906e6058403380b30472251428684db20ca182c15480c3208a0b0cabf877b2de20ea4083806500d20fdc2be904c8c171c0c3058b3d20ca276c4a280511c4a0dcc3eb83a910291f5e2f381068c172cf402886a11c4a0dcc03280690fad136e11c80c900ce2cf43698892847303240598819167a08e452d83d48473206405980c90c16043c03387d509b61b4c3e18b3d04722d1c4fa81068c172ea410580c7092e0b1e6d082c71bad031e71e82c71e7102ce03389e7062e3da2033c81902c2032459e86a1178a38941b9832500a22514033906725ee244c2f490b90166182c41890950c1216640638ab69063019cbc5460b8c221b6c2d58a4480cf0c940648b3d0d422f14712850d00ce173e3128b4880cf032459e87d91752019c317876a80cf20640b0832501922cf41b2894500a20dcc2e780670f862c622e7cb3d064a0a8c44940c990322b6c06488190b9e141c2818575021e182c62c882b13e220be6c08d790932343a415cd0d1aee12646bf460b903213dc2e783d50a0e1fda2e7d78b27f616a63e387f689ef15dc193c7d52f150afe19387a0819320644aa816110561b7c4c087c10d2a5c042bb80f709ee0dcc3ca85a9057e032419380e10d9205cca1c860a8b531a541b986df0ec65c0407b89810c920c9c07086730d9220c498c85a9020e1a442e794671232245a415c6df13021f0434a97010c9235446a78998903b197c1ea4819870e04bc32f810090271eac1ea48019ed21cac7ed469d9bbe20047b242d59bbe0b546d0412f8d3a04bc7b181311c5104be09a812f1c7d1a766ef8df702663682223c2f70d3a1f7213fc74d070d07d678187a11e9a111c1d081f484eb3f543968f6884e709cc0a680e102a6324c525813f05f209cc0a680e102a6324c3ca878f15ae23740749439009202dc1a2427382a603840a6827504e6377c13c8ece84e709fc1398dbc84eb37b476e82751ea50b4e11382d3092e3baa405d21b1e390a06140826f1e0509ae7d28f5304d63c42403c7a114ae3732400c4991ec11ffe7b18f65092a3d823fec87b07791fe630e84368fef2cf4a33923b13e11fc63cc885e8fdf271c6cb81d08fc7417408747dd85ee54a459e47db85d2146232cc19f0bc60f4ca3f44398906043a1c3c439070d17be2f7810e89c31964272856509c11f5e526847888a7114c09c8b128f6306348e447a78262383221eca91027210f23a8c1890c0101b652e806c8e8b0bc40a782f4803f007c5574727803e34fa38dc01f1405162600f858883bf007c0ef4709803e27f2006c01f00191bae00f89388dcf007c4c545c9803e17220a1c01f02850eee00f83ba8ab7007c2ad46e5803e2f52368c01f15950e1e00f83868d73007c35c46bf803e2cfa354c01f14c50e9e00f83a68d0f007c53b4455803e1152340c01f283919ae00f8a688cb3007c555423b803e08ea32ac01f15090f1600f83c48557007c155425b803e096a31dc01f289501e600f8078856f007c15b42ff803e0bfa302c01f1959180e00f8bee8c03007c30045d9803e3f322dec01f14f116ee00f88fc8b6b007c4c745b1803e249a2d6c01f14b1168600f89828b2b007c447457d803e3c522bdc01f1e11156600f97368a8f007ca304541803e) (q (ReplayFast.packedGroup 6 0x4e4540408181020bdc07982f1017e43ca041c29d0491020617b82f101022c6c05f814d14110206038800080d712f40878db1093612546d74039813a00e2033c62b2531015e3c581bc80133ddc24c8f7c80030024000803582a60bf2004c035018201ac72c80811d9600241838ec2801300d4004806b00ce015c19286951a6634d4166800080cf01ac01a808500ce030472c812301760e1a040c08500ce030401a806b1cb2048c1c38d331a6a015c376800106220a9c16c883911b2020429f84f70e721aec041836f2f15020602b86df006a01ac6998d3500120c941b7898080d702f40048001010201ac02b8001017a248c36f80091302254c0af92b2810700242838575021e20bc41589f107a901ae0008083010a019c0608035169e048c1c382cb00123ce43498cb1000201ac0c940c1871e0002042c0010fe600041c3815f00ce002471e8001064a38fc24b810f0da624ea02bc067001200d46588001000e030406383251ce2349c24b88670fea032402b803104aa0154041808480af434449d82fd1c3a09740908057010903260038d2710ce1fd424b82d70262032412a90d112763b0c12e8d2a81931a34041806a818f0bcc00040c19c7a0b5c7754035801200d400082f30649020e12e893a806b00d40004067817a019c4d28eb7001200040af85890649019e03386df0182020c4c040c180ce002419280bd09ee0f54041cd0f1a1a0dba033c00105fa00046d080070012019c040c15f0649019e00082d71b7a00d614a893a806304ac3d3402f9bee035c73b4009801202f200bc0bf00cd002600081530012000401780310102001c00b87c9006a132c008930327e1020644980510d4e0a549f887c90f520d34427403187aa002400386fb0dfa0324000864b0c8247942bb851b1f56186c49182f52122224c14a855b26ce197485c9040805f002401782f5000e000401a815f140900be00480070df61bf404180c9000225144498295118600bc040803126cd02064a28a05006315d4530402f912609744a2838b1186000414a828700a2002400386fb0dfa020c06481210d8a3adcb68802f037200c402b80812ede1fb498a94370aea3e3c3948f9081071a8c0048001010625144498051052a1dd49f89315211a15d4acd872326cd020e3df80090faa0bd400387c50af63a8407082a12a4200d672282d71de5005e51582f48013031c01a8009009e2afa004c0bd0d3e03fcb8080350b0e031c3e380090182042c041907b0002222447f89a3132617a43e1918902ce005c09a814309be096c0c94143a016041a09ac69f0b561baa085c0c701fe000405e8035128a224c14a90670eea057c48990c281ff031c06080350d3e000423780470e0608f412082950eea2afc2ce884e818f02f4060803500121a7c000978b141a54b42918a270e26140c231846f0db6043c06380ff2582020c9f48b95026a1bac08541358e9a14e207fcdfd1faa126c7ed40c78d3e289c6fe80352f16118c087846f0a061a7c50680c10012000406392c101fd031e063976f0481031e9f4849b1e79030601a869f000250a423184fb0a0625643e394210b0e27c432589f112be042c6be403580121a7c01a906508f211cc00881c301fd00d6000803505fa02ee0af8000810734746a482cb1a6900d60008035018224ec00480010d3e143405d8365026a409c27d8593135e02ec10d86df12b20af445680830f8649142e690c28183030430c861f0d3e00d428680bb018e1c0c4cc8046818f002434f80c112b2031a09ad42101ff011c063ca270e29030634f803508ce000411e8295018218bc4ac95fb018e030c1a68291023d035e09581231c7d031e000829503020a1c10b80c701ae07841e8830881af00ac0378c70818f0004143829503c6430cba685d30ffa025418440c180020a540c087c3218502f617e80008177187430b85ce810717142c585c1098100d6004869f00022224bc5970128524bdc36e93e909d61f5408b40098a220004bc589a3121e23fc0a9880e8003000400480350096144434f847b135203fc05e80c12f16268c2d58ab6809312fc0874035801202ec0008155064a00d410b890d26aa50e4024808317561a845478625136202f4311813f04e6041c39880c70a72035c38b81672af9035e0858fd4818f085c31786ab0a9e031c5908758806b000405d803502aa0c9201ac00900024d44004869501ae000405d884b28fa011c54789e70c46055406b804701065ae401a810f09d6045e11d82ab0a8603ae2268139170d035e05d800104e6002448a832521de1b3c08789590069020e05d80090002020c06b83250d2a1f544ac8035021e1b4c13940d78012035c00040838012000404180d78faa2452041c001064a27fc45e80090d42012410b864b017604fc0ff832701d6170c547837b062e020a063c7c30a9e0e541ad95c0806b082c1bf96b9006a125c1628eea8177040400080c713e60e1c09480bb044e082c0879577022d031e0048a9b0001002612c82bf0002035c0a181f5026a27fc34e810f0012031c00382c30a12159c2b9899b03b202f42fb96f520822002161c0c72f12000215fc009018e0004282978884b3031c113c315070d07d606b80c7179a00020a1c0c7070e0c546a841358002035c02480c72166231c17c40d7818e0e1c18a82f1000222847b44009818e) (ReplayFast.packedGroup 6 0x23a43fb41f5833a2cf20aec0510bba2aa20a1c1f5033a050c0ae81ed0b5107d60ae820a801312f408781f5043600246f2421b892a126c6f141f5897a07d4087420d9c7a3bac1688f60841707b410580990fee050a105c1430d42082c10680008417086c3ea8107021e050c35089db041641946fa41f59efa379c24b8f7882df1b1c2d5414383da05740a1822705ee05bc0fa414383da057417b82270286043c83381dd04461e440eb422783da05740e1c1c30701088e24a81f10437056c00041b98bd21c720a1c1ed02ba0e0417b809903721f2480f86211fe6401447697a50aee050c83241b983da0e0417b896f04361ba40dc930501ed06e60f684f50372251444980f70ec21d2c052865d0b8242e210dc1ed05ee026428e97a5037108464618787218a17d4279420d814a27ba105c0a113dd07d63b4893683db00040ac82fc83a7052429c41c3813228ac3e441b9a0ca1dd44a2416f814a00020a8c2170436011a08bc4d70a9a0fea063c5510aba031c09c85248133183c3248643013214fc0b78151022e053ca248483028e5da449d41518f8e191c324815125ee02640dc81c303a6043c0eb849503bb38f41588f6083af3d941588e4083a7192404c800102de183c32181452892045a0e1c001029a05ba0dcc151033b23a4000416f8f8e191c324815125ee026429f8643070e5e240b7810f033a07643e285f7037223a434d84bb090615143698b450e7906e61c3816f021e14fc97b81d90bee12e42e8843a833b0cfc1498295097905be2b08557055505463e380990c8619240a8838709c2157409c8a150555054604c86430c92183c0a882f702bb053400041518a7e045c0a784eb289254040a084ca829f043c0ce85550555026604c80cf029e1f1c0a882f305ed05460a78151000205745e541518c8e192497b80990f8e053c32180010f8a056c06785952f1a1aa439e414f8f8e026406781f11ce20004149893a8133192404c97890f8e00040a78151042102660b78099141d05be0b786430c8e19243e382f70f8a4bdc4688e3d062e38b417f86fd08aa0f8443885912dcd05be0b78643020105be04c815301320cac0aa8f628133190c04c81070396000204cc6470c92026443886430c5205bc5c58b6f0cae22ec46d94dc82df191c58a864910e2190c314813903aa31cc22540998f8a02640af8e3e8133191c32487c705ee4bdc39e406f80de44b43cb406b872e0d4c1e8405980b204e404c84490c0201ac02c813901321124300816f00b204e404c84490c024a9c21a81c30a4e06bc3c381d50b5e176c41381b90881070e02c90990c01026604c87510c05026604c856d0906016409c81c3087e17c435c81d7204a13ac081862109a6077489f8b852ed21b1c366878f0f22038429889c90e8e149c1b096d303a507760a293b3135a0e1a0ebc0990ada070c2f8864f00b21ae498181d721d24084307861b0c46134c3aa871f2e9e1b1c85c805f2ae21dec00541d7a1424c0c02c81390132070c21f81d729e205141c38b570c01075e0e194170856074e02c8139038610fc3008b57070e052409f83808387180402c81d50386094c30141c38132070c10285f100b204e4b5495fb204e0384a1586e72132149c3c381af113a404c05b886e838702642f887510c0657ec813813f028a4e6c80d91e48133016409c86b90ea2180c0e185710c02074c1c181d70c8213340ff843508524dcc04c88290882242c47987cc813305dc31b93730132208c067885683af18040878059027210fc0eb843503ba4dcc411903503da5eb422041ed8c02016409c81d7086a07749b988291216193c31f92730a4e452400541dd885218020ebc1ff0385074e0e186010f46016409c81ff136a10d20e1c1c312f618020e1c3870646043c2b187510c06235c39a86ed00b204e43008b5703da10fc06791e48373541c30141938ada043a02cc60100b22d6c0c981b903fe091c1c341b980b22d6c1eb840f171e040495b81b8837b07fc1c34059832601641c3860103fe2e3c0de806b8f6a043a02cc0590c060f5cbdb860080b3064c0de83d70386043c2b183330c021054090863b0f0e17e40d7810529ea3afc46b80710e6e4be435d865f15c20164a4b85d71c0641fc03541c3837a043c5c796731182477c89583d6837b0f5c3008193035e1e1c0de838702020c7c08296f32f6e180cb54974f01c2404c05b8d2d1a42358c37f826104f650ac84d8d44837b1e1c3008193035e0f5c35c81ff171e06f45c695cd2a0e2e0c0d88602837b064c0ff8b8f0c0245341eb41b987ae21a445a925f201228c43c480e1171a2e0c22c810e8327064c5ad8a9907ae0c8490e83d68327180454c83d70326278c5b3419387ae1044102810715321ae4190819307a60f3c07086bf0be21e1c1a9886b12f6062444d86030ae24a7408785e503722e340de8abb104a20a4906890b0f9e17f43cc89cf23e608c458282a7140a088c18641bd92f6226c1a987872a1e074c2ff8607234a242488296290206075c4e78a050a8e16143108eaa83731dbc3f441939d820f5a0c0c139151648845a8413584d60a044058f64821727c439383d1148d03fe2fb810e81af2c5c46682e2819357140ee40c78aba15445be40c18d62086459e82f70dbe1a5410640bd854a31bc07040bb8d5e1aac29d409d961204e41d240858732))))) (q (q (q (ReplayFast.packedGroup 6 0xb4899847f281e09dc2fd92b9116a1dfc3be889122b253149d484c90606445c39b86c10fc2234c1ea87b3002e1c0208dc6d3021d042609c802d03120eb2050c10f0af20e1a016c02d014204242bc810f232e075a084c5210e4600b42a18fd481430e1c222802d8a421c8c01681210aa2042408d956e805b1f5401685210e460e1c2bb81ff0c82193c00680a1037e27ac5a581c301e6048c11580e1063a3da40ac82e9041e401495d883e83870c5c00081591ed1048e09180e1063a3da47d48ef302b209e46fe41a787ca069c6e2826d1dcd069e1308262826f277c12b4123866e5202050c02d070e15dc2908723021e15247ea409d8a923fd2016c1d7005a1152029c0a1070d0036091800d037a02740068053072e048c123842524e6241c44a880311b606e408781c308aa19042b981ff070e04dc22996a9034e409a0e1c1ff24e6241c46d8139070e16f494781d6837307fc2488139070e16f42b188210e6a114c37681b90ad2318c9818fe883731f542dd4123801a014c04e813902462c541cc85830bbe068c3c092731206241481a919d109a16e46d291e308fa03840dc810f09264bd20dcc903206a369422d86370be2070c3699563070d014e006809d00a6043c0dc90990bce18fc32781390a520e643ea81a324e601644818905037e21443cd8887227a46743b797b901c229ec03b94b702e2013c0c3822b08a6116c60583870ae21d3419b939703b242840ab881e83b304e422a85bb09de1554ab941b9801a05be3278beb0015014e006805312ae014c231820502de014c8759187071a003423185730c7e193c09c805924c227ac1cb8b3107ba109a029c1d9001a193c0df800d0c7e02740ec80590c9e2cc41cb8425037207fc2f385870c96014cbdc818703ba04fc0a4968d0cda13bc88c874d07121c8c79241dd801a076404e80590c9e2cc41cb84250372197c2f385870c960774391929d09060384a9f86e32e9a0c741228f0483bb0e5c04e84251f8d06e61c3820517d606e20ecc7d50019075e3ea8058838705dc2ef81a31206241481a919d0b2e34dcb1692f50e92116cb2180e0837304e45cf851e834f040c4e480e082df005c4c6400d813a048c3409273121245dc0068a3108a9003609c868124e624248bb91bd07325f141c386310ca2043c29484d92b9a40240064123a132027609c816f0c0a048c04e84f902c725ec35b41238272181404e810d089e058c09180171322409c1c381030aca069a0b7c7d50245058e04e810f02461ed43ea8604828715cc087412380b202740a18123013a016409c8163086607fc561860482c707548df416180b2050e8648386824710a404e4119864620b2086c54d021a07ca085c10b1b46049c6d6410b825604c470740cb9d0239240918dfe818f005c3ae40b18fca001a040d2f70ece020402880b125a2232a058d2f700a21a9c9f895eb0102419c10b8017071202c43e48a2f0d8e2042058d06701021a9c10b816e8103085c35392f700a24fc483385e90101029e1b380a382c20e1a040c0170ece28bc3cb4039808a00e404086a725ee419c9f8900b014e0d2a04cd18b1d59020601c93ff002e0204382870b14de17b404c40818072011400b80b10146284c0518080816300e494f864726410206053901280730114038845b002e00e406380810162423423a89f90cca19a435181950196042c1c38a130622205c35f86d102c62b4c28f8da50aba2292085c1950e8a540415983511f2e1afc0b18d8b15a6147c23485d90a863ae2065c0cb21e6056417b40cba70a0bd40ec925d0c96190c423901f0ff102c601c80c702161d14058864701021d9c3e4901f0c2e1ea416080cb0bea35aa085c0b1010249ac9218abe816302c410240cb8c8e161c92e9189240a10da058c045002e029419b814d0f4902060638039008a005ca1c80cb08ee4a2494f822124ba161c32387ab0162042c19b808082175db4880843705e902c602284770cce35ac05882c10e89032e01c8045019642343b980f78e9e0e4a065c4b3018e4ffc44f91f90f520262063d79314de4ffc2f480170e16031a01cd3ff002e1a9c97b90670bd200e4063c70501331d9c4274039a0ce011435393f125ee4ffc3b385e90f921ea44274017828621140f68039002e0bdc04c88930d4e000410489db1735026601c81ed002e0e0404c8119000207b401c801705ee23a41048143070e0264065823d01ee06e405381d92666031c32f81f081ef07b401c801705ee00040ee88e903ae050c08787d5092a16040f840cb807207b400b82f70d4a00e40f681c3002f00040f680390412050c1db87d5013200e40f6800111d2032c3e4901f002e09045708300819700040f6803904121da448f4039819600e445640cb843607b45e28e25007202640854039841607b410d800101321eac11d86a1287200e40658bc5248a43b4b8040cb83c650e43508043047a0a241b986df018a032c31385c71492222410080f7148108063508201111100e611d86a10002010c11e8a6b03da086c1b980390483050c422423b83da086c2d4420b83da086c00080990415086e9a8800102860e1c0f6809904360544023850b0a2213fca1c8719016f23a42e280b7112e14dc087823b06520eec6bd423b8c3e18746ab8d5b092a2bfa113c7c12009088e30d83430a29086e0a197888417) (ReplayFast.packedGroup 6 0x8d207cc22b01f2075408d8796824310e429b40ab824202aa056c1210159091e0908246815304840544301824226aa080c12102010816090820485ff048419f421184220e1a107c20f070d026e04d8386814b02941c3408f811e0e1a17ec341070d03ce079838685f715dc1c342f98ad60e1a179c571070d052e0a5838682ab05541c3415f82be0e1a0a9c153070d04fe09f8386828305041c3414982920e1a0acc159070d056e0ad838685b30cdc1c3408d811a0e1a089c113070d03a6074838681df03bc1c3414d829a0e1a04bc097070d04460888386828b05141c34147828e0e1a154c01705510b5e2e58cb285ab0afc42942d396720c2a168c37115f10b2e00b88108473094c11c42c98e7e250a014c67b14a5009e0138028858f094c4e842238c1a088a06bc6a101ad01ce03982e0858b005c2d242c3802e256215fc01716210ade00b862e8563005c53942af802e2882156c017127d0a9e00b8a268523094c9864281802e260213dc0170a9509de00b87128453005c1144273802e5e2a135c01710bd098e00b852284b7005c5064259802e254212ac0170e09094e00b870e8493005c38540ad892202b2123c4910afd09062488472847b124423c410f8982043a11dc4b9021d08d625d810e8463159c0874221895a043a10dc4af021d0866231810e842b119c08742118aea043a107c56f021d026e04d810e8417129c0874209894a043a052c0a5021d0806365810e83ff119408741f38d8e043a0f8c4ab021d07b6366810e83d712a408741e9896a043a047c08f021d024e049810e813f027c08741dd8bd2043a0edc487021d0766242810e83ab17d408741d3802a14c20e1c43302722a220dfc41b02722d7a0dcc41902722a2a0d0caa70845066697283a28313118409c8a9282fb14ac09c892c82ef10b409c893c8117022c20b416f8a5e04e44984151885e04e44a0414f82a21f4a07dc34323d9039ea17904081a3005c4dd4067802e28ba016ca1f1201003632585692c9a1dc2005c16f00ce161c09c800b01a20e7c01684530c9a039c1d6800d01f60e8c89d83990e4e0f443c3876715c62b847c5828b2aa903ee033813900160344294802d08a6003407d80170f5608843238587282a2afc2f58767240a013c114901f0d0611da07dc0170ebd019e0058b1501f6005c03340fb8272002c068839f162a05f407383ad270e0162033c0670272002c068839f02fa039c1d68631201222c445b874921fe08a48b883a280cf04e400580d1073e05f407383ad0bb6003422a86792012019c458810f11761d2446d90c501c21c6c18e873509ce206a068c139001603ec1d180e7075a0344919808481f700340b78017005a002c229864d027214a43d580fb029e191c3f59148829f039c005814f0c0e04e41d680d1010a066458a40fb82de005c073813900160eb40688085237a22dc81a870f01f647e43a485971629053e006835302de005c073813900160eb40688085237a22d48ac85290ed20e4c3e782350385034607383d501ce002c0a78b1502720eb480488b7206a22d48ac85db0c62003400b876915c247d435d83a31442273c38d80e1063a03420a7d32d0019048e0d4802a801710a40d088f70016039c1ea842911ee07540738139002e1da4091838718ee5e0c3f884e4824700340bb876915c21aec00b89b90272039c47b932d089606bc09189911a221394087814f0b5a25ec43f889b094646ac9a9417781ce041a0b7c0e707a9048e01680e711ee03aa073c7d50246193c073805905f6002a091c0e70272107c1ef83d100b235cc5e8864f16621e7431e816f03b600b41cc91f5120643fc8f39035227a21f41fc8bb3055e4dc43dd9277055a120422a86f30e921cec47381230ead05be0eb8177001a039c1ef83d114fa0d1c0b78787035e107c1fc8d7510c2218cba7889511b6441408781ff0372494c1c3417781ce0f7c1e8841f02c31c8c7e340e78faa04e402c816125d605dc0c48529074607fc1cc80e70e921dbc45f8b1481cf00341a985710be21e1c3cb880d072a1aec02681d321f208540df83bd09aa039a0e9c79b11e223e48ac88db0f9e3fb40e1c401042906260b092eb02ee07fc02c8189001a0d4c2b881c315fa49e48fd91292a4214d20e1c00d06a6016432e81bf0f0e0ef40cd8bfe837f00342b883b303860ed410c83530c961db432d81bf0b0a043430f81e103c655a46e3802b0ea608c40008a350f2220320e1c4891ffe1ad471a41bf8ae20d4c1da876d076608641f89521257606fc0e184891c6a3ffa0e1c3f1257615c4325821303d6043436f8b4303a620220dfc3530f221ac4406839503d608445c841898272277420c417782c200b409c817703fe11820bbc059005a27742294161a5d605dc09c8161074608140068353027214a42de838700b217cca6b81890f3610043e78903120e44f446d90f9251e274c22a85690f0e33bc3b68e932866087c2ee824d0b0906261a9912923f649e457e967f2a4214f20bbc059070e00b486484528247369422d817703b6256c0f48059019e24fa086c62109a62752084c9cb01c100b60168101021204342a6802d0a4200343918123021e062422a89970cfa501c518931b060622d439b8891222211f435d810f0bea041c15b8ae1207a0eaa0c4c5751fa9048e084810d027214bc295854d0c62)) (q (ReplayFast.packedGroup 6 0x4b60938e8b0e5e1ca473781331d1902fe093812d017e07f43b58f8483fb436c3f9828d02660b740fe87291e520c1c7a441fd9e560c1c7a540bf8346158c2ae812d046600fc0fe80bf158a07a47bd82e11db2251c12e945b1e1a09847ae41fd9ac6359479882f1239e07f2119c1331ed107f61838f0c82671fcc1754127846607f40998127025a38bc86d87f3051a0a647108e530e520c1c72a82df1c4d04ce005823303fa157470981331cde436c3f9829304ba0a6472e8e8b0e521a2c74687fb05be3992119c53f1ca107f66d381271b65042e6d081271b55032e08580ca83f7158c08d41f9820208142f79301021d07de7408f45060e3c8a0e7c1d9021d07061ef8a16837f2afc12041b98d420b0c17141b18a0631520d1c29921b5068600583fa83330914302418fa1a61abc3559286831b0b64070418785e2144459e418183b63814087417980161fea0bbc6d50079054600583e08273002c35f40f99c0a02ba03cc00b00f103de21c820f0469036e0f9831281830f3ca73408b8d3e0a9a03bc23b0072043a036c0db07aa05dc0a880db063a06340d0808b0f0e01b42f58abf282a1d9c4759403009e3154364823880db04e40bb80db063a06340d08787002e1a1c0a88789116e40d403681b7018201dc1e7865504561da407c80f715ea06fc02780f5055904e606d868702a21e2445a9159063a04e42db85b10fa101de06d868702a21e2445c919d0abe01b42f191db03822954038817900ee19520bbc06d01b61a1c18e815101c201fc3c4855f0d8622e4441919d0942131a0a8c19902a20c7419080db031a068403686870bc6067c0fc8411059e464c221865908720f3c070865503aa046c475935904761d2452180c082a314fc06d868700da400445d88db1182477c45a9159063a0c8409c815102ee104c3e7933d0302110c3cc81bf079e09ac3b4865483030c8420987cf1f821e7c91587370e6a1dfc34286f522c905ee39b87350d0a1bc43e7879f061e4214bcc411d899a048206dca51063903560ec85d680db06e4036831d0666036c34381390faa4cf406a91ea81b706e4036864f0201035e21c820f0a7503562da819880ef01dc03681b90d0e46b40cc40c196c604e406d4077818201b40dc85f1001610c45b1876f0faa52dc99e845b0332035c0df82190bca0354167966500ee152423f887f03424c5c24e40d58002035c0df80f30182002c5b1808b0faa016406a97b9031e061c967827f099a1c1c0a48ba281af03040058b6308621f5402c81990ede17c4036832112f6060446b88eb0d76305a06ac2f305f60b3c23581be81830c74000806d0372022c09c80d50d0e16c40bd81a10faa016431a81a51206242c81a91df01820b6406b40c18bbe000406080d79f820382060c22b11f6092c08e91f301820d5406b417ba4e60f240d18905109a22ccb5a80e104860b6447d40d58c9e06340d0806d0372402446091df116a45642c780011f820694070805905b208ac47d876901ee02f407780c080db01b40de8687001610c40c681a101aa073c18b411d85b208ca06ac655037a002c218868701aa03841e6831903f6066206ac655037a002c218806d00021a1c16c80d502f62d8c08e81bf033210440d882cf030a402405188b5020640a20c2c53f22ba22dc460903523be083c190827c823b06f400584310d0e047417c82cf03f2066208ec00b086206f4343806d0146040c8048199116a104408e81f70c0e231402c825303fa0a420bdc0d500da00040bd822d05b206f40058431031a0684343808b0bda47240c28199063e06fc13f81f9059d09fe17c827f01450c7e03681bd001610c40c681a10bda06648e4818501aa00040bd822d05b206bc343808b03620b3c1e89551049600ac08880a303171ed410740d580da00040bd82d9037a002c218818d03421a1c04580f301d236e406a8321063e2d8c0c5824b027e055459b8e6a863f01b400080f3037a002c0bd822d045e10c40c681a10b1e423418f828b0f0e025c01393bc863f002c218832100da000416c81550011062e2f6818b239105ee036800105b201b400080bd02f603cc0de800b08621a1c06a832102aa3d8a0bdc6bb001610c40368001037a1a1c50b82f701461bb429f8199064207e40bd82cf0bc2083a0e7c5ed0f61035e07780e90055025e2fc91c880db056c0de806d039e195404b868681a7005c0798290812f0bf404b8053029a072c069952b2b19034e2af809880db01b40de868680db06fc0e7865500a6038417e855301a60f340a6809700a605640e58b770132035c465806c81a70bf42f081bf0c5a154c32988b721fe10c40ef917d037e073c32a82fd086219e406d85ed0332178431685530ca622dc89e8053012e034c18f86ed064e1d242d381852b4d0c9ea0a87b700b10c7e2f6805302b2072c17b90890b4d034e2a985e118aa232c351869f01a62acc79341cf839e0c760058430839f06f40c681a1035e1a1ca1c805301c20bf40ac815b0396073c18e855f0d86356c7be8787069e288a18ec13909d90c56351823c83cf076c2eb418d8d0e066418a8687268a06e42fc831d03ce0f040c687cb0ca906361ce83c70782038432a8053045606340d4896a863b04e4343831796c6176c315923d03310c5609c83348627076411d430d82360c2e0ea83098872043a181c10f299a) (q (ReplayFast.packedGroup 6 0x11c33886652d561de42cd864508de086428d861509a20d141428e05015a056202dc0d50a3219c4332801306ae035428c804f0cca0d3401b866f109d00de00586bf01aa1464465866503e6016c0278037069a08f4b6c86450a361854258935680b7002c35787850d7e035428c88cb0ce2199400980dd0a36185426888170ef211bc73e805b11c903763388665002619143bc881681ab004c06a80d98366016206ac0dd018f079c35580b08157075411d4047808e1462039c563006e0262023c8cb05ed006e00b81fc80271f54083800b008e01cc0558765157e1afc00987d50c92094c00b8015234e17e4063861b0c2a188431184cd099e13442bd85a30ec6035406c801b01320bdc2b182d881b319241298017045a00ac11e81ab057e175c17382d701f9035615c81ce818f2afc3248253002e0a4428a80f5106e08f40d582b925f102ae00586bf00261f541298017002a0b14114826b02561ea4069867321fa198406340738016011c35f87d50c92094c00b801500e603cc05582c504d60f9c3d490fd018f0b4c11790108157005c03980f52db2011c009864904a61d9c3df87930f1a1e440ca8a11015647dc06385150c2a175c16b80fd04ce0b7407240c789fa00dc31382b90b96043a039c01304a6005416382bf05224f0c0ca9615009e186c30a84cf025617e401585a30f1a00dc0d580d4808f002c35f80130c92094c00a804700e60b1c15f8c5b27865854465804f005605a40b640738016011c35f80130c92094c039826b07ce053c20640738016011c00b80f52db21afc32487670f7e55742058a1123ee05b2023c00b01c21afc00987d50c92094c02382bf044e316c465857b0e46026408b83cd01b1011e009825300365574465840d04d5006e00586bf0026094c00b80e5102e0b743c880fd2a42020a009c00b04a6005c009804700e61afc00d80e1018e0b6cba490890f222b44a908268818f002c10081eb0036038435f8073008e004c19880170faa1e440b682310d86031c16e8f648403002c35f801305f205b20f5c0130016239435f417f80161afcb6c83788037002c039876700361afc02380130c92005c3df87910faa23940ca817f01e603d416e8a112db20a948fb8247057105fe4728253002e0bdc16c80c7046205b63918f94818f19241298247006e4c9a00dc00b0d7e01cc02380130c92094c00b801505c20b6c352801b045a031c10882f902da1d9c11e851d264a185426787930f22168c151926f049e42a4568816582ca00aa0b6c15b018f005c02382db05c201cc009864904a6031c28e84cd02da1d9c3ea8247057208020b6c253008e005c1708649018e14742678073002a05fc0f580ff02da168a0f5c253008e005c1708649018e147426687d5048d05fe32f90fc818f005c11680730d4a05fc0638abf047905fe0398037018d038e07f85ed047901ce02380e302fe08a403988cb055905fe005801320221afa0a7c8cb2021038e3ea800b002a0b1400986bf01c64044108826b0f52005c11782d321f9038e00586bf04d61ea430b861d04a649741148015058a011c009864901c63e5c21b93c314da481423682d281c709ac3d482530256005416280470c92005c17080e3045e0ab411e814f2c5e0b4c902414f8c92094c023826b0c2e187492e8229086d011e009864904a6005c00a8047029e07ac11b82c504d604ac3d480e3047e08bc0bf823d055a0b9c1698200847f19241298047046e04ac071814f002e08fcb6d88cb276e03cc17380e10d860cc47b24237829e011c3248253046e5574465851d01c2133436187910e463f6a11bc00b0f26011c35281eb029e005c116823d02fe004c3248253002a1efc3c887d50f1a091c266851d0d7e099c10091a70e6220dc2c691f70a5a2844568420180161afc0ca81ef8646588a0f5c5eb008e094c3b3826b2fa21ea428286a711960e0414a884e82ff094c00b80f305b20e020b6c1d9040201220a7c211018f050c08040ab82ca065a02dc01502d619fca0c401b8c92094c30d83430a39004e00982110faa0402009c01b0c92094c00a80130c4605b482d941903c60fcc1f580e501c6542c2ee824b03dd004e00d80130f561ea416440138036016c3b3801b006e1a8c3ea823d00260114a0c8097020d016e00d87670faa1924129805b08160a0c28e82f7099a02aa02dc7d50c92094c00b80c70c36016c28e40c780361d043ea97af048e056c083817f25f102ae123815e8037002c3248017002a0b14114836d06d2006c00986bf029e075411b80c7069a17e41568b7f01e608fc17380ab0cc5053e00a82c504520db40b5826b0c2e0da469e87d5029e08443c385d703d62b8487e414f8c92094c1f39189002a0b14114836d02d6004c1b48d3d24ba1f5400b8237029e08f4156824701e508de00586bf0026008400d8229046e1a6c1b14237802e08dc11786a701c20ab407980ad00fa1b0c6fc423784d61ea411482c101c9027e6e78fdc8127027c04942338ba6072408741fd85ba0b9c02341e784ea001a099d483042502a6054810e8127024c015412d8ed2005c162826b27ce1ea411b8471109d04ae30792e0824f06b40f340bf8ac607f486d80bf023604b205fc12703fa1fcc16e813321b604ac05f82331c121ca47034233851e376c1838dd283fb0c8c0fe812b017e37a20fec3231ccd) (ReplayFast.packedGroup 6 0x11c727803680bb1a9c028823d0ede00a411580e10d860174180807d1bf1017602e806304561a9c02880910c8200a407982fb00c20ba428d84cf109d018617d80e1014e02bc030813480bb018c11586a700a208f40708091005250e41a1805d00d205241348afb026d01a6361833121b657f2031c029020d00f63cb82090bad00a6353805100c600a401e86a7001a50e41a182170436082c0f48db503961e14034833b0f7a14c480286e105ce03f2034d439042e1e341ca87430f7a14c426786270a3603b4ae04029807a1a9c02880e3001a08ac0148093012a01a40a18233021e174497c97490875025602886a700c61a9c02880e3015206f41a1821702864724a1c92f926b602540d481ad0e62032c82a802a815350e40288343024d024e115802901c206f401e86a700a2038ca1c834301260bb417385050152033407d8127838a53e43c78a1881f71a9c10b833b0cea079a066c625021e03f421c82d68153158c467409380521a9c0288063037a050c802806b85d204ba014c06b00d21a9c02880e30456085c01497490e7e06a40e881ad106e04041089005046607cc3de402980d61894034800d042e00a42ea81ad035620dc1ea8227044210ea014c21907aa1a9c02880e328720d0c10b82c5005203ec096406b8d4e0144071822b042e01ac07982e70a0a06a40c0883680d701a401e86a700a2038c115834300d606b40e8974904d60f52035d439042e06a401584d10c4e030c080821101460ba47d540698d4e0144031d7bb0479016e1c080c5014d00f6324864107a90036115800d21b6016a006c06b042e0144a6b834328720034066802b04561a9c071805b007a01a415a809300c61d8c0934093842e014401586a701c650e41a180a8807b038419894d7042e014401585050302072c049803d02b90606353805101c650e41a18063024e076c3c7810e80d308ac070806b042e0144a6b834328720034066802b0d4e038c02d83810e0e140c0c08069014d06061989439012605dc0aec56302b71b0c7be40cd83c603b41599093070102a63b18e0480d7081402d40698ec64332032c14321f9018e070805f866201f46ef405b80be016a02ec05d015d016e006943900a21a9c1a1821700b6084428084f505f6056c11e86270bba041c02886a701c606b4815405b81e6018c02d80a280c703cc00682e905b63eac2a3405f81e650e402886a70686085c03180e30296017c2ee8fab219a1c1c3b1405f801a052c0a494d700a203cca1c834321260e0402f840880c7052c079800d287201443538343042e018c30981e10bba3eac22880690e0e041c04887630bad018e006943900a20d0c10b909300be018c1fe806b1609018e1599121020d017ea1c80510d4e0d0c10b80650226151c16d82b5067a53e4109405b82b6016ca1c80510d4e085c05485dd00be018c06640a9845603cca1c8177042e0d0c028800d00b61914054909302b20cf2066c0f3042e3eac3838a4c81530be48fb84cd1b2a177202dc0f3001a50e402886a70686085c11e94110422023c2ee815d02b20cf48f297af07a90036115943900a21a9c1a182170c221e6431284c3001a08640ec80a901e6084480281b9102617bc0de80e10eee07cc2eb810f0302066c0388145019a00ac33f835907ee10040fe805b24c60f4c1e381c280b700dc023824b00b507f6070832f03fa00dc023824b813e177ca5683cb2c7d02a612586a7042e130c00681d90c4a1844115943900a20d0c40985ef0eee07cc0c085d7046602a2125c00d0f56050c1ea400d849608ac31286a700a208f407082170f5a1eac12686752f760f54006824f1bda01f403f82fb031215247db424f842e1eb43538051047a092c126867504561eac26183d50d620384127807d0ac6197c6fb424f8456038407982fb200a0ba41128de904da3c32126c7ab0c4a085c30883d50be21ddc3b7879684971a9c028823d0f56092c1c5838923620f52125c22b0c4a1a9c028823d01c20d0c10b84c30d8650e412697cd05660fc4112824b00be53e403c8f70849b08ac3538051047a0934bdd8300849b1894353821709861ebc11586a700a208f410b80f328720514066824b091a017c526424b815e00ac2cc94d4848b0ce46f242078e4e3dd2005c00b040d09060058348847f002c384423780165a9a117c00b074d08a6005866a8403002c1e241fd80162f1a0f5c00b09d106560058b328323002c5db414f8016532208bc00b2059000e005800281cb002c26b40dd80162e2a063c00b152d027e00583f480b7002c5b7404780160f6a01bc00b078500ce34f8276802b19c4332801300661de42f580370d92005406c80c705b2016c076809f01ba011c10c823a81bb19bc332864d02ae293406ac0650229027e359936680b700dc00980d9018e0b64338866500661de428c92cf0432011e2b1800b286a13a473b4033813e02c4005805b0a32004c06c80f50d7e027c01b8665212e00cc00586bf2022011c40b409f8ce200dc00a866f0ce5016e01b86710cde0054339866f0cca016c822884e812317bc2f3823c80b7002c35f8817001600dc00980d90d7e00cc0279011008f00540b48191032e0df404882a0806719c41268032806f002c06a8519008e232c35f80e1006e016c06e809f0d8607640ea9077021d037601b878501c2004c06a85191196)))) (q (q (ReplayFast.packedGroup 6 0x87c0bf4021812a003c02b8019030e01a403c802101433dd47f482250e5e046c7f5409b87de265202bc0d30142027c048806904a20254007805d0e1a1c1c1b9864b0c8217bc28b876309a201ac08f80a300ae026c0f882250056175c33f816b072e2bf410340a180d2003c00f4069812a027c03486410bde028404885170c461334073807b06250286391809f012a003c02e84fb042a006403485ef0c8250bc386870706e6047421c8113028a285c08785dd0d561a42034c095013e003c02e80690872041c07f82fd2036043a034c00f012a027c03d8069014a0c1400c9453030d01a604f809501c2028400c851900d2413a050c09f012a01ec0078b3d24de097a007c15901a606f4050809f012a02a416c800e815300643ed400f8bde038406d80a903e61e440d38257001e021206dc10f039e37240ed825681a70f54069801304a603363b4812a81830ad403640a98c8a077410c906c81430284391407b88424654355842b209e01ec28c40a1812a0b64070811d2856075407b80191b99025605080951275028604f80a1003e027c05080a904b6413c15b86d9023a2cf408882bc8153027c28c82f7070203f444988c900ad028600b80590df6001c34a82c303e9027e079814d000102560528000812703fc17e82348123183430d8516811b011c16880410272021499b86ee810b4f6c023405d80ba146203dc01905e901be9e9820d092a4fb2035ce05219a028a034c1d501b5018e0318f85092a3e02031cff11ef61cbc7f740618916044c29b405d80320bda02dc69107a1005634c817703d24ffc00a90d280af0294051401d8cbe0072014c7231ed10076080801d0032057c110821b0179007600c805702aa057c17b8029009e1f7c00e40578cbe0402023c817073604e200ec2f70d3e06fc00e40298d3e06c2010c3f107a1007662a804b0fb9006622d86a700a20074465802900ae016402e80190a7e008462a82fb0ad2011c199805b0526018403d8377031101869bf8dfc80b714fca754047808e03942f2807b08fe127a010c0190a7e017400e80290272015c0a1819301424bdc02c80210666016c00386f9018210f202dc2e929d500860a8846b01c9006602b82050031007e7ea8f690e5e3f6a00cc05d0cb61a9c0288091003a232c00c8297029a029462a823d003e008433b806e8043213c3ad81d2803f017400c81450d4e014400e88cb014a315400f904905120a5c3c28bce803f1a9c028801d1196017400c80a5047a3154046814d05120a5c32d80910c96015c1a182170ba617443cb875b00c61ef43598079003e0e5c1e883bd0bba0fb4849401f877e08047d6401980ba007446586a700a2024402b80190516046c500878f0f224e940308027040201e41cb8f9e8033017432d801d11960b6435380510122015c10b80190616315411e80f323ca0b8c00f84892802433c151401f80f21ef43ad941327460e5c00f8f5f064208ba00cc05d0cb6007446582d90d4e0144048864b00ae00a41a1821700d20064010920501d2016c053952d0186189c03c907b20fa1d8c0358085039e130c1e88160810b174c1a1840521520a8a035c05d003a232c16c86a700a2024432580570686085c08785d7047a01840da875b0cc61ef2034c05d0cb6007446582d90d4e01440488343042e01a40878c5501e6029c03587630f0601be383806280d3017400e88cb05b21a9c0288091068601bc03480a680df1744035c64b016501a617680b080c301443538c55231a08f202bc05d00c21a9c02880e3003a00a446583430c9619040de805704320ae40a1811b0616043c11981f90ba2065c01e81672cce0b5c39f909326cd015e03081bd0d4e014411e865f00ae47a40e5806905da01aa034c0610cbe1a9c028823d00ae47a40e580e3037a0074465864b042e0df403482e7052a0a1c8f2943500dd01a61a180b10f1e4334094405780c21904353805101c6197c11e801d11960d0c2cf875b0f22015c03182e70161015e98e86410eb606f43258139042e0ba438387bd00d200ac02b941903dd015e0d78057197a0db41f6924480d3158c0d58a4d0d663f52031c0150a36133c0e94061803a232c02892d100ba007446586a700a2315415c80e300c240f421d85d10cbe043a030c2b903a2197c119405d803a0f54014c0130101007600e800d0051007600692f717d60072014c08107a90076006808107aa0034040822b00b20384353805118aa4bdc10b80292f7205c4102805d003a054421e8455065e10541dc401d801a4bdc11580e1040a085c353805118aa020402c802900ba0184197801c80c3003497b86a700a23154050822b010201640708217006e11ac0728061013e08fc8f04061887250e4031405d814250e402e846b00c2011c07283cb0872027c031c78726b239f40f9867f021a044429b4061a8720cbc1e983c7031202140e18439235e1e1c9ac806d1cfa07cc26187b880bb05441e9843c80530e2ca16400d80c600a4006806d045650e41a1805d00d203843ea805900c20cbc04983d3235e0212049c32f01263d4ca7382e9010d024e07981430c820cbc7d28f5303e60ba448d8fa880d300a4102405d80c61a9c0288091005200341159439068608f402e90d30d621ab49ab87d52ede03e40cd80e100b20e240368061065e1e8420382db010a0f4403f8dea80c3) (q (ReplayFast.packedGroup 6 0xc40f88d4f0f1e36d2018c02d001e0384198801101e100b60d1800e802700bc018810a800f00440078a57052a0bfc0544005805a003c00285630022001c08e8722800f00b4391800f000e00b40228013000a158c2b28011006a406c563801b8032006c0c340458d562e9201ac439020650bc355801126061c7c80d90a100c6026c01a903b0446137417840358802003c191800d00b2183432081a1034a241c906811b03aa0c3c07083af033100b6002800f0ac600440164013801e00142b18011002600b61289435017d006e08d90da8027001c060909a800f0014008801b002600b400388a103cd00b600d8013001e158c008851904325044000401b8036001c0fa401b803600d40ce82f08037003c12c800112ce02fa002c011001e001419680071ec5004e34a82c2800f1fcc0074005802600b4173801b027250e416e82eb00223cec7d18eed1af6001c36b868f008a0e4c7c78697000a0e841668f1a808b004c10e802d05ce006c09c8057106e00446bd8eed1f460b7479d94390f2a1e3c70290cd1bee39dc13c830701c20a3c78d401b8022006a020c0111ec5004e009802d8022003c1918f6280270044054801300371e444324013802604e43c787911672022c383800f0ce6436a009c01100ba003c28c801905ea436c0608699200a3eac034811b0d9201bc09c807310c9003600880130c92094c006801b019a146a00ac5ef047500360098769002e0044129805d01da192400980750f9200342064011903a003c008801501660384020831b0a1625bc022850901da004ca1c8051046201f4024876900da17e43c780750f92027453a861d08e200b40508de08093197c00880b301c20104101804880a3197c007801101660384020850b12de091c1018051009101060598040808b02cc00790db0166003c032830101c2011487e406580ca003a059c65f07aa0054009822b0022006c285850901da1da403a40af87be0902056c3df03bd02861ef855880db0abc036409f819201b2012c02500d902761ef87268137131403640958fce01b2048c45700d90236b5f806c8117460c036408587be4d6a03fc3df0e4901ee4a4806c80df084c036406bab8a01b2034d48300d9018e2c2806c80c30f7c0f2405f87be0f4202bc35900d90146009876903e607b411c40498026003c00a804521fa007402886c301fe01242e887690875014600780150022011487e850b12de03d4076801d2bfe03fc02481db02450116007805f0285010e3618f648083436c00740118cbe005400e801107a900ce1998dde805b02843c881ad038e011c02180ac80534d5c86940218d8205e200ac00f0fe6005c1ea800f0ad20cb4014400f801e008400b80148043003c17d83d4802b00740798011855a1da4009400f813e00840088015005a162434a800f058626ba007c02d002a1a54010800f05b2434c35880e1013e004403d858902b2069a016c01500220084007802d01ca00cc2a48040805b0054129805900220084188800f005a157c2a480eb037a062422985e50822067c8af82d901c20f4c03f922e805b00540088021001e00b4020c2d904b6413c7ea402d81c21b0c7e84015801e00840088015005a00cc07086c306223f442af854901d606f40c484530bca0f4c03f8411033e48ba019c0e10d860394391809c805b0b6400b80d8802b008400a82d90532000200ac09f0a321a64a1c80150042003c86986b1013e24ec0548dcd01c10046010800f013e00440168299031e1a5434c8518805b0044007809f005a14649678699047a013c02880e2805b0044010800f0d2a00b40c7401180220c940ac802080231334010800f013e00440a380450a6e16fc2e88033259e0c543cb4033801e0084008803305b2038436181472c2e50f416f8e788067008401981472c2e0114007809f1276014c020808b259d010618a8084806700641498892805b000416c40118042052400886a70002585c2668061005a0082008c09f00664b3c01081492c2e1334030800f047a004402884cb005900ce01081492c2e1334030869f054e0064016c2d901c250ec1424021813e0084069864100ae1a7c0168723054e433c80d8ba10032051414f402d8042027c069864100ae13ec34f864b06e600ccb0b9287022205142e2848900822cf401680bd0dbe4a3426187911579010600080188067007c0698641013e01a432e8057037a192c0108373001e1e443c7804101460114a08858701f20a5c59e82d1011a1b7c01982b302722b3c4fb40418d3e192c1b99485047a161c8d8806b0c12047c06880c500322cf2010c0d30042027c00786410a2e01e426687232df602547ba4021813e034c1cb800f0a32100c059806f0c96024432082ef167a026c31184cd07d2036c3c58723070a06f432e802115de01ac11280af00c60104071c791008d036e3868707026605b409c406f81a6027c03785190372100c1e8839707fe0ec41af809f0c82145c268806f080602449b2864b06e61974010806b008600aa059c09f0a32003c0198b3d00de0aa432080d281431e54511406f8c260b544b040338dbe06e4140803300dd02562a4822880d3005c129805c80af0e0456f805c8043027c051865d0165003e04f8095001e0dcc02e870d00d2015c00c8187042a143427d80d30c96008403c80a107a2026c1cb83e90b1a) (ReplayFast.packedGroup 6 0x427401c85d7038a011a022c00b01c2155402197071d8900de17b80a3020e072c0088046804700d4011802500b1008e01a80590faa008408380230872024a011c107006e0084011804301c2014c19240438016004c2aa832f02b5008e08380210d36008c0a28053008302ec86940238016155408383730042029c0888113007603841128097004500ee006822d005606ac97c4037806a002c00983730042193402680590076155401f8107039607140e680a70222044c015858d02d2060c020832505164d5c3ac8cef082609ec1cb8036808303843f78225008500fe01a81d6807700d402c802103aa03dc3ea80088073171471a403780163f8c7f384e71c9100d6b74801280670c840094023829205140a58d41048a3d5a010c03100250056518800a8027002c00981a102c600da009c7d500b21e6c00990d5006d004e0058639197d003e05d871e80170054aee800e8007002c00181451ced00463e1802080071cbc001808700260b7c36f802300223d82011c08700171aec0dc801305be02f2001c72f0e5214fc0118003001605d44648e6d03222284716400b80161aec22d853f092a0c1400180a51275000e01186bb08b614fc24a83050d121ca4001803305ba0b6c72a8e1b287a387c13289470aba0632019c00b00461ca43978689092a000c71682e11dae14fc0ba86bb08b60c1404780a501c250ec494402380260b9439782df0d12125471480038016138c01d845f10ee000a008c0230d3e0042016c5ef032600b2018ca510201005e1e68138801b005c0068058805f1aec440847d211d00b621c8001800201da013c0010605009600080808047000401c40218002111a00fc0010e35006e0008a28802b000422a4013800209ca008c0010e21003e0008150801b000413981b2801700042ae8565055629440a8400985fa041a002cf7f00030004008800f0012001486d801e800f009ca69802a800b0974006800b07aa0044004928709120944b0b84cd0c9a001c002864123ca145c38687070066006401180c3018a025402d809d0029002e009800f286a003c00480bf0015004e0188009000e00140008011002602a400f40138012003415c8013002200840e58925039217e42a0800f0ac60c8c00280010132011c09c83910e821ef400d8d6321520a7200dc25d0572004c010828d00350086004800723ca00d200dc1cb008e00440078563013204e41c88741124a00340048541000e001400084d90e1a1c1c3de82df05761d8c6da8489286a07ac7438e5b1cc6008470840098012004a005c007002200bc00740098e46190400380050022133428b80190012006c0e084dd0015006e008800717424792005c0090c82004400384cd0a2e00148f28019001e14cc0e08d2521b6097404e8015001600c2004c641000e47940048011099a145c002801b0a660064a178001004a13748678082804b001c00291e50e1a2b64383800f00d61d8c08a80250c3a36d4018401b80222e82004c0050022001c32084cd0a2e006400080090d6a055c14f84dd000a001c8f280010022190426685170032002435a802d001e158c14f82df01be01e400d402d800200442f783088037001400880070c82133428b80190002003c06580150a6617bc0874015800e0004008800f09b2158c7f28e491e8a008477b4009800a001c8f287070e3d001e00280010022003c00d8323000e002400c80bc800f0014009800f064600b400d80ed01ea033c000801100e200542b18f7d0d860384391813b15b220144708735022a01e4b1d81572092001c757805f012100560098641005a001400080110bde005400c82ed044625841898ac101cd005600985ef005a006c00280ed0002004400786ff008204f4299801506d607fc3b1803e8083006c01686ff0002004408e87210d6a020a01fc64d01aa225c841402d8022006c000801e803700b400d40358022003ca1a81eb017e3a22019c00f2e2e122c08a402d8022004c00280f5005a1c8c26e84cd2092055c5d18eaf00be19ec048402d8e46004400282e701da000400784cd005a436c08a8c6d28460a82016c0050026004407680f52092055c245802d2606027a016c013001e004408e8563209217442e9800505ba00b4a1e83bf010a07da016c013002241242e285d302ae190401885f3000a03b475791f700c2059c0e8401b800a0044175800126cd002e000801105721f8a002c00f0fe60012003c0010022297a002c011000202c40029351000a0044007832d0002144412d80070ffe5ae49f7876b001610e4827400b800200440554007800a0044007832d00021444004803f09fe144c13182b1287202dc36d8ffd158900160008011016200440078005056e2cf44648124800b0004008801e8003004c0038031000a00b40008011001e17cc01985630016094408e843900fe006c11a4033800e00140188641015a045c35d8011001e0c8c20e810524a604646ea882501ca033c46d926918b5001e00280070026027402f8fc2802700341ea4007805a00440078045006600d4020800701c2033c6e690d10025011600781310083004400785630aa20014199802d006a0384020811d04a250ac403904a808346bc229403583f6003a018c205001d00b60078323005a003c018856305320102018c11b005b003c102802d001a150400780e10662))) (q (ReplayFast.packedGroup 5 0xac010803f0002083c29f801d00265054001800501c21ed401280dc800b000c0198007000a178401140078056003401082d9282a000c01980dd12f6001c44d88d71eda006c39b857d1539009636180b911ae237c8ac88850fa216cc0124013807e031c010818b0001002e0058185002500ae01a80588053004c964800a804f28dc0054025a4ae002a011d71d0025006e319800a803332e400540178112002a008d3810015003e989800a80134c44005400788ba002a002c62d0015000e20880128003004c018800b0002155400280331ec5000601a80010242134c06b80590006003c0164003806a000421c800500b2041c17e80930146012c00340018026002c002800d0002040c1908009087200fc340801f020e024c09f801914620bdc59e88bb0dda236c00187388013002401a800b00261aec02c87d50d02536c45d88db22a5002601a801300161554190816f02fa01640218f7d01c21af43ea868129b6041c45a88bb00a6104c41e915911b63794939817a800b052400682d90012002c0a98159001a0b6407080010a42155436180050dc639347008e8700aa065405a848e800b00d4005800d05b20384361855500b23fd429c853b0072193402080050d2e04aa002c5d30b7e1a54014400180160014010800d05b2038400085550d86004401a801300b21f5408384131fca0e5c5708fb30ed2005a008c03500020084002800d05b2016400880410cce1a5434b812b1745004601081490009000601a8021000a003416c80590c9a10e40ea800103e600240a381110226050407b8025002200e43c8878f1672011c01e804f02c9004601a8059004a00344be4009806a016421c81d500021b8c06b4005806a002c009800501c20cbc0108009001a03bc07480590c9a1f5408385f9000e15540218d5b0f221e3c59c8f57079a04e40a681a91bee00ac0dd8338800f17e4326843905fa024c00080270d3207cc2c386470ece2cec2d580670e6200f2002c03503ae001401080a50619001601a800b0042002400680e90aaa041c00d96ed01de0164326813f000a0044170822b003204e4630832505161e543c794150f22469c92e802b007605a40d58171000e023401780af07c5004605e8791006a0bc402c812b213a14e2002c0350016006cb768059001a155432682ed0492095400287c10f861f1c05e829b2f361cc402380bb02e207340b987630ce600bc16581bb029e0d742054009806a00841b9802305ee2cf402c803f006e34940048011020e014c05e829b21461ac403d827a801300d40108023007e00dc17b805904922cf436f83730c9a041c02284390012075408787630022) (q (ReplayFast.packedGroup 2 0x640b8874900f2002c0128109027100163408021000a00a42294005841e0002001c005007e000c06389630311000e00680030066008400380e100a60b64009823701d6004400b88990d76210418782430545001e0018007002759a400a40078066008411b80eb004e005c13782710d860bf46f64005801a) (ReplayFast.packedGroup 1 0x7e041c0db8003007e00ac0068681000a1e2445a8891003e0084007845300020074a0a8b150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36832 : (runProg 6 (evenMask 217) (s36832,get4 s36832 0) p36832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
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
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h63 h64 h78 h79 h80 h87 h92 h94 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z822 80),Z4746,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1572,(R Z5293 u79 79),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z162,Z3653,Z162,Z162⟩,⟨Z1007,(R (R Z4904 u78 78) u79 79),Z1007,Z1007⟩,⟨Z1807,Z5596,Z1807,Z1807⟩,⟨(R u113 Z2521 113),Z7146,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1154 23),Z5049,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1980,Z5830,Z1980,Z1980⟩,⟨Z2759,(R Z7502 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z483,(R Z4232 u79 79),Z483,Z483⟩,⟨Z1322,(R Z5167 u78 78),Z1322,Z1322⟩,⟨(R Z2101 u120 120),(R (R Z6584 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7675 u55 55),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R Z4769 u79 79),Z894,Z894⟩,⟨(R u63 Z1588 63),Z5357,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2325 109),(R Z6956 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z184,Z3712,Z184,Z184⟩,⟨(R Z1039 u92 92),(R Z4925 u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1862,Z5657,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5077 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1996,Z6122,Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R (R Z7536 u30 30) u55 55) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4444,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1362,(R Z5203 u79 79),Z1362,Z1362⟩,⟨Z2202,(R (R Z6722 u30 30) u94 94),Z2202,Z2202⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z4794,Z934,Z934⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5433,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),Z4958,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨(R u56 Z2640 56),(R Z7401 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z382,(R Z4147 u78 78),Z382,Z382⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5116 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2051,(R Z6364 u92 92),Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R (R (R Z7602 u30 30) u55 55) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4515,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R Z5241 u79 79),Z1414,Z1414⟩,⟨(R u107 Z2229 107),Z6788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3186 128),(R (R Z7769 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z4857,Z991,Z991⟩,⟨Z1755,Z5464,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3832,Z270,Z270⟩,⟨Z1127,Z5006,Z1127,Z1127⟩,⟨Z1955,Z5756,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7447 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z402,(R Z4203 u79 79),Z402,Z402⟩,⟨Z1293,(R Z5141 u78 78),Z1293,Z1293⟩,⟨Z2067,Z6478,Z2067,Z2067⟩,⟨Z2979,(R (R Z7653 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z663 109),Z4584,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5263 u79 79),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z6821,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3322,(R (R Z7792 u30 30) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R (R Z826 u78 78) u79 79) 80),(R Z4753 u78 78),(R u80 (R (R Z826 u78 78) u79 79) 80),(R u80 (R (R Z826 u78 78) u79 79) 80)⟩,⟨(R u63 Z1576 63),(R Z5305 u79 79),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6878 u55 55),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z166,Z3671,Z166,Z166⟩,⟨Z1018,(R Z4909 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1827 107),Z5608,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z7160 u55 55),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3885,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1162 23),(R (R Z5061 u78 78) u79 79),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1984,Z5984,Z1984,Z1984⟩,⟨Z2777,Z7507,Z2777,Z2777⟩⟩,⟨⟨Z499,(R Z4248 u79 79),Z499,Z499⟩,⟨Z1341,(R Z5176 u78 78),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6592 u30 30) u55 55) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z4774 u79 79),Z908,Z908⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5374,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨Z2329,(R (R Z6973 u30 30) u94 94),Z2329,Z2329⟩⟩,⟨⟨Z188,Z3719,Z188,Z188⟩,⟨(R u23 Z1044 23),(R Z4929 u79 79),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1869,Z5665,Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R (R Z7257 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z4096,Z359,Z359⟩,⟨Z1215,(R Z5082 u78 78),Z1215,Z1215⟩,⟨(R (R Z2021 u47 47) u55 55),(R (R Z6198 u30 30) u94 94),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u56 Z2852 56),(R Z7558 u55 55),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4476,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1385,(R Z5211 u79 79),Z1385,Z1385⟩,⟨Z2206,Z6736,Z2206,Z2206⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7738 u30 30) u55 55) u92 92) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z4808,Z960,Z960⟩,⟨(R u128 Z1660 128),Z5438,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2363 109),Z7010,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z4979,Z1099,Z1099⟩,⟨(R u45 Z1904 45),Z5711,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2663 124),(R Z7408 u55 55),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4164 u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1255,(R Z5120 u78 78),Z1255,Z1255⟩,⟨(R u56 Z2055 56),(R (R Z6416 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2946,(R Z7624 u55 55),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z596 80),Z4532,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1419,(R Z5248 u79 79),Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z6794,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3209 u94 94),(R (R Z7774 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,Z4862,Z995,Z995⟩,⟨Z1771,Z5468,Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z7110,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1134,Z5013,Z1134,Z1134⟩,⟨Z1964,Z5763,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4207 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,(R Z5148 u78 78),Z1302,Z1302⟩,⟨Z2077,(R (R Z6498 u30 30) u94 94),Z2077,Z2077⟩,⟨(R u124 Z2985 124),(R (R (R Z7657 u30 30) u55 55) u94 94),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4652,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1503,(R Z5270 u79 79),Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6826 u55 55),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,(R Z7805 u55 55),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),Z5317,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2316 109),Z6895,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z175,Z3680,Z175,Z175⟩,⟨Z1025,(R Z4913 u78 78),Z1025,Z1025⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7198,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z330,(R Z3984 u79 79),Z330,Z330⟩,⟨Z1201,(R (R Z5065 u78 78) u79 79),Z1201,Z1201⟩,⟨Z1988,Z6008,Z1988,Z1988⟩,⟨(R Z2781 u120 120),(R (R (R Z7522 u30 30) u92 92) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4318,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5193 u79 79),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2175,Z6630,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7700 u30 30) u94 94),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z4778 u79 79),Z923,Z923⟩,⟨(R (R Z1621 u79 79) u127 127),Z5380,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u45 Z2333 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z192,Z3738,Z192,Z192⟩,⟨Z1067,(R Z4935 u79 79),Z1067,Z1067⟩,⟨Z1877,Z5674,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,(R (R Z4123 u78 78) u79 79),Z366,Z366⟩,⟨(R u56 Z1220 56),(R Z5090 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2035,(R Z6312 u92 92),Z2035,Z2035⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z7575 u55 55),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4491,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,(R Z5215 u79 79),Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3153 u127 127),(R Z7750 u92 92),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z4833,Z982,Z982⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5449,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7024 u55 55),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z258,Z3810,Z258,Z258⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨(R u109 Z1925 109),Z5730,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,Z7426,Z2670,Z2670⟩⟩,⟨⟨Z392,(R Z4170 u78 78),Z392,Z392⟩,⟨Z1278,(R Z5127 u78 78),Z1278,Z1278⟩,⟨(R u56 Z2059 56),(R (R Z6460 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2964,(R Z7640 u55 55),Z2964,Z2964⟩⟩,⟨⟨(R Z615 u92 92),Z4560,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1427,(R Z5252 u79 79),Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z6801,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R Z7782 u30 30) u94 94),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z999,Z4876,Z999,Z999⟩,⟨Z1777,Z5486,Z1777,Z1777⟩,⟨(R u113 Z2512 113),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R Z1143 u94 94),Z5019,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨(R u56 Z2737 56),(R (R Z7457 u30 30) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,(R Z4212 u79 79),Z459,Z459⟩,⟨Z1307,(R Z5152 u78 78),Z1307,Z1307⟩,⟨Z2084,(R Z6552 u92 92),Z2084,Z2084⟩,⟨Z2989,Z7662,Z2989,Z2989⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4702,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1507,(R Z5277 u79 79),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6845 u55 55) u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3355,(R Z7824 u55 55),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5350,Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6939,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z179,Z3688,Z179,Z179⟩,⟨Z1034,(R Z4919 u78 78),Z1034,Z1034⟩,⟨Z1853,Z5636,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7228 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4032,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),(R (R Z5071 u78 78) u79 79),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1992,Z6054,Z1992,Z1992⟩,⟨Z2785,(R (R Z7531 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z511 u78 78),Z4362,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5199 u79 79),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2180,(R Z6678 u55 55),Z2180,Z2180⟩,⟨Z3105,(R Z7709 u55 55),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4787,Z930,Z930⟩,⟨Z1625,Z5406,Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R Z6997 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1089 u87 87),Z4950,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,Z5687,Z1884,Z1884⟩,⟨Z2626,(R Z7280 u55 55),Z2626,Z2626⟩⟩,⟨⟨(R Z378 u16 16),(R Z4142 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1241,(R Z5096 u78 78),Z1241,Z1241⟩,⟨Z2046,Z6332,Z2046,Z2046⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7598 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z579,Z4507,Z579,Z579⟩,⟨(R Z1408 u92 92),(R Z5235 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6781,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7757 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z4844,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5456,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7073 u30 30) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z264,Z3827,Z264,Z264⟩,⟨(R Z1117 u30 30),Z4997,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7431 u55 55),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4184 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1286,(R Z5133 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2063 56),Z6468,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 Z2973 124),(R Z7647 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z627 45),Z4568,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1436 u60 60),(R Z5259 u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2242,Z6810,Z2242,Z2242⟩,⟨(R u128 Z3306 128),(R (R Z7787 u30 30) u94 94),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,⟨Z1003,Z4887,Z1003,Z1003⟩,⟨Z1781,Z5501,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1149 23),Z5034,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1973,Z5809,Z1973,Z1973⟩,⟨(R u56 Z2748 56),Z7474,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z475,(R Z4216 u79 79),Z475,Z475⟩,⟨Z1315,(R Z5160 u78 78),Z1315,Z1315⟩,⟨Z2093,(R (R Z6576 u30 30) u94 94),Z2093,Z2093⟩,⟨Z2997,Z7668,Z2997,Z2997⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4735,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),(R Z5286 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6851 u30 30) u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3373,(R Z7843 u55 55),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z823 80),Z4749,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1573,(R Z5296 u79 79),Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R Z6871 u55 55),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z163,Z3654,Z163,Z163⟩,⟨Z1008,(R Z4905 u78 78),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z5598,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z7149 u55 55),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u23 Z1156 23),(R (R Z5057 u78 78) u79 79),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1981,Z5838,Z1981,Z1981⟩,⟨Z2768,(R (R Z7503 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z488,(R Z4234 u79 79),Z488,Z488⟩,⟨Z1323,(R Z5170 u78 78),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6586 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7678,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R Z4771 u79 79),Z904,Z904⟩,⟨(R u23 Z1589 23),Z5358,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2326 109),(R Z6961 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3713,Z185,Z185⟩,⟨(R Z1040 u92 92),(R Z4926 u79 79),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7249 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z4080,Z354,Z354⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5078 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z6134 u30 30) u94 94),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7540,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4470,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,(R Z5206 u79 79),Z1365,Z1365⟩,⟨Z2203,Z6723,Z2203,Z2203⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4797,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5434,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z1889,Z5708,Z1889,Z1889⟩,⟨(R u56 Z2647 56),(R (R Z7402 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z383,(R Z4148 u78 78),Z383,Z383⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5117 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R (R Z6366 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2934 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4516,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1415,(R Z5242 u79 79),Z1415,Z1415⟩,⟨(R u107 Z2230 107),Z6789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3195 128),(R (R Z7770 u30 30) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z4859,Z992,Z992⟩,⟨Z1768,Z5465,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z7101,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z271,Z3835,Z271,Z271⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨Z1956,Z5759,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7448 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4204 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R Z5142 u78 78),Z1296,Z1296⟩,⟨(R u56 Z2068 56),(R Z6482 u55 55),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2982,(R (R Z7654 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z664 109),Z4596,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),(R Z5266 u79 79),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2249 43),Z6822,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3323,Z7797,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R (R Z827 u78 78) u79 79) 80),(R Z4755 u78 78),(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u23 Z1577 23),Z5314,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2313 109),Z6889,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z167,Z3672,Z167,Z167⟩,⟨Z1019,(R Z4910 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1828 107),Z5609,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z7164 u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3886,Z318,Z318⟩,⟨(R u23 Z1165 23),(R (R Z5062 u78 78) u79 79),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1985,(R Z5992 u92 92),Z1985,Z1985⟩,⟨Z2778,Z7508,Z2778,Z2778⟩⟩,⟨⟨Z500,Z4254,Z500,Z500⟩,⟨Z1342,(R Z5178 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6594 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7697 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R Z4775 u79 79),Z920,Z920⟩,⟨Z1599,Z5375,Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨Z1050,(R Z4930 u79 79),Z1050,Z1050⟩,⟨Z1873,Z5666,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R (R Z7258 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,⟨(R u56 Z1216 56),(R Z5083 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2022 u47 47) u55 55),Z6296,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u56 Z2853 56),(R Z7561 u55 55),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4484,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1386,(R Z5212 u79 79),Z1386,Z1386⟩,⟨(R u43 Z2210 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3141 109),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z4811,Z970,Z970⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5444,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7016,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z4981,Z1101,Z1101⟩,⟨Z1913,Z5712,Z1913,Z1913⟩,⟨Z2664,(R (R Z7414 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u80 Z388 80),(R Z4166 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1258,(R Z5121 u78 78),Z1258,Z1258⟩,⟨Z2056,(R Z6454 u92 92),Z2056,Z2056⟩,⟨Z2952,(R Z7627 u55 55),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z602 80),Z4546,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1421,(R Z5249 u79 79),Z1421,Z1421⟩,⟨(R u107 Z2235 107),(R Z6796 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R Z7776 u30 30) u94 94),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,Z4863,Z996,Z996⟩,⟨Z1772,Z5471,Z1772,Z1772⟩,⟨(R u113 Z2509 113),Z7112,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1137,Z5014,Z1137,Z1137⟩,⟨Z1965,Z5766,Z1965,Z1965⟩,⟨Z2731,(R (R Z7454 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R Z5149 u78 78),Z1304,Z1304⟩,⟨Z2079,(R (R Z6500 u30 30) u94 94),Z2079,Z2079⟩,⟨(R u124 Z2986 124),(R (R Z7658 u30 30) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4656,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1504,(R Z5271 u79 79),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6830 u30 30) u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3337,(R Z7809 u55 55),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5321,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2317 109),(R Z6898 u55 55),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3682,Z176,Z176⟩,⟨Z1027,(R Z4914 u78 78),Z1027,Z1027⟩,⟨Z1841,Z5615,Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R (R Z7206 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,⟨(R u23 Z1203 23),(R (R Z5066 u78 78) u79 79),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1989,Z6012,Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R Z7525 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4330,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5196 u79 79),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2176,Z6638,Z2176,Z2176⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7701 u30 30) u94 94),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z4779 u79 79),Z924,Z924⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),Z5385,(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨Z1076,Z4937,Z1076,Z1076⟩,⟨Z1878,Z5678,Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R (R (R Z7262 u30 30) u55 55) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z369,(R (R Z4124 u78 78) u79 79),Z369,Z369⟩,⟨(R u56 Z1221 56),(R Z5092 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2041,(R (R Z6314 u30 30) u94 94),Z2041,Z2041⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R Z7579 u30 30) u94 94),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4492,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R Z5216 u79 79),Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R Z6745 u55 55),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3158,(R Z7754 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3581,Z87,Z87⟩,⟨(R Z983 u87 87),Z4836,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5452,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7028 u55 55),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z5736,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2674 124),Z7428,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4171 u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1281,(R Z5128 u78 78),Z1281,Z1281⟩,⟨Z2060,Z6462,Z2060,Z2060⟩,⟨Z2965,(R (R (R Z7643 u30 30) u92 92) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4562,Z618,Z618⟩,⟨Z1430,(R Z5253 u79 79),Z1430,Z1430⟩,⟨(R u107 Z2239 107),(R Z6803 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),(R (R Z7783 u30 30) u94 94),(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩⟩,⟨⟨⟨Z149,Z3620,Z149,Z149⟩,⟨Z1000,Z4878,Z1000,Z1000⟩,⟨Z1778,Z5492,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R (R Z7137 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R Z1145 u94 94),Z5022,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,⟨(R u56 Z2745 56),(R (R (R Z7458 u30 30) u55 55) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z466,(R Z4213 u79 79),Z466,Z466⟩,⟨Z1309,(R Z5155 u78 78),Z1309,Z1309⟩,⟨Z2086,(R (R Z6569 u30 30) u94 94),Z2086,Z2086⟩,⟨Z2990,Z7663,Z2990,Z2990⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4704,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1509,(R Z5279 u79 79),Z1509,Z1509⟩,⟨(R u107 Z2275 107),(R (R Z6848 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 Z1585 63),Z5352,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2322 109),Z6942,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3707,Z180,Z180⟩,⟨(R Z1036 u92 92),(R Z4921 u79 79),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1856,Z5641,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R Z7229 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4044,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u23 Z1207 23),(R Z5073 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1993,(R (R Z6066 u30 30) u94 94),Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R (R Z7533 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5200 u79 79),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2195,(R Z6690 u55 55),Z2195,Z2195⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7724 u55 55),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4789,Z931,Z931⟩,⟨(R (R Z1646 u16 16) u30 30),Z5410,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2338 45),(R (R Z7001 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),Z4955,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,Z5688,Z1885,Z1885⟩,⟨Z2628,(R Z7284 u55 55),Z2628,Z2628⟩⟩,⟨⟨(R Z379 u16 16),(R Z4144 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1244,(R Z5097 u78 78),Z1244,Z1244⟩,⟨Z2047,Z6334,Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R (R Z7599 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4508,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1409 u92 92),(R Z5236 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6783 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7759 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3587,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),Z4847,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5458,Z1731,Z1731⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7076,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z267,Z3829,Z267,Z267⟩,⟨Z1122,Z5000,Z1122,Z1122⟩,⟨Z1947,Z5753,Z1947,Z1947⟩,⟨(R u113 Z2712 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4194 u79 79),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1287,(R Z5136 u78 78),Z1287,Z1287⟩,⟨Z2064,Z6470,Z2064,Z2064⟩,⟨(R u124 Z2975 124),(R Z7648 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4570,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1437 u60 60),(R Z5260 u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2243 43),(R Z6815 u55 55),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R Z7788 u30 30) u55 55) u94 94),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3641,Z159,Z159⟩,⟨Z1004,Z4889,Z1004,Z1004⟩,⟨Z1782,Z5588,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R u23 Z1150 23),Z5037,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨(R u56 Z2749 56),Z7475,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z477,(R Z4220 u79 79),Z477,Z477⟩,⟨Z1316,(R Z5163 u78 78),Z1316,Z1316⟩,⟨(R Z2096 u120 120),(R (R Z6578 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2999,(R Z7670 u55 55),Z2999,Z2999⟩⟩,⟨⟨(R Z750 u47 47),Z4740,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1515 u94 94),(R Z5287 u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R (R Z824 u78 78) u79 79) 80),(R (R Z4751 u78 78) u79 79),(R u80 (R (R Z824 u78 78) u79 79) 80),(R u80 (R (R Z824 u78 78) u79 79) 80)⟩,⟨(R u23 Z1574 23),(R Z5298 u79 79),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),Z6874,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z164,Z3658,Z164,Z164⟩,⟨Z1009,(R Z4906 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z5603,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z7152,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3883,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1159 23),(R (R Z5058 u78 78) u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,⟨Z2769,Z7504,Z2769,Z2769⟩⟩,⟨⟨Z489,(R Z4236 u79 79),Z489,Z489⟩,⟨Z1327,(R Z5172 u78 78),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6588 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7679 u55 55),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,(R Z4772 u79 79),Z906,Z906⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5361,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2327 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z186,Z3715,Z186,Z186⟩,⟨(R Z1041 u92 92),(R Z4927 u79 79),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7253 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z4082,Z356,Z356⟩,⟨Z1213,(R Z5079 u78 78),Z1213,Z1213⟩,⟨(R Z2018 u47 47),Z6138,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7543 u55 55),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z525 43),Z4472,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1371,(R Z5209 u79 79),Z1371,Z1371⟩,⟨Z2204,Z6724,Z2204,Z2204⟩,⟨(R u45 Z3125 45),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z941 23),Z4801,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5435,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7006 u30 30) u55 55) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z4961,Z1096,Z1096⟩,⟨Z1890,Z5709,Z1890,Z1890⟩,⟨(R Z2652 u60 60),Z7405,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4150 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1253 u120 120),(R Z5118 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨(R u113 Z2937 113),Z7606,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z592 80),Z4520,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1416,(R Z5245 u79 79),Z1416,Z1416⟩,⟨(R u107 Z2232 107),(R Z6790 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3196 128),(R (R Z7772 u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z4860,Z993,Z993⟩,⟨Z1769,Z5466,Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z7104 u55 55),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3843,Z272,Z272⟩,⟨Z1131,Z5010,Z1131,Z1131⟩,⟨Z1959,Z5761,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R Z7449 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4205 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,(R Z5143 u78 78),Z1299,Z1299⟩,⟨(R u56 Z2069 56),(R Z6484 u55 55),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2983 124),(R (R Z7655 u30 30) u94 94),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4616,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R Z1490 u30 30),(R Z5268 u79 79),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2251 43),Z6823,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,Z7803,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R Z4756 u78 78),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1578,Z5315,Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z173,Z3675,Z173,Z173⟩,⟨Z1021,(R Z4911 u78 78),Z1021,Z1021⟩,⟨(R u107 Z1830 107),Z5610,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R Z7167 u55 55),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3976,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u23 Z1172 23) u55 55),(R (R Z5063 u78 78) u79 79),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1986,(R (R Z5994 u30 30) u94 94),Z1986,Z1986⟩,⟨Z2779,(R Z7509 u55 55),Z2779,Z2779⟩⟩,⟨⟨Z501,Z4274,Z501,Z501⟩,⟨Z1343,(R Z5181 u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6596 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7698 u30 30) u94 94),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z921,(R Z4776 u79 79),Z921,Z921⟩,⟨(R (R Z1619 u79 79) u87 87),Z5376,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 Z2331 45),Z6978,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3733,Z190,Z190⟩,⟨(R u23 Z1056 23),(R Z4931 u79 79),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1875,Z5667,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z363,(R (R Z4121 u78 78) u79 79),Z363,Z363⟩,⟨(R u56 Z1217 56),(R Z5086 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2028,Z6302,Z2028,Z2028⟩,⟨(R u56 Z2856 56),(R (R Z7569 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4488,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,(R Z5213 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2212 43),Z6740,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),(R (R Z7745 u55 55) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,Z4827,Z971,Z971⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5446,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7022,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1102,Z4983,Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z5715,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),(R Z7424 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4168 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1275,(R Z5122 u78 78),Z1275,Z1275⟩,⟨(R u56 Z2057 56),(R Z6456 u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2953,(R (R Z7634 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z604 80),Z4554,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1424,(R Z5250 u79 79),Z1424,Z1424⟩,⟨(R u107 Z2236 107),(R (R Z6797 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7777 u30 30) u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z4866,Z997,Z997⟩,⟨Z1774,Z5479,Z1774,Z1774⟩,⟨(R u113 Z2510 113),Z7114,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨Z1140,Z5015,Z1140,Z1140⟩,⟨Z1966,Z5769,Z1966,Z1966⟩,⟨Z2734,(R (R Z7455 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),(R Z4209 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,(R Z5150 u78 78),Z1305,Z1305⟩,⟨Z2080,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2080,Z2080⟩,⟨(R u124 Z2987 124),Z7660,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4668,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1505,(R Z5272 u79 79),Z1505,Z1505⟩,⟨(R u107 Z2272 107),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 Z1582 63),Z5322,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2319 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z177,Z3684,Z177,Z177⟩,⟨Z1028,(R Z4915 u78 78),Z1028,Z1028⟩,⟨Z1849,Z5623,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7217 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4010,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u23 Z1204 23),(R (R Z5067 u78 78) u79 79),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1990,Z6030,Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R Z7526 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4332,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5197 u79 79),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2177,Z6656,Z2177,Z2177⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R (R Z7702 u30 30) u55 55) u94 94),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z4782 u79 79),Z926,Z926⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5392,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2335 45),(R Z6994 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,Z4942,Z1077,Z1077⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,(R Z4126 u78 78),Z372,Z372⟩,⟨Z1238,(R Z5093 u78 78),Z1238,Z1238⟩,⟨Z2043,(R (R Z6316 u30 30) u94 94),Z2043,Z2043⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R (R Z7588 u30 30) u92 92) u94 94),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4496,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1404,(R Z5217 u79 79),Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R Z6755 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3179 u64 64),(R Z7755 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),Z4839,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5454,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7031 u55 55),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1111,Z4992,Z1111,Z1111⟩,⟨(R u109 Z1931 109),Z5738,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),Z7429,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4172 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1283,(R Z5130 u78 78),Z1283,Z1283⟩,⟨(R u56 Z2061 56),Z6464,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2968 u60 60),(R Z7644 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4564,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1434,(R Z5256 u79 79),Z1434,Z1434⟩,⟨(R u107 Z2240 107),Z6806,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R Z7784 u30 30) u55 55) u94 94),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z150,Z3633,Z150,Z150⟩,⟨Z1001,Z4881,Z1001,Z1001⟩,⟨Z1779,Z5494,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R Z1146 u94 94),Z5024,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,Z5781,Z1970,Z1970⟩,⟨(R u56 Z2746 56),(R (R Z7459 u30 30) u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z471,(R Z4214 u79 79),Z471,Z471⟩,⟨Z1310,(R Z5157 u78 78),Z1310,Z1310⟩,⟨Z2088,(R (R Z6570 u30 30) u94 94),Z2088,Z2088⟩,⟨Z2991,(R Z7664 u55 55),Z2991,Z2991⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4733 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1510,(R Z5280 u79 79),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6849 u30 30) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3359,(R Z7834 u55 55),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1586 23),Z5353,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2323 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z181,Z3708,Z181,Z181⟩,⟨(R Z1037 u92 92),(R Z4922 u79 79),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7235 u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4050 u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5075 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1994,(R (R Z6068 u30 30) u94 94),Z1994,Z1994⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R Z7534 u30 30) u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),Z4426,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1360,(R Z5201 u79 79),Z1360,Z1360⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,⟨(R u45 Z3115 45),(R Z7727 u55 55),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4791,Z932,Z932⟩,⟨(R (R Z1647 u30 30) u64 64),Z5431,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),Z4956,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,Z5691,Z1886,Z1886⟩,⟨(R u56 Z2634 56),(R Z7287 u55 55),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z380,(R Z4145 u78 78),Z380,Z380⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5100 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2048,Z6354,Z2048,Z2048⟩,⟨Z2916,(R (R Z7600 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z587 u16 16),Z4513,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5237 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7760 u55 55) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4849,Z989,Z989⟩,⟨Z1742,Z5459,Z1742,Z1742⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7079 u55 55),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨Z1124,Z5002,Z1124,Z1124⟩,⟨Z1949,Z5754,Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,(R Z4196 u79 79),Z398,Z398⟩,⟨Z1290,(R Z5138 u78 78),Z1290,Z1290⟩,⟨(R u56 Z2065 56),Z6474,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2976 124),(R (R Z7649 u55 55) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4572,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1438 u60 60),(R Z5261 u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u43 Z2244 43),(R Z6819 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7789 u30 30) u94 94),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3642,Z160,Z160⟩,⟨Z1005,Z4892,Z1005,Z1005⟩,⟨Z1784,Z5592,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R (R (R Z7142 u30 30) u55 55) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1151 23),Z5042,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1976,Z5823,Z1976,Z1976⟩,⟨(R u56 Z2750 56),(R Z7480 u55 55),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z478,(R Z4224 u79 79),Z478,Z478⟩,⟨Z1317,(R Z5165 u78 78),Z1317,Z1317⟩,⟨(R Z2099 u120 120),(R (R Z6580 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7673,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u80 Z820 80),Z4741,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1516 u94 94),(R Z5290 u79 79),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),(R (R (R Z6853 u30 30) u55 55) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R (R Z825 u78 78) u79 79) 80),(R Z4752 u78 78),(R u80 (R (R Z825 u78 78) u79 79) 80),(R u80 (R (R Z825 u78 78) u79 79) 80)⟩,⟨Z1575,(R Z5301 u79 79),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6875 u55 55),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z165,Z3665,Z165,Z165⟩,⟨Z1016,(R Z4908 u78 78),Z1016,Z1016⟩,⟨(R u107 Z1819 107),Z5606,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R u23 Z1160 23),(R (R Z5060 u78 78) u79 79),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1983,Z5972,Z1983,Z1983⟩,⟨Z2770,Z7506,Z2770,Z2770⟩⟩,⟨⟨Z495,(R Z4246 u79 79),Z495,Z495⟩,⟨(R Z1332 u30 30),(R Z5173 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6590 u30 30) u55 55) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7682 u55 55),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R Z4773 u79 79),Z907,Z907⟩,⟨(R u63 Z1591 63),Z5373,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2328 109),(R Z6968 u55 55),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z1042,(R Z4928 u79 79),Z1042,Z1042⟩,⟨Z1867,Z5664,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z7254 u55 55) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z4084,Z357,Z357⟩,⟨(R u56 Z1214 56),(R Z5080 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z6160 u55 55),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7552,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z530 43),Z4474,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1383,(R Z5210 u79 79),Z1383,Z1383⟩,⟨Z2205,(R Z6728 u55 55),Z2205,Z2205⟩,⟨(R u109 Z3137 109),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z954 23),Z4803,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u80 Z1659 80),Z5437,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2361 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z4964,Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z5710,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z7406,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z385,(R Z4152 u78 78),Z385,Z385⟩,⟨Z1254,(R Z5119 u78 78),Z1254,Z1254⟩,⟨Z2054,(R (R Z6414 u30 30) u94 94),Z2054,Z2054⟩,⟨Z2942,(R Z7609 u55 55),Z2942,Z2942⟩⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨Z1418,(R Z5247 u79 79),Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6793,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3198 128),(R (R (R Z7773 u30 30) u55 55) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,Z4861,Z994,Z994⟩,⟨Z1770,Z5467,Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z273,Z3845,Z273,Z273⟩,⟨Z1133,Z5012,Z1133,Z1133⟩,⟨Z1962,Z5762,Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z7450 u55 55) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4206 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,(R Z5146 u78 78),Z1301,Z1301⟩,⟨Z2076,Z6486,Z2076,Z2076⟩,⟨(R u124 Z2984 124),(R (R Z7656 u30 30) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4644,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),(R Z5269 u79 79),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2269 107),Z6824,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,Z7804,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1579 63),Z5316,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2315 109),Z6893,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z174,Z3677,Z174,Z174⟩,⟨Z1022,(R Z4912 u78 78),Z1022,Z1022⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z322,(R Z3978 u78 78),Z322,Z322⟩,⟨(R (R u23 Z1173 23) u55 55),(R (R Z5064 u78 78) u79 79),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1987,(R (R Z5996 u30 30) u94 94),Z1987,Z1987⟩,⟨Z2780,(R (R Z7513 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z505,Z4288,Z505,Z505⟩,⟨Z1353,(R Z5185 u78 78),Z1353,Z1353⟩,⟨Z2155,Z6606,Z2155,Z2155⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7699 u30 30) u94 94),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z4777 u79 79),Z922,Z922⟩,⟨(R (R Z1620 u87 87) u127 127),Z5377,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R Z6979 u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z191,Z3735,Z191,Z191⟩,⟨(R u23 Z1057 23),(R Z4932 u79 79),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1876,Z5670,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,(R (R Z4122 u78 78) u79 79),Z365,Z365⟩,⟨(R u56 Z1219 56),(R Z5089 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2032,Z6304,Z2032,Z2032⟩,⟨(R u56 Z2859 56),Z7572,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4489,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,(R Z5214 u79 79),Z1398,Z1398⟩,⟨(R u43 Z2213 43),Z6741,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),(R Z7748 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,Z4828,Z972,Z972⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5448,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z7023,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z5723,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2669 124),(R (R Z7425 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z391,(R Z4169 u78 78),Z391,Z391⟩,⟨Z1276,(R Z5125 u78 78),Z1276,Z1276⟩,⟨Z2058,(R (R Z6458 u30 30) u94 94),Z2058,Z2058⟩,⟨Z2963,Z7639,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z609 80),Z4556,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1425,(R Z5251 u79 79),Z1425,Z1425⟩,⟨(R u107 Z2237 107),Z6798,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R Z7778 u30 30) u94 94),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨Z998,Z4874,Z998,Z998⟩,⟨Z1775,Z5483,Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z7115 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R Z1142 u94 94),Z5016,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1967,Z5772,Z1967,Z1967⟩,⟨(R u56 Z2736 56),(R (R Z7456 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z455,(R Z4210 u79 79),Z455,Z455⟩,⟨Z1306,(R Z5151 u78 78),Z1306,Z1306⟩,⟨Z2082,(R Z6548 u92 92),Z2082,Z2082⟩,⟨(R u124 Z2988 124),Z7661,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4676,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1506,(R Z5275 u79 79),Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z6843 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3352,(R Z7820 u55 55),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1583 23),Z5325,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2320 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z178,Z3686,Z178,Z178⟩,⟨Z1031,(R Z4916 u78 78),Z1031,Z1031⟩,⟨Z1850,Z5632,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u79 79),Z4012,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5068 u78 78) u79 79),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1991,Z6046,Z1991,Z1991⟩,⟨(R Z2784 u120 120),(R (R Z7528 u55 55) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4350,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5198 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,Z6658,Z2178,Z2178⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7703 u30 30) u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,Z4784,Z927,Z927⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5395,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2336 45),(R Z6995 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1088,Z4943,Z1088,Z1088⟩,⟨Z1880,Z5685,Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z7279,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4138 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1239,(R Z5094 u78 78),Z1239,Z1239⟩,⟨Z2044,Z6328,Z2044,Z2044⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R Z7597 u30 30) u94 94),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z565,Z4505,Z565,Z565⟩,⟨(R Z1407 u92 92),(R Z5220 u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),Z6779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7756 u55 55) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z4843,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5455,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7044 u30 30) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z263,Z3826,Z263,Z263⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨(R u109 Z1936 109),Z5741,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),Z7430,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z395,(R Z4182 u78 78),Z395,Z395⟩,⟨Z1284,(R Z5132 u78 78),Z1284,Z1284⟩,⟨Z2062,Z6466,Z2062,Z2062⟩,⟨(R Z2970 u60 60),(R Z7646 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 Z625 45),Z4566,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1435 u60 60),(R Z5258 u79 79),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2241 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7785 u30 30) u94 94),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z156,Z3635,Z156,Z156⟩,⟨Z1002,Z4884,Z1002,Z1002⟩,⟨Z1780,Z5497,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u94 94),Z5027,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1972,Z5796,Z1972,Z1972⟩,⟨(R u56 Z2747 56),Z7462,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z472,(R Z4215 u79 79),Z472,Z472⟩,⟨Z1311,(R Z5158 u78 78),Z1311,Z1311⟩,⟨Z2090,(R (R Z6574 u30 30) u94 94),Z2090,Z2090⟩,⟨Z2992,Z7667,Z2992,Z2992⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4734 u79 79),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1513 u94 94),(R Z5283 u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,(R Z7837 u55 55),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z4768 u79 79),Z883,Z883⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5355,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2324 109),Z6955,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z1038,(R Z4924 u79 79),Z1038,Z1038⟩,⟨Z1859,Z5653,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4056 u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u23 Z1209 23),(R Z5076 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1995,Z6086,Z1995,Z1995⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7535 u30 30) u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4430,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1361,(R Z5202 u79 79),Z1361,Z1361⟩,⟨Z2201,Z6719,Z2201,Z2201⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z4793,Z933,Z933⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5432,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,Z4957,Z1093,Z1093⟩,⟨Z1887,Z5696,Z1887,Z1887⟩,⟨(R u56 Z2635 56),Z7399,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4146 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5115 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2049,Z6356,Z2049,Z2049⟩,⟨(R u113 Z2924 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4514,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1411 u92 92),(R Z5239 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6786,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3185 128),(R (R Z7763 u55 55) u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z4854,Z990,Z990⟩,⟨Z1754,Z5462,Z1754,Z1754⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7086 u30 30) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z269,Z3831,Z269,Z269⟩,⟨Z1125,Z5004,Z1125,Z1125⟩,⟨Z1950,Z5755,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R Z7445 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4201 u79 79),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1292,(R Z5140 u78 78),Z1292,Z1292⟩,⟨(R u56 Z2066 56),Z6476,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2978,(R (R Z7652 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z634 45),Z4582,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,(R Z5262 u79 79),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R (R Z6820 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,(R (R (R Z7791 u30 30) u55 55) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨Z1006,Z4896,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z5593,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1153 23),Z5045,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1979,Z5826,Z1979,Z1979⟩,⟨Z2754,(R (R Z7492 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z480,(R Z4228 u79 79),Z480,Z480⟩,⟨Z1321,(R Z5166 u78 78),Z1321,Z1321⟩,⟨(R Z2100 u120 120),(R (R Z6582 u30 30) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7674,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u80 Z821 80),Z4743,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1517 u94 94),(R Z5292 u79 79),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36832 ok36832)
