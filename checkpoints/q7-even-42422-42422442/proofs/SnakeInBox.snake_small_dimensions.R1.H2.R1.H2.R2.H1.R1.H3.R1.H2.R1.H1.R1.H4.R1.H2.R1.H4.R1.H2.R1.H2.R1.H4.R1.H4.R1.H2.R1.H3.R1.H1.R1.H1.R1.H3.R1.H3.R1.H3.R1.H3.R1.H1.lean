import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 1062952877964492848) (lf 57349)) (node (lf 57728185999399) (lf 109955994845200) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 9150539916047970631720) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 90169349013516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110511187370119) (lf 3178869) (lf 134156391448686) (lf 110511187370119)) (node (lf 7449600043) (lf 1144052852273938448) (lf 7449600043) (lf 7449600043)) (node (lf 1745107) (lf 8855392024062220468288) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 1098981672701820942) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10035389090457605750796) (lf 1116999920173121560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 9371873814539030609944) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 116011094540324) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 103365502828586) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579283) (lf 16912769148) (lf 10671579283) (lf 10671579283)) (node (lf 7121298999747529801888) (lf 1144030862041055260) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 846773497975144484) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3539273) (lf 129754184122416) (lf 1597587)) (node (lf 101716705222823) (lf 900812289282998288) (lf 101716705222823) (lf 101716705222823)) (node (lf 130305886871749) (lf 136352864600136) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 96766418878476) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 7379409281792660979736) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 9298077857433082495048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 792721505279934484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 131952334995484) (lf 14295408787) (lf 14295408787)) (node (lf 136901614182553) (lf 1134993975837704220) (lf 136901614182553) (lf 136901614182553)) (node (lf 2056347) (lf 122608164405296) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 1044932980823097394) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777367054) (lf 1116998271643877440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 113260301500446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 12617809956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13154877508) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 900825483422728208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465358) (lf 136353669906516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 9395896332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112159649513604) (lf 10938974224) (lf 112159649513604) (lf 112159649513604)) (node (lf 131954281685160) (lf 105563317338136) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023635) (lf 8855446078252865290324) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 855787293226024980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 927831144039825438) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065187482) (lf 16107044892) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 14832804045) (lf 1062965523690389572) (lf 14832804045) (lf 14832804045)) (node (lf 17114833147) (lf 12751994942) (lf 17114833147) (lf 17114833147))) (node (node (lf 123156108132504) (lf 1117004870861127756) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503794375) (lf 9150485867354883948574) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 6493893502061884063756) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8560118003799113007142) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 12751339582) (lf 11208417415)) (node (lf 7315267597) (lf 1080976068271767568) (lf 7315267597) (lf 7315267597)) (node (lf 44535523123217) (lf 8855337980866691924032) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523751535) (lf 10738581518) (lf 8523751535) (lf 8523751535))) (node (node (lf 113259295359110) (lf 734173610880778264) (lf 113259295359110) (lf 113259295359110)) (node (lf 16443138197) (lf 9298023787849274884120) (lf 16443138197) (lf 16443138197)) (node (lf 8120901657) (lf 116009215311886) (lf 8120901657) (lf 8120901657)) (node (lf 16712114419) (lf 1062939682751217700) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715094446217) (lf 13423370312) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 1144024264971190300) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 78074452492296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245805) (lf 15839002732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026913085091496068) (lf 1144052856904466556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485861384) (lf 136350717116456) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 792721504743063564) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 882808892466692138) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 104465416306736) (lf 1138821)) (node (lf 57727649128485) (lf 131948911755280) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 91268860657676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 756688309476966532) (lf 3342709) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449403407) (lf 864774695634042904) (lf 7449403407) (lf 7449403407)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 107761669537806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 286748) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 9298275989428408090648) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810643) (lf 1044951123033391140) (lf 1810643) (lf 1810643)) (node (lf 13798732086666477846630) (lf 1062942981286101034) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 869298094524989600) (lf 1117024657037197340) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925315) (lf 846770197561163784) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 103366441697336) (lf 1409359877)) (node (lf 128104447402121) (lf 1116985074618007568) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 101164465455116) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 4362477585) (lf 8264852997332330070040) (lf 4362477585) (lf 4362477585)) (node (lf 729111) (lf 9372081006510169096264) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 87970862989332) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 138551552344092) (lf 14295408773) (lf 14295408773)) (node (lf 16845889725) (lf 900812289282998300) (lf 16845889725) (lf 16845889725)) (node (lf 6510321741) (lf 1062965522482430002) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 882806692772347960) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282391) (lf 1144019869408149568) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377247941) (lf 136350046027806) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 855758701360300040) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 130852890460196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 134153036005456) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 1080969471201902608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405532684431) (lf 136354475212896) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 130851279847436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13691363460) (lf 1335312) (lf 13691363460) (lf 13691363460)) (node (lf 1378164161560985618) (lf 116558433779736) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1630359) (lf 950340894362599432) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 1062930883168305172) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581245) (lf 900825483422728220) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 5239505895649074839560) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 1071964474192019524) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 9298086841542593069086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 8707502790911056789516) (lf 16577847527) (lf 16577847527)) (node (lf 3391773) (lf 12617826342) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 13153992772) (lf 13745036271623)) (node (lf 3288686631) (lf 1008919572671741968) (lf 3288686631) (lf 3288686631)) (node (lf 53331750395977) (lf 7600977398250670227520) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735119) (lf 765690007347609614) (lf 8523735119) (lf 8523735119))) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416491669) (lf 8265042148516679974936) (lf 12416491669) (lf 12416491669)) (node (lf 14564368537) (lf 950363984509779982) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028069) (lf 792724804620124198) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6789122479188201341064) (lf 14227767363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028280) (lf 1080976068271767580) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764448) (lf 747685508200841224) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703804) (lf 6494001601647080685604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035920284480454790) (lf 864774695634010128) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972888033719779464) (lf 7527136365566029725736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205487591464) (lf 87970326118412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391789) (lf 12617859114) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1044931877553176624) (lf 1138823)) (node (lf 31339370061833) (lf 10603446288) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 846770197829599244) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812294652502150) (lf 3408249) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 532529) (lf 954846689523630104) (lf 532529) (lf 532529)) (node (lf 102762974726248130400632852) (lf 9298239982621621616704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 127552879132686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509587) (lf 109962102112284) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526425) (lf 864777994168942620) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 14966620196) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 828759099197292592) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072873654468620) (lf 918839888039215168) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 1144050653250650140) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 7010555456314998652936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 828752496758816804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 12617973816) (lf 2483134469)) (node (lf 101716168319113) (lf 13690830864) (lf 101716168319113) (lf 101716168319113)) (node (lf 990904631520952460) (lf 139651667968076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 1098981672567603212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 8855446073854818779212) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 10738630676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080579607) (lf 10940039198) (lf 2080579607) (lf 2080579607)) (node (lf 12819259547) (lf 1134999473395925020) (lf 12819259547) (lf 12819259547)) (node (lf 8389369941) (lf 116011631607876) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 1098979474886524984) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1062924286098538504) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 7010555472807673069606) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 15570796648) (lf 1006706695)) (node (lf 3288686629) (lf 918844280247222288) (lf 3288686629) (lf 3288686629)) (node (lf 1071978770998018190) (lf 138554572243056) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 738678309348737038) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301739535) (lf 107215269134352) (lf 5301739535) (lf 5301739535)) (node (lf 12416606373) (lf 138548666662936) (lf 12416606373) (lf 12416606373)) (node (lf 5973385289) (lf 116011094310920) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 130851816718356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560988168) (lf 13087604776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 1008911876090232860) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 6493884492663606050824) (lf 1843423) (lf 1843423)) (node (lf 2056427) (lf 129753110380624) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 9298275992726942973982) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 720657313635139596) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 134151559610406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 1062977062656868432) (lf 40134926016521)) (node (lf 3288653839) (lf 1080987063388209168) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395921) (lf 9298077853035035983936) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 792711605111881742) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220117) (lf 9371846792941266337816) (lf 16443220117) (lf 16443220117)) (node (lf 16711885001) (lf 1062965520469164052) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 882796797167697958) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576584) (lf 16107044899) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691421873) (lf 1008919572671741980) (lf 106115691421873) (lf 106115691421873)) (node (lf 942183) (lf 828750301493657608) (lf 942183) (lf 942183)) (node (lf 1139544861982818492) (lf 91270471270436) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 26940786663461) (lf 1080947480969019408) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296242312) (lf 9150449844055423057960) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404841) (lf 1098966279404814348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227955) (lf 846777896827027504) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 8707908134668730171440) (lf 1204363)) (node (lf 97318121824421) (lf 1134993975837704208) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827885064449117683724) (lf 113263120072776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 792710505600253964) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 3288670225) (lf 1143997876691763224) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406084) (lf 9372081002112122585152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 134149948997646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190509573) (lf 113260637044764) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622809) (lf 954849988058529820) (lf 16711622809) (lf 16711622809)) (node (lf 2056403) (lf 14161330214) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1062946279820984368) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696870935) (lf 954870336271843392) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 9297915704756752678942) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8707655911099364409352) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 882808892064038948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 882809993186279486) (lf 4630814725)) (node (lf 128105521225897) (lf 16107044880) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695823) (lf 138552290541646) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 882782498147827724) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946263557) (lf 3506559) (lf 1946263557) (lf 1946263557)) (node (lf 12886352040) (lf 7822176175558769311768) (lf 12886352040) (lf 12886352040)) (node (lf 1777863) (lf 8265096221399022469198) (lf 1777863) (lf 1777863)) (node (lf 132506990739632) (lf 93468420816916) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10268893331) (lf 900809546275553310) (lf 10268893331) (lf 10268893331)) (node (lf 12013887643) (lf 13690830876) (lf 12013887643) (lf 12013887643)) (node (lf 8389369885) (lf 130856045215854) (lf 8389369885) (lf 8389369885)) (node (lf 8389615731) (lf 127555966599272) (lf 8389615731) (lf 8389615731))) (node (node (lf 123705863954585) (lf 927853686511222860) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 9150449838557864919070) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 8781442903887011250214) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 15973449838) (lf 13355786375)) (node (lf 7315218469) (lf 1117002666804314128) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434573) (lf 139654889193596) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930598604) (lf 87970460336142) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113810124955787) (lf 136352529055760) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685041813) (lf 7600923333064909127704) (lf 12685041813) (lf 12685041813)) (node (lf 8120967257) (lf 116011094343692) (lf 8120967257) (lf 8120967257)) (node (lf 13724936101522781798484) (lf 828752502127525924) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715631349911) (lf 12885426211) (lf 101715631349911) (lf 101715631349911)) (node (lf 8523341855) (lf 1144019866924613660) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756252) (lf 1099005863165591656) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 112161460944936) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 81373255860236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 96768432144426) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 15838576720) (lf 79791760605869319544422404)) (node (lf 7449485327) (lf 1117024657037197328) (lf 7449485327) (lf 7449485327)) (node (lf 62127843385361) (lf 8855365002464456196160) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017742) (lf 96766553096206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398541) (lf 954870333587488792) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675520901268) (lf 9150503878454858579992) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 761931) (lf 1826976) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 11141382182) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378259) (lf 16643981347) (lf 1946378259) (lf 1946378259)) (node (lf 106115557171377) (lf 1144027563506122780) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 1098966279136378888) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 846770199440212004) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061863) (lf 86863432089616) (lf 31339370061863) (lf 31339370061863)) (node (lf 5167996939) (lf 9150485872852442087464) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803301) (lf 6567779557548658819084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309881) (lf 855787295105073200) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 1071960077219250224) (lf 155655)) (node (lf 57727112241161) (lf 112155286536208) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 9150593959243499175976) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 6494001588452941152268) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92919001325701) (lf 3195253) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449436175) (lf 711652306021744664) (lf 7449436175) (lf 7449436175)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 12617629710) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750792) (lf 1135014318682636312) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953443865) (lf 8265096191712208519192) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 122608164306980) (lf 614427) (lf 614427)) (node (lf 8121147495) (lf 882798996190953514) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579275) (lf 16913031292) (lf 10671579275) (lf 10671579275)) (node (lf 869299194305118384) (lf 1080987063388209180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 7010555471708161441828) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 130853695766576) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 918826688060915728) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 138551887888456) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (node (lf 4362477609) (lf 7526983234382605828120) (lf 4362477609) (lf 4362477609)) (node (lf 729171) (lf 8855365006862502707272) (lf 729171) (lf 729171)) (node (lf 13577312605488242360368) (lf 828750302298963988) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876933) (lf 131954482479132) (lf 10268876933) (lf 10268876933)) (node (lf 12819341491) (lf 1144001175226662940) (lf 12819341491) (lf 12819341491)) (node (lf 9224371956932425629850) (lf 14161412144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496542763149099064) (lf 1062947379332612146) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 86441664369572064459407374) (lf 1116999922857476160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 116558836432926) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 103363220471816) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 882795692287361060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 127555966140496) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 918839882200645648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929432590) (lf 138552693194836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 8707908114877520871436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112159649513604) (lf 13086457872) (lf 112159649513604) (lf 112159649513604)) (node (lf 131954281685160) (lf 109961363914776) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728663) (lf 9298276029010826690656) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 1062952876085444628) (lf 16846348531) (lf 16846348531))) (node (node (lf 711652314142883974) (lf 954852741804097566) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065121946) (lf 16643981340) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353237) (lf 1062977069569114216) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 107762877595716) (lf 16980599027) (lf 16980599027))) (node (node (lf 1008911880453079192) (lf 1135019269370642508) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 9298059819944828796958) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 846754804666581004) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 101166210285606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 134153170223166) (lf 13356032135)) (node (lf 7315169293) (lf 1117004865827602448) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192783) (lf 9150485886046581620800) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 6493992582353198022670) (lf 7584211023) (lf 7584211023))) (node (node (lf 113260302033034) (lf 878294296514854936) (lf 113260302033034) (lf 113260302033034)) (node (lf 12685090981) (lf 9371810764144247308312) (lf 12685090981) (lf 12685090981)) (node (lf 15101272277) (lf 950349690858405902) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 1098968479770247204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715631349897) (lf 13691805772) (lf 101715631349897) (lf 101715631349897)) (node (lf 139650863194270) (lf 927853678659469340) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457315920) (lf 720657313366704136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 1099009161700474990) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10847144904496058220550) (lf 83564762955792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 138549740404776) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 801728703997820940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 103365502173226) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 882802289357127728) (lf 1204357)) (node (lf 31338833158153) (lf 136347495137296) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710789) (lf 113262583201856) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 6494019602851450667020) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600015) (lf 900803493189877784) (lf 7449600015) (lf 7449600015)) (node (lf 64327135043605) (lf 9298167925027583557696) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1062927584633421838) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 1335324) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937216536) (lf 9372062965723380514840) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1810635) (lf 1062965521542905892) (lf 1810635) (lf 1810635)) (node (lf 16712130803) (lf 1098971778305130538) (lf 16712130803) (lf 16712130803))) (node (node (lf 1279038238836817932) (lf 17047249022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 1135039055815114780) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 765686708812726280) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 96768029491236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1044938479991849016) (lf 2483101701)) (node (lf 101716705222821) (lf 1144006672784883728) (lf 101716705222821) (lf 101716705222821)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 882808890453426188) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 8855148807692109463576) (lf 7583834161) (lf 7583834161)) (node (lf 778263) (lf 8265069198701746569292) (lf 778263) (lf 778263)) (node (lf 132507192074417) (lf 1044923084413141012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 139646432731164) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685041835) (lf 918826688060915740) (lf 12685041835) (lf 12685041835)) (node (lf 8389402717) (lf 116011094704184) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 101165807829048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 138549069316126) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 104462731952136) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 6494019617145101828134) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1540176) (lf 13221666949)) (node (lf 1400875) (lf 1116998268757737488) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 138553498501216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823949) (lf 134149814779916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 548880) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 123155503644696) (lf 1466515) (lf 1466515)) (node (lf 2023575) (lf 116009215262728) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 9932767252) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428896601853558792) (lf 1134996726899245086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980123837) (lf 918839882200645660) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 720652915320127496) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 1098986071956291652) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 8855392005370522796062) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781289767206029213708) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 1062940778772955174) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 129755526299716) (lf 13745036271621)) (node (lf 3288686607) (lf 1080977167783411728) (lf 3288686607) (lf 3288686607)) (node (lf 62127843418185) (lf 8265060184905422045248) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 93468018163726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 864780748853870616) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443187365) (lf 8855337958876459368472) (lf 16443187365) (lf 16443187365)) (node (lf 15101272265) (lf 116009215361044) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 801732003874881574) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969714099905612644488) (lf 14228676692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028272) (lf 1117004865827602460) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958095008) (lf 765699906710355976) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054572732) (lf 6789149506826970382372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035920284480454790) (lf 900803493189845008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044945627757707400) (lf 7600923341861002149928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205353373736) (lf 1044923083876270092) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457325) (lf 107763548586026) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1062946276331094064) (lf 1204359)) (node (lf 57728186064937) (lf 864777994168942608) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 136352327729216) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 8707628891700623392780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812294652502148) (lf 3424633) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 401425) (lf 1080947480969052184) (lf 401425) (lf 401425)) (node (lf 134704738771141) (lf 9372026958916594040896) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 8781713106670514438158) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496389) (lf 109964249595932) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711688377) (lf 900806791724777500) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 950360687585460262) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 103365905481776) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164980977407000588) (lf 918841539252813888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 1144052852273938460) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8560118002699601379364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 107764488110136) (lf 4630618117)) (node (lf 128105521160357) (lf 13825064976) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062962225558880396) (lf 116562057658446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 12617613324) (lf 1941613) (lf 1941613))) (node (node (lf 1946296333) (lf 3408255) (lf 1946296333) (lf 1946296333)) (node (lf 62125695639569) (lf 7084306412609045069848) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038938879508502) (lf 9150593979034708475980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 846766899831537684) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910023) (lf 13087522846) (lf 1677910023) (lf 1677910023)) (node (lf 16845889715) (lf 1144006672784883740) (lf 16845889715) (lf 16845889715)) (node (lf 6241820701) (lf 14161510480) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 12349341752) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8191210140627843072142) (lf 1117002671837872200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 7600923336363444011038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1098953083654373384) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 792724799251415078) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1071986466303623276) (lf 2617319431)) (node (lf 3288686605) (lf 927851479636181008) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092016033906830) (lf 139654083887216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 747685508603494414) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080497675) (lf 109964249595920) (lf 2080497675) (lf 2080497675)) (node (lf 12416606357) (lf 139648178307096) (lf 12416606357) (lf 12416606357)) (node (lf 8120901717) (lf 1044951121154342920) (lf 8120901717) (lf 8120901717)) (node (lf 68727329300565) (lf 747687708834709540) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560971784) (lf 900827139132686376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 1080969471201902620) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 134151156957264) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 9372062969021915398174) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 6789068428839538032652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 846773498377797674) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 1071984262045827152) (lf 40134926082057)) (node (lf 7449485351) (lf 1117015860944044048) (lf 7449485351) (lf 7449485351)) (node (lf 62127843418129) (lf 9371864829330008408128) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 8560081961807954444302) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398543) (lf 918823944382414872) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443023509) (lf 7600977376260437671960) (lf 16443023509) (lf 16443023509)) (node (lf 14564270233) (lf 1071972719723921428) (lf 14564270233) (lf 14564270233)) (node (lf 16712114389) (lf 1044926383753330726) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161560200) (lf 16107462768) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691389105) (lf 1080977167783411740) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 103364831543304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 6494019616045590200356) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 1116976278524854288) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 9298023796645367906344) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 10738565132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309875) (lf 828759093828583472) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 8781695110963702595632) (lf 1335435)) (node (lf 101716168335525) (lf 1144001175226662928) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 8560081960708442816524) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 6198817661073102192664) (lf 7583703081) (lf 7583703081)) (node (lf 8117540287063797563540) (lf 7600977402648716738632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 738678309751390228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981044251920580612) (lf 116559171977244) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288604825) (lf 1008893184392282140) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 122608164356138) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 1098975076840013872) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 105563719991326) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 8781442887394336833544) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 103365099520036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 1098982775300456510) (lf 9463472261)) (node (lf 128104984289417) (lf 16643981328) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028331806735) (lf 139651802185806) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 107761535320076) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167620109) (lf 3539327) (lf 5167620109) (lf 5167620109)) (node (lf 131954281685160) (lf 8264898033328603856920) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023641) (lf 8855446074954330406990) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 846773496901402644) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 16845791403) (lf 13825064988) (lf 16845791403) (lf 16845791403)) (node (lf 15101305045) (lf 134154580099188) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 129754989854828) (lf 8389615723) (lf 8389615723))) (node (node (lf 123708011454623) (lf 954875284275494988) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 9298023791147809767454) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 720654015100207116) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 96768163708966) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 16376103028) (lf 10134610055)) (node (lf 7315218445) (lf 1135017065582231568) (lf 7315218445) (lf 7315218445)) (node (lf 44535523155985) (lf 7527172407557188288576) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399366860) (lf 1062937482520002574) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113810124955783) (lf 138551552344080) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443220147) (lf 7822284261949826400280) (lf 16443220147) (lf 16443220147)) (node (lf 6510288921) (lf 14161117196) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250566740) (lf 103365100175396) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520954912905) (lf 12886237248) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 918844280247222300) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 720654014831771656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065690716) (lf 15570567272) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10773348921001831055364) (lf 1135039060579942512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135164195684672269221896) (lf 116559507521576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 738678309214519308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 8707664936990316838954) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209030) (lf 3457393) (lf 15972810832) (lf 79791760605869320014209030)) (node (lf 4228210727) (lf 1144046255204073488) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192721) (lf 9150512907644345892928) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 882808890587643918) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398537) (lf 1008895936929988632) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476094877844) (lf 8855364980474223640600) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1007709) (lf 950350791846445092) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 792727003643379754) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378251) (lf 16643981379) (lf 1946378251) (lf 1946378251)) (node (lf 106115557171361) (lf 1008922871206674460) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 10738532360) (lf 1876163) (lf 1876163)) (node (lf 14093884494345342271550) (lf 8707628904894762926116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663433) (lf 92361661317136) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214667) (lf 9298059825442386935848) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 6789140486433576091660) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 882808892869345328) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1098981674983522352) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 113254932381712) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 9372080988917983051816) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 6789149493632830849036) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228177935) (lf 756688302966538264) (lf 4228177935) (lf 4228177935)) (node (lf 1990867) (lf 9298113881832055013440) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 855761999895183374) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 1144021517937393688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524816023593) (lf 9150593950447406153752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 950367284521107492) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 93469226434602) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302683) (lf 17046683683) (lf 1302683) (lf 1302683)) (node (lf 869299194305118368) (lf 1135030259721961500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 1148553160883421374) (lf 792723699739787300) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3391821) (lf 134152230699056) (lf 1089541)) (node (lf 128104984289447) (lf 927833887449874448) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871693) (lf 139651399532616) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 846777894411108364) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 7600770210677578252312) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 8855446071655795523656) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 103364831641620) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108257235077) (lf 136352529055772) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819341483) (lf 11274616860) (lf 12819341483) (lf 12819341483)) (node (lf 1810525) (lf 14966718512) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 11946688562) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521357615247) (lf 1135012670153392192) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 123155906297886) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1044938476770623496) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1062939679261327396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 129754989428816) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 927847081589604368) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644899552838074382) (lf 139652204838996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 127552744914956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13691363466) (lf 107213658325008) (lf 13691363466) (lf 13691363466)) (node (lf 168228701880338) (lf 112160387203096) (lf 168228701880338) (lf 168228701880338)) (node (lf 2023647) (lf 9372063005305799114848) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 12617678868) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 1126003272882405530) (lf 16912449564) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16980353229) (lf 1071986467847127148) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 1044942876427747396) (lf 16980599019) (lf 16980599019))) (node (node (lf 123158188531870) (lf 1144026468625399884) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503843527) (lf 7600977379558972555294) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 639588118269378572) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 1044938478783889446) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 1044942872669454404) (lf 7305658333200028598407)) (node (lf 1351106279309082636) (lf 1135019264605519888) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 53331750412305) (lf 9298059838636526469184) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735147) (lf 6494001589552452780046) (lf 8523735147) (lf 8523735147))) (node (node (lf 113260302033030) (lf 10200834072) (lf 113260302033030) (lf 113260302033030)) (node (lf 12685090965) (lf 7600959361861928157208) (lf 12685090965) (lf 12685090965)) (node (lf 14564368585) (lf 950360685974847502) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 11007164452) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307817394313) (lf 13826023502) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581121) (lf 954875276826345500) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 81372987424776) (lf 123709958095064) (lf 123709958095064)) (node (lf 139104664527037) (lf 15973220462) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 92370185240710) (lf 711652306021711888) (lf 92370185240710) (lf 92370185240710)) (node (lf 128106595131529) (lf 139649252048936) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 828750301762093068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 1062952877561839658) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8560172052492199690288) (lf 1335429)) (node (lf 57728185999397) (lf 138546786828304) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 116561118134336) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 6567806579146423091212) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900812293645844612) (lf 3277175) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567661961230) (lf 918817891967795224) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 102762974726248130400632900) (lf 9371954901322555981888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1071934784022380558) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 1597468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262794264) (lf 756691601501437980) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056413) (lf 1071972720797663268) (lf 2056413) (lf 2056413)) (node (lf 17114800375) (lf 11409817642) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164980977407000588) (lf 900825489529700416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 1144046255204073500) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 6789194527430081380360) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 8707664933691781955620) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 1062952878501363768) (lf 4630585349)) (node (lf 97318121808009) (lf 12885426192) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629901) (lf 136353133035596) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 103363488907276) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 9150296712871999160344) (lf 7583703057) (lf 7583703057)) (node (lf 974919) (lf 8855365009061525962828) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 1062937482922655764) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 16845873323) (lf 927833887449874460) (lf 16845873323) (lf 16845873323)) (node (lf 6510321693) (lf 1044951124375568440) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 1044936279357980728) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191075032088930599054) (lf 918844288233209928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377182341) (lf 139648580960286) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 882780299124572168) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 6789194543922755797030) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 1062977068025610344) (lf 13221798021)) (node (lf 15771984011) (lf 1135012667535654928) (lf 15771984011) (lf 15771984011)) (node (lf 999912930287337614) (lf 139653010145376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091597) (lf 720657313769357326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080514063) (lf 1597456) (lf 2080514063) (lf 2080514063)) (node (lf 1990835) (lf 131951596797976) (lf 1990835) (lf 1990835)) (node (lf 9076798002143725928598) (lf 950349690455752712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415253) (lf 127553281785876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573011789929414664) (lf 1135014319085289502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2072765) (lf 927847081589604380) (lf 2072765) (lf 2072765)) (node (lf 1040479) (lf 6051162634893771505672) (lf 1040479) (lf 1040479)) (node (lf 2089211) (lf 13154648132) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 9150593953745941037086) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 9002650696090946486284) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 11140726822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 130855037943876) (lf 22541666230281)) (node (lf 7449485355) (lf 1117005965339246608) (lf 7449485355) (lf 7449485355)) (node (lf 44535388905489) (lf 8855355995265201438784) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 846773496498749454) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898509) (lf 878307490654584856) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684927125) (lf 9150485864056349065240) (lf 12684927125) (lf 12684927125)) (node (lf 16711950553) (lf 950349691261059092) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 828753601639153702) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969822190145161576596) (lf 15033720928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047669808) (lf 1135019264605519900) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958062240) (lf 792721504474628104) (lf 123709958062240) (lf 123709958062240)) (node (lf 1139548160517701820) (lf 747687703466000420) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 126455045701766) (lf 918817891967762448) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262138234951729288) (lf 7822284270745919422504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 1062937482385784844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 130853293113386) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1071953475720052784) (lf 1335431)) (node (lf 57727649128457) (lf 918821190502694928) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 138551351017536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579047833768) (lf 93467883945996) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 925745) (lf 1116976278524887064) (lf 925745) (lf 925745)) (node (lf 134705007206549) (lf 9298276011418640646208) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695729) (lf 129751902421006) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 112161125400604) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 918821190502694940) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 116011094556710) (lf 1826971) (lf 1826971)) (node (lf 1144050661371822310) (lf 96767761317936) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1279072873654419468) (lf 927847087293972544) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 92369580261406) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 792708306576998408) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 1062950674377605176) (lf 2483200005)) (node (lf 128104447385737) (lf 14227767312) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 131955220676686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930661) (lf 855760900383555596) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446929) (lf 7379454317788934766616) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777875) (lf 9372062994310682837068) (lf 1777875) (lf 1777875)) (node (lf 132507124990128) (lf 6494001592850987663380) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2080563219) (lf 864780749256523806) (lf 2080563219) (lf 2080563219)) (node (lf 12819194011) (lf 12885426204) (lf 12819194011) (lf 12819194011)) (node (lf 8389369933) (lf 127557510332520) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 107764757299268) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 7822284265248361283614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9127460872) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1099008064067895404) (lf 9597689991)) (node (lf 7315267627) (lf 1008916274136809488) (lf 7315267627) (lf 7315267627)) (node (lf 44535523156041) (lf 138555109113976) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 765699907113009166) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080497671) (lf 112163272884240) (lf 2080497671) (lf 2080497671)) (node (lf 16443187379) (lf 7379562404179991855128) (lf 16443187379) (lf 16443187379)) (node (lf 5973385241) (lf 1062965519663857672) (lf 5973385241) (lf 5973385241)) (node (lf 13724936103172250681444) (lf 765702107344224292) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520954929301) (lf 954855490918711336) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358271) (lf 1116998268757737500) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 846753704886501384) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 1310800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 105564391079976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 846758103201513484) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 8560081977201117233194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79790579942186610048679940) (lf 3375473) (lf 15570108496) (lf 79790579942186610048679940)) (node (lf 4228259855) (lf 1135030259721961488) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192777) (lf 7822347334334842257472) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 8707655914397899292686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 918841536568459288) (lf 26939175837705) (lf 26939175837705)) (node (lf 846777896962130068) (lf 7822338305145354944536) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16711884953) (lf 14161510560) (lf 16711884953) (lf 16711884953)) (node (lf 16980549861) (lf 1062940782262845478) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 1117005965339246620) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 1044923083607834632) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 6567806592340562624548) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 1134990677302771728) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 9371810772940340330536) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 6272631652368769122316) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326259) (lf 8560118009296671146032) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 127555160834096) (lf 1597579)) (node (lf 92919941079177) (lf 11274616848) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 123158724870216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 8707655913298387664908) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 4362477585) (lf 86871619387416) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834406036) (lf 8265060189303468556360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992432) (lf 747685509006147604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981046450943836164) (lf 116561319460892) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184553) (lf 1080950779503951900) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056395) (lf 14161362986) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 11812470832) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 96766150443016) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1044938478649671716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 12752224318) (lf 10000343173)) (node (lf 128105521160329) (lf 16912449552) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 123159530176596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 1071933684510752780) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 139651063988259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107577512) (lf 9150341748868272947224) (lf 16107577512) (lf 16107577512)) (node (lf 1777815) (lf 9372062995410194464846) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 96766955749396) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 918823944785068062) (lf 10268893319) (lf 10268893319)) (node (lf 855787295240175770) (lf 14227767324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 1728700) (lf 15101305037) (lf 15101305037)) (node (lf 8523833459) (lf 134153036365940) (lf 8523833459) (lf 8523833459))) (node (node (lf 123708011454617) (lf 1008918479804039244) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 9371810767442782191646) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 6051171644292049518604) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 846777896155938854) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 882809985938522174) (lf 11208351879)) (node (lf 3288637453) (lf 927853678659469328) (lf 3288637453) (lf 3288637453)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1071944681774759950) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 139651063988240) (lf 86871016292486) (lf 86871016292486)) (node (lf 12013838485) (lf 8855301930079440338968) (lf 12013838485) (lf 12013838485)) (node (lf 8120901705) (lf 14966423564) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 90170691551268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349909) (lf 12885450816) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 1117002666804314140) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 6493893499862860808200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 1071986464424575084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11342749829) (lf 1144046259834699888) (lf 11342749829) (lf 11342749829)) (node (lf 99135754527523827993837576) (lf 123156577386536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 747685508469276684) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 846777896424374314) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014209028) (lf 3482023) (lf 8781713156148537688168) (lf 79791760605869320014209028)) (node (lf 2886000655) (lf 1135043453861691408) (lf 2886000655) (lf 2886000655)) (node (lf 101553901283135817486237712) (lf 9298086860234290741312) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317913796814) (lf 103363623125006) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035244958226898321416) (lf 1008913529116033048) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098981675118133396) (lf 9150512885654113337368) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 761883) (lf 950357388916310052) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 801734202898137130) (lf 2023543) (lf 2023543))) (node (node (lf 2080595987) (lf 16644595832) (lf 2080595987) (lf 2080595987)) (node (lf 106115557105825) (lf 1117009263874179100) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 93469494558756) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128487) (lf 229392) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 9371864816135868874792) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 846766899294666764) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 103365904826416) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 12617908272) (lf 1106053)) (node (lf 26940786647049) (lf 123151744991248) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 109964048269376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803241) (lf 8781397853597086302220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600039) (lf 10200776728) (lf 7449600039) (lf 7449600039)) (node (lf 1728659) (lf 9371900858127027437632) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 882783597659455502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 107212987154460) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 9371954879332323426328) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 116009483239460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 1044928582776586282) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 869299194305052832) (lf 1144037459110920220) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 6494019600652427411464) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 8560081973902582349860) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3457357) (lf 12617924658) (lf 872488965)) (node (lf 128105521160359) (lf 1080956277062172688) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 116561923440716) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 8707691942095406694412) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 7822131139562495524888) (lf 7583703081) (lf 7583703081)) (node (lf 974937) (lf 9372062992111659581512) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 882793497827508244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441557) (lf 138549404860444) (lf 14295441557) (lf 14295441557)) (node (lf 12819341467) (lf 864783491727163420) (lf 12819341467) (lf 12819341467)) (node (lf 6510321749) (lf 116011094655026) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 103366442352696) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521357582479) (lf 1135014321366990912) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342661) (lf 131951999451166) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 12617580552) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 11006509092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 130854501072976) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 1008911876090232848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405532717199) (lf 131956428636256) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 129751768203276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112159649513604) (lf 286736) (lf 112159649513604) (lf 112159649513604)) (node (lf 1378164161560985618) (lf 113259898847256) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023623) (lf 9372081019704308629600) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 9002893894868871446548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 1008895937332641822) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372394033306) (lf 17046683676) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1135030266232471756) (lf 1099008065611399276) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2072827) (lf 1062957274937262148) (lf 2072827) (lf 2072827))) (node (node (lf 123158188531864) (lf 954876381639639118) (lf 123158188531864) (lf 123158188531864)) (node (lf 13893165191) (lf 9150512888952648220702) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 8559928838321111941132) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 1071960076548161574) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1062957271447371844) (lf 1122313)) (node (lf 1351139265060618252) (lf 1144026463994478608) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843434513) (lf 9371846814931498893376) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 8707610878401625505806) (lf 8523735143) (lf 8523735143))) (node (node (lf 927828394254614662) (lf 10939990040) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443220153) (lf 7822320290746845429784) (lf 16443220153) (lf 16443220153)) (node (lf 16711885013) (lf 116011094360078) (lf 16711885013) (lf 16711885013)) (node (lf 16443662549) (lf 765703206855852070) (lf 16443662549) (lf 16443662549))) (node (node (lf 119309428072601) (lf 14227767331) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356228145) (lf 1008918473160097820) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764448) (lf 738678308946083848) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 16375873652) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 126455112851618) (lf 10200743952) (lf 126455112851618) (lf 126455112851618)) (node (lf 1044953874296258756) (lf 7379562412976084877352) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751456828358694338600) (lf 103364831576076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 1098981674580869162) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 107763951239216) (lf 1597573)) (node (lf 57727112224777) (lf 139646432673808) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 6789167508031340363788) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 927825091356753944) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 9150666030031676768320) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 9530114062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 107215269134364) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 10603446300) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 1098994318561935396) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 801737501433020464) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279072873654468628) (lf 900827140743299136) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 614467) (lf 1135043453861691420) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 846773496096096264) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 846777896021721124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1098981675520393272) (lf 1409392645)) (node (lf 128104984289445) (lf 13422362640) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472097464516) (lf 138552156323916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 1062952875548573708) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416572945) (lf 9297870665461944008728) (lf 35737416572945) (lf 35737416572945)) (node (lf 581655) (lf 9298086866831360507980) (lf 581655) (lf 581655)) (node (lf 132507124990184) (lf 1098966279941685268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910035) (lf 756694358199435294) (lf 1677910035) (lf 1677910035)) (node (lf 12819259563) (lf 1116985074618007580) (lf 12819259563) (lf 12819259563)) (node (lf 6241820749) (lf 1062965522885083192) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 1062950677867495480) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843104918) (lf 927851487487967304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 846773498109362214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1071984267280367720) (lf 1105927)) (node (lf 128654337392778) (lf 1144019866924613648) (lf 128654337392778) (lf 128654337392778)) (node (lf 1071978770998050958) (lf 136355548954736) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127590605) (lf 846758103335731214) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 105564055535632) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685090995) (lf 136349643374616) (lf 12685090995) (lf 12685090995)) (node (lf 6510288981) (lf 950360685572194312) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 129752305074196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980123837) (lf 954868679756480540) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 6124949611188743929864) (lf 778271) (lf 778271)) (node (lf 2056435) (lf 127554087092304) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1144030866671910996) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 9371954882630858309662) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 8781713119864653971494) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 134153572876356) (lf 40133852274697)) (node (lf 4228259879) (lf 1135020364117164048) (lf 4228259879) (lf 4228259879)) (node (lf 62128917192781) (lf 9150503900445091135552) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 7010555459613533536270) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 900809545872900120) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220133) (lf 9298059816646293913624) (lf 16443220133) (lf 16443220133)) (node (lf 15101272217) (lf 1044951121959649300) (lf 15101272217) (lf 15101272217)) (node (lf 136905641205973) (lf 103365234393126) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926222979120) (lf 1144026463994478620) (lf 175926222979120) (lf 175926222979120)) (node (lf 843877) (lf 801728703729385480) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 927825091356721168) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258696) (lf 8855301938875533361192) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 1071944681640542220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 134151828045866) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 11811815472) (lf 1597575)) (node (lf 57728185999369) (lf 1116979577059786768) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 139650862661696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 846773496364531724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 1134990677302804504) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 9372062987713613070400) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 130851414065166) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46730922074117) (lf 112163272884252) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622825) (lf 927828389891653660) (lf 16711622825) (lf 16711622825)) (node (lf 1728715) (lf 1062965521677123622) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 1044931881311469616) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 954868685058244672) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7379454321087469649950) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 101166076067876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 134152767569976) (lf 4630683653)) (node (lf 101716705222793) (lf 15033171984) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062970472097415308) (lf 136353267253326) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 104463000387596) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167521805) (lf 3473791) (lf 5167521805) (lf 5167521805)) (node (lf 132504104607913) (lf 7527028270378879615000) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 9372081008709192351820) (lf 1827033) (lf 1827033)) (node (lf 132507124957360) (lf 846770198366470164) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2080563207) (lf 878307491057238046) (lf 2080563207) (lf 2080563207)) (node (lf 16845889707) (lf 13422362652) (lf 16845889707) (lf 16845889707)) (node (lf 6241755165) (lf 129756533588076) (lf 6241755165) (lf 6241755165)) (node (lf 8523849851) (lf 12617777232) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 8855301933377975222302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 8707655927592038826022) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 15839232108) (lf 11208302727)) (node (lf 2885984269) (lf 1080973869248479248) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399416012) (lf 792721504877281294) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5301854223) (lf 131954482479120) (lf 5301854223) (lf 5301854223)) (node (lf 12685041829) (lf 7527136356769936703512) (lf 12685041829) (lf 12685041829)) (node (lf 6510288969) (lf 116009215295500) (lf 6510288969) (lf 6510288969)) (node (lf 13724918087124272316500) (lf 792723705108496420) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954929289) (lf 1135014319756378152) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 1135012667535654940) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 630578719991365640) (lf 1826975) (lf 1826975)) (node (lf 1711436586065756268) (lf 1062977066146562152) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 109962437656616) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 7231790286609372577804) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440927) (lf 8707655929791062081578) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 1071986461069115472) (lf 79791760605864921497911300)) (node (lf 7449600049) (lf 1144037459110920208) (lf 7449600049) (lf 7449600049)) (node (lf 53331750363153) (lf 8265069192104676802624) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 8781442890692871716878) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 927831143637172248) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520901284) (lf 8265060162915189489688) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9150593986187708924056) (lf 1728672) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549845) (lf 1098969579281874982) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080612379) (lf 16107724912) (lf 2080612379) (lf 2080612379)) (node (lf 106115691323553) (lf 1135020364117164060) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 1062937482117349384) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 6789167521225479897124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241189) (lf 1143997876691730448) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181279307) (lf 7527172394363048755240) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 6493992581253686394892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178809) (lf 101166881374256) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 8781713125362212110384) (lf 1335443)) (node (lf 128104447402149) (lf 864783491727163408) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 131954818023496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 8781442889593360089100) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 7084261376612771282968) (lf 7583834161) (lf 7583834161)) (node (lf 9002984002601856041108) (lf 8855355999663247949896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111225344864161882050265136) (lf 765699907515662356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268876947) (lf 123158389325852) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184537) (lf 1116979577059786780) (lf 136902151184537) (lf 136902151184537)) (node (lf 1663131) (lf 116011094638640) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 97867272945714) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 112160789856286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 846777894142672904) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1062952877159186468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 1062957276816310340) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 17046683664) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100948774286038799349235726) (lf 131955623329876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 1098955282677628940) (lf 8389501005) (lf 8389501005))) (node (node (lf 9463480452) (lf 107212584452112) (lf 9463480452) (lf 9463480452)) (node (lf 16107700401) (lf 9297915701458217795608) (lf 16107700401) (lf 16107700401)) (node (lf 1728711) (lf 9372081009808703979598) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065187498) (lf 15033171996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 1827004) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 1540256) (lf 8523833451) (lf 8523833451))) (node (node (lf 105563922088088) (lf 1080976073842098252) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893181639) (lf 7822320294045380313118) (lf 13893181639) (lf 13893181639)) (node (lf 7986864231) (lf 6124958620587021942796) (lf 7986864231) (lf 7986864231)) (node (lf 3408153) (lf 828753596270444582) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 107764890763326) (lf 13355835527)) (node (lf 7315267621) (lf 1008918473160097808) (lf 7315267621) (lf 7315267621)) (node (lf 62127843434569) (lf 8265042170506912530496) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 1098966279539032078) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394254614662) (lf 107212584484888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138213) (lf 9150449835259330035736) (lf 16443138213) (lf 16443138213)) (node (lf 5973286937) (lf 950340894765252622) (lf 5973286937) (lf 5973286937)) (node (lf 136905641320661) (lf 1044925284241702948) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307817394325) (lf 13087801408) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200686117023) (lf 1135017065582231580) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 846754804398145544) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436585663037532) (lf 1099008062188847212) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15369314469) (lf 1135043458626453624) (lf 15369314469) (lf 15369314469)) (node (lf 99135754527527676485877768) (lf 131952670539816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 765699906978791436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 8707691958588081111082) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001325703) (lf 3506545) (lf 134156257230956) (lf 92919001325703)) (node (lf 7449436199) (lf 1144050653250650128) (lf 7449436199) (lf 7449436199)) (node (lf 696403) (lf 9371873836529263165504) (lf 696403) (lf 696403)) (node (lf 1144046262788374734) (lf 1044938477173276686) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035389073414974177288) (lf 1080971123154092056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675520786580) (lf 9298086838244058185752) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 679963) (lf 950360687451242532) (lf 679963) (lf 679963)) (node (lf 8121147507) (lf 828755800662409258) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595979) (lf 16912449571) (lf 2080595979) (lf 2080595979)) (node (lf 106115288670369) (lf 1135023662652096540) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925351) (lf 846766899026231304) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678942) (lf 6789194542823244169252) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31338833174537) (lf 105557411463184) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 9298086847040151207976) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 8707601870102859120652) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 1044938479454978096) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454e8a9819ca3db2294451875aa3d70d343b551e98a7e479e3a3876aa3cb1ff440288b110b61f4c42c819d09fa157a8a7d14f115d478e339844aa36315541af81af0a421e023a5d1b10fa51d263a587490b21478624287490d8d46a62d386108fb71f6c8d4836aa3bf15543a683610f0d477624085410939476e240849c89330e8c24c51d987fa10c28ebc52b0a921ff442888a106d6158434b875aa3ab20148ad819ea3a7169c32951d1853e0dba8e7c4810931473642d88589f9b0eec26b845d0a9614ac2af8fcd202e214413888b11056110a8e5c61f0d4e444a8e4c18f238f1f243df51c582ee04c48a4819ca13342640a751c38282024e1e184cc812302440038092a38314fc3b551bf853a0daa8b3c5f922cd430e2e085a7218546f62a780cd034146ee254855ea37301bc1ed51b78dc21bc42c8516f822a11fc8b751b58cd619bc2c851b389ea05b28bac54d22e946c64588850a2eb157c42888b10fa622bc8ba51938a9a464a8bbc53922ed45ee26a847f22f546be84591ad86d246ae42c91a990b620128bec4f10c0a1cc241ed17d1079469e42891a5916222ba8d1c6050d714686074818ca33f1d1c8cec5450c9a1db28cdc851211545de1ab9176a333136c2af51978eee22bc45887fd06d146563308778a32714ac8a5917f1146129c45288530abd464614f836aa31f0efc1f7518da15e1d628c5c8a5114546261f09187907a229440c5185a15e422a41fc895107d460e299918188fe133c24890b9211545fe2a6873722961ddc451917d914a22ca8bdc491029e45e641e88a50f7d45de2a687372296228c45287d5116645d60ce84b10eed45ce3a6870d22e315541ae8780a2df12448b6c83f112a1f2c0c7516b8b821dfa8b4c7590abe42be85788a2a2cf1c342aa85ed0b221d2c335877ea2cb033c081516389021bbc8608590a2c314143ac515f8d921d628aec6dd0dd216428adc85b0fb51f2645287c8a2b314fc2b4515789961cb28aac85910b622628a9c36922a31f4c8a7c8b10ff945362aa870d0f01452e39b8758a293063c8a3c7d311621f1a8a2c13b2119196e2a8865aa2871c348a0c6f309ce1cb289fc3bb07b544f62a083a3093544ee18384e102a144e604f8ca28b9f17442e784cca26f18ac33d41eb83a617440f547c390b61f0a89ac5a70c1d444e2d386548ecb171c88940c98eca16bc32c40c5818a002406444378b9a18ac21b81eca267171c11290f0903b12e425d881ca263170433d512f86c619d4071512d8a761272895c4f10c161cba894c0a5049d449e1c584130741449629190850846031a891c00701b9204e4278812a24310942168522a23f0f041f7511d86e60b0288dc38b09160e7a6c5c26b1b15446627284cca1871a9c30841eb80c607aa444c04b21851e5636a87338f2a2222395c72b09761cca88bc61f0ca544560c481870045444e02e81ec8f47227c3d151118a8a1daa887c5870cf51e263c48004a21b0174127857f03d9442e0c38340a21316cc32951078d1e178a441c883113e21aa1dbc39108560eda882c38b0b46122c1d0510389ca1272880c4270842148a87fc7b50fdf22743f747c582a21e663cc87c4a1fb147421a50fb8f22221a3b4c7690a1a1dc287cc391076d43de2e08610a1eb170430750f387160e8436c888590221e2e4398884858f041c35d81cf10161e2c3f782c6a1e301740f447e3913a1f8a433c5730f2a219a877c39300be11242e583c8a1db18843118522a1c308640e890eb03c215d42bb90e0a1d7001c00481e90afe093a874c625049d439e08382c48fef1fbc44e87f6a1cb0e4402685b90765438e1c8804d0b720ed23dcc11b0f231e443dc43f18c4a1952001c1cf04020fc400182c6a1c307a421bc011049d10ce21b850b086543763d2880f9116203a86cc1d1009a16e40f04ca38c56093a32dc53b09c6159a32bc6570aee196a64dc7a901cb22c43e940e381c600440724a5394a6437486c846b08aa29aa529cc9b21b2295c22c8a529937326c64f845b1945326e23984671935437e18283071561437623c846d08c232b286dc46b0bb241c286cca5d14c2117c52850d78156148a86ac6c10b521bea869c61f0d0520762a8877f0a3a112a30bc87d1039185630b85750c2943462a884ed0ad142962a890a4a147154c85150cf813e02fa866c62b0cf918b6316824e8d87133429186c30b221d2c38a50cb868a43263a8874f0b21431e84b81b5218b060c01143f18b7a078a1f5c3f109720faa861c391092e16d41db50bd819a42f2860c6290c4e148a85fc4f302dd42f60688aa4a17713cc0b850b990a617ae452883c8bd317ac2b785e8a16f14cc247818d216b20fc44a87caa16714b40c6855d21631f24857c8a510a542b61fa8416906307440e982448f2f1e5c41850ab89d61544850850b0ac942a618a812702dd12ae25884ab0eed429e2a983bf214b0ff422650a3877e1142850c3bf213f1544226509d8e9a1e0a84dc5510a7a1592340c3fd085d19fe340857f0cfd42663e988b10f790cfe3bb81738fb6216c45c416982e612f40b4433d867e148419e5097827e06040da50958b521832849c6472123193c2c8508f856a11cc05a8100a11b06140d7504d8d1a1a24826508b8a92133c293855ea11314a42388416a10f14a42a4847109b6156a842c09d0142148a841c0430181) (ReplayFast.packedGroup 6 0x10f62a5843c83b7152c22041c98392076a3d8c85b0f611f3e42d87ce903f216c40f4849913e2122406c89f10191f7e44f87de904f21f441347eb90fa1faa3d7c87d0f5d12ce44a84b2909f22544494793914a1e4a412c8a510491fa645287e88a0f22c428347ed91621fb23fdc7fb10dd20e63fd8838902b1fec40a4837909e20da3cfc84f0f3d1c2643987088f6f21cc3db484d913a21323c4c89d0f111c2644687088ae7218c2b9484d90be15ca425c8650ae5212643085728a0f212c2834793909a141a259c849096500163c980048f1b1e3400241e38b7a072e0e581e28ab715242ad419d8a9e0672976c4db0abb15242ae449989ca150424c52eb827606ba3bdc54d0ef545ae2aa916aa2b315548ac5105806e44123b2c1d30ec944a60ea9128a1e3074c878513983aa44e2316c1d50c5942762aa909c875f0e441d743b587220ed2363c4850d8d0436243810c83c307440f041ed83a607b22b3c5510acd07a60e981e883cf074c0f341e583a60792250c4810941126e240849a893f120424f4407872a101a1d8c39107610ece1c883b2889b154c226456d8aa215b21e4c3930791093e0ea824e889f154c227444b8aa6112a228c55308a1114e2a984528f0f15543c3477f8aaa1dfa3c1c5550f0506ce2ab81b2835b155c0d6508d8aae42320d7c557035d06c62ab81b08f0315543c047858aaa1e12974c4eb23f54b9e3a0914ca3c31c448f0513383a644ca972c4eb2135425e2ab9096a5c713c4302872e836b155c0da52e188de18dc83c52df8336140c21f52dd87fa10d23e2c7c510b94b6e27892d98c0a1ca2915d22b0e3d45ae389916aa5af190c91447718c921bd43b852d58aa60efc26652d3872e4b463198432a3f715448fd52cf85661a8a966c8ab1053216c41452cb908622aa8ccc70d0632216639687310dc2459a3e0c5492332216442a885b112a22643e092b2a37715248dd523d89c214e491e52b389c20c2403985df25654b2609d92108abf15242af48a391461d62963c3fd258b14f421751458aa206e48a252c391221c6a960c54f0262067295fc65d257b11d435152bba29e0db295cc10f23b54ade087816ca56b1ff41b547458e8a1d0c2c8481b912a206a945d28b0e5547ce8f9814aa56316448ae870b0e51202632492b08fa320243e852b3a53e0542958c6430b214abe29f9226a55b0b9c178816c915f22c42a688af0eed222e2a891588fe3222c3f851558e021c868aa8720a32b15348ca5175a2ea12a4253833ea5571bb4954c3190e551276274849ca54f040410880fe891f11fc24752a5816a0642951d27106dd15962a88564a473153c91c52a18a2e133294fc4b10e414a763e487fea53720ac3d4524d8a6e49327c1c4e71f054a66376872ca52f074417b52958e6217142665293900a0dba948c70d0e594a0e17b928305f11e3e002884f0f1d4a3e296817723fb153c8fe449d8dee1272651c1d519454a36098814ea5171a9c3b4528980da0542943c10f031d4a1623f810f09214a0e02481e0a3c70efc8f152818f921eaa92fc53724bd498e93188969087216c42147b390121eca415c8b1105549fe01d80bea1d30754874527d8a7e054e3a386ed23d5052e0a984a9029549ee29f85698aa206e42b45279a34a21d293bc10f24e549d639491e122cd49ce28284fb031d49c60a7926fa3e220027c1c4811f0549b6232852d0a920fd493587a90f5e22c443e882b10ae10fc252855c8933120424c526b816a116c080513d890244f2934c047017d499e42e9265900e0dba931c6a310f721f443d525f816a06528abc4bd22ad480638785ed0e513ee626687290c0a0f227d5cfab1cca0a0c7dc51038902150c37b91029f630c64376876924be1cb27c1c6eb240136466c88fb103ea3e0a930c7fd06d9486e26a921a893b12042a1849ca4bf192432191eea4bb15143b6525b822a063a92cc13106a6454e2a79152a4af120424e52478e3e228e92388a2a3ab153c14e80cd23aa0daa92ad18b0ffd0cfe2a6833ea46748cc38f51978a9a465a91ec47f022a48f2929c1290242008a928c5d907bd493e2a1876ea49b02d40c6524b87fa148a924c3552427152429587372425491e4528890a48b1f3c42d88aaa48714cc08a813122f5481e903871a867f0cfc0ce52238aaa488a920c50d0a1e0d0291fc47f247b1b3c248523b8a721384367916ea47306748a8d15106d948de2a8856989de15a291ad14f06d515ae2a8856aa46717ac44852318e0245fa8b4c54909b214ac8b4522f88fe0e64246522d91221c7a915d1a5111d211e4588847096548a638887130b2146ae8d5836ca44f15442758564900f20244035225916e20be43e882ea4471d043c0522180de054290fc6f70a861daa90ec53f23cd486e08a814ea43302d46f95217869e0c441c4521589b214b42af52138eee469c2af52118aae0d84846449d824e1272907c4dd0bb21c82906c54d06b246522adc4d708ea156a905c4850a4548262e38610a40f12b41ef51e78696479a901c5572405481626b84770ab9480e1ad908ca403150c24e51bb8a5a46623e9c7fd100a22c442d87d310b246ec0ce51ff8cc21a8a896c481225947f68cc813110ba06743eec8090fb947ee29e8566a3f314843b551f78a5a136c8cc91f5829e47ce42a91f1912a1f0283fc63720fd47be387870b0b21)) (q (ReplayFast.packedGroup 6 0x51c602280bea3ff0a848ff546f814a008a431c0a510c551b6376872aa8d7169c3b4486790ce01a40025469909a202aa33c625221151961ac9174a8c74e9422054618a161592a2fc34f0dda0e0ca2ed4590ed14a261849288a8b7027c12754598d5a1caaa2bc04121f151561ca8522a8a70d241c154518b6e1beaa27c30f048d513615b8382a897035c0cd51bd86b246f2a24c5270ab9511e339844aa88b04c439b870126e9510e2ea86a2a88317043a4543f899606d2a1ec62f0156093aa1dc5f70c061642a1cc5af0c3e1642425c84b10260e72a1bc603074a0f9aa1ac74d06814f4606793d103b550ce3058730a863140c20d51f78e6e47daa17c0cf01fd50b6067819aa857081c7fb500fa01e122c75e46778cee19d42c854298b620ecaa11c77f0f0219741a894230881060e0c180d90359509e0bb819ca673123499c841ea84b14bc85693390919508e41987dd033d50863e380e510564f5e9eb819aa83f03340cf541d824e126aa0dc5b5075d5066858855ea82f47342af5415827a0232a09c64d0c920ecaa08c09b017d503e087816ea81b131c1f7540b877e112aa04c5010835501e0bb818ea7c301fc09e93e0a5af192496b540587ea141aa01c04707615006265816ca7ff147c21a53fd808e16d41da53fb87764bda9fcc4f50c0e0c8439853f78a4e133c2348399266d4fd630383210e554cee99d8490a7e70ed42d88434a40f01740f64f2f8e323cba30dc61b0a0d177e03885df240d4fc638687308bc721a42f148598e1a21629f7c6330d494fb63a5855ca7d71d049f4c70d0efd38e605a8e38a7cf12e4264816ea7cb18042c853599036213c9ac53e387fa114a9f0c4f5064205ba991c3bb26454f7e2dc90f8a7bb0ae435c50d585ea435417f53db905e215a9ecc13b02e14f5e257843ea7ab115c97b53d3a622106a9e8c50303354f3e8d2882b0e6e197c3ba84ad08814f3630f8654a79713ac2b6538d89ca150c326913d07464e329c8c0b527214f26098817727694f1e303872aa78b170433e5189873214bc8c4848ea46748cc24853c3808e0eca9bed37d116d42de8f890b6a783026c06153bf899606ba9dec607062e1caa981d30309214db640d83da87c3137c36484a1072e0f849b683da82a312bc0a853bb8082022a9dcc0cb03694ede06880fea76b03340cd53b388364ec641387cca75f182c30083b2a75b1d1c3b353ab86c24e9a9d4c6f3062e1cb29d3c74d0f014e9641787d88127016c04953a38e8a148a9d0c7470a454a163649284a73f1cdc3ba539d89621c7a9cdc51d086a4e66217804707694e5e2179395813649a29c9c53f0ac94e4629b87c9104a06349c7c503082d4e36217843308024e2e02180bea71345e40a553879056469421e93858a021dd29c1c5050eed4e062c8937f880619b4225537d905e076a9bdc73726f31c043ba53778676148a9bac0cd06b206840b98776a6e700ec21853718b021bea8c3d18709194dbe0528ca2a16f1f5c41690b6a6db12bc38c8150a6d712bc1ed53698e021dda9b3c6690ef54ae636492b8888f43042238406a6cb0efc22653638b6a43e29b0c40108614d7e3809212a6bb0eec21f48498bc62124435535b80820ec29acc6cf26af176490353558b5e194a9a9c3ff0a454d468ad81a0a69f13b42b2534d86b24a3a9a5c13102ee066a9a4c0e510a2157a9a3c18503694d1639b8754a687149c367908b217342e424653418a5a157c0bb933f90a203940cd533d8eea12c40a651c58a82471299dc5eb10a6157a99cc82710814cde24785eb10a615723cbc79710fd49461dd9250a66b04fc01153338e024cc639b8776a65f06140d6532d8c6e1a82978c4f10c164bc41f6532b914e1d62994c6f709414c9e1fe844aa64b14fc2b553238cc61102916c4d50d9e14c4248917b0bd612c4916532189da15b298fc503087d4c762ae90b909214c6e09f810ca633461c1ed53178b9a07b298ac6f7239d4c4e1a881b4a62318cc3b4530f8e821e0a8ccc537022a486c1cc9198a61b1e3c425530ba5824c268ad88b9260f19843bd529fa3e2213c270929f24354c162708115247a4c0e8bc814ca5f74bec38d53018a76138c2b252ff8c6e1a6a97ec7890f694bee25683d8a5f31d043bf52f787ea10f297ac52d25d94bce30583ef25e3131c39752efa39e476c09483b2a5bf182c39552158a021d6a902c4c70e6147de3308774a3cb1bf439751c589ce043c8e1c6f323b546668bc848ea303469490647098b560eba2b9c7090ae545be1df83e6a1cf139c87351278a82139c89351638de6127a893c6f3239d44361d491cea1e71bcc24c50eb821e127a873c53b0ac9431e41588228dbf1b7c8b150b78a964b7a859c4f5233115262a491f6a15315248f248b18a9e4712452c53322dd1f4e2a487d2913f168c879489d8aae431a44ac47f216d224e2a490b2911b149c8c0487d8a924812439c539229521be2a4921490cb155c8e1486383aa4432430c59f224d10de0ea843690bf073c873485b83aa43aa3bec4e92151067e2a7819e8ac715242b142c9839e0b22162c1cf05890e761c5839c873f0e2c1cf43a187160e8221fc54b087d124623f8490891b11fc24645618a9215823bbc54d0eed068e2a781a28337153c0cd41a18a9e06823bcc54d0ef11dd62a68774888b15343be44438a961112220c54b0885) (q (ReplayFast.packedGroup 6 0x453c3bd4d0384a2340aa94c0452a5156d62bb81e0ab6746dc39755b18b5a561e02281e099f3561c67c4d119a22337412e8d24ab0f0d94ac355af8d760b22ad6c011049d56ae2d682352b5300fc0f055a7845256423f0c7e10f3e01d2ad2c57f0ca9568e35682c2ab431aec08382c8ab3f17340f3559d859a1b1aacdc5c703cd566602e81e4ab2f00f4046559580ae07a2ac9c05703c9564602b958f8b8e07a2ac6cbe506b22e52ac5c3132531562626b8c5cab0f15442ab81c4ab0b1cdc8ba55838446560602b957f8b9a07a2abec05303954e1e3809386aaf716ec2f2557982ee14b40c6557790a21feaa24c7310e5a17b48db47fb899e51223f3c7fb0fcd55d62e690f0aae713d4398557185ee125c17a50dd80660e7486e80bcaadf018c02e844caadb1894894556b902a1e82ab4c6690ef1559e1dd845d087d559601d93c0aac7187c328556189ce150c37591ceaabf0e642359066aabb19c41e2844aaab715041fe864b075210ba9d1c54527450f961f285ab00820ed2a17c45b285d556624890b524994ce62689338aaaf169c2d787288213135c22e855c814704240518022aaab135c2b1538789ae0eec22e86690ac64e1c428555380ba05fa45bc4a5095e15743a5819c887b22dc45c882f239a10f4252855caaa3385c7c082632001553e300872eaa9b1cbc0b79541808216ac1f283b2aa4f18942d98654aa030114063509186965404aa090910e821db42c4801d2a755406a8085452a8242440078589003a15ec1a587410f06195406386a92a4e093c0f094baaa8b1aa432a55018e820d2c3b595012a824244aa28976aa035504848858906961d043c186a92a02552e16a8382aa8b550484895450b1215ec3428654aa930b7c19e5545aa824244007801d017e5512aa3c2d506795516aa09091072a0e44218550389b2540c2b1554390f6215aa81d50310ad55060ea834b03ae0cf2a9fc5b10b6a1da2a9ed0071f4209747195123813e448c060553b849e53d2a9cc03d011d4246a9c92230e261c443a087832a76424496b80c5069654ec2d785770b6654f4a8ed51d1f4154f63a0834b0ed6142c9118713098e1e0c894844d0cf954ee1a59496aa730d2c91187410f0654e49145513aa76544c70882591bf9544e12d9512aa7738bc7cf82571fc954e630f862b29ea1db2a9bd4f50ed554d62d98768aa67002400c812a8027001c009812aaa63069405180dcaa5f007400780c6aa5b056c044552b807e54a62d981e0a63b133c98e55278696549615b830f0705548e3d9885caa4306dc0d7551f816a0412a8ece332a37095c7f45519837a222aa8bc9fd016e2ce2a8ac0bb016628c2a89c2631ef13f6e842938a9f1b42c40c84f759be6388e7b0825b1e19383603f80228e4313642ed87210abd37e67068df904b2095c7114df99f1a096c6fc4e0d9fb63dd41318e0caa234214a7480bea40f14dc05d8192832b1734903418b831613f40ca550f89b2157aa86c1db2a1713e42ae55098f061e143898748aa0f12f48e755058c12463a97ec52908de157227fc0db01b2008a259c04727810e362c185890cf905fe0f687130b9a1e1a0bec0292582068427f817702fe05f402884b3023a0e3497e550390f61a82a80c33d068253fe0c4824ea9fb075c0ea833ca9f713840a754f98a0210f2a7bc185038153d6286850f068553ce2e781eca9e302d423680fea12f425ca7881b5113a147c1e3844ca9e313240a0844d29df1014011513d89ca44f2a76c4e507dd53ae127862b0c4a1ad2a74c043008e126a862c5a7048504fe09f81b30362050486254e781360382a72c755016e5022a71c4db0abd45c63a69170a9c3147421754df86b606141a054dd830a06c2a6dc4bd09920fb2a6cc85525e906061ad8386827f060409f81aea677149c99d531b83024c6aa6bc35b036115260988548a123187c8485311899e14cc23880b50aba224c4298503104a17ac20d9311092151d60589474a9ab179403b94d38f3e21b2a68c8532375533e04f803b0181533622b94cb87ea076a6ebc0b50732375a99ac0cd054204028d8c14126692b9e26984dd15cd0d7e1af8567097612f48d853bf8bb22e721afc50f0a1a0d7c9df835f0f01532629e856aa98f05dc96054c58b0e1952a31d46303454ce629783992671530e31f875aa98312f42b354bba976530ca608fd2a987094412e8e10a983095c70b54bb9f0252ec7bc54bf84a2097c7f254bd84b24002a5dc2531bf942660989099258152e602590f8a96f13ec2af54b58ef6469e8d3855ca96714bc24854b18b8a170c266546b8b5251aaa47d48f0ab947d68fa9086a95f0e6424752cba596452a915c73724561ddaa56c701188952ae3808ad2a9530d04316833ca94f002412754a5914e1d72a51c399284952866dd8d5b01ea395aa4fc47b0ac1527639584c70de20fbca4dd45707cd52663c087830e224b5c8da94978dea1da29cdd2af0a7e19349cd919ca92b02d41cc8e3aa92719343405491869e1da2a47c8af10a152362f6872aa9170c24a44c06d0295521e2a2864d085d52161ad8382a90704542a454818d9e1c7aa3fc4f10c0a0f9aa3ed1670e5551ee2e381eca6170d6498554798012022a8d0c13102ee135408a85332606124441d884501ca1f448d0819aa6231b249885477a3161d62a3ac0b5015e51ce1ce88150009) (ReplayFast.packedGroup 6 0x5adab6cc353033d5b5e29a875b2dab140420a56d390f622a2b4ec3972d395b4678e8d7b040e3b92a10c0cf07ea50840c851d582ee4752b67c17706a60672b66c2b106dd5b0623596c0ad9705dcb64c30724b14ece05a93b325495b1e1838ad0ad0f5a1cb5f56c587325afab61c7b310895b0629783990bb24beab5fc4d30a5e1232a82c0872a095af61828bdcad771aa43bf562b819a0d64b155065a0ca5ae62d883aea5f7137497d56b78a6a530a37ac6f50dca164297dc48d108217ac30b889125f55ad62ed871c8c5f18bc20356b3856a0dba856c45b21595ac614e8100ad5f432429156ad8baa45bab55c35726654aee14e92baad5319743c256a78d9e57d2b52d2cd08395a3eb47841ca25b138c89656a3895a4bdab50c4eb077e0fa28a8c13122a15a7e2368104a37311b48dc569d821e5612b4dc2bf20415a6605b8e46a9370efc275949b2c695a5e03396348f471e8c3ce55f386a60a7c1b692390ffe1414af9569588e602dc31d841aad27326c080481d8ce620742b25691a36a1dfab47c3972d1b1b24af8568b8c121acab44c2511f4118362d3860cac5b0d5c62651ed85fe16bc360513b8d9e1d62447c7ff0a0a47b20bec3592665053e183813109c2153c38083570e6e1ddcb1688b51172223c3de915b0e3e44ec0a786cf02f9454614e9150ac5b03948d2962cac7320ac22141a388b2035c0d193a52c715a1e4178840ad0b173c0f456838b06163438a9400a96352c4306523389a648cab40c22d2cd94f7e02693deaa7f54fc1d7567f8b5e0fc2b3ec09b01b959ee2be858b0ca953160f281e700c2173a20fc5792989106620c84f9083d59e68d29368a30f0d748c38566acef2b241848bdaac0b5814454523f89a648fab3ac0cf087d59ce02a8088abeb1cdcafa56718aee59be2c386faacdb16dcac3566b877e114ab21c2412c8609229b1d36307d557d6afa9332acd312dc291566787ea115c334843d0ef5599606e8055231d598e18083828817102c45956618b5e1bea88cc553077e4462b2fc2b71cf159761ae909cacb70344747565980de3092b2bcc2300de28f2b2ac35d0709594e0669651852604029a2c6cf0c7e4d12b27c6730e821dfc96b876cac9b18fc05b841aac970d741c156498e02314ab23c97312ee008ab22c19b0196114a8c3c4bb274d42e61cc90688817462c2f5853509a61b3c246840b230d11a623483992172157286bc5550e9a435c1a147558c7e1d5a205c40b0ea9590e02b81eca9cb462c41285350c7e5392b20c1d105e9295e2348a56ac7f077c17f563d8a0a067a95dc35525764ccaadbc29f0e0219841aa95b6ac7711cc33196390f2e4cb2b1cc6632995495692a836aac6f001c00480dcac6b13ac8c75151819a0d4c8a881a0ac674e9421f56318eb6502627d9408ac5f18dc3ab562da6d21414960562b81ca46940cf850526d158a63808c16a8030e4c24184cca26b18ec350503ba26a169cad2410d8596043281cc5770afe184a086c139021940ce25d94009d773fec802848b1d753b067609039091640ea75fd0371d7e122c819562780aa00ec046562588e611bc22c8a68a30f11fc29787929237246c48e80228e472434485802280fb532c3cb86a280f7461c1ec400180f6000403e471d8e3a129c3915623a44a532ab10c9311266008ab0fc94b129a008ab0ec13d010205aab0dc1b10366143ca6054af8a5e52ba952c53725494a262709288814f142c053518989a246228eac35323a9579618e95e4aa5b00f4a96531d8a4e4c72a5ec2512979517e189945ea687133c9a153a989ce4ea2a03c52d280d45de0bb9176abf71554afd5619869e57e29f2c5b527c9548609d9520ac2f027ca804ae789c22b9ab0ac4ed2521478e2aa91e290c300cc4305337899e149c99b56038276580aac2c4e32b095466277951886bf06ec1af56138e8e0d3490f5611859a4782b07c65f29f21de2b06c73706ae45d2b05c7db033d53be228844f078e53bab04c55b08ea581e42b960590f61a92b01c1b72405580638987110e9246d43c1511989024462223c523014f029c22355ff8e02491c8a546c185fe0bd436086faabb311c420f95d90ff557f60c285570e8e151429155fb89060e4c27a870d099957e63768768abef57dc4e1863b13b557de31f8639137d57d645995f3a3161d52af8c4e30a76473aaf6c3950b120e4c2c195ecabdf0e441ca92c4a83b02ec46a5073872241c6274941c8d1741c4808868b20e557b633d844aabd708b40f055e98cc619a44ee55e789620672af2c2b70c0e091aaf1c00f003a576c06355e1856e0e22aefc3350a455776236933893731d1c3b649af9372115c23489ae937326e422e89acabb70e441ca9486abb3209c42b55d7872a0e4ca23547f87220e4ca3f55d58a4e3e343fd55d3845e56c2ae8c1430999573e37684f506324a42ae6c99307322662ae5c9c5136e0e644e755c9860e53eaae3d5630ca218843bf532d88e64cb2ac2c53b09354f9624b83b4a6cf17d49f248a589aa22923afc2ad26cd1d5e3ab84fb0ebd4d9e31c86a0a2b313bc8ac4d2182ee56123a5c5610e96067a68dc7dd11764d9a681cd211a06346a1dbc0470b620eda5f6cbf117da1b3c5f955c585ba0d02ae1cc970cd231eaae0c0cd01a22f22adfc1d703aa0d12adec09f21d156ee3638590ab7315fc12755b786da)))) (q (q (ReplayFast.packedGroup 6 0x4d62b06c52b2c19466626a9198a607135498146df8dbe126234fc65d0d3d542e26b8477019e542abbdc3ff0c615dde3758498ac7b0d64b1e576581c63a3a902c4b924095abe1ac86612ef516d61fe87472b7e1934bb297370ede16d4b57557788ca5e14abb563d81ca58f4bbb578386ae3112b3ac0cf08ca5e0c2b184fd09f212940cf93a52ce920ce2548832ac7b0334b1e578789fa1582419c0cf1066076a9e8c0cf08ca5e0c2b0835110a21e1c072882b0cba4f42a85c3bb2a155e16232975e8957067c0d0850509555e0e23285612ebe2142854d0a906d55e0632586b8aeff1414a3bd4770ffd5df63038730915f22bc3fe577b90a25de607291a50ef21dec28295e6a96f0d5c3fe8805215246948e694b709555dde8d280e506b212ac8de4dfd84c237f2bbac70f0e615dce4288560aee31d3c3a8936721921c3c397560f8e6e1d6aab4cdc501ea39c245cc35911712fe6514806f17f14d463bd84ad2c1d22e639b956926a222e425491cd15c94d46ab488b901ae4d42bb7c3c5089958fe187963eaedb18e43ad576b89ce47728f2c6c923c95da62da842eaecf0d64ab457658ea219b49325763802e00741c980dd08995d862fc872aaebf20ac07280cf0342067c257931eaebb0c4c1c152658aa60ff49329326aeb70a7451c428d819a0a7414656a388ae5a8ab9fc3152e7d17262e48714ad630334b5857578bf65d5a737c29d019a39babacc0670532040ababc5ef0b2127be09889eea8ab120ca2a575582b6091ab5ac3052d695146a2882f4aea75d4c520847b18c15d4e23b847514915d46295914aac83075cb20574f810242faba6d0af0eb55d2e3db8810ae93149c246574787fa4994229574588f6119461a5743857e348aba0c2a906dd5cfe04390beae7b019c0b7573b8c120f9ab9cc3fd089d556e240855307fa5574aad524b8aa6492a1d5c3ab09355cde2a983fd2aba1a04325864524155cd606b8a6eae670d649835727884a112a9e8d72727a15cc62f2839d2e5f2034435572d8dfa1e029e8c46527a15cae0679728a26b0ab489a535780de4d5ab94d3d12e4f12bc22057258d9e1c6ab91c3fd28155c860378102aa171f64072882f10a2542c21f56af8aa65574905555baab65aba905c5912192482ab8fc4fd0ab95c761fa93d7819e4f5aa23c7d901ca20bc428950c95d70ff4a23410988ba2bac08455798bb25822a0cc52d283255e2b8dc3c50999599e2949666ae33197c5a6519d8e824672b8bc1150921031e84280c6ae2b476c25084e521c95806b008780ae2716c487c571184b23c02b87cee503e23be2b86d1972e175bf41b45095a2d6183484a8766a7cb012c9f2570984c63c62b83c307150d5c163e9836aae0712e422655558b720ed22b7c56f2af94af62ec92bca7ab0eecaaa885110564f52a0bd41710095c066bd8ee503ea3be2086c11f02195a4e26c9692a50f4a1c8ed56938ffa20148d291cd2d255bfe1a68f3eadfb1ffc3e49272adf7550c35156f982324c32b7bc3671e25493e37b924ead9f04c4b6756f58a1a1e02b79c12722795bc61ac819ea36b1dfcb0891b4addf16c42d791ceaddb010c095483390661f740cd53b1add65afc9d89408add714e431f96bf2dd349143ad56e78d92127ab72c57f0ca55b8e999883d247d5b862c58652a3fb14ac8fe548189a65202b60c6cf2d815816b028756ad8f0dac94e8190ad572dfc5af839916d95a4ea5b9368821b061c08653f3860a2f8a440d3f3086100d6b55803511021ee4b63523989f20642440d6ab2d261ee40bb803511022b44098835324715b2e14f8c50910300d41a993cb0cb62b9c14e89f502ee426408a8c42909b213444056bf8a6e02ec0c856abad5600d462556abad2621bc42880e502ee0d4c0cf8035019a28f2adac045013e56d41275693806a2d12b43c477020558c6b49819e806b00d4b18968723aa28dab43d631006a2cfab18c4d915ca217440395f386a64b4e148836a829f217c083814ea2ef11dc082515b86a64a3a513d2d30ead242615182a90556289a3f9c3151e6500d601a87b989de15b20a7c7b90fe500d601a96ab1172456c1ab9177029e4b040bb8908a2ef532401a91772d5622cc8c587370cb65adc57a51778d9e45dc5434035a99200d29fdc0e31cc11e5e33187969e4b02cc0c84035806a2b4cb658b46806b00d47928b38a1ff18e43ab4f25806a3c949e5874d0ada3d5425d877f0ce62cdc22a8b3a9e4b3c9401a865b168218dc09883070a6a2cf436795f28d970e64b4386ca9e4b2a1c01ac1772d9200d456247db8fb6067201ac035060e43fc7925259903a19cc285850d0896131c3bf50ffa79615b47aa856b097614343bf8673158611545634f518c6e14e405a847303221f343e88827115a58c2792cf510c6e00d4183865b0a7205dc56486cf0eae22ac3e7884303225afc2078f249ea300d41838acc806b00d40bb92589e4b195c7a846cb88aa4fea01acf3f1e660b3c17282e705c63c947588f671dca041c36786cb006a046c87f82c8adbf0d4c06b829f2c155b763f7885ea6db1364572523f8a6248fa932c4bf0a452bee3e9919087530ea4af84aeba6da2152572c52b0abd1e5e3518797088127be1a9829f2471226e932889a93d727ac233847915c927ae4f5845f13dd27c65758afb08c227c29cec4a927395b6e31f80b72812) (ReplayFast.packedGroup 6 0x13645a08ba70ab260d462886cf2676043c37e936d10aa213ca40830102de40cc38d810d103621440889343006e0e5c23f854f028a25d44b881c506ca60e460f84770bbe0f345ef830b108e01fc04187f9026e591c04a878eb07312ec2ea84c707cd60de0598104b06b2e9c3868c4f09b22d04bc6885101ca28e45a08177292e3044a0fc353283d599e1aa9666a2ef01bc8bb51f586aa4cc2314c14d092201bc364912b183d101e31484068b5716ac3944889988e30ac51c908710aa47c426d810f23ea0534180806700de01b460f8bdf2256182c44483eab06713c41f740a38276028ab7ac70d2dea4342bcbc5992f2d60c60c2874d06c20d0ac17c7010ef560b626384b906321cc2c15d0591fd260a613f8fc8b04f14c43679230b04b1cdc91a9368a86302d4a188892b04704e408f94b6a7130c0c08a8073271147ce8f9855eb0431b248f452cf8bb64b3ac0fc6ed277946b68d691bab03b03a40a651e9869a47a2c0dd161032160660eb81d5068d605e20a868707b11e5e0688796b02b292c1508c8e94f30a7453c490994860acc63642a792120a9c5f782ad143d0a9e15282a71491604e6f080e91ad952fea5f8ed69ee7096c7b956e58aea5b92a5fcefb04ae3782a5ed67126a9454e14e8177019a582a829c35702ee1cdc8cb904d8962454a3b8c34d0ee13e7eb49836a9f033e0482690430d0e41127c0d047209e1a4c8294f799ef252fca5e8fd29ef33e047cf82551ef160468188fa103e63f22b48c0c50a8a4212a6bd05b0e324142a4bc35d212119263249496a8c719b4a055433877611840679462a0cf06e43dc47f789ea0c84a19439f8356038a186c30d0fee56ba0b3c0290b2e0f54245839f2e5e179a0acc16702b213327d1d0671f4a167c7d150678b4a1684833537d8376535a96bc66901a24df43ba47718e8214fcbd3876d0ee21b9496b9690b01f20ac8d292f7095a1dd2bb6c5392ed960362a28152b01707041c258098176601e31f8e2eafcf13b4189853f069e586437697db2fcd4be696b86a925f1465639b9194b00b0dcc81e4fb189ea3ec2c01c36125cd600638097a0afff217440391d0a6bf13649af5417a82e0daa426c3550e6e14ac26d97e50abe484c42888530e0e1c148d2918b0ef21d6c3ac86650b3a213436b57fd8d9221cabfac3532fe95fee2568442aff3035c0e28e60afef181c39457f582ee1f6abf9c1b925915fc625d93aa83674d4c2c840a3837213bc05181b2afdf0c1cadb57ed8e1a4eaabf5c70d2f35028e05181aea96f0c648d951d78e6e475c8d29194a7071ff4a5b87d3234a129c9c157e98cc25de2bf3c76b0e561cb42e18744a17704f404090baafcb1c041839196afc7415cbf0cfa12ed309647f4539b8c9a14fc3b6876927361474bb457df86ae5de495a57dd8c961642084c4d707760422bedc6f10b4e1caa425c38b10955f663868784afaf171c87846db8b461b6a442c40d07a60e7236dc48b2236221436d57d58916446c44286d683d71a2421d847c80c307ac0f480610999396e1448e5aafa7374436c8de2afa30044004808caf9f00440048088af9b041c08d41c98b360722b8ec1f3039112ce259956507d10dc679f8f4106e23c72910c4df244148de0de9236a7134e24a575633905603940bb971c916f035c1a9819f116e58caa0ac16d282a05a2930c3572c7a0a7493050fb8d5a185236cc10709161aec08d90fb0db15d2e08d974b0741227e24586bb113d5f2e6d383d520815f2629385290a5a2d9299fc177267e1582be3c4d926811d2e0bb874aaf8b5e94be1d52302015f061b08185274e4274265936f03690b263f187ef2afa15c416440018b320f54000956b0739028e0b8816d00aa00f4051501da03a1c6481257bf80a2009c0748076af7b16542de83d70d261792bafc4652ebd5eee929912caaa300240704dfdaaa237f2a1fc447287d5ee625484af07bd5ede0c2874d23be5ed69b78342ab8b0bb4ae257b382fe554c0a081b4828f137c257814707bd495e2749256915f1cdc1ab81770fb60dac25888aeaf6320ac8d29384af5f14c4b9557618e1e1c2c2c8915d2ec15a8e8d2882b0cd25a8c3ba57ad8c4a18841a157ab8896113c1e380dcaf53328c00881e89f2713d43964f7f9efe3e4c0fe8f6aaaa35ea4aa8825d1c5d5ea6131825f1c2d37f67cf8dfd2aa15e9e3a091c0a7af20ac07293d6af4b14a42388560af470fd422d80d103b64a6c93557a186aa4c1abcfc1b902764cbabc3c0872c695c8623b9720a70b11040ed84ad270913e6232883310a25e1c27c41a18342067c25784b10a061414221922508895e762329785094a511e4289446836704ec0dc81b2af371d343bf5799804e1654209979787aa0e7262fd75318be11e46445795863e55cabc9c5430dd6479abc8c70d27f15e3e15a9267293d426608a9098a8a3514417c578d8a5a157ab95c115116112ae1ab84aaac8b04b42649644ae3f17fc2f987488957469407284aaa88f06840cf84a92e3d20ce41580e52e5512963ec9447105e129422044f98ac2158c27c8832aebf14ac2b05729819e0394415975f06a21e1432e9728aceb5d7c4289674af17005400d80dca21b1bbc273910c814f147c05357898696467aba4c4cf2e9152be26894aeac3b13ccb0e4fb9a4023ee2aacc5332ab1544624095108bbf13742ef535989a2)) (q (ReplayFast.packedGroup 6 0x224c24784af025e0fea929c4450196494a1fdc3970b465a8461a843f07ea0feca39525394722d040598a392eb60402449c30b159a01b45ef806f183e2d0408a95c92436313c18092de8f730c2c5668005187e13545a08115088a032c51c897512e21fec99b885d0b461ecc3dc80b301fe224c035806f00d205e40bd94728f732d041858acd1472001461f87fb10a61f2408a925e800b111406586c914721ee46238005028f11dc2389648800b0c2c56684db16824bd442a885d103647c43d98005185602d4b28400589121b245a0830b159a25d44b884090932222c60f810f00de03fc0a5814d016202bc257812f0266051c00283db0b2e20541d0488b8d920c2c56684990a825dac60f8c4f00de0f82410c1bb0cb51ee636495f1225a043c1cb8445168228e44b989770f72062c89f8c3501b2036cbdd48178376222a3dcd83d147118a6230935c888b1b2431487b9225a043caf883970a762d041858acd147225cc4bb818525ee062c93980b5185612649298c1f186a137c037846107760f6c40b8819104246943cc984d029a4d1c258835106c2314c3348444a5ef06149be8c112be244b40258397147225cc4bb87c90ffe44fc61a9839212d46e61858acd07720efc60f84df2371494e29d848107525ce492590a50b96432289fc7cd104e1f2c40d830b159a2d044448c2b0932307c26f806f08c244fa444c537016a42b23dcc6290d9228e461f87b91822222429f8c510d9e313cbf6853d1856142c5a0830b159a045405a818b0f9620fca578c1f214230d422d8c5324a60c0418192df17bd22263148889269e313a929c30b159a2d043e387cb105647c490d84af0cd24bda444c629187e1b2436791e918a11ee636481bb0f72434462786cf18a2222c1a784bd0ed614840d647b983761b24287853f035a31443678c4f0626455a314cb4106162b3451c8c470a5a136c3dc855d10aa47c44448c3f022a4cdc1cb862906b64d1c25e812d09920534033806f07d2307a314ca39188e1ee45a0830b159a045429684db0aba21548f888530bd630440e3932f025a132c90d95c906020c0c627862917bd0f861f0810f0296053438c81469113612c608835b268e132c44493ab18a5222651c86c906162b3462384db0f722d04296855d10a621548f8984b18220d6c9a3984d0a8230ac2a18c510282132425e818510a246942ab8889189e494c61a96a38e6e5a8ac26c12d097a2d041858acd239e476c1cb810f029a4e4403796499856126460f525392e625dcb24850b080a494c8ed56498ee6592424084530cba4dec3ba8c510e6a611e2a185229113132c264812d097a1b24c23844d061622245665847988e28e43dc8b4106162b3429684db0aba2144c238c349113142c1fe888923b5612e6238a390f722d041858acd0a5a136c2ae885d100e0d940e38185036260e6bad9838ac1b05dcb0658498e6e5baab15c0b30201528e27a831902dd4ad637e8f92a2a702cca0c47b9ac5611dc60f430bb092454c51c94a30f72311c1858c532eb60d54c25847708e2307c6159723256a1974a51830b18a60d5418c91a50ef21dec39b86fd18a21bb47c9584ba9460c2c62983552eb62d043dc8c470a5a158442e880706d5612651c8b410f72311c1858c530a5a30d4ba2856110a2611e334983581a25ec28a9c7b9188e0c2c62994a3189e5d6c1aa8f9e8f7328e43dc81b9174e2d041858c5329460d5c8a9577782ee0d5c0c887c701ca4694a1384b126613d0e1e5839908da37a4a018f42a94730442518c47037a1ee299cc63f26714d2626e86cf2945128e9a484a318215486041816e89472d042968a390946307ca90887cacd70334b78558b8996562a251c4a3168214b4b15855d2a4321441858c532c0658f45d347938de6495a251d521168214b4c23830b18a6153425484a3094e135c26c84cf183e313c61f962b2eee314439b87930ac20fcc428960301ca46945d3942d0eea30d432e966aaeef2d04bbb95611f0630acbc9c397021e4e42b15c4712e8a429c6155521ac062e9c42987d5168214b41858c530abe12a41ac9426a69330445a0852d308e0c2c629934918a21cdcb019465174d4d2651c9521189e4d24bc98c3eaa432d04296830b18a613642af952110a14d261889348aa4358acc1a53499682611c26780cb0a5a54841a8960326922e9ac23cb4102ee60d6b018ba6aa432d04c1a817502ee54845d35835899e2d04065852d0616314c1a78385036e60d45d35843821e4932c1ac35926934d240cf430b861660d4b018c10b06b0c2c09d9835188e28e40c28361036a032cc218c1f08ee5d6c5a0852d308b02ccc205843968260d4623830b27561c34627975b3086499c5ef5843aeb62d04c1a8c4706164eac3868c4f10de2174403813b06c2061484e8711098e12ec3a6897312ee021cc219831068e0dbc18082d9217d610e315943b07dd499e437830524cd6106be18560b07f0dbc08183012e7960f60598b40b077032c07581b530730d441b55835afe60c2a64dd41f19365ac2185cba7061660d4608542182ee02d422d9420b06b2d048ea8a3886170c2c62381bd06220d24b2a430b861645c46088b41174e1fe61a9878f82ee14b42efc7d325a50c2e5d3830b187e28e43868c4f168205dc24e8c51079b4db442987c9168214b4792430b947212ec265870d189e) (q (ReplayFast.packedGroup 6 0x21143e8818a97bf49f4628497589da0c2c5668b41021e045461f853b2385205e5a0806906162b344ba8a3906162b3440b8c11060e2d041ef8c2b016a00140c587cb109e47c49ce94fa92eb04544b8d301187d0f7e1ef8c3f12e201a21efca3906162b3403492e5183e01bc26f853d102e30440028b410a660454b8b93031082211441f84af0c2e1e6445383df029617541808307189e13b40a9873118a21c344398c5292e7001451c830b159a2d04980856b187e06ec8d08ba692e3138c84d4817902e2e9c51c8b4106162b3400291a1187e22569808068904302d4b1987a9285d205e034800516820c2c5668a390376480c25e812d102e314429c8821187e045426a84912606211403787d1183e4ba492f8c2a904320840344819815e1e2440583a080d32064002830b159a2d04623852d09b64bd442985eb2e2e30fc3e4834900d2043c9399049079b001437986f7189e45a462840699032311c1858acd16824bd442980050a5a136c2f59717187e01a461583491472222c62788950dee31448b4850507992256002904891171bccbb5481986162b345a08c4725ea214c8c587c910322d04296800514720d3462880b33035206618587bd838e3cfa034c30b159a2d0462392f510a2039451c93c9000a0c2c5668b41188e14b426d92f510a617acb8b8c3f00d228e441287bd28621bdc31f8c508f7b1ef4002830b159a2d04623852d09b64bd442985eb2e2e30fc51c810f2206539462847bf881203123decba706162b3451c8c1f00de1ef43df803b1b691efe5d3830b159a2d0462392f510ba1ecc51c8c1f00de547ca7880b51bd2071c1ad82751c691ef651c8b41016a10241858acd188e4bd442e87b3183e01bca78951f0f7a032c4b98977018246c46f481c706b64d1a3deca3906162b3460f806f002200240458d57013e362a034ca39168202d42048c47000a0c2c5668069183e01bc71f8db30076022c222c011018101a6002830b159a2d0429684db25ea214c2f59717187e28e4272806918a2150c8ed9793239d01a61858acd168214b497a8853147220943e480690a065932034d6bf168100165a0830b159a28e40028ba7026205dc03484450f7a311c29692f510a2214c07287c9033603a40c847bd94720c2c566844500de307c0338069000a2e9c36487bd25ca30aa3decb4102ee0c2c56680b50f7a30fc08a84d5112a00f41cb87c72d4258cc61a47bd968202d429b817706162b3409895f1225a0e5c0879391249a1f543e6913f0336209c61a80cb082e0fcc850444580d22d040028ba702ee0c2c56681310d9228e42228c3f0f7a30ac29b80b50f7e57c48968397021e4e4492687d510321f3489f819b104e30d4065841723720fcc84f47bf94722d043de8c2b016a14dc0348005174e05dc1858acd188e3e3497a47bd947200145d38069088a30fc1858acd02621b245a08499183e137c3de814d021e44b44458c47103653623deca39000a2e9c5a0817706162b3409887bd01ca4ed2222cb4102ee0c2c56681310a66045426a814d0f7a1efc8f880e50f9217ac42a942d007a493424792f5186a02b46158397188e0ff429e843080d32d040028ba702ee0c2c56681310d9228e40348445187e045426a814d0f7a1efc07287c9033603b401e444594721b240a383fba602311a034cb4102ee0c2c566813100de03dc0788c1f03361f543e4803d187e051c24c8c471856610c896403d8a6604540c640058d9228e41858acd000a30fc1fd803d00ce01ac037806d00d203dc60f8bdf088a31443678c4f062e13c49794445983e11149578c46888b0c2c56684d5168204544ba897108e21114a6847ad8c1660ca222c5330f9217ac0c6848f02f205ec2d19472807b0fec0028c3f088a28e401e8c110f5a31446658c470a7e06ec2b54ccb88ee11c4ba28c1f18560ff4a05818506b61d1c1a597b48f5b0c2c56684d51682045436486cf189e0c4c3dc8c4708ee1eb460f8c5309e24a423dcc4ed037615b23d6c73706162b3423b84712e8a2b9460f8c2b07fa214442a940b234a47c432e933c807b0fec1858acd000a30fc26a8b41022a14cc3648a39007a31443678c4f0f5a311c23b8ae5183e47cc429830106061ee45ef8c530e1a44aa3d6cb4106162b3408a87ad02961efc3dc97ed18a51eb61858acd09aa2d0408a83012c2a314c3dc87bf0f5a05323dccb4106162b3426a81150a661f242f5918b0316123cb0780ad016a0e5c319843318551eb625888b323e900f61b283fb16820c2c5668005187e04542228a393042311c0e384712e8a30ac06c80db07fa57f42438ceb199600f4b2343fb947211140028c3f0f72311c1fd87ad18222d041858acd022a032c5a082a90166040c449d28103151eb636481bb0f5a307c449921d18a1224e5a0830b159a045436486cf189e0c4c868872b0a7a17548c48c2a8f5b06ec36484eb102e31443678c4f0626455c90143fb8f72311c0028c3f0d9228e41858acd00de01b460f8bdf09d60fec608830f102e314436792df189d0fee51c830b159a01bc60f806900ce1ee46238005187e13545a081150a66111406586c912ea25c41fd92530f521eac3d6882b0bd647c42478893072e168c257812f2d4251d461a931f03190fee1858acd00de307c034806b00ce13545a081150a661b244ba89710f8e1f2c41591f1107e) (ReplayFast.packedGroup 6 0x1e6c1648efd05ae3c02164c10705911cce7918ab51da91b5e7918ed51aee35ac36b873303de08bc10c822b1e0e3b9c77f8ddf1e062ad402685b91caa3c2c38c83b521ca150492b8e9f2ed6052457683d71e093d5e083830c9cab01342dc83b509124f9416f8e9f1dfa00a40a481072f9a0b243da4ddf8dae3c8c76a8733045e3c1c6bb85951e0235ac1ea802d0f770bb41778e9f1e161eec88d47339e463b5431990d91e061ccc78385ad2b6207844438ddf00920bbc2098e9f1e161eec88247339e463b543998ab585da3c02399cd771ad63c8c76a90d91e060f5401686331d3e1ccc4438ddf2f321eee1778f571e151cce86c8f030b3e59b4785911b1eae3c0236bcd771ad63c8c76a863323123bec8af8f010dae56c486c8f071e060bb417183d5042a3a7c77f816902922ad236bcf231daa3c0417681ef1e463b54319918922be011478082ef1e1616746bb8d6b1d3e00a472a8f032aaa122416b82e31dfa3bfc08386bb0292046c3da87bb05921ccc77386d7043e49ba72acf231daa3c041778f0b1caa3d5e16382d71df939560148f231daa3c041778f0b0b3a446c88283d50c7e3c1c1198eff05ae052436c8efc9aef3c8c76a8633007e56ac78385951aee462477d915f1e023d5c10e8ee704e239527abc2ef1e1656ac78390d91e060b5c17682e31dfa3a7c77f86bb006e1c64bea83d11e0935de7918ed5007e18cc753822d0b6e16e47858f031e62221c6ef82d705da35da7a5c23705713d1e0458f45802202fa798d7d1017d3cbe204839c9e5308949044f2780f2014472ad4111ca93c8e12c8f0c9d5b3b6412c8efe95f31f8cabe4887a4ea379a3f3c48b1e991e46b888f3a8b271ab4889411d95f21f9c8fa879124ea221cad5822d1d4e0bbc86c82ed05ae0b8c2c9811d04b63c2c7818d779d3e3bf424582c710c104767a38f5f1d5a3c8c79780330239221e6bb825b1ad51e463f391f50b663a9c6bd411d89161aec08382c70dae0e8444380bb0f220472753c03f2bd5388e02094288fcf1f9c57ccf0d04ae3b9257ac40f01ee29423f3d1f51eae4f7c57c871715ea49d479a85b31c46012417981e11e7a07bc10c822f0b463bbc3f38f389c473d5c9ef8af51e6a019c7528f3105d63c9c0b492de95eb2bd457c8f5723ea0bb471182e305de1cac356822f2b460d3c32b4e2385de096c75693df1e8e46e47af4af59e020bb47118eff1e023d5c9ef8f0300ce3a7c0b4814905de2bd47854e239e0247d4115837905711f9e2de83d50fcd2be68fa8e2325e63d5c9ef806724ee43ec79a8f4b1e8a0bb41718ea702d23ca40a4871915f143ee8fa8e2325e616cc7ab92f5009243ec17681e11e7a3ce40f782190b460f5477785bd0fcf55f43f385e6a5eb3cc475852f38d5a08bc81d4af995f202dc4f94f3180ce46e479e82e302d23cc496fc14913db27b405b80bb13c527b64f680b315192bd62458a35016e2bd27abcf5724ef0bbc79f4f57a3ea3d5c93b927525be494e92980b3016e2daa96fc4e725be127c86c804d275e4bbe115872aa5bf16cc02481e105d208bc39552779eae49dc92991f525be150c711865705c6516296fc2ed2e293d5e8fa90fb1eae49de07b8f54a1f7012417692750b660784174822f1e4e3ce438c8f3c9eaf47d487d8e229e5f3d7c7978f56a4eb3cec12d8f00a1f743ec115822f1e673d9c7ad87191e6543ee38b90d9093e139487d8f4d1eb63d541ea840f14a149be38c8f06a4a7298c05d8a0aa47303146f9522ba456377c1288ddaa45709741298ed4a41b094c78051f5818a47ce6f98f1d04a63c328e1c5870cb146e62458b65946a02cc05b8b64a3134624130825b1df5462678482531e31457e6f08ded04aa377a080c0cf02ee02cc15481010f521eac9eb87c9247144fe400881b23e244aebdc9220a2070454916509f82ee507a824c73522bd3e360bb852d2e0938fe86c849e9b670d5cbbc4d8b8fba22ec3ec882f019e197c9c24cebacd605cc9064ccb89d65184a0548679dd23b5c0fa8d6c80d701ac4334c53838e071409d934698a30d5cc12417189ea05c2627c3bb08c21102623c3f52c9905c61908170987f1c3493a4c35ad260db2615c4d30d9e1c049154c1f8a72530a608c293306d2f7e29680b3055261025d3c115091d2d062a184811f061bacab0876700964404a144acd86ae4a3a51cc29106dd25d6367933a92e70d444b8c70d274d225629d84e30de657c42d592ee867f04c40bb8357067d1ee6966875a87f71f343e88827115a1d6c3ab85012d1d0f36b5f85052d6d0c2e189929080d30ce49bb4005800a2d041858acd00d2224444c918b239a46ec62383cd18a214e43ac8505114a25c21e6c30b159a2d040348899239a46ec62388910bd6001493e8c4f09c225c40a3c5332e2d01a60028b4106162b340348c470f7230441e68c3f0a66045426a9717114a211441f85050f32229c0a3875917be313a1e6c06907f5051e183939d2b9101a6034800516820c2c5668a390a5a136c23b84712376307c61588530f9217acb8b8c3f028e44f493b83cc8f73001451c830b159a2d0444a87b9189d22560028b4106162b34270930112e630fc292853f2e2e22946288817907e141499547b98f724c045d391a1187d0f7e937814a80d3205c6278a3916820f7c61580b500d200141858acd12ea225461f84d52966))))) (q (q (q (ReplayFast.packedGroup 6 0x3aae1a997ae9d530d4c3994ea3819e11841dd8131216e4882750c13123313a7e29e92369d3b02d46dd4e9b83a607441204e578a66496a72ac4c70e164e0203dc4d1073211541dd807a9ca3045403794af1be35b0ca8f4d6782ee03346b34deb82ee22923aed4090eb91ba630286e89bcb05dca038de3a28e0672374c4f52ae6131c39583e707de1bac37494569bbf42c49524ddd8a8a524a6e8c50d0c613636779820d1da5360e067950b2f0a511a6bec70f0bda1cc26bbc70f0e1635da6bccd791fe63efc0f88f909af335e47c281f91ed935e60f982051f6535de35c94390d6d35ce8e3814c9adf36346c181f11af9107e3a19111083d35ae376945d0711068e0d18459095e508a6b4c02d2f2d359e15080b52c61358ebe0834d3061356e2fd9780956b005c01081432801220e03783bb01a21184081929b088121c638684f12e3e1cc240ecfc104123eb2408c19b10a21efe254855c8f771c34bec94410f011e2e2aa959f298a14649f4473382ee135484c46d98a82556a36bc5a90df6160430946d589b601b414c846501a2040c3d487af1056215ca8646418a665caa2f3c1772865178e29b94208bc3207433985718a1a4fa21bcc29d065319a4bd1430d8b4e1a9c3294167864e0ca489040798c3e1aa49aa40758c3e5512014d7ab01c50096023912480073c8c77280251e9a0de40b3800304aa3c8c78e85b905ae43640f782ef05da3a9c11780291e9e3cac78f8f531b6a3aa438c81491ead00a686c8219045e16e475382d703de0bbc176861d0ae23aac7ac8f211aea3cb477981490052041c2ce82c900a621c43cd87b500ea0c3403c811b08f211b436786408ae3436410c85b91d4e0b5c0f782ef05da1a4c2b88883156a3a7477b8eeb07ae17a443487ef2b4115c6349859503de16f40e58d711ac635e46b787192dba178a0e5c5bd00a6072a1bcc0250006095479a8f130b72436475381ef045e08646b98f391dde16f40298f3703975ef443487e303950b1e0a4802900f1059e012800304aa3c8c0b38edb1e6a3c4c11590d8804b3c8c79f802502cf0b8c77240259e463b940b380251e7e0b1c17682ef1eb23cb40168eab02920de416b8f2086f3122c2cf8378858f059c0168f3f0b3e000c12d825505da15c46f28dd102920bbc16b8df11bc6122cbe98107058d15c6176802d0b3e56c4177822f05ae3c447508f1b1e1e05242458379820e1b64163c63f2e95059e0128f3f0006096c12a8d6902ce35b46a595d31ae9059ead58deb05de3d6417682d71d560b1c79040259e7e000c12d82551e4600941e583d50ae2059c1718ed71ace0de47a5457185da3b5c6ed8d67008602fca0897d11ca209f44414167804a0f541e5800304b6095479181671d36358c7518dd11d4208b401f968101220234a0a8eaf00ae13d438c8e9d074308045f041679e463b9401283d507963cfc001825b04aa0bbc0b38f1b1af20e846f84167804a0f541e5800304b609540b38d711e2237941d0c22d007e3cc20b3cf3f05ae00941e883d50796000c12d81671bd21c642458045058e35bc116808d0122505402b813d236613a436b8eea858f122c01b859f058e1efc1d04167804a0f4400182551e29009679f800304aa3c8c0128ed705de0bb41718f1b1d42059c7884025804a3cfc1a482b882cf1c642f040258006096c7918167004a00b42b888830bce376ca08827d1ca1179e2b8888304b608b413e87ba8ae3096c12a8ed71ada0874408827d1dd1059e79f800304aa3c8c0b385710b7a1b5476b8ee9043608741778f110bce35b236ac1670b7a15c479f8f2311061ccc11582191dda0bbc36a8ef68e673c8c001825504b63cfc0b387330b7a220c028857103de167c76982211d5a1e2c4428edc8f1720543d0807902923a6c17886d51dc51cce3998ee50b7a08646ee878b1ca51cce2de85711dae204477487bb04360bbc78885e78daa3c6a0b3c1ef1e7e000c12d82551e46356c39985e71dae204477487bb04360bbc7888f1b0e32059c1768ea08bcf356c39981ef1e7e167c001825b1ad2086455a8ddd1ca6179c022809b10d6030c4068f2e9ad33c8c7724d5b9e7e167c001825b04aa3c8c13e8d5b10d620341ce84091ad235ac10c80c51bb535ae0628ddc9ad3000c12a8f1c9ab707bc2cf85e71ab63b5c774821b05de3c4438c8f1a9ab73b9455ac22b04323bb438c82ef1ded220e4418d690432359a441c223045a3b4a408ced71bc2395c01f94108e6707bc001825b04aa3c8c13e87330f763c741168ee48f77359c6a58d5b0f170114a0847338e662be443447338b3e179431d979715f2202a2f0c0370b3e1eec36d97d5102618e42b8886d0bc11b5e1008c008dab1c642cf802d042e1b5c1ce863f0c761b5444185e88daf2044409878b10da1b5431c85e880073c040018f030b3e1b5c1e58f230e663b523ddc03722351cce3dd82ed006e3a7a001c6d707963c8c76a85b921b207bc55a8eff0e6635acad58ea7043a3c1c77d8ee70b2a1a542de85e51e0221a417782d70fc61fbc7858efd0d76000a399cab51dfe3c8c76a87331e160bbc7804ab59e463b541718f008e673c8c76a804d21b207bc36b83cb0c661ccc7738219043e462477d8f0722be1a5438c8f010bd20bb44368e9f0f3e00a40a48f268e673c8c76a90d903de1b5c1e580530e663a7c014814900f2) (ReplayFast.packedGroup 6 0xe3400b801d01be23344b2839108ca51fc49d80cf1d0e39641c895610ab207148b984a52b9524ee3a98391001e007449f894512760e640608e39120d0e364b288cd08ca0e441c989dd1b061d4c4ed80cf127e252449b8945071a0ad497a87fb129e24ec42b865f09e20f9c43d944293b7005c00e80df12ca276c4664d83802e007406f8965119a11942c4857b0ca2360c386874d01a23a2c71e8949137e14a49e84e3d88ca38f4b3a84f906a25aa271ec93f0c6e25326c1c57b0b12194400b801d01be25942328d83267e4b8474780cf1291277600b801d01be2594466846522e6276c06789492372253a4edc4651d1d1dde4be8739119a259400e80170eee0614bf689dd2c060d6c71e89db01c206d425e958a93b711944f089c31206276c29492ed0cbe4c7271ec7771c7a260a726c3492eb938f61ad945e93bb25f439c97ed0eee259446684650722003c1c9801d13ba264c4d385292ac22664060890f099e02d42ae885310ba20943d988892b9a263c2788e3d0c0a0fb403393b69c7b26ac4b285890b0619e44cf865f1c7927764be87392fda2594466800f0b1200742c180c11e1619e44ee896308ca39348cc49dd801e00740608465138a277449680b50cc638f2785c97d0e724de41c89561119a5fb43bb896508ca0e4c8d9915f138a24b43fd885310ba20943d988892b9613c430283ed00ce3c2a8d9c97d26f21ce41c895612f9223344b284650ac221448d99834a6f325f439c877713054cfe4f091b913b544ae14e97a29ca7182c0444e4d816a19a471e4d83937e46e44e2477792ca2334bf689631316119429585612d462142252c0d70cd20d6425281a08e7323344be85591c9a1ce43bb8e531316360c4b2866909f1360e2ac87390eee394c4b28465129e360c4a4865f22564cbe2b0931db06a2142729d1730389360ea3f893b09ae11940688669189e20ac42887fb15ca25123bbc017003a1ce400780210eee04b4b10896501a211942ac800f0042007400b912b267e1c8a3bbc9650e72034400b801d01be160c0f68e530b1257ec3418e5d0cc611943348287129e27746c1947f136d1ce64b2801d002e04ec39c80e1265d1ce61ca84832bfa260c3bb919b13150ef626784650ac221744038853231617ac428882b091a4c743ac8757006e1414280873b0e72167caea983b2ace10fc1de884aa0930e442a091cf209242623bbd60308ca1564895856110a246942ab84f50276500437e87370eee0d4462980cb08ca003c010801d002e1c8c5ef895ea413043cb9e4e4d91d225f47269127001e00840958017011600744b0872312d601bc9044e4d92fa51fc00284db12ca11944be85591c9a44ac2ae8851038e45cc4c5865f306939360078021003a005c893812b1c9a1c8c9bbc11512d5393600e801701c225940688e4ca6bb0d44a13535581ae5bc29a8c00f0042007400b9620a67b214c3e4925aa24f0e4489353378e6e5d32419c13102ee512a408c52d02ee119406784a51066204292dc52d24b54cae36781bd1ecd272636789c8a62b150c1c89314923b116cb2d4821923a28d44d8806f10414ca64e786cf13c14c7e4e586cf13b54c6636789b4a5ef119423188d6a4ef1b3c93b52978722003c1c9801709d649d494b52f588c61fec42a881b10a6209429384d707760fd41cc981727a94bce1c886f72be14b7e0678e9891c7254c47152c39fd2401c12a9056a5371504839529781120fa2941d58505e657c293bc75923164b0a93ac391072613acb9d526f801e0e5400e853d21364b9427180bf1101254e037806d12a5483e07081b4a41304546b24469899e11a28e3c90300de26d28dcc9650b12160c342865f0cf241ea1c6c38d27d546ce3348964a28f4fb4a1349458722003c010801d002e2514ab0961ea25744ac48f85390a66451a895c52b22553a760678e9ca25714b4293912aa33704ecafd5199801e008400e80170e454626276909aa2bf0e444e7956113c1451e1c889d52ac22722895c391001e008400e80171236558449451258d920c04b0a511b86065b32881c3912205444e29f91118e8e4262881c6f32be143ee0878543265142de9d58ab4a1631bcc78350998aae0614a2a497589b225d2783c4e91e0d389e2a884ed28011e463c88eda9c1f05dca324d2186b234826fdcdfb1c1e09647135095af8615727fad5232e4103fe0c880ff1fe705d49dc4fc1817602cc5334fbfa1da474a7d9c4ed0e513eb60758e829f2301240f04f31869e3cc27c2c7c725493db626885d92e493d660758d4a9eaf001caa84d6b862635aa7a9cae5094e4cc27a7c2eb2a6a078279bd29725053cc618983889e5f08147dd4f2b847e51ec1244f278a8a492a791c29f1dc52d063a38b409acf11cc6b34f21869a467a78fc741212927be0bb89ee91330eec22f865f29f24de244bc06f0bb211e490788971132185c3e1912a9e3707cc7fa4f1582e659aa6efcddf2f493c3e05a97a52162062a785c29d2a3d3c1e093849e9b6736cc8cd4f05af6e4d1a780c12711153bfe276977c9b17119c6c54efd88da02d464d4efba34a20ac32f846726a13bde1b281be9043116c4104171810e05c26c5c3571b153baec138a349b17197c6c580cf03413b9e15f8f1c9dc748d43bc4edd860e440a76ac3570e653abe29984df26322e9a756c4ed244e18148be853b2939)) (q (ReplayFast.packedGroup 6 0x160c34186691b6e420483d906d07a627723fdd3510aae0e3438b813b0ff60ef42779682877b0ef44b747fb92924d4227bc82d116a22621ded351077a580c27b478386024ada27bc7fb071a15642ab871712ca007400b835b118a13dc07093470f0625842658349270e237c1c690b72651237e2c4801d030a1d1c6f747838f06231646f835b030a0e4400e8017118a0df40709347097a26bc24d88df118a0df41ad8185072226b48e789af8a1a38e2462c35b030a1fec1c8801d002e03849a384bd0692389c46291cf135a126a462c00f002e022c1c88541248226bc6da88c505aa0b4c24f48c5802e160c0f6800f011635e479588c49c4f360c28692412b8a0b7c24f4d83a39e0bcc24d49b785ba0b7c25048df86b6007400b80e129b922264dd86cf13851fee4db86c90722003c010801d002e1fec2728499093e043c46687231e1e258a3fdc9b7071a25943fd846508ae4bdc51a88d52bb61b3c46d47fb921a1fec4db88cd2376214c412852d0d920e34444896b0d9e260a444c349072a120cafe896312ca0fd405a93d28ff726dc1c68965001e0e542418021003a22fc2328d8311f21b3c3fd890310a657f441288f5018204ac46f8889016a37662458dd89b071b241c884e50932127c46f88f513c3043c78749b78f060d24272835b030a0e442c4801d136e2784a9d849a93c30d2417094a8936f0d241c88589003a54ec8e749ad86920b8419e8341003a18b23c1c38d11d213644b5890d08bb045499d43bda6a20e342ab871712ca1e0c1de845d1356394c47688bd121e46ec42891a50cd2360a22ec783071a0ef44b285890b06389c496886f10ba201c7438905060e0dbc1b489ad09ca26dc341845d04ee41ea4d6c92d10de22f44f08905060e214c8c5852b209226b44e24e87871a155c38b8e53827613a4b414e27877a22f41c689651c4e21449b6886f1251389e8d28777130522f62a19110877b0e3471383bd0b1a1c5c2bd91110df61e0c7298999134e1b3c45e4e53871a1c044b28e531d0e24a2729c38d1c7b0d549af4e27877a426439a838d22221e0c4f0932922d122f64b285890b06389a1dec5250f0606142ac838d0e2e259400785890b1a008400e85830af6005c45e86fb0a8e10241de8e531d1224a471e891a9d131c04743c86f10a2469472ec66906aa1dea729c965071a06143c18525117a15642a38409077a163438b857b0df616242c18999134e38f63678e278d0619a484048bd92be0e5424195fd0f06262c4b1838d0e02599c4b243bd935622f44e789e1265224b46eb813b077a23726ebc9ab139e27844968edd1209362e2458ed09b071c049bd877b06aa269a4eed3191361254e62994dc8f0724344a987830e9a4264292838d09b2157c4b2896b0a82257c4b18307135b0fd422b885d100e214441591ad06de09dc13a81da8f071d3484c8525071a13642af88530bd61e0c4a9923d1305254e474894986c2061400e80170276483a471c6cf0ead1e0e3a690990a4a0d840c2838d09b225949d58783099619740da80cb0abe214441594cd072a120cafe89628eef19a49bd47398e02491c43945e786aa609a044c4eb0722003c1c98017279649d41f481bd01110e361c6935112fa1ce44b2877711c6254c4d5870d12e25e6c4a48e2706a21974a3f812d121e263c2f388d092a7238c4be91731315238e39c838d12fa25942c4801d0b06005c3b989dd0a7a360c4d680df11c619e433480d71d19238e4be89dd1b06375c6c5800f002e1ce40de808b003a14f4060838d01be25944d6850f0a1a160c1a48e3903da0ddcaf28db5118a238c45f80cf2ad1238e4a9807311a5231647188c49c73162400e8def849e0d0a6ebc01d002e0e3406f877312ca19a44b28dd701ae39726ebc5890b061a0a6c5c73913ba14fc2bd85890a7a25f4a3f86510ee6160c33c8d83071a2594007801d002e037c0608d8b1bae197c49189bf1d3a235a6ebc3911cba3d747a48def019e104c46a4d8b89da0e440078393002e06f46c549ad89da0e440078393002e4c840de89ad1b170f9c72983e8935b362c46a84611359362e22d845511a5360e39c89dd0a7625943bb88d1019e005c1c6801d01be1ce44be83911b064624a3f898f2b9a3a226c1c77312ca16242c1899f0cf2197c74b49dd92fa4d3c39c49db89aa14cc3ea87d70bd647c4b8b91252435253e2a88395090614fc9d0477792fa1ce44b2800f0042007400b87772c8e25244c58d8b119925264be85890b061c3433e979a8eef46244b1947f12c21154a3f89612312258c1c89103217225aa0cfc177033d0e361c6896f12fa1ddc4a481b9119a440c1c8800f003a253c46f88ff11f24624a3f80c111ea5254478494fa33223340078021220604ac1c8801d000a25ac8c4947f022a03044b18dd712c125264be8777220625942c485830d0a5fb433c898b0cbe003c0dc802102563b44474937712191dde4be88cd21a2003c00e853d0182466490c89628e730e344b7443daf625dca1c6c73912fa25944668777071a03444a4865d12ca119421e870d274e0d44bce893f129a532c9ed975e887b19744b2846509f224fc4a6894f0e6e10f24a4c46512922534bf584a513c125264a497eb1315252623284a50e6e119449f8669087b14a41fa843d301e1dd442884a70ab925168e6975e927739040759016871b) (q (ReplayFast.packedGroup 6 0x5f5c66fc27919bd33a612e8cec83a7074c129936f1a3933960f88d0a83a7074c1298d1d19ca10dc12e8cfa99cb074c138825d19c5074e1298d1d03a60b8c6728d1526de3a32672c21b2b3d074e1298d1d03a64dbc21b8ce504e2344a0e9c2531a3a18ac1808e8903b209849b78ce9049e0c9419780111a6e339c0e982711a2933a61298d1d26de33a421b8d189d1b09c46734ce984de09c46744e8984a634749b7843704ba338c1388cfa9d0f09746804e75806200bc67642418482092402b93169ccf16ec1098719220d074e319861f03a5397e10e95949a1707f46844ccf999e0b8c66841d3890a120c0e985cd03d216440ef82fb0b5e342a670c0eb19c1394eb9785e49c730104b894e278b3607dc2de85e49c27142425a85649c0f1aa430f867c9c07014407780769bff12d4b3447e183ea00ac0a487e12e39203e078840d101d37d68008e1704b63f4a6f7cdef04ba09841298f7a9bdf37bc6ff82511c2537be12a825f1be9376e12e82611a1533ae0bb873719d5375e2ba85770cf5327e23b847b193d36fe00b801d01b936de268922e9b175a5c07e4c9d993a11cc2378a54993b294423d8c9c9af305dcb054c9b88da326a6b7c50b089531466288e3b20d210448354af587a62bd2628cc5120f2103c7234c51881a104c72049f1814a03721b6c36d229e1de21cfc377073e06ac4f881c5188f49641b14ba798ca0e646424ae7916e07124f8c377057d20d619b95de901f22141e9880f106a07aa4eec10b0255158e2b1852b2e99275e91594be93a30614a1a49cf819a5cd22d5c3af283616aa4e5c52b09b2469c9bd49c98d9e5b124e2c2ad2c55235e46b899f0542234246bc29f053a235a36dc357270500de01b86da93870d84bdb4001805a00022dac5450b691166150845888bb133c22e46798a6a19e24dfc5392c1d01ee297807a937713545d348858b3e2212234c52908d126d63868fb2861b187c186414789aa051a201c40328c5089e113959a91b70e5446d40358ea600d24d8d5ed0111029e28b80a68c5f02ac31749af8a8244324d6d5d7011125de878857f225125960448fb8929f13749ab49498e9a46d2482c38b28e916d6aed85b491ff14d49a2445981a258ea03ec45900f923e629495d891eb154cba348f188e644d246fc9eb13e123760c490d691b75d8c04448d58eea489462742438482058c12148d38a5a451a462c4712f8922a629b88a90a061404b7492a4915314dc05a841b2766209c28288a90eb5230e0bb8f24917f20148e6949e917300eca08488985de38fa1dbc047076e10aca76942890cf097c1308dda903b219c444881d1da522260fd81f91add0eae2a083aa9043403c812481d840a3bb23fdc81d0ff63dfc0fc82011f0d2076410881d040a08347da48219ed63da41098f6e8ff707c40fb8f1a8e9736840fa8f968e2b115c535413f83aa002400e80a5027d19e622d8c468b07160c7e782791ccd160e13982711d2513e613084f904e609c46e544f99c0e09e46df448f9c06387c1448dc0871b3edc80f82891ce906a65da86cf17710636296874a81870d548ca40b18a6602c408c818c80675064019848e81130e348cc896503520224061886f10a203940bb895f01ae5b62080c2a324cd030e4b789650352030c8cc88cd130614e4a10926f12c50226044896f0186260c080898b035222e44b24101820206a44b2965d0cba13e44664101811225ba06fc9c913a902262c680c30af60e3438b808926021bea044c0c3130625941c681a901861fec4108017032e007404480df0af61b3c080965d25ca558c96f88d720fe2352080c38d12ca06a406187fb10421b3c00b8197003a1c5c04480df09d615442c4858d0b0615ec38a8679156a06f49748e5f1ec6040432880cf1ebe18dc46b4821872257c44b547fb872257c44b580c313060e340d480c32332259499583912be21fec47889dd1362468446947fb872257c43fd882124de2222410c82124de23d48d088d490430e44af8926f13751fee1c895f115ce1fec4b58455001e0e44af8802102560e64a128ec7016a045445f47fb8812208436787fa9043208447c4101937e197c4e240e785223142061c0e7020206a40cb8965003a005c06f80c32bc6576c46288db1199030e061890f2f12245a061c00f003a102406188c3019e02dc6e748db819e373a073c1a9032e0d9445b80e6918b02cca0e48b78a7e15ac9c984a589de06fa1dec17707ea115c45b40e7803a06a40cb801701ce25941b281972ff104060d48965077a25dc48688cd08ce04021dec95f094a06a4a4b83bd12c912962c48583292e19e41a587470352231425289d70a7e5464496876b25e6241446e86c92342273a462c9d10a7e54643b592f311fe248c46b86c92342272a252c9650cbe0d2c82c43bd877a2374af484f8877b4bdc25241a983520ef2416c0d11d051fee48188db125227344e189b5238e116c1dd83991d5d06a61c693510ff620b40d488b5897a15b239cd0811b1641b2391c4cb275506a62658185129e06a445a93a711d2260c4c5830709c20e440078021003a005c3918edd0e725a344b5482da6a2007400b882d06c203849a3482da6a220b445a920312bd22d60dd895e905b0e3438b93510aae5a0c27184eb0ff6003c00b808b06ca4d440c2894f071a375c2c687170af61bec4b283910b12) (ReplayFast.packedGroup 6 0x1bc89f836e9f7318bc41a4fb7a1ca360a7dac6610cc632fa0b5c4ef037204ec0b54fb38a7a492a7cbcda71f42083c8284f959c66415c7c5c25b1fd137eebe4855e83e307c43fd4d0d9a1a3f7c6fd82571f293e26044855328a93e1e3a38df523cd031e24094e9018d3dfe02985bd29a908267728f5b04123c727bec4b90976174a7bdd01d1fed3cbe3a383449db30e5476c4df58a1e0d126ced007040b37d47f441f19b3a0814ad38f2f1fee07c47e14f2f83e63cba6cecf971f1608440fc8d812b4e3dc2102cf7b1b4208146ce4f7b841650aa7bbcfe92d12401a7b9c393072a112c0444f6f846656c27b5c2cb22153da605d8ac49ec73d4c2254f5fa3de4b6a7a9d36f1e9350f42264f1b862651b278cd4a703c11b8e37185909e1704c49218147060220ec1c180e526b93c262978db69dc319ac35a4edf8d6a170435c46e38a861d0c371876a9db30e4c226808893730d2c4dc4ed78dda5232708d0051c62094c7f34df584a638ca12acdf504aa38441298e2e9c233f9412ac26104aa3842769c5751d8f15dc3414eaf8902611a74ed70f1e393a4e27a8d7d22ba5d847c94ded80063a4c6f68f189d27000c7844ded84a23b82433ce9310ce3b8412e8dec9d273b5cb848de09bdf0a946b64d2b9bde34aa746c54309413a1e128825d1c29382e7438f8a9bef187c35391309a5734ac6fb82631ee537de6fb82591c153a2600c800b017d3a1e7ec82571c4139d67008f8b04a63df2733c28f01f603bcab44e5f8aea4dc26edc35d070d183e8b9835d0c1e43d438987849b1b376c6c68eec9bb7376c79681f31dbd376e0fb82011db1234e09884db11a52e5e0378b968d4b11ec3524d77830a0d0a6a3c6632f4516062c0910e9a8b22ac3e7818a980b2e641ac8c049a8704f4ba749bf8a82139c8e741cf8a7222bc0e797770faa462c13089be839f05dc0e74d41853e001269dc74d2c01106e2398637083534d623792fe9a6714b479291bf17be05d4699461b8e76186c3ad4d3381964c4a698c16f02d204ec0e24d2f8a16113a3dfc8532f49066e3d487af01ca215c3df819a9a5b1d341a34d2b9bde3e247eb82571c39228e2988737060e1c0436788a3290134a605a87cf10524e3c9524d2786d61ff440291a5239a3d4a68cc29d1a2f0d54c124d138a7211cc05a863708364a92687c24f287a06242914d09964a0c145a14cf199e2437c6844d0d9bf6096c1318f769a1742148414d0986062b3a683c4c1287d341618a952099ff13c438692d899fb4f1c15b8d770e6133ee1a4838499e706e409d94b689bf42d4a5743db89ea0c6494c415189be206c8f8815107b527461b089d081c302940704cf197aa437c5f04cefa2fa13c4173872899db15d4ad246c78dba1b1a674c3170e61339627383b499c7075419795ba99c3000c6f68f0904ae3b8266fc5412495335627384cc8c2316b4117861099a716b4117860e8f73151421843e989e20fa220dc5030a0a1ee420d4cd1aaca369a667d411000e539a666d0071d0633261388fc89803001423d8a3c95733fd443ec52d10f922fe296889f917e46fa434d2550eb521860e18f3e8b531c3427696150b521cc242dd4772d651ed60ca8fc88f1314e439a850d0f92462c0c792b90eb1165e13e82831f8d120e7d7828920050b262d990c483a70ff49cc92dc839f0d5c083d5e72661015e18b954e805f097401782531a3a376c0e98d0d2ada2182017cd3d005e074c1298d1d0a3612fc26084c3096a0bbc171826100ae073c66f81070ba655b410e816f06920c940da81bf19ed073e1648d42820f12fc260848280af098425a802f05de1304171872f04a6347402b81d3090212fc08390d91802073c241c5b319be078442d85d2839f33c46a3848b1a81041e13082e305de094c68e832b005e074c2418d4319e235146948d471a5e041c2cb8e67039e21a2241c4b5005e0bbc26082e30e5e094c68e81d30a3612fc2618cdf0ba655b410e816f06920c940da81bf19c228ea164cd470e3234ba017c05704a63474241878906560bbc17195ab04c212d4261816f015a33a42408cf119aa35046948d471a5e00bc24581492f9a2ae43da821f0592345a3c4c48304c234da241c5ad00ae094c68e81d5015a145c24284830a12189466f95ab0f1217c4bab90d9086219641a68cd11a6234cc1e9840f17ed1e261298d1d28ce0d3469e405780ae07e413087891bb634dc1718d2e8f13015c0fd81f103f207bc1298d1d0902332473a8ced19ca33fc6668e87059e0b9c67e8d0f07ca169c31280ad0a2e14246828789113e1d4c2188658999354ac667405780ae3462430c27919c51e262078d06839f1fbcad7405780ae073c2e3878903de564a3c4c7890412081c6694789999a085468441cf83de079a02bccc91cbe094c68e8cc919be015c1308cd480af33bc1298d1d1992337c02b81ef042208540e782e304c234ba0e7c02f015a34dc69d8d2b1a6a0b44beb8ce91a4e339c69881cf020e025c028838b09161e24405886099df0bbc1758cd1042234aa674c5170902142421a93de99bf075424284830c4a16cc2c84cc98b8e332410882151a5a0b8c69a4cc98b8e33246698213199d33260f785752b51015e0e982531a3a0754241848719e633a467d85c719de0854664803f00ae008c0528cde99f733a40e98cf303de397c664821519de)))) (q (q (ReplayFast.packedGroup 6 0x46cc08990f5236a471ebf98ba2a37314f42b451b5a3aa28d287ad1b3154e30f4057846f10de214442e91a50f6660046228a35016a423cb5880cb13de2e8a683c1772d7d27be1b089528e3b176423c92630e39044e0898004912f1d1c29f8361244643d46834113959231048d98113236a0c1c4f788972fde311244bc7470a7e4eac68386fd25ca28d444b8c1a93df46cc18389eea36b001456491b5188127be4f78ba29a8f0a846a34113822631024b4d6b3253a344a089cac9000a310c8d991b5022628d24b3c5392091044e18396b30ffe1f246898c2712d2259c08992e5183546d68d98307187a5ffc8dd51b3954e30320edc6a110ea21dc415918b242a076a8d0d723077e50dc33b40c3a34a030a27bc47909ee206c8d0411388f2044a8d3c131053e5fd28d0c4e100de49428cac1bd0709066eb2980cd03352a9e5538b3ca2bf0a4c70c5151a1be28d28a3c349071144fe7108dcf01e63902553c349154e309c51a80b5221d44d60bb9848888b001c2225131a2e212ec2b651258e1a555cae3510f818a38ca886c63f1c8d231605a88c4a2170c4cb0c97db07e1441e33088f0915318dc23988a884ef4d7c13b937aa173147428f8340a16f462c3e483cc977f142c28e876a8777033c1dd846128452dfe15b843320da0faa5bdd4c124052a9e85c8aa729912c0e39b8b02954f42e420480af037a06ec51a910725ca2dfc5bd8aa7177e02cc0378349216e38cc45c8da696ff42e48c48c412172441c84d84bb22e25e2451a81bd22162a445bf94451701442e85c9107213612ec8b89789146a05dc62290d71885441e88590b9220e14f40a98c40a217441c85c81bb17462cf400281bd1592525ca5681772616525c6225107967a001485c81bb174642e48818c43146a33ac622510386ba1d343c090f58976426a86fc17721af59ac0b9817ca18b1a347ff50b9881202bc61e50b7a0963a0c07980f1200e369c15b8090a1035db4b69875ea0f7401c1bb903c960714e4bb692451e491e5e2ec83bb05421e5a553cb0303762a9a5bdcb7b03762c6271ec2bf200d314e296949e8b6b02cc15496c6849301bc08440af815e2cf20cec0d7264502be1248c27015e06742da4bdb855a61024aac6452fb916d64aa85b5181a2f6c2ac8ba3000a4b241b08c53146a032c23d8bde97b700146228c4106aa5a4c8c845b592aa30342da8c0d1c7a15645d18c43188204ec964836126da314c51a885301960a743e4926717b602cc5ef818b08ee043cb9f8c1a9c7b31146218e3d188116d61a6919d0a5a2e8c0c285b5146a31146208c3306aa1364a56866908ca52d24aad80d181a255451a829d188a310c7cfc3551a4d2556bf68ba2917f0d5445f419d815e09240ce8c268bbf3114b068c42833b067460685df032e15646208c43038a00d22efcc0d069a177c8ce87b68fa71f4c3c645dfaf06311462082911f3d06760ce8c0d0bbe1ede69080048bbf0c6427a97912fd619cc337866b12e24a440448351236e255414b8f8c833b05dc296819d069a177a0cec7b70ff206723dbc1770a5a467c2efc7b72f06177a0cec1771902321c1ac86612ef22144bc684a9094e4c240ce47b7990e09d4642478d9a820daa251d53d026f56f47bb411b88a60222057cc270492420483d80af2c062e8a057d081188a0d9462090b7094621bc42e87b310a61f2426c896712d214b40a28a350542033423d93410206610409a8137004e02bc3c687b70236501a85bd65d0cba19cc6198811146941eeb018ba320f61dcc1b2978909463104a56886f10a24694b995081a2e63114b018ba3301a41ee296817706b245d439b8c42a0f3214cbc650258e6e4cc43ba828704ee3eea690c353053e3e3213ac52d1a4109266138249159209d46218b3d23762174403885101ca30344b389692d9e2e8c4268c452fda3104707c30714712ae626584bd2fed09d656484db18862b9442b887b10aa47c442788530fd221440728b3d06922ae4622917306ba310483c9525000a09d45d19831049628d4150902484eb136c098928f2682383c13a828b257a306a83cd17318822f6c9598c1b1c1e3f1c5d14e0f89b604c49a088330196429c6194ab989b62b94429918b10a246942958b3d0e6e383c5d1835b20f228d455c8c4120f60adc7264ab9a6f64d7c32e82770cd20a2c6198ab92e46306a83dd76d000941e65ed8b3d069228d403680b31b4e38cc836d7cf24fd412679285052ed9409631c80b304cd09266138249167a2b242a291bb10ba201c606834d204a31148ce800502a6310418391d0a04b46ec42e88071e420014606900f86aa4642390c4c3268d0926a4b900f188a2b2459e8a3506b6309c2a281532f120d3c29691bb10ba215c3d9887b000a310423d87010e420c3c124828f137218cc330950284931d1c0c28341184e151433082a123fe1a842ea8633275a0b7c12480671821403ea4b900f18891c86b3b872117b54076a6d9346a01f2b2459e934d17453f1ebe09830903302cc0c5472386b25fa22ebc723242105463a68d0682275acc40187af100247c415a806f1f8e48840a5810502a2175c09781330226206267ec60719f940160bb966a9a0f06142ab83612756341c84e4ff5818a02cc7194fe58d9217544da4fdf8cc20a7cbef4fd7869a3ec27e9d1511469235633488d49f9f19e496696b69f8f) (ReplayFast.packedGroup 6 0x3c8a5e2c35523ad251e33083551e45224e05a8893211d068e3c083510345250633990a288bf035c741408f9282117c04789472fe62ea24a3d1d51475250604789470a6631242678291127a505a464c94111924c3a53cc29f14f1276e62488c51859251e047845f128e0d840c2874d2f6628ec09d934712cf02cc4a6c3610f1e5f043398ccf1c6e385413d8e089297048c6824947800a023c22f813b06c24d1c0658533053e312451d847b30891e3616b8d2a88bf023c3c68ace833b117c0ce49398f92462c4b3478d8f1a023c7e98ba88f1b24e43c69259011e4eac3c784bb0cba426c61b8a3b225630b23c6c939112e1e341b282be91e74eac479878e8fd714f496e478d811e31541b081850e9a5ecc08a808f000a0a7c3a68639147602cc0c587cd0fd6099c12598310bc20b643c6827b1d6925063a691ce92731f4c0478938927b0d4c5d44939959e31244348ba891ef45e44dd48f38e264332477cea51e6a122c79e47d386ca46b2241c4831cd91e3e1b0909c8f174eac1b084cb268d17861b08185068d023e3e9808f0f16178404491890e1a0c648599573003600340e881d50ae25fac355878e8f17023c3e9878b032e1c3418c957306ca5fac35386ab135a42cc0e881d5038a37b23c5c4f52f22573c38683192ae645f46be8f930de21b843c5478f818234aa3c5c70d2fd64eac32e86730cd61aac3c589ad0b22251c4a589411f9a24e2047c7d30f1e023a470cb95173a4e245cf478f8bc20224276870d0f1e1594284850d0a1e4fa43c0866b0cde0d44470894d11dd238609889db298d1e3e3c785e1011213b438697eb275619ac337856511c246dc284893c91df1784044918909da3ab4b0a93f110b21b242ea88f711e601ec47745718d4e15c49a7478f8bc20224276870d2fd61d349d5866b0cde1594284850f0f1e253649e82e72b7e46da49ec70d2756178404484ed0aaa26d4b089167002a007c0a189648f1f1784044918909da1c347568eff10b224e449793891279023e3e9808f129a1b2438697eb274e19ac33789ad06a246dc6f5878f11f525363868489274e58444d68351129a0c0439991af1595253640e947c811f023c3e948c98ce6022244fd18d15c920c600a800d011620c240ec1d7001a007c0e8812b05f5023e38693ab274e0d44047830110392236bf5867301121d34386834d0dda054c324850f2b7e252240ed1af1749023ebf5867301121c341b293ab038619bc335808f0e5624c48db408f8e1a45f4bf58673011219bc33593ab0bf2181c355959f011e46dc4a4408f802a00340e8892f011e20723e9c0050fa62234833870d09ea0c6439885d52c2a1b842d495cf0e9a45ac44f91d50e1a5e6c4b8835106ca23244a5894d0b2219dc8978bc901a2119c74748c9856a19741b58803186621ec351846711b6426c49e86771789227e386979b09ea0c64b0a86e10b52573c44f8177119a232433b96df1465227e386979b0cba25c41a88a19053e0dac619909b1429223644680048e931d249f4488da42a1f4c1b297ed038a486423d82b50632133c299855f10ae21ec42e87b309ea1c3444f83510f0a197435185d50e5e1b2437886e1111a043c0b480670206475449989310cee03445d052199a42284290ad7ed146e48468ea8ba4a3d30a7c2ea870d23d20dac2ff835106a61e1449989310cba19dc3518463174147a614f836b06a20d4c3c292bf1739427e92287569fcb214407289e7213e2a727e9c3530c813aaebd78c4a8fa75fb43e944478a8e111a554c3d71efd1f4e3e98aa91d5660345cf4eaba5ce0d44320980d15892aa63e98aa91d5613b484d8ac49d571f4c5548a9d000a34845654aa995523aac276909b173d3aae55481150a662e948dd88530f9217ac8c589bb072e2eac5cf9273031637ee3ad80ad25a12aa609888691552276cb674aa99d56312a434c177267a46ea0d1c0d703451f4e3e988688ecf14fc9f587410dda58544da8767062e430a3e9caa9153a49f40bb92e706a214cc3e98aca95534b9c1a893eb0c8249f432e86ed069a1da43198ba52376215c43d8005053e25ce23786a090d337ec4b98bab0e1a21a45558aa9053e25c4bcd83510cba0dac619c6370ffe200c8c5887b2c5e3f9434e48698a6604544b883510f1a49cc002829f0c6e21a24b9cdfb12e62b440bb853315963f4c0c7800506a605dc14f96df2c160dac56380cb0ffe42ac619846b15853f4e1a9878d8f921ffc3c649739bf65b3c098897313b6312a4b9c9732f5d37ee3db8dfb155611bc7e94dfb891210242678dfb10a6462c2f587c90a6626ec08a8bab24e647a4206875aa3d349cc0c584130ac53f4e2448409099e37ec42987c9155e2aac31b8fd31867462c4128637186658ba7e9d2730ac530ce24596d68307060c06d8022983731045648c1b23662e8c1838fd2983731045648c33022646cc60d8aa7235b071c2eb4c33822646cc60d8c45060e0d548d68c3c9837306c3a6836124b21e0484e84bb0cba426c51a8c27053a5e8c6194c1ba42228d415492af060e0dbc400884f23e247a43648c1aa4233114621920f86aa1cdcbf24c1b860e4e749108c1aa39f0d34a4c51cd8cd2116cb11937a8227044c00250f58cc6313e0688c4e8227310408991b321ea13bc8da8a35239a2e8c0dc979f019647ec613908f0f524694c008c44a39b)) (q (ReplayFast.packedGroup 6 0x58b45e78cc72f5e2c1a0d6c10305460d9c0d644df816a137a481c0bb14bd1fd61318de687bb133c4a3436786321bb43a38185069a4a2cadf8f731f6106b6151810306ce04ec0dc85690a1e06b49e584f5063233cc9ec80552b2e4f1c1788f3e855f0abc940861686cf0a8c081808f06ce0f74267908b10a621748c588070fea23f451e47f590e61b243fa88fd143a0a5c7cf47f5863213d430387f487bb312c18c84f5120628dc14e8bdd06aa0dac3fe87ff100246943e4918b10364cc443986fd094e12b436492e30e5e30742ea807107ba02cc245818a92070c6427a8607146e0d5414e836b0ffa1ffc8d2918b2662479443948fd86aa46fa3fac72f0dfa49223ccd2351cb90d9e3cc8c4d06ce043409d84f5129614cc3fa934701b603644c5898700451e663cc8c4d027614cc3fa9347019628fc14e8c3124da30ea3fac4cf06a2251a3ccc799189a1fd41b3cc59099e043409d84f515ca0d9c42e8351147e201c3d993470196036c06c898b130e2f9401182af0246528cc1f808508ee30923fac10d1316261c18c813b09ea181c4a584ff07fa5574b9c844d0cda131cad94799989a31642678ae510ba201c42987c9027628fc61d84651a650d9e267853315ca505c42e880706ce0abc51f4367a37e28aa151c2a324fa0d9a30bc46d00e2547a1b3c36702060a8c04786170f31137e26f818a8c2f462427684890fea3ab49138605062e142c56288fd13ea185c378949b06f22bfa30bc6052402185a47ed1891d5a0c5c18089e715620abc1b78831a16e1ffa3fad1890a66202456288310d921fd44fa8aef157e11b46db82af00e237c2418d18910122b148c4848913ce02d441883010e5617e41d788fb07322b0a47dc0c51c7520c62998ac315620e6423682af1a524a4a404d18909da181c9de83170d921bc43988d7d10622b143fa89f512062bbc05a84d1073211b4a128e5515fd1fd62998873158622ac4218db68f330d9c0478ad28c2f1ca4263983307ce010471c90f92ce61abc2bb93650d050d9e08a810305464624047853306ce1b240a38841108a20fc30b87990fa2229c3fa8873147a30bc4048ead06020c5c0a588f780da2f8a404ca3d09aa595c6119303073211b49b547f59862497c51f436782060a8c8c482c502064ef408a83670fea02d40c587cb23e220fca578bd7060652223faca2f271228721b3cbd906ce28c2162c115231213b42998ead0c0a0c0439484c730660f9c033839711ee052a151c1030fea0b14151908b10a61f240c2874709121bb4790834d0c9256fc3b4864320b62024245904107223d7c1d748099ed2062a151c8fb11fa12241b286ed1e420d349de8af70c921da455d8643054647bc96d8ae92a7e0e6415c8ffa858b1fd408a81850e8e040c3a9853309121bb4790834d0d8e1da432495bf0c863b2c8c18ec5211652e442990410f92168c0c7818b02f202ec1628963204e20241698ed69d97045461480bb03161f2c41f94af12de3d7c60e4d45a1c610ca3fac08f0a661fd46a28c4b147a0d54267829d282d35163fa8d4515960d544f38dfb853a349a6a2c115194228dc1aa8d13853a0dac3ff87c9103132861aa82911a4d26161aa89478522505a3fac53318b2313456984cf15ca045442987c90bd6462c939818b13761d6c0568413072e18cc2198c308f2b0a247d541038f2a49f40814795928e0012162c2c50d761e543fa4947930a251c845885d100e023c807908b10ba201c8c8898986a62eb24c2c94721162174403900f128e422c42e87b3100e023c8c8836506a2254c51f80cb08f627124a3c08f189a14cc4a349698d8e1bb42a293ad0c9e424c32391ef0bea1cba4a3c355128e14142da8a3690d305dc1ab85b4902f043c40c43cf879e2b4a363c7470e160b3436343df8a8a47621e7cc4d10d22eb21b3c2af07bd074e0a680f70079040e002808f079e0d9c40b8a3d18b2040c5d5963d0ffa403a0b8c53d03a5040e0868319056a13b41b291452f3e04ec0dc8cf306a24f64091806702064ba40b895650582378405a8c2e8207032c08187a91df630e44c089830305040e15a908f020611e42b5853d1941229694282f4902f0014619808f079e0d9c51f906723aa2eb230dc533102d0d9e002836715a20d9c047861b18b10d9e0028c3306cd224e0598d452ed90d9e1e7808f0a6628fc15a836706d61ffc3e485eb2316344c5698c31022a26ec939818b072e37ea1b3c367011e14cc1a88ad3022a25a418088930d92205e4528817028d224e2769157268e032c449909b186125a615a836f12d2200461891f125ca59640a54367811e2b4c1b38bac87bf0c0c03683df06dd030e06188a0879f00144c283191312023c1e78a3d1896422c23d885110ae469443d97a11d7b47fc37e85d52ae526260478c59079f0f3c0028c4d2116214c49c8a3e930b00141b281c705563b9a30dc1150b7f0a7c1aa89472dfa0daa2b9d16d295d124696584908a9f3f7c00243cf8e6e251c002436782ee153c047853308fe045426a8deb0c8204c40c786c90d9a1b4c4c489850f8e1f2c3e687d123e220fc43d88ad251a05344dd861b06020d9c1818067072e2f949788c25079e0f4c1ea88470d4616fc2b94db38cc20012255c4cf1b66422ca0b885104f212aa75ad60d15a13a961aa8bac9a0b3b2c76886911d7930ce33083550e6e) (q (ReplayFast.packedGroup 6 0x101c2ef8005234e2b2a2efc319088f455c432440782122e921ded4071bca1f24254907882f301ac0848178864f46dc9de417982f233e41b285df2fd626b43398c3d015e0ef485981c3064d0ef6057852d12860ef44e343278812151cbf586730e1a1d343c08cf71e7e3ee41938f0d088e148c730840700224c5c13e8ef88bbf30f42ef8ba282f305e45e587f9198105e65d18d2118790426084927d00d605e408448e18ffe23f21bccc2f06f230e20bcd30102f120c6b4e818a85a70f14852417982f2310c8c48c27146a20c447e4179a1ce0b4a090c7c9231645849524109821201ac0bc812111f505e6084806b11f605e409d886484cb5e944708f0f10a60e5c087918b2ffa127a0bcc10900d605e41328a3d15a22ba48dd4265821201ac0bc8265128b0d546fd4265918e232c42689e682f323ec132813b02f228dc62586fd06aa4cc48a788fc84cb23ec6258acb146e06142ab835504ca23f44188c2891f728d461e80af15d25e923acd7a51e1e377c4708853021e14141cb918b2dce1d62470c0b52f4a377c4298503104a4222432c6f3024e42c418c88059e02528caa0872a8dd719cc9f4417989ce1bcc09390b1063205e221fd5410e5d05e6780954c821301ac169812100d60b4c47081092fda219451f4109afda04240bc80cb147e04ec0c2855709ce12044c58c59130e30c44d785410dd61e2461d84cd08ca10fa0bcca3f0276139c24081850aae0d944a9898b18b2261c6188351135e150437591bf1876251440241098a5a5fb424081850aae262c51f8987186226bc2a08789021200140bc978e917b12044d78541036743240d94865816a139cbd28f0f10a6043c3e48825254a140c844839722c510fe1dc843e82135fb4084443f8a5a1584428843f10a51e2638791ef21924d4a21fc82b087e120428183f30f12148a375d24b0ea243248f7971a8dbf150436f46c7815e0a74462441b816a106c7a842af8a1e05d49434121917a1bac1578499024116feb8586c684cb25b44b786f309ce477408785bf000a3c841328c4b0d9a1cdc363d19706d212c4253927085a75fb462241218e8e06141a695bf0aae150c0c284810e8e148c7c1956100961bac273834d0d8e4eb4090942921da5bbc8f7859110ca17cc011872f01560b4c797473395a6316400291bb08de214c3e4882523161cca470d7ed189921a613e8fe88e6758bc36486370e661d6a2b1c46f0c6e158c399d6d724e60e5c87546cd86062f722b9c63712e50abe2ab81851681042689381850aae1bcc4df8499072e313429689870db209945698c2518762f94039810884cb1bcc2a089af09ce120430383172ee21cbc29183ff23dd076629691bb0abe135c578418fa1da194a0bcc3012281040e2998572811f482407e406b8a6601ac4708869011d01ae03582af020605e462a927b175105ee0ec826482f305e4148836b0ffe01ac157810309de2ea40dc90b723f630b20bcc355011d01ae470808f00d60d34157810309121ccc56792af27360a746108c2d08da3942035c8e1011e040c2998acf18aa25ec4bc811509aa186c39b8355053a1b4c3668ee306d6199433387fd0ffe20048d287c923e24cc40c784b102f605e4035814c8e67040c3998ace91c3040c51d48a585223b8a399c1150b7e00122a5c54b280912ae2a2926487b7143c8fc4367914a0bda157c2af011e133c2998984855f040c62442a386a6251a047c103011e315a0d6c4f32a09040e15182af035a040c1b383db231212ac0bb831923123ab41628a3d184630bca8a8c9a895714cca8a977687b70b145d5918906323ab429983db091228445ce8b9f172a0e6403880b511f6500c9ad8d5887b70c6477f93c70dfa1b241aa917e86cf040c15181ad055e0d9c1ab853307b612ac1628c4a87b714cc4579777039e22cc8c582612c1d0d9e1aa82c517560c645d284cf2326484c36492b4855f0a8c0d68103011e0abc162c7470dda0c641ed92ab069a054c2fc928b0ed2143c32195bf1ee647ba157c319175a05dc16291891d5a0abc65b8a811dfa32a2157d1891d5a0d9c0bb8be5186228fc61282af25490f3e8f7944886cf462475693c70d9230c451f8c25017618fcaee42c5975a0d94626908b10a2214c07287c9280e043c162812d1312509a162c1c5296d0a8e0d682a306ca0d9a151c2a3035a023c1628ad3153a0c048298ad0858b0a8c18081ad011e1ccc76a810311c2462415181ad15761b241628317079d2aee30d8baa91c30a8c0d68ba5062e2382399c3011d522eb2151c1ad06ca0a8c1b3d27d03865bfa151c103035a023c1b382a30e662386845885d100e214c8c587c90a6620245d58a9d172a583c08a8303157e0dba399c08f020606b41b382a31576462475683cf06ae1ccc56888af052e2ac2399d7af0e660c0c5f143cf91c22a72151c3cf175a0a8c8c48ead15a62f94618938918492ba642e880711f92026b068acd15a10d9e1b3808f035a0f3c8458853231617ac3e4880915d23ad454e4ae9a116214c8c587c90a6604545668bab1a4e583c55fc26103152026299835717562a7439b960f022a26ec319818b2d6e0e5c0568433173d0f3e2ac83ce86cf023c0d68367020606b42998abb23123ab49e38eff0d921bf41aa917f101237ac5d54abb95762e947558aca95770d5c5d24367989a0d940df93208547) (ReplayFast.packedGroup 6 0x158c002884d11ca02c445883610a66076c56186350dfa4e9a0edc74d0a7a42640c28361303213ac0ed8ac7249612148d041db800a119c33180d10c72076a31ac061000a3db449c889081630184367853309a623ec1b7885b0dfa1c0c37f87ff0a0a1cec8ef87c90bd6462c058865d091a01ac38e86351095158e426925927561e3c25d865d21362b1456385632f45239e8bd84b1246504ce62c88e70266238a482c4ef027606e47b392ad1e7d04ce03085330d9e04cc5d648fb91361c7a099c4ef037247ec61880b5228a0d4414e96c72efe0daa097c061060e045429984d325460dbc258812f02661ffc40092330f9217ac8f8929f0da2062c404814b07aa2412473c8e318b2213456948e3a60228d48ea88e3260200548e38c1a91c74c0462248e189de4e4a157c10f055d226632f86a310ea20ac8d28898918729e4c0a48bf9ee653ba02bc6f100ad22c61b28cf0901f00b4407488985da2222457d26700c1223622d96328bc31d342f048858e9e5672432d1891d59213676e8060901314cc4dd4803805a2212288caa7169d04962748124814f1444053475b90de018200ac71700291d0639b853900c20d5c99988b323161d6c3a08261115d0f8626e83e087f714d41fd47f989123d0a3e9c479129d1ede354893a85c70b8c7a747938e1e39523a0c5392eed01ae471806a883f107c3b4473388aa4d22394c53911851c2ea50981301de3d6236dd63d0ff91b1e89e82f10931158e14e89e68ac31f24792454f86aa2622075c0eb1ac115267418271200d10fe8ea8b9e887b47545ce440786a628420ecc1772d92018603081d8875b03340688bc687571cd4927430381a20c0a030d30100c10cfe172833e825304a41d5433f85ce44b2181c66906aa0a7447e87991dc61ff425685012c710abe05a818b0f922382124c669189d073e21c80d127f505e629b80bb05225b1a0a1c4650cd210f2030c14300c200541488ba906a63e320a1c1cf028601840ec8015093a28ec4a28c548287018400a817918ae073c1b08143030a1d34c0c88c902764d1c0658249024e13a4296801506ca5ecc148836b282e1ffc40184d70f5e0abc05980fd00ce1df415c8ff9111236445f042af94fa296485b913d14c5092603586c7146905e603081cf06a204ec9a380cb03b2049c00a829114762f7c4ed847702f1076600a806b1881073e00a81d9055e073c5828aad161658341ab824900d60054b098c1a839f005418181cf055e2b345d441cf86060abc03580151836050c5e6817702620d5ca1387d50fba1f2445d81cf1986150c37b93ad0c9a5afc6594303855e076400a8bd322b63312157c015055e2b3a158c6692ff63972157c2af0aae050c0c280610e8e01ac00a8c1b0a86120437b834d275a190c687834306a2136c2968946855f0764030801518aa00540358c5712f625e44264265935a4be20ecc061002a1f4c49e81d884932c249478bd083b300545678015251e2ea20a1c005028601840ec8015117e28ea0ecc01518ad046e1c98395023505e689e8c20828701840a180050a5a05e40bb840682f300545d44143802a1e3c3c58a79032a0d841b282bf20125f0415f8fd904f63eea084c6f9075a3c1a030c0151891007e29d8792802b0054980810900d646d45d14015802a584c00a801f00d6042461e80af111a2e8cbc181772d7e1f1c07292c1058a2b2200fc015021201ac00f8061028605e40ec8f83021e1274124800506ae14b436d919084932f9456983030a91076624e8ea5000a2a745ca91bb05620c0c8d541798f6e3a945d680051f060c5cab083970252127427393150a8614b43768931153a25a426d91bb275a4ebc5cf88530c661cbc23788250dfa5b54a474143803e01845d180052f0614b4057846f0ac2214407291a5284e3114258973280c31c343a080611f064504172921e80c3573c9738351003e2e8c9478ac8803f007c5d2854f1899007e3a08c3d1f06487c1729142802b04241b281c500d605e400a843f146a2e8c61e81770ac5005600a801f0e1620243b9833e803f00545d186f317562e8c2738ba50a5a2a748dd89331262284442982650f922e7c1578499137e1b645ce839704922e8200ac0610e161ca4296801518b21bcc0bb81d9093228fc6ef8c30802b1bcc273848119f21c3455a86ef1292005400f814312ca19cc9f497d90a1a0d448ed810f1162239a394cc4d0de6139c67c870d156a1bbc4b689488e1705dc51a8c3d0ac7377c057406186ca07145d18bad0de6139c2408cf90e1a33fc55a86ef2752480404880610ac6252221fc31909ea1bcc0938f01216205a4819843e8ddf139c37785f90e511b3631f80bb2dd6307c28196a48bbf0c64223c6f3088d0766b0681d910a20394b678ad2867f0cfc36686fd2752177a366d62d02ee413419f45df8d9a2b2a19fcc4b189a2b2c39b833e8ac70744b80892e824b04941d5440786a62bea0bcc1790de6177c203817902121fe42b1870b15a22b3462c470bac1a2b4cb06852d09ce46ec42987330f9230c48e294068ac72eac54e80050a5a1bcc27391bb10a61f24157885d100e462c41284db19f2158c88d8b9527521c3c3858933126222f45cf47f98212101c0bc87b70de658443fc8301153a46ec42e88071a820dba3fcc4e70e1a1cbc54e80052376215c43d885d100e47a2203c1790de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a21b4c06b00c2313468b8c4a847f04040a28061002a10f4bf283ab1835073e82c87b51d05060e86c8432820308fc3ad885d100e57cc0e7810106aa0184080823f0eb621448d28db3305d040621f8351030608fc3ad885d100e04040358989000a0a7c1b4834d23a20d940e282bf2ded0da60028369062a08fc3ad885710f601840808015175642749d3865d09964af45ce8087217e1df4087871c839f073c1aa843e839f040421f83511312073c1a68586839f1d3411f875b10a6462c3e4810100d62eac1e68b9f06a20d943c081c5080e131c0e78aeb174116d642e8807147110fe11f875b10ba201c9694183820208fc0c18b94847f10fc11f44ab80d62e9221fc06b2422040608084ab0eb62174403843e89570404148818506aa0184380806b304a0dac3cc87fd0ffe46943e4982f26d2197428284fb0e6a5afc2da8a5f14ea12ac534423f80d628da080c3690bce040418a83650d860afc0c2875b10ae21ec42e880700c214b409d806b0f2e1eac1b0874d13de554c00282ab23221fcc5178087217e571411f47f3aaf24af431c8287147a0d347d747ab8eb6217440388530f9234cc23d80048d8704040c2875b10a6462c2f5885110560184296813b0aae01ac00a8365021a0c543cb83610e9a27bc6b1981901961eac4668a3d216e28c43f9936f287a029412791df0aee15fc25d84c1098e1b0c4a58541004628d402a940f247d1fce1b081850e9a04ec1a18d2d05b20b6cb9f8a2f0f0212ec26391dd15d628d4519913b0a02559a3d5c75b10ba1ecc40388530f9204ec69982a9011e119423b84bb09e6477c3398c18811f02cc047818a8f2f1d6c42e88070202214c3e4813b147e02cc699818b08ee043cb9f8c24820301843ad885d100e0404148836f0602214c3e4806b06ca1e5c4f780cb143a205c3ad885d0f66201c42987c900c2040409d8a1d016634cc15480fd08ee019c85f8bd68f2f01840808be48bcf01ac14885e700c20d940c283610e9a27bcbd98797057e28dc0598fc710b61fcc3d58e2090b70b3cbe085e08fe75af47fb47978f2e179a3d5c8b9013651c411f4797830a0d843a6879706ca01ac4f797b312991e5e03580b3146d1d0605989028e3f03142a095108e3b25d4089463589722baa2fbc15d2ea902c600480b08bcf01ac62645bf989a25b408f8c4a8b0f53f44644563aeae463a21fc35525a5104e39b976c84cf02ec31d826686d3104c4f3836915d21d6a209c36908263f943ad441380d60d940e385d715a50da60358aca855f104c82b4183852e22ba0b6cf1526d1024e2998537184d01ae04984ef272601aa097c1d12975024e03583650126065c0df93248127018409780930e0210fa097c12f000a13bc04982af00d6426c0c180b301762852097c16d2602005460d8093055e01ac957812f154105b600283cb2602005460d806b02da0da41cc834d2a7e41021b4d301002a306c04982af00d604bc55142af80d649ec03082af2fde4c0400a8c1b0a66279c1aa8368855f0abc00243798bb222621b4c0610b6a46fc28296790ff90abe0359301002a306c0b6812f055d0ac683494031c810abe03589ed030505b6790806a825f6084299812f00c1024e1488092823f0d84464409380d60d940b6809300d60d9493d811f06c62b9c8ac411f869a3fe408f82be812701ac1b2809302db0d441a68e3d023f0d34a7e8f2111923f040c14093823e01ac049834d0a6601840b682af022a239c36497a7147d0abe4fb889713c9047e03580931a26045408f4183869a3c84887416d860e047e56988971539024e0359301002a238460d406ba60201ac049811f0a660d5c3a081770b6a28f208fc7411885024e0b6856301262eac03580150ee613bc2a8813b037215a4bcf96830a7a0d94b658f1d023e1fcc160416d8ac6024c1578baa823f04ec030830127e605b44c08a3d1296047c0c18378855f13bc0dc91fb027601ac158830102da28f41578c2e85634514030806b2f3e13bc0dc91fb0b0e134c06583550e024c041b4970d232e1ff43ff8801021e1414280882b234a1f24427816b056260bc38f80550cba122c2df85670a16502caae935b03da3cd4778832504fe3c0a2dfca6f254a32ba2c3d3011885158e03583552602005460d8093087a2b4221fd7a1229e403a21ec061022a0c1c2df409380d64c040308d190bce28d2035c06b012628f2035c093087a01ac2778177032e426c2038179146101ae21e88e3012628fc1a9843f000a0a7c1b587ff231618e4035443f86a6213492c8ac701ae0a446bc443d887a238c049884d13ce5fcc508443d947e024e04988e302ee14cc1a985b4826711e49ac41218c72427c39440b188022202049c8e30266024c5d580b12d9604820edc4670f2d04be08a830711cd0486bf98ad112fe04ba058c74d06c20614bd989670f15024e47181330162158c0908093056a0012049c0610d9e048400281db172a14cc20d8b9f126224cc1b2809301c62e8406882bf1cf1024e29e806109de14cc2a883fd087e10f4bc391a1214217dc30184850b0e1c44b1b920b0126445221fc6cf0bb211e497d8397085e18ccb02412189de496484d829d00c21b3c2998ba1087e034409087ab24d5158e03086cf120902c6058884d1539076e182889b2d6902c64268563053a14cc058800508362b12058c0150812) (ReplayFast.packedGroup 6 0x2647d0904b03920f8c82882571fd255b474180ed14de41042d8807520b2428c21d8a0487c73e840e78ae7018a38cc35685a707e2546a0e4cae704fe073c0628e330392388c457904116b611d41e8886b16d1073e13f8ae70392401c57484e520a2412c4668699039e168c542904107c6280c504820508ae1adc7a98a048b47073c719904b09ca4144574827f21ca22bc82083d116b5165e0f0821d12fd139657495ab04fd103e0b181c684ff2b9c6d3840f153616cc03a90590b2e38cc8258f7315de168c82093df21b21394117821907de3f241e0827f0dc618947f440378ea608bc3088cd303c243641e587170dda0124820905b006e3b122cbc5b300ea585c02295291fd2504410c85971d052a6e2078da715ce3e8482580c51c66026454d905115ee0f2c55190410b4a29a254dcda72096031471980f7081e2b9c04c83d7130e41042d88a9a95ef1ab42d38f2907e23f247f4827f23964162207cda715ce401c57481cf1c66412c577840f07d60e449ef84e507de0f0437186250409103e6d38ae9039e38cc8258aef200e03d457385b30392280c207846f20822824026860903c12bbe8729041081e0f4c5ad46e38b660744371865895d354f40e7d00715ce56f40e74ae7818a415c719904b08222ce2566ce3304c6415a51cce331472415a565c2711d052b26803905704be3e8255fd54325f924264848a6188e2327a38ac71514c12aee343957a956b09ac1348e831f920874aba4aa39c6616c41e58a9b9f42369c12b80751fd24164312956d07e2164c741868520a23e5c2cd85bb2f7e534c2f24a85a00e38cc82580f91b3a56aca9390510d6e261c9b780971d0529e62d98ea694df03b44c345a38132369c1cb83cb20960fac53486ad045e168c32b903b0dda416a534c0f7081e437252bc3d10739276e10e9580938f44a47414909921211bc52b498787a2103c2cc90dc8133026404b89851fd12426530847514a1240e2d893c291f709e482c48af8822103c82b8e23208121ae3569050905b10ec5b941c9839224223b5c8af1fd107260e49007105a0314719886b14063674a9e8261007e415ca9386250b66196495794132c2628043b5904090d7072480388cd209520b60e490071b4e031471980f514063674a9e826120ae16cc3128659255e276a0e7c1cf1fd11f7e500876b873228d20e4c76b12120314719890311f60724913850f0a1a142c9e582b9037a06ec1bb97cf105a261c1a141c987961a140f78609045a088c8288fa11f9200c4713886b0fbe072247dc90311f624224c4c22d147123ee0628e332602412c9ad88fb2082280c5ad80ed07a23a0c79f9051226608ecad580911656058cc084903818a38cc484876b1b4e2624275904b138e03dc82b86a90d5a416466583ef098e5e6c48149899b4e031471989092602412c47d89889473098c7d04903940a19a4507476b9212240c062853f0e8e1dac719876d0b5e0fc47f482571f420bac1798ea720623b146d3814913da48dc15f4a1f93f62a140378b2893cb280c595807116b5276e98088fb2095271e2088988937f09f474149bb850e40f24c4c0f71405261e651940a91f7104420788fa930b55b47414981873e3cfa4bfc2731f9125eeb8c8b5892f33f244b9c28920b125b6be5905092d30a8414f89fe855f41041578e328cc71984331496788d6297a4b2c9e915aa01c4559494f929e2a840388a9a929f01b45cb4947928e033406b8a44928f284c0688bb2919b03e407980fb119920b64a3882c929b416474182831fd125264fd8a85165a3a8c594494781c63a0c4a2c0cd01ae2812416cb1713f2038c4164943962a2c4c1cc8b18927b0e7c7414663971a198c5bc493b96de0e645b0493984ae38ca0e7c26904d609b40e74931816e2dba497c9ff019e2d32484cb67140e031405b8e32920b2d5436785109207195c464905691f7415cb5c904091cf14d4b0748e5894227a2471c90917d123367418cd11c6523264588b690c7e2e2a458c6390c762db2457c26d20b1229e380873724ed226e0018f5c9133005429b853918e1211600a8c85184e44d45da4379855a0de20c9c533247e211441f87d1114e064c282913a912f3a24b764891802a284c05a8bb090b7097476d47f59e761fd476d484d9c4a3e3c131902c902f00ec7a347f3802a2f523dad181114115e62bc91c28f5741ec79f479986b2346c9aa47978bc631d2259c4b30e511d6e3ad86390c7631c23adcc910c7e31b238ecc61073231b2361c015016602ec52143fb8c7e0fea2f3d149269516fe2f18c7a8b0f178c60544b3a48a21ca255c26b1d0512862508a1f00e62902250c06f00da2f9a21fc6610cd231e221ed031080f0dfc79f43cd822a137a1d5c3bf215612cc7204369802a3032133c015182908fe00a8c0883b3005460741798a7248c2080c015182d01ae31b8ad680c32e6c00ac10103b20184255801500c31d6c42e88070202383c030401582f20d843b9810100c20c1c035829106de1ffc3f48015189616fc1a680053062092ca1e8267185257f4012c4c309823c1200ac10100c20c1c148836f0ffe462c3e481790e9a061467c814500d6005442683cd183630a424085410a4650f42f0983105b20b6c16782d7094200948808d0c82f30184035810105220c1c1b4834d189a0d54adb97e5047e0014282864d02f2)) (q (ReplayFast.packedGroup 6 0x3344a741eb81e239b20e4ca9900de2d820b2c16502ae1332016c9690059060e4a48b0c817b02f414e80ef852e27ea05ecb27053227fa04cd5b103c20c4c378872a812f17042d68612806300c46d180f31abd025699380778972426a01bc4c10a321dfa018c0fb01de39f2016ca09053a2d4a015c02b0062060c354861f012a29e42d98da70ca600dc828802d03de080c0f08fc9000e55fa016c02b0062060c35480950b66187c329803720a229e46d381c90812025c7198099004e00b47e48053209603dc1eb80bd0f4601da01bc5c1006d025e53c8da7081210acae995292082414410c8d691f92202c2de8af8812b3e84018802b012e369c82580951fd207ac49c4095830600c401581c91a7a34fcab695bd21d2088c7418e33012a151421380ed061a41044c390508447187c3548d0f0e8e1d346eb8652812f00ac033838b1f92025c7f4827d04463a0a04bc1830062072469e8d3f03aa55b4ade90e9287a3a0c719801d0152025c2d385c127460c321c5c031030600ac0e485cd1c0e08761fe956f03d9060e018802b0392415c10e9051009e0e2c1ce81ef030513964348e82873b0e2c0e4802b0062415c10e9051009e0e746d3822d03050e760e4802b0062415c10e9051009e38cc2ca8027073a3f24825869301ee2aa21cec02b00620e2c10c959e87173e840e4802b0062415c10e9051009e07361318e32809f165420491391fd2073430e839d1f42013c0f7966d21b2416c820838b0b2e369cac18fc90b7a13922cbc1ef21b2410410b8d692062202c17482d10fde3b14ad09026809f44e47f4804f1b4e07aeac18fc904fa07aa027c39d1f420114204802d1f9244e47f4827d28223a0a016c0670b9a0864aba81e921b23a0c02790412f9635a401688150f4201dc2b7c0f120950e7689c9768843b00ac018821d1f9209a47199057073a3e842d6822f1f1611f63158f18873b00ac018821d1f922b34134d1391fd226fc89c8fe904473cfc1cf827b207900c682c859700623f240b0c2891d0655b4c1541398b76369c204842b20964104be5868d0b32394c6b44031827241440158597006229e46d382192a52436471990412f9602642cc8a69209500c62cb905903923e8409c905100623f241118e832ada3fa412b8e3308560584825904110261a341e8886d1c4d088e018897882c3166c204842b2096410401c8a568063416409c90510b763e842cd85970056072420480311fd2095c719842b20964104346803907a20e74409886d05061794741856f1f2d00c609c90511f42165c82c802b0392102469e8d3f2ada3a0cade90e9287a38cc0088095015200c404b82232b2a1744229904b01da1a344c3843b017a41043d287a722022cb43f888390676083423e90272062217c1e581611d89025e82881c90812369c7cb80e9012e0f5c8254139805604e4c15802b0b2e04e47e490592ada09a22d0d5991d05165e82c802b20ae165c2d08fe904b23e841168ea70aea5654c1545a18b423a9c87085771f9244a413444e5840240c417482d109ca3b122d0d0571f42098c13f8e328b2f416482b8619005607242048da70b2e16847f481cd04b638ccae990510b2a16ec2d190412f960f8c016884b03de085cb36903120b60b4435d90268b47436410c98288b43369c82b802b039210248708fc90b4241442ca868704060f8c2d28e330c2250f42d14611804e080c2a090e320960f2c07b8f7e8b4700ac8708fc91a7a34fc41a89ba8b4300ac0e495d3045e060a2cbcda720b2415c0e484091f4216841318e330b2e3f240fa85a320a217a61f185a5a72a09a22d1d05903ea014c82b82591fd2098c71982690056167c11c8b248b3f4e5404f90312096415c820880307a620549c587a1058e3b122cbd0571f4209647f4905903920874828868710c63a0c82597390d5e20b21f1cda707c641022b7c22300aa539cb91962689cb409c88286bb28d109fe01d90ce843b00ac09cc2252b3500ae80384e504fe04e4015856f0b6600fc9b7821c8adf2ad47f444e5894604e213fc1390056401c82c84a3007e16cc2cb426985123a0a10ec1e11d0608746644139a00e415c1039007159200ac134813883d722e47414139a0ae41647b9827f0d72401c828869500562b2401f81d103d6026c02a802312fe015401f8d3d1a7e0874046967309e604e4b42426993b63f2413491391fd109fe56495ab005507ae82c904b03923a0cb9c882c82c30584a9c402ba00e07242048da7005607ac82580fb000238cc102862504fe414410a83d7138e025e01380972f7e1e8c05e427f9b4e0724803802b03d6412c000820504fe3f2422bc27320b24dbc565427f8c4a16cc10f8f18800303ec204842b2a5241040f7802d07a609fc82886991ad216640008f7f10263f24436821b0bd240c4a6b814905e63b1213fc02d03de087c7e4805300ee1e6c3ce87e3101a15bc1ce41eba00e415c0f5820784c238ca0f5d0570056401c96191391b4e412c07d81c90812416413f90d903de081c828859507ae2aec436883704e607ac7e488631d0509fe820859f1b4e0724204827f20a208541f1d7cb1ad25cbc55d427fab62081e10f897e839f09a47f4402b9b4e0724564953d200e3e84103802b081210ac82590410b4a0f4c1ce8f77102a1e84701898483932b9c13f81cf14f2073c57380c51c66) (q (ReplayFast.packedGroup 6 0xb26b1e81771f0909f659a8c090a721b32139ceeb149905ae277816b05ca4f62138c6cf096509b660d851084d714c489d4269963e0876b1e87fd11f9081600a820506ae1b6c1b542059a322c820f3c015152e346454c41618d9e186a0acc15900da01c4576415994b201cc4f9413997f22af2027c5310d9e134caff402b89a6229a000c00100ea0afa000d0071b4e000407d904a80030004825900720a21a6403a85c30055000609c8765009e169c8258139200e369c0008fc88273401c74188fb040a333203acda7009e05640b080750d520adc3569059209641441eb81e7043a55b43d58fe91f42095c09c8e32843b416474180f1087608720f3c161009e01d435682b702b2079c7cb421d9442428c512407582c20af40b0828f02b2013c03a956d1fd2065482c84571e7d01d66d38e830ade3a0c0ac8161044a414403a905905063fa4a1e965d2096113c346826880eb05840ac8225009e187c2e6867d043a01d20b0c26d20b209ac8038161009d09b6135819502b109ae80381591d0623ec102c205086e3fa2102ce8304d6401a0e6c13109b64d020b0c26d2ada3fa20acc04f1f9205640e686a902c107367e4900709ca3f240ac9007040a013c13881cd1d05081602786a709c905660ac82bd040905860b09058840b3f2480384e51f9205642a49007009e09cc0e6d36f1eee07341024273809e169c3078df6827304e4062415984fa09cc027956d02b23fa2139c27d1b4e3f2402790070592412c000c27320b2401c027936f279a3ddc000820484fb3f2474187ad050a09f481e8fe906ba184203ad04b1b4e013c03a80c50b6238cc82083eb15e91eb64b98e828f5708640f3461d8aea18723bfc5b30cb11daebed91ef22f91b7638a8a708c3b15fc32c46198c4a16cc78c43e387c635522f4c45b08e231da2d0cc8f002a2e222cfd641236d12ae7f08eb709163f9a21ed4f70a45107e048967309e201041f343e39b12095c6bf425d84ba3eb41f1425d84ba370a1f1ce6d01da3ff213cc62503d5097670b80f31c59089e00894788437169c31281d50bda47bc2c891b71109081e6808d1f04ba33620f5c7471a1d0736a27952883973754715848b1c61018e0fc81fd2055017636e841e809f013c82b81eb00c64384803805d2272081a02ed05700c6013c0e581eb21c2401c10d9059039a0e241c182791d06017410341cd80c6013c0e5821f20a2415c0f590e10d62401c34a802b002a0a4c52441cb809e567c027806303d641642d090e104f2401a031cfa120ae018c12f900680c73e84031804f044a414482b81ef039607aa031c04f2b3e07ac7d0905700c610f411390510397072c0e64227ab36013a031d059009e415c11384ab005600545f786af20b200ac00a91332b1e3a0c031904b08a210ec5f54227809e3e841f19031044e564c7cb44ab8d0e566c828443d9f4210f40274457850241ea21ec43d07c7082c10683e283d7013c0f597e304324b0a0f5cfe9009e07ac80384572aea12aa22bc1eb0ed6401a1f1d0512b22369a0f5c04f2b3e3fa482c8f3f05020a0c49e903c80bb01740d5967c806300c40f58d8e873b1734bd4427b8aea15dcad681e884d329ac3348a7a839f001c7a241cb8b2a44e406290cf20b21024023803b07c505667e4828f04f61eaa027c04f200e3f2422b81ce809f415c0ac804f1c6626247e4826920a2415c0ac8da703de072c825404f84d2415c0ac804f045a00ec86797e0809f41447e4859503de0314204804f0bd24162134c269200e415c10382691f922b242cb81cf839e401a134d05702b208bc7d081cd1f92056411d8da700a609a4741809b0476369c11c822f20ae07bca08938b0b3e011c1ce42699f9209a44b94597813e51c20f5c1eb1ff90e7630c839d0b2e18741e988032ad60b1a371ca090b870054524415982b22b24803905725860984ada8e3289cb09cc82c415982b213942e18e330056436405d843317b1170e2728a38881f0dfc160415982b23f242078da70f5a3f243f79051040240c4189877e881f07fc8188f3f06fe0c640e341598fc605647e487ad0b86369c3d6840f1f91170e0e8820320a21aac2d689ad20b2542414489811d0505667e481591b4e0b042e187ef20a2080421e45c38dc60b020accd3f1a7a07d410181ff1f4241448188cd30b8a170c79f837f02b2071a3f1c4e51c661eb47e487e31b4e103e3f790510402103c81847ef8b5a3a9a3f1c02b002a080c0ff9031209603dc79f837f1496293c52384d922aa21ba3d6cfc91f4260440fa8da7081f3cfc1bf840e8f4f3a9cad585b70e551846a1e867f226e4dbc30847a589ce13c487147a38a1a43f23d0c50f27fd1e7609d81b48f37322400a8b828eff103c79f41b1838e06c2272c4e51f9244e482c9057013e51c405f8fa1008e00ec8208da703ea014c825880f1d060a1c2cf980505711396bf18045282213947e446e3880e604235dc5ad21ed19ee89c965c8c4f189c33d461d9d6e3acc12c8ec28c333f7481682591f1d18462e5844c8bcb11e464e45d1a40a1eb22deca2317ee01bc55b45978b2e40fa1cec39d208916962d28f9d1afe085c7c745a58b4a082c1068da48b4b40ac1078d9e83cf079c0f28575000e07822d1c1e503ce0044adc459b890233522cbcf9904b23f821cecfe304b23e6a1c5c62b27890a5e2718fb68447) (ReplayFast.packedGroup 6 0xb2638182b50db618f2154d0671512030c549421d96ae2a5c83387ee841f27f459a816b040a013c1bc82a92602087454c8b8106062d8449d846d20d2506c9ef870926b64fd47d390751b6a083c599421d809e4c84102816b059208740df4303a64213b4432860502c6463a10ec04f0632219410e930106f22c4c4a1846d016e0ac2164d067150d0aa65a382a9043a0c0c58b42a982d6419c1818a8e84e736a49ad905c84e3195c3ad969881d703ac6ac4269816e44320f3c14500da287a0b5c04f040a0de406289fd016e05ac1bc80c513fa09a49808b3d016e079c59b426989da0de491388650c0a14ec18b8cef098e60cc1f38e3927b908161bc8b38822f02ec99c404f8692013c1028015022e292a081c1770205013e1a6804e8147045440490b5240d013e1a48205002a045c1bc8899149e290c02793011469013e00a8a4d0e6e2344467847f0912138489d804f0d9e09cc08a88a111560c041a889e9234a210c051937b1e12202c32e8a4102ee332c2a58a44840b081408b8a0a840b0d249808269040a045c4fc8a0f13fe20dc51a4269822e0d345064205a6020d248338205168e2cd441885cc840b0d345a241a99d621f9c7b3416b8cae2324723411786920de408b816b0352325c5aa8c6f20ce0b245dc41a9822e05ac00a8b91002a419c134416b822e13bc10281a9272605ac9808c8682d732643678b5906f231cc05a8b5919320de4639816b177a05dcb5f863f213d06a61a69301035105ae1bc979f037205acab28df28353081408b834706f21b0c0628df30372211413881a902ee4a943e888ad11fe10da0d4c379177606a4154427198e209c45d8434786f203145a58b57016e2414154c63f1c96391c064d6710191081600a8205168d033e0679764840b0d3408b9067055208120f3c06f073235649ad8e3a82c301bcb4f4117822e05841bc834d192e325439b8c6f16aa079c56f41a798de2d5405a89a113462b7c2a8811509be062c63187cb0f9a13ac91393cb107e209c284850b0a1a143c0df8809109642841cb8ccb077e100c8b781a703564dbc26697570d8a0d1a0f3c0b5183e22ac3e79301031604541364161822e0de40b08ad715c62a2429b80b5069a2b84062841b1be62b740df83fb087505860f3811706f203140b08c7316b214d405b841b1be6324c43681be82c30de4062811703ce1d4c0b0863f016e239c7238df3114222ac32b81bf234a20a4421937b0cf219744368b4d19964c0422b826c90db4c0421d416186f22d2c0b0886c83cf045c1a68c14822f045c0f38753056a1a1400a88b083cf045c342801506f20d345b688c9018a195cb4c411791f6005408b85a116ea0d34453801526020d341bc8b6b018a228c15492530c7e11b47108e4716ba1aa4665411791fa1d4c0f380151a3224ac08b9301170123f61a6882c91630de445886572d3523ee1a68379002a20b447d8737168d23ee00a8fcf1671228e45180c5016e3902451c01516da2dac5468b6f1146309a124c17704924e949aa48cd802a301a40ad7290f5220521bcc53d06f213bc2b248af98362df2453cb8f002a3252447cb77002a31f243acc91002a2e2a439cbbb002a2c82435c461019e3a2c6e2825b1cd1207638684ed136a0b9c398433f867e450a1bcc53d269e0de2409c7371125197e0bb813110390de61a4834d06f113de03784791b690de61bc94c921365fc40df43798a7a4b942a88379012a426c2b59301096a12e40df90a501b654c44358dd7031e05c21bcc813182e21ac40992e509ee1cdc1bc8b551496323c6318c7b08f2197c8404379a5ca0de4436d30104d90de639b84e10a6244ec45091a526f621b408a837915b921b64bd8b5289ef2b845268c95192231f427b8c6490d7204c59a8813260253240df8c150876304a409d301102521a69dd937290c700545a14813802a20b45a38813002a2d0c4518a8690bf4ccc609484b98de19e463d405980b242922e1c5310b8520e617795ab0e5d20de1ab9826906300544518b3c8fdf0874590443b8e2e14e413684d30d9e10ec27088a710e604542ea88ab11da20a442187ef091a2b5c1cb839915aa13ac8b78ad90cf227a23f7c53d0e2e09b436784d3030a14e43a9804f09c221cc1808115114222ac3f791a5108612341cb97370eee2b62416c0151689135626a81151ae6062a40ec4d51cae04546b9481588ce4592409c0151679203e4c88015122920365da80151631202e509801513f1200e5d7801516252006520801514011fc69e7887486f327a45718ad515b227ac1bc47ef8afa163c37d881c8fc70c946f6406b80d62b823edc13102ee14cc08a91c924351eb600a8b0e8f57005459b4765966e1b1c59e475f94162dac33c8b7487d30e9c1f4473b8c720aac8c887db09fa223a36dc015115a201c36d8b0e8187030c31e4703843a2c7237fc6cf184d1b6e1ab836a8d9b197c233875e8c7b18dc473461b9f662db21fdc9e9016a14e439b83fa82d706e40b543fb8d9a0fec418460f852249522e6c015150d170e29a8c2689c3134c36784918a62124208bc3072e8220048f8884f0ffe462c2f584e10d9e14c4916948104d64e743ab8755091a045c38186ff0e76488431e884a8adf005415489fc8a9303cc07c8d4889cb03dc6e04457969627245a4443b82c22b8a0c9c115032510de5ab8bbb18e2)))) (q (q (ReplayFast.packedGroup 6 0x4fa43a480e50a3a591494a404fac2a1b2402785a902ee226400a80c902ca233c4688a4d148219dc31b8f0927d220fc39a94a482cb005405a8473254a1f2c3e687d1107e209c4568f0918ca18dc3ae40c98b5213bc892870d0aa2294c99085651f46142428693e922d643dc9f083c902ca099c98b86371f9640d47d28ec91b62014c06487e0809f05dc00a86e3009e31820a8c3190b5258542ea870d032e00143fb85f302a2332c85586751b7e5e2c8db41518e1a05dc00a808902a2233c5228871034505460448177002a178c23992a5111e26545f587cd0c6e1d24159887b0d3d048618c96150dc216a4386817709de00544c9880f0242054433b979a82a3316c5218c690aca14341dd41219486264c63683190e1a065c3fb85f31a862fa447191b70e9219d4160958f18d2038c4a38467102a39940fa8e62818f05dc00a8c8f18de031c525410380d6030c0168015003e0de4051819702ee06fc32d8103184e044c56d8a352dea04c495283511bc5040e0cb81bf002a048408196f506a2190456e8d6713d1040e0cb81bf002a292c9e581028243005456b8c6f0c820d44b7a4103802a2b7c1e68c62814701ac0168015003e028c52597ed1425028e051810302420de4016889908350486035801f10e65fb4453410380d600b400a801f06f22ec4bf68c6e814701ac061802d002a007c2d097ed176d01ae061802d0e2e069c03584ef2726028c0c980c3005a040c367802d0326030c00286370eae22ac3e78d06820705dc00a8875149a031e05a92a508e61f343d79334814700b40c980c3002a0de46368c710d9e0484521406b891200b40c981770e2e030c00a801f06f201ac29f92271e3e08fc051863b018e2b541cc8150818f065c08a810280d700b40c98177018600541bc80c704ce1b3c6f58add00d61d5c45587cf2d7d064e38b80c3005a064c0d3d3010225028e00a8add0e3a028a0c9c02d018600541bc8193176e202c1a68015176214cc20d887283270d34061801f06f2031432b97c1057e1e342f040c9802a161a063c177002a31c491d8ad681870d24061802d046e02ec00f9259002a0de41a680c703265fcc06280e3128e0324154863f1b92069c2b8881c834f00542df8a4a832700b400a88eb040a2b7a063c0c3005a00540a29301018e22bc4cb8204818f051400f834d018608dc92c802d002a0de408a80c7019205dc6f587db240e1b2418087c72c2a03944198c7a819300b400a8935040a2ee2063d7ed114e069c525404180822032061c02d046e02ec00f9259002a0de40618197018a09c2020c0150081030e11b8193069a032400f874d005a02ec92c801506f2154413480c3153e2034277853b018e09c607189471b9d032600f8717005a02ec92c801506f212241388197055218fc36780c501c6251c6e480c91b990aa692c8015111e178c5264271a4b209a40618bb3018a202c07189470591030ebf9878b0f1e2b644f480cb0cba116c061426990e65fcc5704193828a1c5c11b802d002a0d34980826d0176064c1334237869200b400a83791811081600f9259011213b4138881c80f708dc398402d869a0d24016932100f500b61a6802c82a31764235906521b500b61a4815106f2195c464802d2d3501ee980807b040a2d14134886316a909a659a83530c1e0aa20a8c269003e4964044807b032e0de41a4874d037e031407184ef02a220749f48271061a0754460891110d62462134c01f02a2181440e4151803e4c0492c807b032e08141bc8349018a038c13482b1125e27fc0a88b4c8593116c6e242b186a64b4c3ff882523161d7c154c7550d9e2cf2134c19701c62ddc50689cf02a3116c05b8dc480f70d340a8932100f6054432d820504d22c645908b1f163a5b049e58b1280f7054432d8205003e0de492c93cb04d22c645908b1f162e2c4c4a1852f0d9e0fd422a89c900f61b2c42085d50cba209c20a86330d5d09a62eb801e82a30d34102801f06f21d340628151103a5fb49f4830d164209a44fc415186922cd45a28b0f06f2031400f81b92f8205442f0853b059e0b6c5a197071c5240dc3678b6484e321648b382e7059e478210ed301154d083e0bb85e6818719e486394ca80e3079c50f80711515007e1a4801e809f3c2485a92a4803f013c93e80c3002a007c60b40418f2e28d200fc04f01860104833801f06f2226411f86c3041e099c0bb81910fa222b410e420f802a2eec509841b176d007e18c801f06f221941b4823f002a28b460380b5073211b41584103802a2e6c0818c0680830104061801506f2083c4f48ad7018a09c2107c3790186226400a820f2602309c6428a3508363202107c3790186083c3618115002a062c3e888ad182a087631e8004841f030c08a801506f2290c636881318e101061bc80c3002a013c27693010082083c56a88eb11da2b6c4f48ad70732134405a846d043a181c9de83170d921bc439894250f262b6210ecad515ae27a42368adb0732024455980711aae500c6d6420fa60200546068379002a045411f88cd09be28b2020c04f260213b41bc88650c0a0c5c1738cef2402131c1f383ef008238e420f90f90d5e42ac763416b8dfa3bfa061c34d040a083c0b58a0d13fe283c06186e282d7083c102837902d62e4c062865704d105ae107816b040a087439b82a905922d4c58887b50c79) (ReplayFast.packedGroup 6 0x1cdc1a481d91e0242c41cb827c83b30d2407f80a3166a007c1a481c70de6139c2ab852b034e46ec0908853064a0cb48c5908d0e3e583c55c863311120ae443341a786922b0207fc0ff0692069c51a8c83020602ba0d3c3490e6e133c0d386cf182503fe0ec80ff03e2144207fc349166a0d24516852b2116214c42e87b30f921cdc26781a70d9213d418c813b0166062c08794a301fe0d44191921305f61bf441c40ff82760d24059818b021e528c03384f50632007c4a980ff019611dc04782a503eb301cb9f8bd483b3028c00f8349038e2cd40ec81f1946a02e405741d98e6e14ac267908b034e214c42a86c90f92462c8f8960f00060c94846812d09962ae456081152906062c0a68301016645f447241a388ca31a20cac0c7147d05467058e871ce9048629591bb00064cda051c01f014604841a481508243028c02b801f02420d246468015170d04861a480a30242007c5a88c330f35048600f80a30241059eb57908a82cb00545c940a38692028c1338349014620b45ab40a3814605945e2800482cb015c05180c9802a2d1a051c349000a2cd402b80a3182e1cdc06485df046e3032064c057182e2b0406491ba81470d2405140c9a15e104a051c52b00ae001460b8c130e6e028a030cb91006e29fa02bc06100ae00540b2406180c2015c00a80c902ce26b448590b282cf07d402b8015168a1eb41a980050a560a7ca0b84a90e7503260fa806100ae00540b3897103b20d445a280150a5603241ee8a90819314ac00a80c882cf015c1b2801503ea059c5908a9710ea04c426d82ab06a642a20b3c05703ea14ac00a85cd0193136c0ca40578692015c0648061135a256c8594057803e303c60a80610e1a03240b385550576015c5ea84f506321cbc177827104d21fea0b4c639040a1d5c8c280ae80af032402b816700c21c345cd82bb06321754acd81690de60bbc0f8979b164e19740d1416982ce1754064805700c21c345cd81690f0a197418682a9166a068e0bb80050c720814057908b10ae21ec0d142a9857613d4780888905520cac69580ad166a14ac0bb81910f9a21ec0028d35181105a61a8832305522cd418c84f502d20bec41c816f025a509c3ea80e5216e214484580ae85530c6427a812711120bea134c4c329890906267958882d3043c1344167803e303c030870d01920c5402b801f038a0afc0b481670482590c3c296e50fc5059e06483150e1a05a415f80570aaa182cba982a912e20c948fa8ded13ae0c340b3416989ea0bb441c816882cf059c25f97268553251c0718e5884d32e6c1de8b3480af032409d806109ea0c64386805706c2477c9a382c326de178416c82db05ae528c39788b9061a34aa02bc0c900c213d409d894b0e1a466c18c80570e5e0bc416d93e126360d8413485e080af03240308361054613d4386805723361eea151c1d703aa1782138c31909ea1cbc17882ef2946564c3fd426983aa51bc44e40c98692032211bc5270c725d3484541a78a56227a064c0c9034e2b02102c639017611bc9d841a783ea01841028b5710e646ec42987c9034d08160fa8061166a136c572885101ca25c41a894c71735076638686f309ce1bbc8a18cff05ca0b3c0ec41f5afda01820ecc88b093e0e441d9800d187d069e0bb940724b65afc0878c85111631c20d1c2950d3905466458015170901860a880611059064e29480b72129054603080ef86923052030c0ef00c22d0a0a7c47708e2316a077c19302a201841a4801f26da217440381a3027627bc065814f01de069c9b6885d0f66201c4fe856f167a040c09384e9167260fc23b8764834f4db442e87b3100e214c8c5885110561b3c4ba826b0eae1d5408785010c7227f459c856f2e7e001459b84770c5260fc31a8b3a81df3424ba080ef06dd068e0c984d90a5601841a48b35032b0a8c587419380c2059600f8b3e82a305441a4801f235905461a4814f00c2007c0e1803516362a0c9b683070b69053e03083491669040e9b68853104a14ac31f80b708e2502403540b9a16e1efa030c0150692304c1a480610e9a155400f8151017206144f7810326da214c85b819302ca053c0574165a6da214c8c585eb0f9214e489d8505032202b40b24193a6da214c85b918b0f92032c29c80150d86290c0c8850522d209ac3648c2724ae142c149984108ca11dc63491e318b5053e240812709d215048ee852305b650f42f040b9869200545cd810309b20d2403081450a7200540bb978d10a61f242f5918b216e501c0c8810f015a02e46048165015e13a48ee85410d920b6c17787570c6610d4a1e814f1bf1059626986cf144e12320a8c34900c20544964813b27561e2c3c797c109760afc0ca85e1059e0b6416b816f1172382c69582a7061a090a0a8c103069200540a8412186920762030c349002a304c0818349003e071c09085d700c105460908bb7006e202a090c86f10a61f2400a87291459040e1a480150193007c60740378a7200da063c53926da158442940c3842607e477940a38c7201aeba6936c809f000c7b040418c96356c1d285fb16fd00de62988530f92462c824401f8692007a016d7ed037d007e1a6810309de01ac061802d002a007c1bc85510146065c0bb80c70e1a207419f83192c2a16a437082ef05e204840a885ab009e28d40208999132e4a9433b87c7006e)) (q (ReplayFast.packedGroup 6 0x43a2020c35b030a01ac0ec81a705160a3c02080b902820c8c3a382052c260cfc1a18769059643a430c800902560bfa0a0ca3d0166050447b819082830c245f140b989b20d6c0a08ad11e4203144f68e371c12279c562828508e2064a020c1d906b601ac0d3834d0082517c7909613154e045451d9311185901060ec806b06b60a2c1a684db051e069ca7e852d18aa28f405980b90082255c5fd917d0c0a132c387872b268e46dc0658403212a11945ff404180d60d6c0ec8a3d051e069ca7e806d01fa0de461c8983184630bc20184f100820f3a1a6cad128be2b3a145c35b28a50646714906d1b4105ee7228e290e32392a0a5d4d7206103f68439523069902e643e952322ed01ae0d3835b03b25494145835b034e3f1c8dd806b01fa0a2c0a5806b06b605040d391bb10a246949bd935f10a60a3c1438281017228741a7817a81730c241b7406b851602e40d381d91f8e0d6ca7e8c57131628fc1d2831304d201ac7fa40b98516069c0ec91bb10a60d6ca7e83a501722f844a890b7062609a40358bd8817307641ad828b074a069ca7e8185032225f451d8379017230dc36c8c2c83230a2c2ac81a703b20c4c1348190874b15648dd88530f922a9c08a845d0d920e9440c8a3a874b069c18981918e5618140c8414b8516052c9b683a506b6069c7e380fd90aa47c45f280fd147d0e960a5835b02824db442891a50e02409207ec06d251204b407e414b86b639340d3814b1f8e315a0a5c28b09b62b9442e87b310aa47c40ec835b1c9a069ca7e818512fa28ec5f0829900da0d346168379186e1b6455381152cc6052a1bcc6690da90a2e0d38fc705162b4a1b7c34f1f790a2e0ec835b05160adc0a0836f051e069c4f3936d26be2144429834f234a05ec140937a86df15640d382b7159e2ac418980750f4e6042145c1a71f8e0a2a1b3c0d108ca0d4e29680b305266102145cad306a6136447494ab06b6069ca7e818503b21cdc9b6921310a246943ba8367154e4db442891a513ce1ddc13b828b158e231436c8ac486cf4db4429918b04d50d4e1ad8e4d159d09f60ee82fe81fb21743d988530f9202cc13e82a51fe603f2137c0752b263f2481e826f069d062e13493bc82f71fa43e480b302f6062a1a6c4712a3d06460488074831714b40c8818b0a0a043c1a69168869f101c803434d8d920bfa0ecc1d90693069c7e34099808a026216bc4c105ad0d1e76c9096867f069c79b42978a760a5a196c01f23290cae0d3963e864b069cab84323834e192218ec01f27350bf60d382fc85f3069c17c42ff834e0bfa17bc1a705ed0bd60d382f485f710ac48142f1803e5e9a177c1a72c810bb60d38d3e85cf13043c442e58c56338a16dc1a706cd0b6618e8cfc8407080c7bf42d7896a33a2167c4090ff1015e02b94508593069c8f642c380ae4352160c0570d810ac606891cc85570d3c6b542a986963e1a13ec5391e4908de00a8d08840b1b2437b823683b300140ec827d040a0aa48dd8851234a069c3808661260e1dd41a885050e6a0ac2102c2ab237621743d984db034e0b0453f82a108f6081460880cb01a201bcb098cbd194e2a9c8538115262232d2160d1bb10ae21ec78d96190baa18cc51f82b385421a92155d1bb10ae21ec0d382ab0cc21bb478d9619177e17546fb86330d36118c23d84751466502c517427d83b209f45698661052a279c23d95030c6618ec4dc8545158909f60ec82b3161609f44fb8f1b2c3211ec62985d50c66581a159c52d159e3c6cb0c8df70c66175433082952046582415e860b15850aa68dd8a3f10ba1ecc42988250f92155c0d381850e8e0aa423d82a109b614b40598205182200f406580d100de140c61d8c252d2a429c61842b1a376214c2f587c90aae06141a1943d1d5e2a9c404803d072e02b43dc9514855746ec42b887b10ba1ecc42985eb034e198451d82a108f647fc1ad87470d421754319924f154e117440486c9072e1dbc2a28c2d016a23140b0951f01963084033901c85530d6c1a1943d1d5e2a9a13ec2a113ed0506acc81e502824d1a0ecc1d9052a00120ecc00503b22b4426d91bb10ba215c3d9887b147a02cc23d8205020a032c62c96570cc203444788c39214e30ba0ecc1d9237607c6429918b03e109c630585d084d31b24379823788ba2a9a102c52d016611ec84a41f1806e104c51f41d9806e279a0d3c34d00ad04a61fe90a7272e4b72077c6691105015e077801500ae2d12077c05701dd048608a84e080af007c02b83490145040e48f80151335028e6078015167d01ae2738481030a155c2a089af0f12221439785ed1179015e02b80a300d6032207fcf930e5617e43c940a380ae01ac1a48c16811f2c8c00a8bbc80d73284035834904ea2cd2035cca100d60d245cd406b80d6015c064834900d6015c60b406b99421cdc07f81d906920484274812700d62d544ff916902061b248ee8b4a80d703fc1a4801f0242049c274813b0e6e14ac051936d22d24d7c035885110a6217436483510c7e46943e487b323ba254c9bd80c514861b0c0658293050e38840478e0904420ae2051c0ff0692015c0ec81850a56028c4d189a1149602e463786c70db2318c63d95c308ee4cba090c34901fe2cd400f8349038e069c09083251e82257c1a883492376214c85b8121211a075409f84bd236204a460441d981fe) (q (ReplayFast.packedGroup 6 0x462094c06b02820054637826b17e104260a08559022227bc08483e9059504664ba9481021e0c0485f8c0682130b2c0a0801508ca302a080c47b17b503f608c82cb028201442ac804113de032c3a681850546069c08689d130620b343c788f301fa040433b810909fd0466002814100a215644f780cb059611ec0358113099e14b42ae885d0f662712080c01511ae23144c940db824609f2028c14100a20402035c0510282010400a80db2fda26a4162806a81b70614165804109ea04ec0a085570ab2005406d81192bf6600c38689ef0546477c2cd80cb0cba0ee487784490b961b7c0948c9106de31b2094c01508f6314c428882b088231f44548c688233036c020849d05a9036e0a0855901b627bc38681a71385036e0288141002a321c165814100a20054649847b0a5a133c2ae885710f621743d9885302520b2c0a08051002a324c15089a905aa1bb40208319021a1d1c23d89ab030a13d409d836718fe0efc06d820518e60464a8f85d500ce42fcbc983ec825301440a0801513520b543768041063204341658c9308f614b4267855d10ae21ec42e87b310a220ac3a3818509ea319c87a8c7f0252081408c41298dda175439784c11e4e0f7208cc2a108f60acc35186330cba34bc9d640518082155c296818500a213cc08c82cb07b21d1c2a18eaf07e607d4028811902520f649c68141047d04a608c804100a213cc0c281410aae005416581930e8e3abc1f9824102523022120c5430a5a07d6bd28471016a214c4128417072e278424d4193859604640288773008204ec0a0801500d626944ce8c530776214488c91a50dfa47da094c1850aae1d1c7578773002a44f424c80fd07fe1004179867f087e093c7d48fed04ae1c7c724411986d2010402882cb025204641de819308e207d412081ad211621743d9874709e606143b9813b0282155c00a81a72b7e5a0c133829917a9099e0d3840308e2547c13380670dca158a120c4f30c0a1ba48c781631ea907d6165908b10a61f240c981410482497c087847110ae21ec0208051079604ec00a80050cc2304c96781f484830b2c0c984712116215c43d885d0f6621448d283bd02321d1c020805109e606140a08015034e1bb4adf8005063204ec33091ff069a17549a3872f06a21bf43bd4193828204a411f41198ee6050400a806b132e422c4288853234a17ac08c4129859601440c28141081202bc845885110a646942f581190e8e15141de924b03261934094419385265d0a08cc4cf0ee60504020852d002a01ac4d281d703a2069c16d94fd06320de2028c05104ee0f62088c01502820f22028c041059604ec0a080150482064c0a783ef268e0d441fd8415181a02d4296855f10ba1ecc42988250282005423493f707320464088908911f23044280838f07ee0fe42ce835300a2523c383870512b24c3220ac141002a064c60443fb802a050460343ef8596064c06580150282053c1a943dd857e0314059915e83270ef41ec8747030a15141fe924b097e064c6ee864d25ba4e542264193802a050416583bd00820f642a291110e8e061492584bf090e0f7426083fd1bfe14b4120855f10ae21ec09d83e911ea4d1c32e8351296a1c040028c13032647fc19085d50dda1cba1f4c0cb06a50f761fe85450ab211dc62f844d131a377432684ff008e4b721ecc141002a1dcc1e4c95b00d50ef61de82ca877714b43b98141002a01ac0a1899484ef12740204267877e23140658bbf0899036e1df8545214e492c06d80d9090e008c04283e880d7050400a8c1700d6099a135c2991189099e0a0826680d709ac165806b07760ef40a0855926be0d444a980d901b6032c9b68851234a010400a810d04ee23141e48023024a30221e4d29b13250ef60a080150a5a050c605426b80d60b2c0a082670282156439b83bb26da4d7c428885306a246948c58953019609ac057827711890eee0a0801518250da60a08368874b0054516437986a2217a1b7c52d0eb101ae16582d500d605040804205935613d409d80cb01b6036401181231296528cbac8bf480d7010418c813b00d6049c3798805216101ae0a08015182a050400a8c0d0a5a050c39b86850e2e0504020813b0aae156400a84cf2116214442a885d12b2257460591a510361ecc1a6895306a24cc43bc86fd095a1c14383865d0cca01acb9c8c07181211dc2348399040a1b4c42483d8869b257c08684f50276032c06d80d90046048c4a594a317aa019c04282992d0e301a0a1c0d102850b5616580410632050400a8041000a305460b8c5308f619844288857234a21ec75e939e859700540a08a2c854b1194068829921290a6e08896f88517049c18c86f321623c0487282fe840b0a6430b41d983ae074417b419397aa301c14d855b08ea1774b7d41918d0e40520a0d603008103f62408cde817327b4719406b877e4d9427892a0804b0d8401240418082069c2ac87bc8083069c0ec8041056e0c3ca424041808207640d3806b030a0d6c7908747018a0d041a182d505a21da4874813f06fe54f2035c041062601ac2968ad118aa543c42a91f1147a14b45f187c1054a01b4a458c2301fa043c08a8c2f227a2a9a020c06b03b2069c0c2835b1f8e010462c945f1e421d1cb0980c51f820d041a18aa715a6045462b80b91ba60c245f240b9834e0b844ee87690012) (ReplayFast.packedGroup 6 0x80477441018fb6286a07fce9920c60a147e840e5ab265b4206dc9fd006628da03fc07f147d031e6dc8daf09163592041d229274d01fe1ac8a1080c3300c0208b2e804700cc0d380ff0622008c223807f056e592c030810902ee031a03fc02301fe0c44019812705de13a407286f900fe0d744d68d3a80ff00cc07f8311088e049c27480e50d9201fc0bb819526da214c8c5975080ff315c2598a3a80c309d462b402381fe0c44019812709d2111c0308111004601fc11682ff0d92036a03fc77d099645c2011c74d06ba15541888447024e0bbc27481a709020e0401186f90202020c03f8157010e05fca58824305be49041a0907322290406011874d0aaa069c240877d099604f43c28f2b05be0cf4920862b1a1d036e0198311088e0402011c74d024e13a478382ff23ba036c1c890e51a86021c0bf8023048d044601980e50d920406002810126da214c8c590fe820300dc51d406181fe00cc1888447000a01840f8936c81cb0bfc07282f880c305dc0308b03147503fe0d385590202044418780ff06ba09ba088c101034e01042ac80ff03825952080c1a70a5a156408883010202019c03a411182ee01042ac91fd06a2069cc05410984ea28fa080c4db02621f14a714023829a069ca7e8023222a0d041a182cd049a50ea07fc27515a5039616e8e3e81ab10bcade8430806703fc0728033154e133c296855f00a2525c06a978910ba1ecc059965308e230c2072caa7099e14b4019855f10a2039480280ff80a20354bc48033008202cc0628e4108e22e7a06ac00500660354059852d08f605dc0cd40d5800a14b4020803300a2525c55384cf0abe035442b887b173e441c5d640d5954e00cc06a8051292e133c0028041175214b42af885710f602cc08080cb08f601045d6811123fe429c9df40d580a201042ac80d5058a042206ac0d5154e00cc0878119099e454a06ac0d50236014206ac051006604641a58aa7023e4c442ac804100660704028834b292e2a9c3768f1b2c32054c18980d5177e0f6ca358df70a8a0e141f883511e5e55dc07f89dd15e658dc227411f80a2156402081c1021e035208cc0410066014408f834b154e054c08d85450231046e18f84f50dda3c6c17f91572b5605ba08cc10f26222e7a07fc177099e04c496080d311a503563768f1b06260bfc798822f057901460288033154e133c020852d034e0c4406a80ff06ba0464a26965d0cba19cc059811b102230e208dcb99054a2f2208cc033154e0464267852d0abe21743d980d5000a300405993348233035408d40ff954e133c01980d5008214b45d5855f10a258f462c40d580662a9c267852d01aa03fc1ae909d0ce6157c42987c90e5200cc088c04106ce2e8207fc52d154e00cc07f84cf022103fe06a8051154e03fc267852d0abe214c0208bad02322ea207fc52d154e133c18880330abe214c2f58129062201042968bad02862e840208933231614b48a586c901fd04462af8853020f1f2439440d5806600dc00240d3822a1f543eb87c923e2074a028c051154e422c267803301a62b4455384cf0066422c42a884f10a2034c06a8107060204441ae874d159e5cb4a404111959e52aca404107954e133c019855900820704845885101a603540d38acf02d2595456940d5a2e658f456940d390aa47c442987c910a203940bb811502624d2cc0e803c80a3059c5538559008207040d3917306260144083838480a301045d58aa7099e14b4019855f10a61f240288115103101460208037155500ce0a781a7008200ccb2e867301c6284422f8a3280672a9c0a781a70326044451f908b10a617ac42880e502ee133c29688c71196046451e919f146201441ac96f122ea5de4a1380d501a61cfc39e8667026a0a6c019930c82d3422c42891a502fa4d34568416782ce2a9c020811b0d9e117454e416780822ea20a7c167154e064c51f9497022200140a78a3c8223044451d4167800a2a9c0b38192829f1b3c0bb8168829b069c7b5411b80822eaa088caa7029e45cc51f852d099e0c4c0c9908b10a617ac094885101ca05dc1ac82752de25de4065865d023604447eb8a3c820f0d44267852d0abe214407291a5029a05dc9478ad3020e2b420a6c041175a01045d584cf0a5a157c42a91f10626010454e9213022a062c13486fd096205345ca92e300e62e720a7d173154e064c8458851029e28fa0c9c0411421053e39180048253075c0e882da823f047c0208a9d2376215c43d9173000a2eac5d68f1b2c32054c33085d50c66151434d846f173d047e55384cf0a5a157c429804122e6462c0028413175904668c5852d0d9e452a088d28f13cd04260e082aa81fb069c79f405187361b44ba440418082014407e849d02220424339878e82130104028849d021101ae274877d12963832028c06b01fa0144151811e80d7050400a8c0d0232010409d8111028215644f780cb0596042407e867323be131c57584bb002a0a8c086874d030a151c7c484ff129604a44378855109e214c2f584d90dfa01ac0a78bf317da2fa49a1871b13920e5cb568c06829f21bc42e87b310aa213c00a8c15002a520460480b5254d0466020813b022205042ac89ef01960b2c08480fd0ce6477c2638aeb09760054151810d0e9a06142a38f8909fe252c094886f10aa213c37e847108ee053c0578c71010a))))) (q (q (q (ReplayFast.packedGroup 6 0x53a206ca1f017616f2154c34b015a54f4129c2530b6e56a41a580750696094c2db9587082a104c16f82a91be60ddc19e42a986960aa412982f30b6e56a420984152a32369c8188fe91d8a096c0a482bd081a415a20ac2530b6e078400484150a7e43a44dc44158696094c2db95a900e9104e1a582530b6e56a420989b90a7e01d2209c253069616dc0f080092b0e43a46ce425388264364a4885b303c2012474680092a520d2c55390e904a504e60ac813888274364a4885b303c20124746834b0e8e2a9c20988ef06ee54da209c61929210b8e1fd8aa685530b8c175834b00121da487482d105d60aa2129ce111d76072c1298eb709163f82206c64d13d90fee75d81cb04c23b0c81f848b20a90fe679d8edb04be3c4a1fbc62b0595003e00784fe8107003c041406b801e01aa10dc00f04350fce007876a87e3003c2cf43ef801e4ac21f6c00f0e910f3e00783ce864f003c19341b3801e06ca173c00f05cd0b6600782d887d3003ca2443df801e25521eec00f1d250f6600791ee85cb003c17243cd801e1eea1e4c00f0de90ef600797e68777003c3b843b9801e5d5a1cdc00f2e3d0e5600797368727003c9054391801e593a1c7c00f26cd0e06007911486f3003c33b436f801e1d121b4c00f236d0d9e007915c86a7003c8b3434d801e48a218ec00f21910b6e00790ca85ab003c84942cb801e1642159c5312d4d0aae31b955e854715f4b7041f39a9a07cc6a7429f841a07dc7024277865e0bda137cca32a2509aeba98c5f148d080e410820304a609a67258dd91c75080e7f78eb909163faa0d4c1a9154d07fe25b84c50e59050e1eb85950405047e0a1874b03fe047a0f8c35103e1095e00796e50ca6162c30f8748826b24e47d0412f800a18ec31c8c2e81bf04bc06f813508b6119465841358dba04beb12812f08c6119c52f412fac4a297423d8caa81bf32ec38a8471195902be00f91c081133c3477282571be50146060951280470054485402183aa04ba00ec50d29c1005e00781d528dd003e486800f002e0e4487d8021003a01044994021803a02bc26c800f01120e44a0c80ad01760f7c4b1401d801e01444b7400f801e008400e89a68043003c0108023038a257c0578015006a241a011c021001e09aa00ec0151251003e00780230b1215ec32c952f003a275448f89bd0c7e02ec723401d802e0e4400f928304dd003e007801d017e037a011c9830046243206fc01707220e5406f4023801e007405f80228207069c03a4023802e0e441ca802301bf15042184023808216242bd8659034e008cc04893e815f09dc4be4051a5e6005a010d301002f0a7c09a801500a249bc48b80af011201447b9865d24de496406f8135002a09dc0078021003a005c4928913122e24b4081891a81bf037c09ac269026a269c028801f0112003c1ca8589072615ec14f926f1ec61964a9782552a260adc0f0429f84d201442c4857b0ca657bcafb82c4826b04d414f82cb0c7216242bd82690ca60b1214fc13500a249bc14f827711b6419c94b82d504da1b3c46c89b3079a240209ac051003e163413b857b04d20aca081d37b107a2722057c08900a23dcc76c8409072215ecb50949b2aca1a9c628405184d209dc044839500a2040c0578135134e268c4cc89930d9e11a44c782a323c60aaa151c26900a204d44d382771346266436780af132616342bd86fb0b12194483f899e853f09dc37f89c0826b00541348929015e258c00a8089072a04d4a0582d502062584234896a826b0a7c044867304d209dc32e82a3002a040c16d858d0af61bec1c882d5125a41bc4e5835502690a7e08182a309b200540578f730cba037c48b8923053e2afc2b940df802a037a151c0af04ee270413489df0b1215ec32c863f058902be204827704d201442c6857b0df60a8c48780af034e416a16dc2690a4e14ac4e640af820601441348277002a02bc4d386cf13450b561348277001e008400e801712522494367891a8207014408142cb84d209dc98f89d8858b069c82b405180a2243206fc269125101460d3826900a209dc4e980df0b1a15ec159c6fb20b509a646d8269003a16241a58747056509a6134911302050ace127835b1aed0aae4d5890f134e010413a8936854700548cc427784ee45cc15189b0854b0d6ca7a42a391b6162400e824f001e02fc2bd835b054609f415b81e104de0df467042a39c9a1aa47b9429b849e09f60d3825484ef466400a895e84df162400e824f2a2509ae081826980824662133d3df05fd091e00f8dda83435d9c0b9c1730341081614782050415090e635801516cd090600a8b62847f267400a8920842b0cbc68141918322404480c8689203506460c886930d1a407a0c8c1912025082e34586910d2e41f2102c68f0d3241da0facb5906b22c420f8cee506e2094478641d39e2208546b8419b814a50f43168522832b3f047184193867250f46ff418b9bfa433c7bc417fa1b2360a0a6c14d121229544b38a7082df03340688b1682d3282c0198a7282cf4c0418e4141960a0504556415394160104539414182822a520a7ca0f006629da0a6ca610bca32942368cb081d7399c07541439f8636141058f70826b1034afa41298d263ffa093c5f52ee9042e17f810b05ed047e0f98d80823719848ff9279273d0466592805117b9044609693748213) (ReplayFast.packedGroup 6 0x321c8a88c8481bb017c0e48b3500be07245cd81c900be28b40e488b71132496402f808502220374087925900be072460b410f819a02d40bb87012c7a59ac86b83590f521f1c41187dd249a22ec08793690ef65614280865d072e107420b863308da1ac4632828f1b1504465d88b4b18e231cc86f8a42810b041c0e4805f0222021463790e7184d04465aa90e70a21021606e81c907d20214083811100be49649808bb5190e28d462e836306b2033405a813c8223017c92c96350606055c0ad8081190644b44f8911921461af42e44107810a0fa427781c901ba017c2448111020e58d4a4d81ad060645bc0b194cf010215d45f881e914962ee46378b5527be27c405a80cd1b7a0a7c6e341078392017c604811107d2072406e805f24b207540838c97269e142caae982d25524dfc1b441078392017c51681c900be2e6c244811102fa072402f9259019a0d640838b4908da0e641b18e8520ba58dc1d8410786b203340cf81070fa905f61f481c9116e017c92c8873192a2d5c64c8c71149a0c0c05a80cd06b231941b1813d88da3a148918e348223122404283e909de072445b80dd00be4964269811110e62d5c64c8c71149a22640bb80b52cd61f543ec87c90bd61ebc926810f027a1234364817d18ca11b4b29417d89de58d48b7816304cd04f61cb916f174d04461f484ef0392037402f9259182e04445cd87370e021b3c24485c309a658f486b93751076140c0bb84af091a2d2c0cc839722de2d22088c7370a9a290c50989ff02fa05dc205408587d213bc0e488b700be4964990865b0ace142c0888085149e29345098a3514960d6423f4111899204f44f8844c810b196c0e488b700be496421d80850a222ed464390df190902161f484ef0ace142c0e488b701ba017c0888b5718e202d4167808518c9044621d81c900be49640888bb11696437c639411188760fa427785670a164c840e480dd00be49640888b1111220b3c4018085821a58d4042936500aa005a088c6cf09a60c9c5ac81f50e021cdc088847e864f05dc05a9559059e043c193961d13e24d9221dd321039222dc02f9259114e325c5dc8c6f226a2d521f4c1c9037e0daea1e8f63097215b216cd43d19465eaa0e4c0dd24b2007ca1e80c526023d8c55384b9078e0efc2b693930aca27c40de844f0c56328c0049533044e0ec40e48377056e1aa4920828d05be139403f82d918a2279406342d98166072a146c0c51471072606286b90cb205e62d9953c81bb496400f81d501ba50f406293011ec62a9c25c83c7077e15b49c989f10e1206f4146844f0c56328c3559533044e072421d808f0b5a3c64364952505b20d441b5847502f23f04c038a6682f30fa40bc8a1688eb138431f8a0287d33c2c4f3436b9432283478589f481bb037435584df04e60294285802881bb22dc06e81c8864f2d2463190df18cd0a3692c8df709bd0726293852881bb22dc02f9259003e585ca1e95ab1ec60f1c1df90e5250627c4227808f1bee290c52684a90c7e40fa047c0e91b6a03ac1f4405f811e02940e480dd00be4dfc12742738aca12942b5424b86d22212047d43d089e328c0049139089a12e48508273002a023c12586a92602426c1d88c5116d9092e1398015011e50f48508b5f03920d94439844f089a49642a78ca3015212fc5068e6f064e0cdc30d408f84960724a1e844f011e49642a7865d0e6e2292047d2590a9e19741b2808f0522005492c836b0ffa1fb41468a0e87d3121c6ae4327853a03342368e7084e74e4c26f84b91ea507260e49393264a12d425c8f490a7e15440d2819a8393496423a9321039206ac1398355019109ce00f903c839309cc23a934f0a1655742879301264206e48c484ed002a49640ea844f2142113432e862b0992131c0da835113fa16ac00a83e916de2e040e48b61127611b419343e98e6e0a741b6830107d109ce23a934f0a165574980932103724624276801524b207545c98a0d152e2db41aa8273089e4284226862b16be5aac263806f08da16ac193cdad064e0242139d18916da4c840dc8a97141a4c040d584dd16be5aac037846d04e513769a7850b26de502a23ad259105a11d427781b90ace196c28792eb10c60d440dc84ef002a2cf400a813b168e11fe61587832dc511d6431801513fa20b492c84752576032223ac0152e0d066626e87010e6e153429a847f139220ec8d28507108e066499940e981d211d2296cf1310b6379a294c01f1bfa062c0628047258d149e31285a70cb113fe18c83ce89d341048258e3315ea369a272d06120be36ac57a8e3689c328345058a0f056628d226fc451089e12e4a3044db814a52a226cc3810689133e6f98f6104c23c72266ce670a910fde2e083f68117303c0208b3480b30164434808a80b3015402c44a9946a29041cc8a42893f309c51a847108b632e2243c0f301da3542074c0f101d111d6ab480fb09c911a62348a4708d711cc002446988e211bc52443ef8c860fba231d1e30a3a1baa22fc4670fe21b3222ec115028e42d440c40e99cce55a40748e1888af069c82c44558b66445a105c317071e1caa102c1a71a7906460c882050d2a082a224c1a71b39111e2cc83d10b765cc2220c61d21a510fe0d3954b23cd10ee24f82e2886f073c05f8381013e0d0a20fc3d90e5d106e68e8d1f04a23402209cfc11262)) (q (ReplayFast.packedGroup 6 0x2e4175953c81731c5c0de8031018a004c01580b9003e54f41b2801f01c209b49ef830f04a60ba41fd80ff8c4a1dfa070c4e30a760c3c0bf40b9803e3672015c0130056007c1c181bb006202e4042862f0c4a43a4054964b066e038432c84410b4e1ada070c53f1bfe4e4a05cc031018a007c0098d9c805700c4062801f0376095404286b51dbe18acb258682802700c406281bd0e2e007c15b837f00261ab4980821d01c21da405c802b20721c2407f85ad03c23c6402481cb04b612aa07fc7172072007ca89824f2a660b0a009c37f06ee0adc01880c5037606f438b8365003e078c0ea808503ea4364941826d01fe004ca9982dd00920e04316834081ff1864071803101fe11f435740ffa1b2438400f85770b6e093cbe780ff1f8a0fac27282851d2103fe75f871901fd07d60f181f506fe00c406281bd0e2e007c9808a3921d254cc164420f8b6e0a5cb388f1883c707d41bf8377056e00c40de801f029600acaa481e283eb0dfc15b8031037a007c95782530342078a0f3c1351c29078e04880c50b4a0f8c2068e32834314fc2a889b91c2609e2070c6ad01c214fc4dc40e1a6020adc38b802b0dad02e60a586ad20ad00ae1bf80310e2e007c913802b0a7615e43569661029500ae01880c5003e02e40159056817309546fe86b50d7218ac30485fb1e3100ae10e8031018a489c00f837706fe00ac712902904c610447c79241185e0b7c367902e805700c406281bd003e02e415b8377043a489c29d8525006206ec0de801f29ea0c240158ca30d560024be7936329ad00ae357909d0baa00ac5988b99180a1902015c63f00562ff202dd61b2406016c070416d86b205b20ccc31f07b905b6b1e88512a1e13f427d816c832700c4062417d8b1e092a0b9c68d088d059e0ec841e82cb0cec0c94159a8be442a0abc0f1090d051610081e281a707541fb40cf898a0b9a064c1a707e102f6331800480bf00540188b39002a017c59b801f016211b4825405f80be034c064405f86ca4f2c05e805f037d032600a8b3a817b02f418c8864817b033c0a293cb0372034c00a80bd16ea2c5c1ab80c8817b033c9e581b90e6e489c2858773002a0d94a0581ad0a9e02f432e823706d90516018807681a7033c9e580b10062034c0dc87370ee600542a7843902de038c747845b027a2c52069c03101620d949e581bf06aa005406981ab123a2ce2077c45b1d1d034e00a906108b62ce2067d3cb255e02c400a803116da03bc5bb845b019e034c1aa906081a70d940d580d31d1d033e00a8b7706ca033c43940efa7964abc058836500be06fc43981ad060603bc930405fa44e142c850805f0a1e14349e5801f03560d0a09ec0d70cd20682090c51d02235c0c2b24101875a29b406b8a1681df00541b288a7060a2cc2073c50d1be9032639b93331166462cb5b4077802a2ce2018c0c900ee0514018853d2312007c0738a4b1416489c10e80ef142e190432f835102b2549451440e7806227f401880770192039c0808121043a28b2080c03102ce28f2073c0310222462408080e714fd0406018811102ce2a02073c0e7019201dc0188111149e283c515821d01de0c2408040e7819201dc0188111003e293c507821d01de0adc3678f0b1435032608880c9231200545a18167105a483c03b40b1802a27f203bc0b100ee005401881112312059c09e91b91016282c50680e7141d04f60588077002a00c44f140b1806214f491b89e680ef28b4018d4c9006204f400f80b1129900c629e9301027a00c403b92e502221aa40ab83ff0a7a159498084010a3a12d400f85511a1e05946a2826e82cb1004a3897e282af1aa421a842f008e3b4c1da407780ee4292069c0d1111d00c600f80d323724b9409e825d102e00c2038c107002a01c209ec01f01a604f4a0881a503564c0429e856525ca220428e90b903260d0a09ec0d3034a3d5c98080d301b214f409e800d02ae011c1ca415787fa14f400f92dd086243a41d390e329761aa404a413d87fa14f4a0892e5110103be0dd94c881a714f406983fd25ca426c98084b9214a58dca08888080b30ff429e805881a7059c09e95c101c6034c088853d02ce32fc9138e8f08c232a2069c15702ce04f4ae080e30a7a462407781650962129c38091bd192a2e3c91b821d02ee3a3c0698b0881df055c09e853d02ce2eec5e49237244e0a4c55780ef1785059629e81672c7a1f1c0b28b77111e05dc91b821d016600f457f416586b219a40b9877a82af059c09e95c1022246241b28165114e223c439854f0e0219a40b98e5c827b044429e9189003e4c042b292e509de04f41d688af0a62055c0be8b5d17820454107417d875a038c037817d16ea2f1c059813109a905f62308e7c82af2c2c57e8aed152a0924556413d8a7a159427792e501c6044409e8157217a05f410e86cf1d1e06642308a8b15e212cc5504199951e2c042598aa482fb2b8c56c8ad50e6e1c0446a4157827a14f42b284ef25ca4c048c4826d04e61b3c22e829302de038cb2f809103ce358209ec53d0aca13bc77b94c88223426c25d853d22064eac139410fa10a51c2083c4a112c9035668e8d3704b23402058c53d287a0354058809f24d102c6a1e853d086a43a484d84eb09c602c206ec1bb06d5021604283fd213612e47b1408580be49640e488b7020e021406e8511176a) (q (ReplayFast.packedGroup 6 0x3ac0eb81d501ce1592075c70d2fd619bc335836902fa0d4c4da40db90ca0dfc8d140af8c561ac2055d09b018901f6b658a4d05423242036c031000900be691802f19b501860d38cf480270474030806d01560df41bb80db0026195cb3d8ced00fa16cc1b79549015d01f603e83bd24a5004e036811d01b602ac1bb837d00c2004c92994f5269d036e08e80ab06fa018406280da81bf11bc23d8a0281b701d453c951c81771d045b380b7140d02ae0628061089101b603080c5015602ec03686a90c3e19641a58d9c80db069c06280611b3a0314030806d017604741be837f06ee0adc05582530cb20784003800901b6188c356833d05be05ecbd681852a625eac0808dce81b75524a2c40bb834e018408e80c501760ddc6ce40bb81564f3403080c51c2a39241408e3680db018408e80c500da03140308150815716cc03080c502a216cc030811d018a01b61be81e680c3047406286250156065c0dd81b70176036c06f86570cb216cc2d381a702f20dfc15b945902f60184874827b0282054c03697cf03e6354a06fc34b01560d6c06f8383018a0c3c20a953c81bf04741a580db07b6525c05d80ab06b606dc0dd8557018a0dfcab681b50986037c075815881bf55b467680de82b30adc20a90e9026b54cc17f40db81560d6c2ab86250b5e19643b1956d0e4209e205dc625017619642d9811d018a036c1bf822281b7189405d86590b5e169c2d9811d018a5f6c929814b06fa04fa05dc11d01561894062834b0176494c06d95270caa169c2d7824681b7047405580bb24a60d2c1ad80db06fe549415440eb8a8609e206dc34b06b606dc0dd8557070650f4ab687470d5a4d1c261814b0ec610f205dc35b02b102ae05581350176494c31281a10492196205dc0ab017614fc2a880c519b609e205dc0ab003e189406286590b5e16c4af88aa7039602ac31286590b5e16c4af8811d037a54cc87440ab8c4a047406280ab06960df410e8658815702ec12586250b66196420a811d03821274a92831b056e07540cc9497018a02ac929841301b627f405b8b6702da2c5206dc0330e8102ae19790e9015602940e08e2119ba336c41a876305f2056c07580da8177092c08e81c10c4a075406280bb06fe1aa415b956d0d5a0ddca1e90e9213a113c054825903321d1c12d8e451c6e3804714820d2b19096e929814b0ec634f469f852284b304740e080c50cb216bc11b814b0202494c6e7424b823a070406295272a7a189432b94970caa16bc2d38ced023a03141bf956d046e052c92980dfa26e037c7204247aa7a0dfc0a5422386f654f210ec5b3027f069ca9e411d834e047431282230cb216cc062852d023a189411186590b5e169c32b80c5051e1aa4ab6943d21d2113c09f8249048e0872124c3132fb5091e1a78f32843b494c10e413f86b604fa11bc31f2fb5088e08e8625044619542d79527034e08dc12382bd242d091e11181a7023a189432a85b10b5e43a4b09800900322a9c09588ee846f0c3c13b838484470474312824f04460d2c18783112f9e068403a422386960474312824f015202ac06295e107120e1420a86ad03420cbc19b85a31b1a0bb417b9613164a1d8c019874119ae148a10ec1011b750476062811d1be5083e0d38f7683e307c41c241e385220a5452441c9866244820d7c747086d06561c08522830757044e78a18829b0bb413c40df81be428c0a6418184a6519a032c4b9097a01920bfd2e9018903762d98f9080fb031406e807d003e05fc426837f0fe905fe09a801f2a3904d601586570a7e59fc8f340dd803e02ee062953c80fb031403e801f2a7901f6147802b0e2e007c06e865719da05fc0dd8377212206042ea860d2396164c665862501c603140f380c500fa02cc05d8a5d142a04d406b8e6a80fb001405e8183140627e4502894500f9060e0b78e9683030374062802b003e5474b3f8301003e052a0bfc0dd00564c9432b40dd803e0a3203fd09d0f02328c26088dc80b750f441a402b8056007c02d83890062031403f80dd1e661ab43fa40dd80fe00ac00f805b071203743568f3281bb00ac00f805b071201fc01880c527960adc38b8f33207216b478c888680ff00ac00f805b071200c406282b72796196c38b807f04a6083c05c888680ff00ac00f8031018a196c38b9325017228e202dc0dd00b600ac32d81e3279600c400f807f070e0d440c0824702fd06060f1921c82ff031455383010e2e05fc0c08a5b14322994750831113e906063678c2b032905fe23a8a0c80ff00ac32d81810ada13bc00f83730ad653d487495330d52597401893cb061e05fc0f180dd00b601fc5534181803e00c4015865b27960c3c0bf81e306e6037402d8aa703020ba41689241230e01fe03f8ec0830300ac01880c5003e1fd20bfd0d9075e5ae41d88577294e05fa06ec02b116a00ac0c08373035e143c2b5405b8056060c0c0837300b6007c1528b7a80b7037402d4181803e06020c1c31100620314015801f030607242b58d9d0a1a143c1b98342830700ac9e5830f012200c4062830101c6060c10e822302de02cc6a5422381c6358210ec0c500da088c4f68dba8307038c04881830166352c1118dba83eb296c31f8a5083c700ac32d803105d61c5c00f93252ce202e40bf945b0fe905fe0629512817315e4b30402b8062007c06280130056) (ReplayFast.packedGroup 6 0x401a03ec1a71f9101ce0d38fa080c3069c07181011d0500960d380150e9a155401280610342002c05581ff089202cc6fe82070c4a343c29e853b00e602e4718807d1c2d02ce0d38015004a068405581ff089203fc05981e31c5e305431f86390526005452180310dc502ce0d380151c2e400403980b30062293431c86e280fb069c005801503c601f492c80c904c101f6089807d0d9e230a0f1c01500e602cc01881e284c3251c6e140ff81fe00c4a3341ff834e02ac00a81a1057e00c40398e32815709bc0d084ef01550686030814f834e0982030c1a704de04ec1b09831268e4dbc84e402584e61d342aa8269029e00940e280612d2251c415f81ff2b7a042a012c0c50a8a1d340c289ef004a492c667414f834e3f1c0d3826904e609bc00a81c504ee01cc135827b062a021c85d82bf1e56053ca9381a084f70a9c15c8de084ef09cc0e282690aaa15140d38cf5034e0afc0a78279034109ae00a826b00e637a2134c1a704e600548ce8d6300e60714134427391c209be133826f032e22dc0d3826f032e06fc133801504e614f403980c51bcd09ce1378267001600543a6855504e612d4271826d182a069c0bb819704ee02cc0df87291bce1f440628fdb210a02fc4568031008e23bc00286c921fd09de00a89e7149648ec526427384de065c0df856704cd00960d3802484df069c00a8fc7173509a60d3919d2471099e0e380fc84c70e944fe4261838a3cfa0bdc497092a05ea09bc1a705e654f40d382f3026d096e0d38ce71a720a2468a4257834e412a0ffc1c5048d07660d397e3227228e20bfc1a71e7105f60d392c28217069c0e283f880eb095489c807502160ae435a410b84aa44e435a8255013e4e2c89c82ff04721aba064d43d014a4dbc01440c1834e1da203ac1a71472039c04f94eb034e039c08580c9056e516c81c80c106fe05fc867803b00e9042e0d397e302fa0304069c1a7080d03260d380d302163de4064817da2721aca085c1a71bfa034e06980d581aa1caa073c1a72fc5034e18983170571032606a860701a60322070c1a70f21034e18982b88193069c30395b11ef217b42fc80d50e4a1ad4064817d01a5035612b81d90bda17e40ff80d509ce0c7438f40d5834e181c12b95b101aa3de42fc82f7059a034c35a40d58c0e095cad885ed0bf21aac07081a701aa07fc17f81d9021601ec073831d2ef6342a085c10b2dda0bfa12bc6050c0e0954ad5825684b3069c6d3425784aa43640d3843309d109560d38a3884a3069c16d833d030a0d8a125c1a71f29054e0d3815282bb05740e34249a2025c4a123cf0d1dca094478e40f59042031c07a8268847f064400240838c56020a111cecf1da21a1c766421d9ffa4314801420d89765032057c0af04a9082e2d781f2824f049c1b341f38c4a194a08fd685023d054e0a9900683cf08bc977405d8c8e0174376820a839708c4ad441b7836a13e424141b58b060e32094c1b50d2e04a20dad0430d2a3ff20b4c35b0679053e6f3920d1e2500ce0a7816900660acc53a41a19e763c4c1308de6833315044db417b813e4d82087c205021d05e6359800482b3193400940db81b64f2a0a9c15104c20b120a8c1a71c65051e0e3804e828313d41908126807b051c85a803c827b07440ea8f78820f28b46058467000903ae1ac813c80e71b0c075407180e2041c4f38801002a01cc50f41399d0239ec2458e4e826b01149e0412b9cc203b46f9411d8bd2090a075c9ff016e2d2a073c50b1ba10386ac380c1813e4e2c17f407b89ea13fa028c00903c1007e02880c100a2039c07082e922064f7c175807b003e0b8c88180c481cf440c03d801f01ce03146fe40e780a203061bf913080f7440c0094051a2e212ec028909b00250146028801f0e9a0d7403d867b00fe490416f8a3880a345c4260801f0aaa01443a6835d2cba0cb4060951329ea3f6c17f40c18e9a007c03f8ca30a7604d2028d10303b245c425d8713098e0d7c005801f018a1d341ae965d065a01ec315824f225250f403f834d0012006429d85b90b5a04ac22683e7065619f4048802b24a60404028407b803e0d748b884bb29ea1592028c1391a91006e85e89e6801745cc07582bf0015003611d807a8017006c00680eb09da007c028934f0a121434287853d229a4fa437086f106f2039c38685551bfa3de404f8445065e4334bf680c121060bd42e5800b06325742073c70d05be0bac398838b06890146276870d2aae006c07586ed04ad00b64178442803758544da800d003e00b400d82330bea18041f68051019318ac30f8f7880a300344da801b0c020f34b0a8233005a0bc407584ed003e0e3c8f0909b065e44947bc401b805a006c4da80eb09da007c3a6914d27d2430c35d8dfd1ef2027c197909b21060bf2016d615136a03ac11c802d0a1a103c868402da23a453200dd615136a003407585ff0c160f3488e870d01d626d42ff85f3001a0e6c1e683ed05ca585427682f125ca449400f8f7900360b4407390d0803726d400696150bfe0f341ba83190059003607584ed003e0324972800d0dda0bc2006c1d503a2003400d912500a1032600f84ed01d61d9c0648023131a047411f800d0afa1c3484d91250766225440782ab132d04764938015134903262c581d503a2006c2c2857d06260c2c12b80c92716544a075c4ed003e)))) (q (q (ReplayFast.packedGroup 6 0x24014958704a60b7c07e90d91e3218b4b38830b038241c4167837702a5007600e817d0b2e054a00ec02901fa006c86c81d106ee00ac02280c5003a0c42015c0fd06ee0dfc00d804d067e0be41308577049e0044a968102805300c40159253018a054200fd529009d006e017801b061e451a00dc0290b2e006c017817c803700a4009842d003e56f42d9837500360d6c01781d1038251c404e807f0066033c0a084f50e5a0b7c1614033885a10ac83884250b6600cc32282ed28e202740e8810f0726146419985f10332397c17c4033a2121884019407f86020b7c8f3401b805e00a4022801f06ba154418781df228e06f40dd941128e20314050809d260214f497280312a662a9c40b83b5000a01fc84d821d096a025403081390036341475f8149018d01fe014802f0b2e05f2017c01f06ee00a42cb80c5005e10b4027402f805200bc019c2ed021d00be00f8029018a51c40c4802f0b2e0ddc15b87512212013a017c2050a8a26e43a382ed224100a600f802906ee0a3c1a883708053007c1ae807f00661544014853d1d3e4c04224943d21d220d4a99802e816703fc22440338066054c224956d029900ce0a98633061e451c0ef801f06b605641ae807f06a207440e08449066e0cd4a33862500f627f40598033146902ce224943d09021504052c2ed0a4501fe0098152805309f4a1e830f228e06ec03f80050c22064410f81b7014a00a203fc27d0d7202c406495ab011d01862918761031d007e18180050166007c030804d00fe077c18782ed040a0564130946719f60c2416781dd03a202f4290832d0226070405d812f1c8d044eb018611030502f600f8061009a01fc176820502b20984a338309059e07740ef81d11a1e0c2c126862b0052060a03fc2cf04c21d3403f40b380c2007c0ac804d04c2519c16783090869018600280bd0166018406240bd808a074418881af0ea24422059d5d31ede514a030c59700c205f40598045282207441888261003e08b41158cfb038202f49f182dd27cd02f63a681130c4d02ce022941103a20d1a030c04503a20c443a6867f032206a400fc1d10aa2007c002830f03be077467d9453037a06ec102822f00c250442cb9471018a098416d81af03124b9416e82df031e4c0455390e302e219fc11180bd0e7101861879453045a08bc67d81bb03ba0184071963504d2004c12580a505b101861879453045e33ec0dd801f032a004c29e821d012a02cc13082df03ce052c0304195861e514c1178294830726e40c18453078a0f1c18e81948307060c168c63905890a5600f824b0c22137c00f80050cfe0baa134c53d21360ff42718880843b074422a867f0b020b4c16a40bd800a02f408a801b04d21a1c74a418383063ed474b419982be17dc0aa85ce82b306643a3821d002605643238545000a112414a8d231a4a343a10ec153033306a4129404d85be0134a4891e70a8a004a026c04d05a208740cc81a9845a040a0ccc2d105be08748708345020656ac0fa814b03fe0e8403e404d85a2066410e82ed05b6092c2d981a90a3e0d2c1688cfb05be013492b94f6869710c4009404d85a233ec16e81d1009a0ed41c08d4329ed06a62d9801305b60814148818f0a3a0adc86c843083330b4416f821d040a0bb416e8377065e0cc4199824b002644040cc81a8817702ec0209516868b0b7c168872b2b56040a1a1c72b0d5a035210ed453065e11220d3c1a7043904a60d38128836f069c0db4139834e04e202ec1a700b902be0d380ae82d3069c0b44341834e218219ec1a72bf107c60d381f0827b069c09e4207834e081a0d7c1a7035d01fe0d3807e865b069c26d432b834e1362193c1a724b90c860d3841a863f069c4b6431b834e0fea188c1a7086d00860d38020842b069c10a418b834e062a185c1a729bd052e0d3814a80c7069c0314309834e42e2181c1a72a490c060d38f2e85e3069caa442eb834e3e02174c1a71bf90b9e0d394fc85cb069cadf42e3834e0e4216dc1a729e90b3e0d392408587069c16d42b3834e3f12157c1a71ff50aae0d3876c8553069c82342a7834e413a152c1a72a250a7e0d38f78852f069c7624291834e0d0a146c1a720850a160d38ffe8503069c815427b834e3eba13bc1a71ff909ce0d38eee84df069c7de426b834e3c4a134c1a71cfd09860d3833c84bf069c7f8425d834e39b20ffc1a720a107d60d3903083c7069c74141c9834e40f20bac25f058905360d3825c807b069c79f81a72a3a069c0a6854523ce00f41ba9546807b069c0a6854501ce479c3a382ed034200f420d81c9087d00f60d380e7029a15148f381a103ae1b24b098aa7292e1d1c32680ad06ee0d0c0e7843702ea00ec081951925ca426c25c81e304ae237c01e867f017a41620f1d531214906860d382f5067a0ddc09b414d834e053415f8f76829b069c32697e282270ff4bb74001834e0002080c1a72a39036e0d398308173069c25140b3840a16cc0a681f28163098c01880b3006202c413180130172280c5058a0d01b60c4c06a86f30de218fc1d787df20d502e601880b104c6031400980b901b60c4c06a86f30de20ebc51a81a700260b140fa84d102020abc5324101834e004c00f82c50d9218fc5338491022a3cfc0de89e68173069c0628a6314fa494cc0340b1816200ac51640b38a7e004c4dc40ab834e) (q (ReplayFast.packedGroup 6 0x3ac1178ea701aa516492b80070166071c79940d5800e0bcc2498d3101a903ae01885130a321124ab6805b014601e206dc007039608cc18a80d5838e3d6c6bd83d71ea9009e00180d50b7200443428153043208bc753815100fa09640ff82c504ae009c07b814281ab000c12a4011800e0ae400840a589e2339202bd201223e4f92023c0b90f45004686c8010800702942898519085610a401880d50b72436402b859702fa08acae982191d4e036c00186f304e24ff2001d0d90b72011c075872f21820834871828b2822000a075c607062e059a06dc0070166052c1798d31028d000e00381c70006226c72d8ef480af03542cb842b02fa03543d290d90456574c02b814b0165015e06a90d904561e9405282f30d7e0b7c249830100ad03562158047219e039a052c205084610a405240d38c0a13c4376833d064648041f740cf800e2d640208c8c8193001c15c40c7863e02f61f5809481773d6c7aa83d11e9900a618b8028810f021c04a402d81d6141401640b390c602ca016c0d701d64d543cc85010fb212b401640b3800e304a057c7470555024e980800724b200c404c800b0692025405880b30126265463d8c6918ea0eec236888f0d9e045a049c0070062024c6068007016200c40578c088167001c92c8031001624d45dc8bb111222ecc5da83bb0e662eea057c0b5111a0e6441190ac8147001c3ce81b08117001c0454099800e2cd2037c06f08f2176415086a310fe21e43e1881f109e04cc3e9826d0a760f8204ac7ab000e301a041c355053a30d203fc007057d01ee00381c680f3001c0a74073800e099a028c007023a11c40d1404f800e0d02026c007181d01260038c14808b001c15d4035800e312c5d28c0f006a3122017c0070fe62c9200ec0070145006e3c783610106036a009c19102f1004605c8038800f001c07e837f003604fc00380fd06fe006c01c95bd0036001c069820e800f006c00380e70022001c00d8255013e49fc0814011800e006c0738007009e154400d853d0022027c89c943d049e18b404a857f2716073c66782f503da0ce412d8522802300bc003c01b002601140038e9f006201440248625041607cc12782ff075254ca003c0130036004467d8007007a151410282ed00b5001e0089147009a1ab435482b719f6001c02280130812006c08090e9065e0cdc19a85a300120bd417b82ed02f659842428249003901360088cfb008a006c080832f04160bda008c0450026006c0288073009a189403c96e50416474c17f82f7057a006c1278011001207b4122815b13ba12641134079808a0144039804d0c4a001c009801b0c960adc1278103002254b4be797d12de60b02039c01b027d01460098545003600f4176820504f10136024804581fa0114ade801b05da001c009803d08561094216804d05de0bfc17a82c90b5e1b9c2409071093653dc25c84bb1bfe063c0d9833328a601e415b86ad0ba6073c0f2404d808a56f4009801b085610b49c581cf01360274026815b02aa057c838805106ee083a028c2ed002600f4216820500a20c0ca798fbf0489014608f8118809b0704a99835b02d24d1c1709506808b004c00d95bd007a10b474f934f2602225c1644039815605d4039401d9eaa3d6c77c8f4d1eca3b940fb803902e5001e00e80130036011400382b7009a5f6c0f996e505460c740288101085a0b5c0e782ed210a07b493f824480a30114003823b0205012600d8100808b007400980070092181c3258645008a3a6c1ec9794809f0314017404d800e006c3a3804d064e00aa026c0130c8e00f42a281d523ce049c25a84b704f1001e00382bd000e012600d8049009a081c1748d1128a6004cbed805b0a8a07ca026c0490036027c9c59453065e0bd2024c01b041d001e00d800728a6012410a832f06620ccc190829f08924484009404985ea0bdc09b82e90086062a022d45306b607048a3403383aa0402003c3430dc2007435686a900261914bed801b00660f3c1658f7d0b4607940038011017e0402019c01d0686006c0eb81d5034207c2017c01b04a900ae0628254803b006c12a8103003649fc04f80e680370074189802b0f4e006c08140298e561cc438783688037006c07e802b06ee00a400e831304a603fc15e80d505be0b3c9a7402b803600ac2d681e10052002487495b102a500ae014801d003600ac0178619006500be0c083130e5616dc0f08009005e0a6a019c313015e1cac14d85b700a100be315823e805700a400d95b48053006c00e831301fa0264014802b0062004c13e802f01a900ae00e801b013200a407e81d1068a00cc0b48377038209f411b80130c8a01ea014c01b003a026407e8029005600ca014c029003a006c12996e50026026418980fd25ca46a439582f106ee02ca019c34504c100a600e801b0132092a00ec01b21b200cc00e952928e2031405092c4803b00cc00d90d925062a9c00e8253008a00a486c827d01ba52f4101404581fa00cc0de801b21b24a0c00e825301fe0af455390d9008a0c6c024953303c215dc14d404584a616dcb3881e100120a6a019c01d01fa00cc02680450036060415e8152808b00ac1304033803654a42cb817d0053006c15e801d8052006c00e85b32b52040a015c3770891007607e801b003a16dcac3802b04fa00be1bb82f08057006c00e85b703c2) (ReplayFast.packedGroup 6 0x54a8a805100cb154c0d6840300f6335c0f58f7480970314025951502a1012e957801100ca011e023847100950196957803f01920314008802700ca02dc66d8cdd04f2584c08093df014d019601080b3023e0474232826516c630c40d68083060e00a201fc01100ca11ac00a811f01be00fa015d5ab0001009e01385430a8a00ac9ef82570a7e004406280a3012a054c053c0c9045a029a013c5430a8a00ac9ef82570a7e142c3b18011018a028c04a8027019229e4053c22f07d5009e00893df0892549c01386b7281656ac30480dd01ea127a013c44926de009a051c47708da047a015c53f0a8a143c053802b0ec6031408581012ada028c19782fd024e0bda053c2570a8a00ac00880c5020255b4095402b8a8a00aa052c095009214ac26b855f10a258f4008409189d60eaa038d3ef0fd501265a280150091018e05280a700c60a12010c6ed018219340628021303e0322010c0c10892008410d872b303e0c64069809101920044017807b00e237ba07bc2990651026e279809480fb08c4a944033961e0054019404d802a01040264053a0160f5480840018002031c08c80c9044a043403f400181360464064800100fa09540f782190456014a04dc119018a003403f405380a607d203ec07f02310006000815104ae096407b80108003046421582fb00fa000435683b68003195c000809a80fb0bec1e183bf29ce01f2035c06b002a2dc208cc011052602aa000c53f0001026e913800080fb004412c825701e2078a029c10d002207fc12c807d04ae03c407b83d700a6078c0a8809b028a1f943cf82c727160a5a086c07d0d56115c14481e301fa0e7c14381c881631c2c008401f803e091a031c0630565029e109820104f50296140825f03fa09ba04bc277050a0f44157408f860a00ba046c4eb01290226913809480cb0484052809708f6029a02ac11908da00fe5b48015014d00a6546801500c9009e89f802701da03e473c40278f6e3a3a00ccb79002a022200bc0170032064c12a4017807e00a400b80950062009c29d93df019208bc18f403f816200a40c98019011e09f49b786b48053009c285803f089a0f1c014403f80aa00a601f80170032023411a822d0d71005e0c98031004e14ec9ef850b00320efc27593652d42502c1f38055007e1aac11a827d2ce6043400b4027803200a40138031026a1abc9b7824a800f001c1284127800e0572012c007004901c60038070820f001c0834121800e11a208fc00704850476003880e8233001c3714117800e251a089c0070eb504460038a2c821f001cb14410b800e0712081c007037d03fe0038c1681d7001c4ad40db800e31ca06ac00718d102a60038c08814f001c63640a5800e31aa04bc007148502260038c7e810b001c605406b800e31da032c00715ad015e0038ac08097001c5a84047800e2d2a019c0071735009e01480190d72001c01482b9045a086409081d103be07742b284df097200cc032866d1ea6009c1654029a69e00c49138029022210140588047046a08bca80808e808f16b430980970b8a1142014c0290aca13bc2b580310ce219b42d68551000e029c0e881bf034a0e4a014c56b0052154404281a5287a112c25f819a805300a4913801904fa08bc2b284ef0122001c0388258805300c409a4019800e00a400c86a7008e137c0d58c46805300a417382db00321a9c004402980321a9c2b284b90896147c28e82910032169c2b284b509724dfc01440478ada15ac25c8d6e803300c400c963526025ae406340338ce23df2013c2cd065500660c98031003200cc00c8031008e1aa430f8449040e009a00cc5b30032011e26f956d020100662d9804680131894127956d0012006445f40478d5202e2019c1d114f21adc30f8671059619640e887430a7e0f248f540298062009e32c85510a7e09e2008c00704c5000e0238645085600340138002801b000c008800d0f42000a006c033001a000c29085150a36143c018842b0b62191435686a91a1e012c86c822b04323a9c0148057000e3df4059814b05be094202bc0070166052c1798d3100e500a63d280288097145428d85210a1e343c080403383a2075402581d103aa039a006c00d03a2075402b80330549015e00681d503a2012e2158100801b00340018521008e16c4322834d2d75011e00187a10067000c008c09d24d100360018011001a4364019829f1dc253fa019c00308561914013d4ff0891004609e842b00410036003800d0c8a19acb4580030a42147c31880a90a2a146c2878031030a20d40c3878709960044871806b0386165c2674011800e042a006c00329fe1124215817c8007009c001820505da4402001c027084e19142d88011000600c406a80470172036c019800707b20c749fc800d038e022418b802902ca0bd2006c04b014a003402b40db81aa000c0198007004e000c2d880d501721934080833b063a03ac7a580da81d70bdc1928e5e81b7009c32680d5000616c402380b902021d3c87480090d5200442138421006203ac44086fb01b6088417b40eb864a0c5403940478d5a011a06ac007004e16c400880030062035487180eb062a099a075c60903a2193432283f301d61adc224936f0e9e1bec0a5814d147503ae0e8860904323a9c354831d01b73df488f40d5804e109c2d88011000600c41d1809501b6))) (q (ReplayFast.packedGroup 6 0x322009c013008200ac14f4041819208bc02c40138022010400088b90025014600882ad00aa09da01fc5a700a1004e342801280531a1401f400580520012001c003000901c603a800480a31a14028405f80be0012027c685009d01be1ef800480d71aac00240698d520012033c6a700090196303800480c31ad4002405d8bfa001202dc6ad0009016601880e0809b50f42ab805b00d20614196804c80a71c9c84d402d805a0012026c557106a4d1a022c045034e1a6434882a68017002c0b74045834e0a3434782a88087095c2308042802f005c00240278aca13dc046401380fe00141508027008a03c40098d9b0d123664ade82831b0d011600282a104b9004e079801300fe408a009c0f3004e0014344868d002656f4022807f009a08a43ca404dab7a014a022d5bd008a0134029c2831fa90136ade95910f29004e0268045002656440da404d80fe004c11481b4804f001423c8059009a017407980ed00c21a2434680271c86014c70e4027804e011470d959b091d009e03f80271c35018607680f300fe387a02ec05d1b9603e403f8e7680bb00143448e95000a1a34348847900ba011473c405d80fe39cc013c02700a2112202cc07f01d10136026807f02ad0136266807f1ab9010e23b806a806300440628043006201ec02a800500020324026927f1172021c12b80e7014211dc23086a9089e01aa02ac68500fd00c6018853d000a022423c82568087027ca38827f2b7a027c03f824f00ea00340c980c5017e01ec085804302760494a51967080a708ec02240478016026201ec685008d00d601a8004803f00bc00f8d7b007a3be40fd8f1c803f007c01e8e9c803f56ac00f403d803e014c00f85c703de43c400f80b1007a07bcad840538b8e07bcaca403d83de039200fc209007a07bc02980552a5216cc00f8977039602c202ac05303de007c1ce801280a709ac13981fd02fd00f60f78053007a3c5c78882172b2635b2029c05301863cb40fe8eec80a73c5c0848f10807b07bc01e821303a607f4ac98eec807b3cb410881f91aea564c779403380660012011c023007900260ea8008803f007c8f94051801a07ca027c00d2211013611680c8808f003432b4041801a0c3201fc3cb0c2900f61f38094806f0e8c04a40358c120252019c605012900b62f78094805317ec04a40278c060252012c0810129008e1e08094804301dc054401581b600545b7400f804603aa005c0150016008421c800f004a00c400880d120ce038c07780a8804b00cc01080d7032e10e408593fa801f003c0024021801e00140138025002a00cc00e80ff04ea012401080b302da0042012c027004a0254014802d006700540458032805b002c8f184050a2e250406584630166100c2798015032e03ac00e97c7025a4b5438883b92cc9009e00a8026804b003c012802d006a001400b8018806b00b41e5800f002a024c002402d803a009401a802d001e00540028085006619cc0088477019a06341a8909c804b00940268033003a0f2c00680a4805300540424025802a00a2005c00b0692009401ac01501fd00b600a8349019d00960058015011600540128029801e0014013c0170109009600780050016010400a801d006202a4006804900221cdc1fa80f70562116c01780b325ae0c5c0b5400b801e0094027800b000a005c019801501fe0214334802c804b0034007800502060054012801701c6045c73040258206004400a8033019a015c0e68034801f00340128049002a004400780b3004e00a40548473006e02541a485d901fe043c08d4037802a022c00880a9016a0242014c049001e02cc0088015004a022c29e856900ae00a404a834900de198407f4029802a4b9404540278092003c0598011002a0094045808503b6116401e8094801f009400a808b0d0a002c07f8661001e041c33f82a8801f004400a8049004a022c342800b001e015c07f86610542009c0548113016a11cc996887710fe20943d88419020a05841cb80672d420252013c025002a022c00580ff0022012400780570e6e009c87991b3022a224a013c011012a016427b400f801603fc00880eb19e606e4bcf98230246032c007845f01090096013802500660054014801d0222359c01e4027812a00940198177009200540088ceb019a0a8401384791ace03fc0cf9631003a02a43ec80ad001620bc43d8037033a01c40424025806600541ac802501fd00de05980150baa17642ed8095005e00dc04281111a8e00f697280a8806f02cc01980152f0e58d402b8067020604c4982865b183500a60088027806e0122006c04705da00a4ade8001007600440068027018a00fc326803d0c9e1094ad5952900fa0bb410280bf013a017403080b3000a0ab47bd404b87d60254025805100a63652028c3d107ae364a025c3eb012a40446cb83d3201900a60068027040a09e4224400d84ae012c006803100fd00360258029012a0044230847908ee009c002864d001a1a04035404b8052025400880a300520254008846108da11e402a801704820352023c027015d00fe0e881d5007900a6014807f019219340068609290e10cc1f5840124fd00a6957804b019203140088027007e00840598051008e019408f811d08ca2d8c0d682e3005230c4183808280cb004401380b708b611c4032806a80a300fc0628011004e) (q (ReplayFast.packedGroup 4 0x4063822d010e001c219810100d2002402140078006000400280310175001600080050006001c05e8013010e026c012802f0046006c0b181e900c5006e00380050006000405e8013010e007a009c005001d001e0088293000a000c0008096800b00040028011055a04a48104005800a56f4107800500220ab4000842b009600ec216804f05da08143109085017d0016008800508924dbc0a64005808a0006003807300260014000853d00a600a40444013800e003e0368072800f0004003816301f9001e12c8011000a095c07d80c90155001600083150002001429e823d04720224036853d002211e40139017056a015a002c073062a0006002800100da01e2002c001000a001c03593272e72132425f80d90082016c00680c901ce0134127806500ba01c42a0966e800f00ac05c81d9000202e40304005800200140368043002100160008011006600d400780b3005e001403582991fee023c0234005830a14341728001006a00140168006801f00040098001000a00b400d800f0639006e0008035000a00b40c282e5000f0324030801b017201bc30c82cd000d004e002802d030a155c0358067027a006c34182052181000602880130002015404f803f28e200e2000c013007e004423c8433006e0f940004013802601542244041845e) (ReplayFast.packedGroup 2 0x340248001000600f41684003808e001400e8001002e0044001805f002a006422d8256800b0004008802108e25e94429882523160012001c34900050016008800d2db60122001c0790022005c00580e303c50006000800500aa003a000c0050022015403680030192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35668 : (runProg 6 (evenMask 217) (s35668,get4 s35668 0) p35668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h72 h78 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7656 u30 30),(R u1 Z3 1)⟩,⟨Z998,(R (R Z4759 u72 72) u78 78),Z998,Z998⟩,⟨(R u109 Z1925 109),Z5405,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2669,(R (R Z6945 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z176,Z3842,(R (R Z7852 u64 64) u128 128),Z176⟩,⟨(R u23 Z1163 23),(R Z4903 u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5775,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R Z7143 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4112,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,Z5041,Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R Z6314 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R (R Z7323 u16 16) u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4506 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1672,(R Z5182 u78 78),Z1672,Z1672⟩,⟨(R u113 Z2512 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),(R Z7425 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3660,(R (R Z7684 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1020,(R Z4790 u72 72),Z1020,Z1020⟩,⟨Z1975,(R (R Z5677 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1211 23),Z4928,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2206,Z5794,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R Z7176 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4174 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1459,(R Z5071 u78 78),Z1459,Z1459⟩,⟨(R u109 Z2327 109),(R Z6460 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),(R Z7348 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4578,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R (R Z5251 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1037,(R Z4859 u72 72),Z1037,Z1037⟩,⟨Z2020,(R (R Z5695 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2755,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z3978 u72 72) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4992 u27 27) u91 91),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2233 107),Z5853,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7257 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4226,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1515 93),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2360 109),Z6638,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4640,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1818 107),Z5282,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z6889,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,Z7526,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨(R u22 Z1111 22),(R Z4879 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2056,Z5757,Z2056,Z2056⟩,⟨(R u23 Z2796 23),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4054,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1343 90),Z5019,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2252 43),(R Z6106 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2976 90),(R Z7303 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z605,(R (R Z4480 u27 27) u91 91),Z605,Z605⟩,⟨(R u93 Z1614 93),(R Z5164 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3189,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z932 u86 86),Z4732,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1863,(R (R Z5360 u27 27) u91 91),Z1863,Z1863⟩,⟨Z2649,(R Z6920 u16 16),Z2649,Z2649⟩,⟨Z3495,(R Z7598 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7666 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1002,(R (R Z4764 u72 72) u78 78),Z1002,Z1002⟩,⟨Z1943,(R (R Z5664 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2673,(R (R Z6958 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z188 u72 72),Z3849,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1167 23),(R Z4911 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2155,Z5779,Z2155,Z2155⟩,⟨Z2843,(R (R Z7157 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,Z5054,Z1433,Z1433⟩,⟨(R u109 Z2314 109),Z6330,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3021 u27 27),(R Z7328 u16 16),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4511 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1677 u128 128),(R Z5187 u78 78),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2516 113),(R Z6809 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R (R Z7735 u30 30) u104 104),(R u1 Z37 1)⟩,⟨Z1025,(R Z4796 u72 72),Z1025,Z1025⟩,⟨Z1987,(R (R Z5682 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1215 22),Z4932,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2214 43),Z5816,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R (R Z7182 u16 16) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z505 90),(R Z4184 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1496 93),(R Z5079 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6518,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u128 128),(R Z7355 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z756,Z4586,Z756,Z756⟩,⟨Z1774,(R (R Z5255 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R Z6857 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,(R (R Z7487 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R (R Z7785 u30 30) u104 104),(R u65 Z69 65)⟩,⟨Z1041,(R Z4864 u72 72),Z1041,Z1041⟩,⟨Z2041,(R (R Z5699 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2771,(R (R Z7035 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z4002 u27 27) u72 72) u91 91),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4996 u27 27) u91 91),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2239 107),Z5962,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z7279 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4240,Z579,Z579⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z5148 u78 78),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6713,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7380 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5296,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6897,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3452,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R (R (R Z7822 u64 64) u104 104) u128 128),Z146⟩,⟨(R u23 Z1149 23),(R Z4884 u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2060,Z5761,Z2060,Z2060⟩,⟨(R u23 Z2807 23),(R Z7101 u104 104),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z354,(R (R Z4076 u27 27) u91 91),Z354,Z354⟩,⟨(R u90 Z1347 90),Z5024,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2272 107),Z6138,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2983,(R Z7308 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z612,(R (R Z4491 u27 27) u91 91),Z612,Z612⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5168 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),(R Z6765 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3206 u128 128),Z7399,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4741 u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1885 u104 104),Z5374,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2653,(R (R Z6926 u16 16) u104 104),Z2653,Z2653⟩,⟨Z3528,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7673 u104 104),(R u65 Z24 65)⟩,⟨Z1006,(R (R (R Z4772 u27 27) u72 72) u91 91),Z1006,Z1006⟩,⟨Z1959,(R (R Z5668 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2677,(R Z6962 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R Z192 u72 72),Z3859,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z4915 u78 78),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨Z2178,Z5784,Z2178,Z2178⟩,⟨Z2850,(R (R Z7166 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z466,(R Z4154 u78 78),Z466,Z466⟩,⟨(R u90 Z1451 90),(R Z5063 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2319 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3037 107),(R Z7333 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4558,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5191 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6821,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R Z7447 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1029,(R (R (R Z4841 u27 27) u72 72) u91 91),Z1029,Z1029⟩,⟨(R Z1991 u104 104),(R (R Z5686 u27 27) u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2731,(R Z7007 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨Z1219,(R (R Z4940 u27 27) u91 91),Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z5828,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4206 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1504 93),(R Z5086 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2335 45),(R Z6574 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),(R Z7360 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z774,Z4600,Z774,Z774⟩,⟨Z1779,Z5269,Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R Z6870 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3397,Z7504,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u22 Z1096 22),(R Z4868 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2047 u104 104),(R (R Z5703 u27 27) u91 91),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2781,(R Z7053 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u23 Z310 23),(R Z4012 u72 72),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1335 90),(R (R Z5000 u27 27) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2244 43),(R Z5994 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R (R Z7291 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4268 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,(R Z5152 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6719,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7384 u16 16) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4696,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,Z5310,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6901 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R (R Z7566 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3810,(R Z7833 u104 104),Z160⟩,⟨(R u23 Z1154 23),(R Z4894 u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2064,Z5766,Z2064,Z2064⟩,⟨Z2819,(R Z7112 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,⟨(R u90 Z1352 90),Z5028,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2276 107),Z6218,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),(R Z7313 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z616,(R (R Z4497 u27 27) u91 91),Z616,Z616⟩,⟨Z1653,(R Z5173 u78 78),Z1653,Z1653⟩,⟨(R u49 Z2496 49),(R Z6769 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3210 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z990,(R Z4747 u72 72),Z990,Z990⟩,⟨(R Z1889 u104 104),Z5379,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2661,(R Z6930 u16 16),Z2661,Z2661⟩,⟨Z3557,(R Z7643 u30 30),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,Z7678,(R u65 Z28 65)⟩,⟨Z1016,(R Z4782 u72 72),Z1016,Z1016⟩,⟨Z1966,(R (R Z5673 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6976 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1207 23),(R Z4920 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2202,Z5788,Z2202,Z2202⟩,⟨Z2859,(R (R Z7172 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z477,(R Z4162 u78 78),Z477,Z477⟩,⟨(R u90 Z1455 90),(R Z5067 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2323 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z7339 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z736,Z4568,Z736,Z736⟩,⟨Z1742,Z5206,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6825,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R Z7454 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7769 u30 30),(R u1 Z45 1)⟩,⟨Z1033,(R (R (R Z4845 u27 27) u72 72) u91 91),Z1033,Z1033⟩,⟨Z1996,(R (R Z5691 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u22 Z2749 22),(R Z7016 u104 104),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u22 Z264 22),Z3885,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z4946,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2228 107),Z5838,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4218,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1509 93),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2339 45),(R Z6590 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3111 45),(R (R Z7365 u16 16) u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z810,Z4624,Z810,Z810⟩,⟨Z1784,Z5274,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,Z7509,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u22 Z1102 22),(R Z4873 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2052,(R (R Z5707 u27 27) u91 91),Z2052,Z2052⟩,⟨(R Z2785 u86 86),(R (R Z7062 u16 16) u104 104),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z341,(R Z4040 u72 72),Z341,Z341⟩,⟨(R u90 Z1339 90),Z5014,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2248 43),(R Z6066 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2971 u26 26),(R Z7297 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z597,(R (R Z4473 u27 27) u91 91),Z597,Z597⟩,⟨(R u23 Z1592 23),(R Z5156 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2435,(R (R Z6730 u64 64) u128 128),Z2435,Z2435⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7390 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨Z1858,(R (R Z5355 u27 27) u91 91),Z1858,Z1858⟩,⟨Z2645,(R (R Z6916 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3464,(R (R Z7577 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z165,Z3828,(R (R (R Z7839 u64 64) u104 104) u128 128),Z165⟩,⟨(R u23 Z1158 23),(R Z4898 u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2068,Z5770,Z2068,Z2068⟩,⟨Z2834,(R (R Z7117 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z369,Z4100,Z369,Z369⟩,⟨(R u90 Z1356 90),Z5033,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2299 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2992 90),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4501 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1662,(R Z5177 u78 78),Z1662,Z1662⟩,⟨(R u113 Z2508 113),(R Z6777 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z7414 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z994,(R (R Z4751 u72 72) u78 78),Z994,Z994⟩,⟨(R u45 Z1899 45),Z5387,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2665,Z6935,Z2665,Z2665⟩,⟨Z3586,(R Z7652 u30 30),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7657 u30 30),(R u1 Z9 1)⟩,⟨Z999,(R (R Z4760 u72 72) u78 78),Z999,Z999⟩,⟨(R u109 Z1930 109),Z5409,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6947,Z2670,Z2670⟩⟩,⟨⟨Z181,Z3843,Z181,Z181⟩,⟨(R u23 Z1164 23),(R Z4904 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5776,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4116,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1430,Z5042,Z1430,Z1430⟩,⟨(R u45 Z2310 45),(R Z6316 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3007 43),(R Z7325 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4508 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1673 u128 128),(R Z5183 u78 78),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2513 113),Z6796,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),Z7426,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z7686 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1021,(R Z4791 u72 72),Z1021,Z1021⟩,⟨Z1976,(R (R Z5678 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3874,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1212 22),Z4929,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2210 43),Z5798,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2865 u64 64),(R Z7178 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4176 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 Z1493 93),(R Z5072 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),(R Z7349 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,Z4580,Z750,Z750⟩,⟨Z1768,(R (R Z5252 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R Z6850 u30 30) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z7468 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R (R Z7782 u30 30) u104 104),(R u65 Z66 65)⟩,⟨Z1038,(R Z4860 u72 72),Z1038,Z1038⟩,⟨Z2021,(R (R Z5696 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2762,Z7027,Z2762,Z2762⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z3980 u72 72) u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4993 u27 27) u91 91),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2234 107),Z5866,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),(R Z7261 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4230,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1516 93),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2361 109),Z6674,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3137 109),(R (R Z7377 u16 16) u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4644,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),Z5283,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z6892 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,(R (R Z7530 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R Z7817 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u22 Z1114 22),(R Z4880 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2057,Z5758,Z2057,Z2057⟩,⟨(R u23 Z2797 23),Z7070,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4060,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1344 90),Z5020,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2269 107),Z6110,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R Z7305 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z608,(R (R Z4484 u27 27) u91 91),Z608,Z608⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5165 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6748 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,(R Z7395 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4733 u72 72) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1867,(R (R Z5361 u27 27) u91 91),Z1867,Z1867⟩,⟨Z2650,(R Z6921 u16 16),Z2650,Z2650⟩,⟨Z3498,(R (R Z7599 u30 30) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7667 u104 104),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z4765 u72 72) u78 78),Z1003,Z1003⟩,⟨Z1949,(R (R Z5665 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2674,Z6959,Z2674,Z2674⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1168 23),(R Z4912 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2175,Z5781,Z2175,Z2175⟩,⟨Z2844,(R Z7159 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5055,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2315 109),Z6334,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3028 107),(R Z7330 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4512 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6812 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7433 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7736 u30 30),(R u1 Z38 1)⟩,⟨Z1026,(R Z4798 u72 72),Z1026,Z1026⟩,⟨Z1988,(R (R Z5683 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7002 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1216 22),Z4933,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2221 43),Z5818,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2873,(R Z7183 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z507 u78 78),(R Z4185 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1497 93),(R Z5080 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z6534 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),(R (R Z7356 u16 16) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z758,Z4588,Z758,Z758⟩,⟨Z1775,(R (R Z5256 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,Z7489,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R u65 Z70 65)⟩,⟨Z1042,(R Z4865 u72 72),Z1042,Z1042⟩,⟨(R Z2043 u104 104),(R (R Z5700 u27 27) u91 91),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2772,(R (R Z7036 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z300,(R (R (R Z4003 u27 27) u72 72) u91 91),Z300,Z300⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4997 u27 27) u91 91),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2240 107),(R Z5966 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z586 u16 16),Z4246,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1549 93),(R Z5149 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7381 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5299,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6898,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3454,(R Z7553 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R (R Z7829 u64 64) u128 128),Z152⟩,⟨(R u23 Z1151 23),(R Z4885 u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨Z2815,(R (R Z7106 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z356,Z4082,Z356,Z356⟩,⟨(R u90 Z1348 90),Z5025,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2273 107),(R Z6170 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,(R Z7309 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z613,(R (R Z4492 u27 27) u91 91),Z613,Z613⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5169 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6766 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3207 u128 128),Z7401,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z986 u91 91),(R Z4742 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1886 u104 104),Z5375,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2654,(R Z6927 u16 16),Z2654,Z2654⟩,⟨Z3531,(R (R Z7617 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7674 u104 104),(R u65 Z25 65)⟩,⟨Z1007,(R Z4774 u72 72),Z1007,Z1007⟩,⟨Z1962,(R (R Z5669 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2678,Z6967,Z2678,Z2678⟩⟩,⟨⟨(R Z193 u72 72),Z3860,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 (R u22 Z1204 22) 23),(R Z4917 u78 78),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨Z2195,Z5785,Z2195,Z2195⟩,⟨Z2852,Z7167,Z2852,Z2852⟩⟩,⟨⟨Z470,(R Z4156 u78 78),Z470,Z470⟩,⟨(R u90 Z1452 90),(R Z5064 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),(R (R Z7334 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z696 u30 30),Z4560,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6822,Z2522,Z2522⟩,⟨Z3327,Z7448,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R (R Z7753 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1030,(R (R (R Z4842 u27 27) u72 72) u91 91),Z1030,Z1030⟩,⟨(R Z1992 u104 104),(R (R Z5687 u27 27) u91 91),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2734,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u22 Z261 22),Z3882,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1220,Z4942,Z1220,Z1220⟩,⟨(R u43 Z2225 43),Z5829,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u104 104),(R Z7193 u30 30),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4208 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1505 93),(R Z5087 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2336 45),(R (R Z6578 u30 30) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z775,Z4612,Z775,Z775⟩,⟨Z1780,Z5270,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6872 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,(R Z7506 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7791 u30 30),(R u1 Z91 1)⟩,⟨(R u22 Z1098 22),(R Z4869 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2048,(R (R Z5704 u27 27) u91 91),Z2048,Z2048⟩,⟨(R Z2782 u86 86),(R Z7054 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4016 u72 72),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1336 90),(R (R Z5001 u27 27) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2245 43),Z6010,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2963,(R Z7293 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z591 u16 16),Z4280,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u23 Z1580 23),(R Z5153 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6721,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,(R (R Z7386 u16 16) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4700,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z5311,Z1850,Z1850⟩,⟨Z2626,Z6907,Z2626,Z2626⟩,⟨Z3460,(R Z7569 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3823,(R Z7834 u104 104),Z161⟩,⟨(R u23 Z1155 23),(R Z4895 u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2065,Z5767,Z2065,Z2065⟩,⟨Z2821,Z7113,Z2821,Z2821⟩⟩,⟨⟨Z363,Z4090,Z363,Z363⟩,⟨(R u90 Z1353 90),Z5029,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2277 107),Z6222,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2988 90),(R Z7315 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z617,(R (R Z4498 u27 27) u91 91),Z617,Z617⟩,⟨Z1656,(R Z5174 u78 78),Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,Z7411,Z3211,Z3211⟩⟩,⟨⟨Z991,(R Z4748 u72 72),Z991,Z991⟩,⟨Z1890,Z5380,Z1890,Z1890⟩,⟨Z2662,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2662,Z2662⟩,⟨Z3560,(R Z7646 u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7679,(R u65 Z29 65)⟩,⟨Z1017,(R Z4783 u72 72),Z1017,Z1017⟩,⟨Z1967,(R (R Z5674 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z6977,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1208 23),Z4921,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2203,Z5789,Z2203,Z2203⟩,⟨(R Z2861 u64 64),(R Z7173 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4166 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1456,(R Z5068 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R Z6416 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R Z7341 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,(R (R Z5248 u27 27) u91 91),Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6826,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R (R Z7455 u30 30) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7774 u30 30),(R u65 Z62 65)⟩,⟨Z1034,(R (R (R Z4846 u27 27) u72 72) u91 91),Z1034,Z1034⟩,⟨Z2006,(R (R Z5692 u27 27) u91 91),Z2006,Z2006⟩,⟨(R u22 Z2750 22),(R (R Z7021 u64 64) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u22 Z267 22),Z3886,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1249 u86 86) u87 87),Z4947,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u107 Z2229 107),Z5843,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z7229 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4220,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1510 93),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2356 109),(R Z6594 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3113 45),(R (R Z7366 u16 16) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z813,Z4628,Z813,Z813⟩,⟨(R u43 Z1789 43),Z5275,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z6885 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3420,(R (R Z7511 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u22 Z1105 22),(R Z4874 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2053,Z5753,Z2053,Z2053⟩,⟨(R Z2786 u86 86),(R Z7064 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z344,(R Z4044 u72 72),Z344,Z344⟩,⟨(R u90 Z1340 90),Z5015,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2249 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2972 u26 26),(R (R Z7298 u16 16) u30 30),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z602,(R (R Z4474 u27 27) u91 91),Z602,Z602⟩,⟨(R u93 Z1601 93),(R Z5157 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2456 u64 64),(R Z6732 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4716,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1859,(R (R Z5357 u27 27) u91 91),Z1859,Z1859⟩,⟨Z2646,(R Z6917 u16 16),Z2646,Z2646⟩,⟨Z3465,Z7584,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z166,Z3829,(R (R (R Z7841 u64 64) u104 104) u128 128),Z166⟩,⟨(R u23 Z1159 23),(R Z4900 u72 72),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2069,Z5771,Z2069,Z2069⟩,⟨(R Z2835 u87 87),(R Z7138 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,⟨(R u90 Z1357 90),Z5038,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2300 45),Z6294,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R Z7320 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4503 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1663,(R Z5178 u78 78),Z1663,Z1663⟩,⟨(R u113 Z2509 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3236 u64 64),Z7419,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z995,(R (R Z4752 u72 72) u78 78),Z995,Z995⟩,⟨(R u45 Z1905 45),Z5388,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2666,Z6936,Z2666,Z2666⟩,⟨Z3613,(R Z7653 u30 30),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7658 u30 30),(R u1 Z18 1)⟩,⟨Z1000,(R (R Z4761 u72 72) u78 78),Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z5417,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,Z6949,Z2671,Z2671⟩⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨(R u23 Z1165 23),(R Z4905 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5777,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7146 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),Z4120,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1431,Z5048,Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z6322,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R (R Z7326 u16 16) u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4509 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1674 u128 128),(R Z5185 u78 78),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3262 u128 128),(R Z7428 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R Z7687 u64 64) u128 128),Z35⟩,⟨Z1022,(R Z4792 u72 72),Z1022,Z1022⟩,⟨Z1979,(R (R Z5679 u27 27) u91 91),Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z6992 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1213 22),Z4930,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2212 43),Z5807,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z7179 u16 16) u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z500,(R Z4180 u78 78),Z500,Z500⟩,⟨(R u93 Z1494 93),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z6492 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3087,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z752,Z4582,Z752,Z752⟩,⟨Z1769,(R (R Z5253 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z6851 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R Z7475 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R (R Z7783 u30 30) u104 104),(R u65 Z67 65)⟩,⟨Z1039,(R Z4861 u72 72),Z1039,Z1039⟩,⟨Z2022,(R (R Z5697 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2763,(R (R Z7030 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z3988 u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z4994 u27 27) u91 91),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2236 107),Z5867,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R u93 Z1517 93),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2363 109),Z6690,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),(R Z7378 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4648,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),Z5285,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z6895 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3439,(R Z7534 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7818 u104 104),Z139⟩,⟨(R (R u22 Z1116 22) u30 30),(R Z4881 u72 72),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2058,Z5759,Z2058,Z2058⟩,⟨(R u23 Z2802 23),Z7083,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4073 u27 27) u91 91),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1345 90),Z5022,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2270 107),Z6130,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z609,(R (R Z4488 u27 27) u91 91),Z609,Z609⟩,⟨Z1625,(R Z5166 u78 78),Z1625,Z1625⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3202,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z4734 u72 72),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1879,(R (R Z5362 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2651,(R Z6922 u16 16),Z2651,Z2651⟩,⟨Z3505,(R Z7601 u30 30),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7668,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4766 u72 72) u78 78),Z1004,Z1004⟩,⟨Z1955,(R (R Z5666 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2675,Z6960,Z2675,Z2675⟩⟩,⟨⟨(R Z190 u72 72),Z3855,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1172 23),(R Z4913 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2176,Z5782,Z2176,Z2176⟩,⟨Z2846,(R Z7160 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z455,(R (R (R Z4144 u27 27) u78 78) u91 91),Z455,Z455⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5057 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2316 109),Z6338,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4554,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),Z6819,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,Z7440,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R Z7737 u30 30),(R u1 Z39 1)⟩,⟨Z1027,(R (R (R Z4839 u27 27) u72 72) u91 91),Z1027,Z1027⟩,⟨Z1989,(R (R Z5684 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R (R Z7003 u30 30) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u22 Z1217 22),Z4934,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2222 43),Z5819,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z7184 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨(R u93 Z1501 93),(R Z5081 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u128 128),(R Z7357 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z772,Z4592,Z772,Z772⟩,⟨Z1777,(R (R Z5257 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2552 113),(R Z6863 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3394,Z7502,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7787 u30 30),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R Z4866 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2044 u104 104),(R (R Z5701 u27 27) u91 91),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2774,(R Z7037 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4004 u27 27) u72 72) u91 91),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z4998 u27 27) u91 91),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2241 107),Z5970,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2952,(R (R Z7286 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z587 u16 16),Z4248,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z5150 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6716,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z5304,Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z6899,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3455,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3799,(R (R Z7831 u64 64) u128 128),Z158⟩,⟨(R u23 Z1152 23),(R Z4886 u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2062,Z5764,Z2062,Z2062⟩,⟨Z2816,(R Z7109 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z357,Z4084,Z357,Z357⟩,⟨(R u90 Z1350 90),Z5026,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2274 107),Z6174,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),(R Z7310 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z614,(R (R Z4494 u27 27) u91 91),Z614,Z614⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5170 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6767 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3208 u128 128),(R Z7405 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z4743 u72 72),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1887,Z5376,Z1887,Z1887⟩,⟨Z2659,(R Z6928 u16 16),Z2659,Z2659⟩,⟨Z3536,(R (R Z7631 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7675 u104 104),(R u65 Z26 65)⟩,⟨Z1008,(R Z4776 u72 72),Z1008,Z1008⟩,⟨Z1964,(R (R Z5670 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2679,(R (R Z6970 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z4918 u78 78),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨Z2200,Z5786,Z2200,Z2200⟩,⟨Z2853,(R (R Z7169 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z472,(R Z4158 u78 78),Z472,Z472⟩,⟨(R u90 Z1453 90),(R Z5065 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2321 109),(R Z6366 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u91 91),(R (R Z7337 u16 16) u104 104),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4562,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5196 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6823 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7449,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7755 u104 104),(R u1 Z43 1)⟩,⟨Z1031,(R (R (R Z4843 u27 27) u72 72) u91 91),Z1031,Z1031⟩,⟨(R Z1993 u104 104),(R (R Z5689 u27 27) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2745,(R Z7010 u104 104),Z2745,Z2745⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1221,Z4943,Z1221,Z1221⟩,⟨(R u107 Z2226 107),Z5836,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7203,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4214,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1506 93),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2337 45),(R Z6582 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R (R Z7363 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨Z1781,Z5271,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,Z7507,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7792 u30 30),(R u65 Z115 65)⟩,⟨(R u22 Z1099 22),(R Z4871 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2050,(R (R Z5705 u27 27) u91 91),Z2050,Z2050⟩,⟨(R Z2783 u86 86),(R Z7055 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4020 u72 72),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1337 90),Z5012,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2246 43),Z6014,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2968 u26 26),(R Z7294 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z592,Z4290,Z592,Z592⟩,⟨(R u23 Z1581 23),(R Z5154 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6722 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4704,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5353 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2628,(R Z6908 u30 30),Z2628,Z2628⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z162,Z3826,(R (R (R Z7836 u64 64) u104 104) u128 128),Z162⟩,⟨(R u23 Z1156 23),(R Z4896 u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2066,Z5768,Z2066,Z2066⟩,⟨Z2827,Z7114,Z2827,Z2827⟩⟩,⟨⟨Z365,Z4092,Z365,Z365⟩,⟨(R u90 Z1354 90),Z5030,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2278 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2990 90),(R Z7316 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z618,(R (R Z4499 u27 27) u91 91),Z618,Z618⟩,⟨Z1657,(R Z5175 u78 78),Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R Z6774 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),Z7412,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,(R Z4749 u72 72),Z992,Z992⟩,⟨(R u45 Z1892 45),Z5381,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2663,Z6933,Z2663,Z2663⟩,⟨Z3561,Z7647,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R (R Z7681 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1018,(R (R (R Z4787 u27 27) u72 72) u91 91),Z1018,Z1018⟩,⟨Z1968,(R (R Z5675 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u49 Z2688 49),Z6978,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1209 23),(R (R Z4925 u27 27) u91 91),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2204,Z5791,Z2204,Z2204⟩,⟨(R Z2862 u64 64),(R Z7174 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4168 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1457,(R Z5069 u78 78),Z1457,Z1457⟩,⟨(R u109 Z2325 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4574,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R (R Z5249 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7456 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1035,(R (R (R Z4847 u27 27) u72 72) u91 91),Z1035,Z1035⟩,⟨Z2017,(R (R Z5693 u27 27) u91 91),Z2017,Z2017⟩,⟨(R u22 Z2752 22),(R Z7024 u104 104),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z269,Z3970,Z269,Z269⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z4949,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2230 107),Z5851,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4222,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1513 93),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3117 45),(R (R Z7368 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z822,Z4632,Z822,Z822⟩,⟨(R u43 Z1801 43),Z5276,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),Z6886,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R Z7522 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7797 u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z1107 22),(R Z4876 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2054,Z5755,Z2054,Z2054⟩,⟨Z2787,(R Z7065 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4048 u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1341 90),Z5017,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2250 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,(R (R Z7301 u16 16) u104 104),Z2973,Z2973⟩⟩,⟨⟨Z603,(R (R Z4475 u27 27) u91 91),Z603,Z603⟩,⟨(R u93 Z1602 93),(R Z5162 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2457 u16 16),Z6736,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3183 u30 30),(R Z7392 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u90 Z923 90),Z4720,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1861,(R (R Z5358 u27 27) u91 91),Z1861,Z1861⟩,⟨Z2647,(R Z6918 u16 16),Z2647,Z2647⟩,⟨Z3467,(R Z7588 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z167,Z3830,Z7843,Z167⟩,⟨(R u23 Z1160 23),(R Z4901 u72 72),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2072,Z5772,Z2072,Z2072⟩,⟨(R Z2836 u87 87),(R (R Z7139 u30 30) u104 104),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z374 u16 16),Z4104,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1358 90),Z5039,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2301 45),Z6306,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z7321 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4504 u27 27) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1665,(R Z5180 u78 78),Z1665,Z1665⟩,⟨(R u113 Z2510 113),Z6783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R (R Z7422 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z996,(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),Z996,Z996⟩,⟨(R u109 Z1918 109),Z5396,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2667,(R Z6937 u30 30),Z2667,Z2667⟩,⟨Z3614,(R (R Z7654 u30 30) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1001,(R (R Z4763 u72 72) u78 78),Z1001,Z1001⟩,⟨Z1939,(R (R Z5663 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2672,Z6956,Z2672,Z2672⟩⟩,⟨⟨Z187,Z3848,Z187,Z187⟩,⟨(R u23 Z1166 23),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5778,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7152 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),(R Z4124 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,Z5050,Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R Z6326 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7327 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4510 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1675 u128 128),(R Z5186 u78 78),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2515 113),Z6806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z7429,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1024,(R Z4795 u72 72),Z1024,Z1024⟩,⟨Z1986,(R (R Z5681 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z6997,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1214 22),Z4931,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2213 43),Z5815,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R Z7181 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u90 Z501 90),(R Z4182 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1495 93),(R Z5078 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z6498 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,(R (R Z7353 u16 16) u30 30),Z3098,Z3098⟩⟩,⟨⟨Z755,Z4584,Z755,Z755⟩,⟨Z1770,(R (R Z5254 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3380,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7784 u30 30) u104 104),(R u65 Z68 65)⟩,⟨Z1040,(R Z4863 u72 72),Z1040,Z1040⟩,⟨Z2038,(R (R Z5698 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2768,(R (R Z7033 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4001 u27 27) u72 72) u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4995 u27 27) u91 91),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2238 107),Z5868,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z7276,Z2942,Z2942⟩⟩,⟨⟨Z573,Z4234,Z573,Z573⟩,⟨(R u93 Z1518 93),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2381 u78 78),Z6694,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7379 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4650,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u107 Z1828 107),Z5295,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z6896,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3451,(R Z7536 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7819 u104 104),Z141⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z4882 u72 72),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2059,Z5760,Z2059,Z2059⟩,⟨(R u23 Z2805 23),Z7091,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4074 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1346 90),Z5023,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2271 107),(R Z6134 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2982 90),(R Z7307 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z610,(R (R Z4489 u27 27) u91 91),Z610,Z610⟩,⟨Z1630,(R Z5167 u78 78),Z1630,Z1630⟩,⟨(R Z2483 u104 104),(R Z6764 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3205 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R (R Z4739 u27 27) u72 72) u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1884 u104 104),Z5373,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2652,(R (R Z6923 u16 16) u30 30),Z2652,Z2652⟩,⟨Z3506,(R Z7603 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R Z7672 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z4767 u72 72) u78 78),Z1005,Z1005⟩,⟨Z1956,(R (R Z5667 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2676,Z6961,Z2676,Z2676⟩⟩,⟨⟨Z191,Z3858,Z191,Z191⟩,⟨Z1201,(R Z4914 u78 78),Z1201,Z1201⟩,⟨Z2177,Z5783,Z2177,Z2177⟩,⟨Z2847,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z4152 u78 78),Z459,Z459⟩,⟨(R u90 Z1450 90),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2317 109),Z6342,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),(R Z7332 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4556,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5190 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6820 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z7444 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7739 u30 30),(R u1 Z40 1)⟩,⟨Z1028,(R (R (R Z4840 u27 27) u72 72) u91 91),Z1028,Z1028⟩,⟨(R Z1990 u104 104),(R (R Z5685 u27 27) u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7005 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨Z1218,Z4935,Z1218,Z1218⟩,⟨(R u43 Z2223 43),Z5821,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7186 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z516 43),Z4190,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1503 93),(R Z5085 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,(R Z7358 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨Z1778,Z5268,Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,(R Z7503 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7788 u30 30),Z88⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4867 u72 72),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z2046 u104 104),(R (R Z5702 u27 27) u91 91),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2777,(R Z7044 u30 30),Z2777,Z2777⟩⟩,⟨⟨Z309,(R Z4010 u72 72),Z309,Z309⟩,⟨(R u90 Z1334 90),(R (R Z4999 u27 27) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2243 43),Z5990,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R (R Z7289 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1558 90),(R Z5151 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6717,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7383 u16 16) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4692,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,Z5306,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,Z7561,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3800,(R (R Z7832 u64 64) u128 128),Z159⟩,⟨(R u23 Z1153 23),(R Z4887 u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2063,Z5765,Z2063,Z2063⟩,⟨Z2818,Z7110,Z2818,Z2818⟩⟩,⟨⟨Z359,Z4086,Z359,Z359⟩,⟨(R u90 Z1351 90),Z5027,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2275 107),Z6214,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2986,(R (R Z7311 u16 16) u30 30),Z2986,Z2986⟩⟩,⟨⟨Z615,(R (R Z4496 u27 27) u91 91),Z615,Z615⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5171 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6768 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7406,Z3209,Z3209⟩⟩,⟨⟨Z989,(R Z4744 u72 72),Z989,Z989⟩,⟨(R Z1888 u104 104),Z5378,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2660,(R Z6929 u16 16),Z2660,Z2660⟩,⟨Z3553,(R (R Z7632 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z27 65)⟩,⟨Z1009,(R Z4781 u72 72),Z1009,Z1009⟩,⟨Z1965,(R (R Z5671 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2680,(R Z6973 u30 30),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1206 23),(R Z4919 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2201,Z5787,Z2201,Z2201⟩,⟨Z2856,(R (R Z7171 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z474,(R Z4160 u78 78),Z474,Z474⟩,⟨(R u90 Z1454 90),(R Z5066 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R Z7338 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4566,Z724,Z724⟩,⟨Z1731,Z5199,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R (R Z7452 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R (R Z7768 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1032,(R (R (R Z4844 u27 27) u72 72) u91 91),Z1032,Z1032⟩,⟨(R Z1995 u104 104),(R (R Z5690 u27 27) u91 91),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2748,(R (R Z7015 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u22 Z263 22),Z3884,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1245,Z4944,Z1245,Z1245⟩,⟨(R u107 Z2227 107),Z5837,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7218 u30 30),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4216,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1507 93),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2338 45),(R Z6586 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3108 45),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z809,Z4620,Z809,Z809⟩,⟨Z1782,Z5273,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,Z7508,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u22 Z1101 22),(R Z4872 u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,(R (R Z5706 u27 27) u91 91),Z2051,Z2051⟩,⟨(R Z2784 u86 86),(R Z7056 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4036 u72 72),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1338 90),Z5013,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2247 43),(R Z6038 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2970 u26 26),(R Z7295 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z596,Z4308,Z596,Z596⟩,⟨Z1582,(R Z5155 u78 78),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6725 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7388 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z5354 u27 27) u91 91),Z1856,Z1856⟩,⟨Z2640,Z6910,Z2640,Z2640⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3827,(R Z7837 u104 104),Z164⟩,⟨(R u23 Z1157 23),(R Z4897 u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨Z2830,Z7115,Z2830,Z2830⟩⟩,⟨⟨Z366,Z4094,Z366,Z366⟩,⟨(R u90 Z1355 90),Z5031,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2294,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2294,Z2294⟩,⟨(R u90 Z2991 90),(R Z7318 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4500 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1659,(R Z5176 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z6775 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),Z7413,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,(R Z4750 u72 72),Z993,Z993⟩,⟨(R u45 Z1898 45),Z5382,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2664,Z6934,Z2664,Z2664⟩,⟨Z3581,(R (R Z7651 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,Z7682,(R u65 Z31 65)⟩,⟨Z1019,(R Z4789 u72 72),Z1019,Z1019⟩,⟨Z1969,(R (R Z5676 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6979,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1210 23),Z4927,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2205,Z5792,Z2205,Z2205⟩,⟨Z2863,(R Z7175 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u90 Z488 90),(R Z4172 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1458,(R Z5070 u78 78),Z1458,Z1458⟩,⟨(R u109 Z2326 109),(R Z6458 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R (R Z7347 u16 16) u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R Z5250 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6839 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7457 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7778 u30 30),(R u65 Z64 65)⟩,⟨Z1036,(R (R (R Z4848 u27 27) u72 72) u91 91),Z1036,Z1036⟩,⟨Z2018,(R (R Z5694 u27 27) u91 91),Z2018,Z2018⟩,⟨(R u22 Z2754 22),(R Z7025 u104 104),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z3976 u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z4950,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2232 107),Z5852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1514 93),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4636,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1815 107),Z5279,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2586 49),Z6887,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3433,(R Z7525 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z7802 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u22 Z1108 22),(R Z4878 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2055,Z5756,Z2055,Z2055⟩,⟨Z2795,(R Z7066 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z348 u72 72),(R Z4052 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1342 90),Z5018,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2251 43),Z6102,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2975,(R Z7302 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z604,(R (R Z4476 u27 27) u91 91),Z604,Z604⟩,⟨Z1608,(R Z5163 u78 78),Z1608,Z1608⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6739 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7393 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4724,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1862,(R (R Z5359 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2648,(R Z6919 u16 16),Z2648,Z2648⟩,⟨Z3489,Z7593,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3831,(R (R Z7851 u64 64) u128 128),Z175⟩,⟨(R u23 Z1161 23),(R Z4902 u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2837 u87 87),(R Z7140 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),Z4108,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1359 90),Z5040,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2308 45),Z6310,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3002 43),(R Z7322 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4505 u27 27) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1668,(R Z5181 u78 78),Z1668,Z1668⟩,⟨(R u113 Z2511 113),(R Z6784 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u128 128),Z7424,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z997,(R (R Z4758 u72 72) u78 78),Z997,Z997⟩,⟨(R u109 Z1924 109),Z5401,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2668,Z6942,Z2668,Z2668⟩,⟨Z3615,(R Z7655 u30 30),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35668 ok35668)
