import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s24134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 109962840309806) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 1153019372147982372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298226494919463764140)) (node (node (lf 110511187435657) (lf 1335348) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 13422755912) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 140753326932016) (lf 729159) (lf 729159)) (lf 68727597867093)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 2064576) (lf 950357389318963242) (lf 2064576) (lf 2064576)) (lf 778319) (lf 14093884494345342271550)) (node (node (lf 532511) (lf 94569274638376) (lf 532511) (lf 532511)) (node (lf 8412670170696942895236) (lf 1153002877996924942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 3506487))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 954875276826345524) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 801731996492890150) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 13624500363) (lf 13691805772) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 9298239993616737894484) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023635) (lf 1153049060707205182) (lf 2023635) (lf 2023635)) (lf 8523800631)) (node (node (lf 116558434312338) (lf 131951596797976) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705591) (lf 1062953972912513086) (lf 69823216705591) (lf 69823216705591)) (lf 1925351) (lf 141304224686273)) (node (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 8707601874500905631764) (lf 57729796874249) (lf 57729796874249)) (lf 128108474212521) (lf 3227973))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 1144014369366425654) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595473) (lf 7010564482205951082538) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946225)) (node (node (lf 87420906365067) (lf 17047249022) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437260579116744491030) (lf 950352989393338382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14564270233) (lf 8389615723)) (node (node (lf 10671546503) (lf 783713200473751582) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 8707529810309797806088) (lf 140200551833759) (lf 140200551833759)) (lf 7852564549) (lf 3522845)) (node (node (lf 96218610196615) (lf 819749693805723692) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769480) (lf 1153019371074240532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 10603487262) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746023) (lf 13825065018) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1098976173398310960) (lf 1744981) (lf 1744981)) (lf 1153054011731837160)) (node (node (lf 7600842263877932630150) (lf 105562780467216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953510041) (lf 122606552743972) (lf 12953510041) (lf 12953510041)) (lf 1728715) (lf 1711436585663037532)) (node (node (lf 10671579283) (lf 7822284265248361283614) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 7010528434717234380808) (lf 1630403) (lf 1630403)) (lf 7986815079) (lf 3326251)) (node (node (lf 57727649128487) (lf 116559775957036) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504266) (lf 1153012775078117412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104396091627) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 131953073193006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 1153025969217847332) (lf 131405666967755) (lf 131405666967755)) (lf 62129856897103)) (node (node (lf 7379382255801213173892) (lf 12215148598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416572945) (lf 13691191372) (lf 35737416572945) (lf 35737416572945)) (node (lf 974931) (lf 8707718984583891894322) (lf 974931) (lf 974931)) (lf 68727329169461)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1044951123436044330) (lf 35738356244535) (lf 35738356244535)) (lf 2089183) (lf 141304358953199)) (node (node (lf 532497) (lf 95668786282536) (lf 532497) (lf 532497)) (node (lf 4899528711) (lf 1153012773601722382) (lf 4899528711) (lf 4899528711)) (lf 66528037642313) (lf 3440955))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1417387) (lf 14227767348) (lf 1417387) (lf 1417387)) (node (lf 62127843434569) (lf 140748628820006) (lf 62127843434569) (lf 62127843434569)) (lf 140203773452495)) (node (node (lf 11611021445) (lf 14228414548) (lf 11611021445) (lf 11611021445)) (node (lf 133053122240674) (lf 16912449656) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023623) (lf 1153049061109858372) (lf 2023623) (lf 2023623)) (lf 17114783927)) (node (node (lf 1237015) (lf 6420223629252828135454) (lf 1237015) (lf 1237015)) (node (lf 34638307647519) (lf 140752455237700) (lf 34638307647519) (lf 34638307647519)) (lf 1990891) (lf 3252619)) (node (node (lf 774711505958748292) (lf 113260972589096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 6567806583544469602324) (lf 128106595147973) (lf 128106595147973)) (lf 8855486620552901755048) (lf 3424585))) (node (node (node (lf 9597689991) (lf 756694357796782104) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 112162400469046) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178546321) (lf 7674701312056231444522) (lf 132505178546321) (lf 132505178546321)) (lf 62129722695761)) (node (node (lf 96216999387271) (lf 9371630615761105649680) (lf 96216999387271) (lf 96216999387271)) (node (lf 11437512784544503480342) (lf 1071979316391034894) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 761883) (lf 8255332411)) (node (node (lf 1677893641) (lf 819741997224329246) (lf 1677893641) (lf 1677893641)) (node (lf 1144019871287656606) (lf 738665108900970504) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16443580645) (lf 3473695)) (node (node (lf 127005875364007) (lf 954857684640104492) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 1153025968144105492) (lf 5302214667) (lf 5302214667)) (lf 16846250155) (lf 3375445))) (node (node (node (lf 79791760605869320014209028) (lf 864783498371137576) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071961176664260774) (lf 16912449594) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 1098982770468175920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011597586640)) (node (node (lf 3288473615) (lf 9664659472) (lf 3288473615) (lf 3288473615)) (node (lf 12886392984) (lf 1004407181514620964) (lf 12886392984) (lf 12886392984)) (lf 1663131) (lf 141304224719085)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1071931485487235080) (lf 55531042054213) (lf 55531042054213)) (lf 7986798631) (lf 3359023)) (node (node (lf 57727112224777) (lf 139649520484396) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980293) (lf 9002776810074652622884) (lf 13758980293) (lf 13758980293)) (lf 132507057823949) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 100059450884148) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813078204559) (lf 9003056033251550101540) (lf 113813078204559) (lf 113813078204559)) (lf 69826438094895)) (node (node (lf 1171595) (lf 1335354) (lf 1171595) (lf 1171595)) (node (lf 91880723694654925561987088) (lf 13825409102) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974871) (lf 1153049059901898802) (lf 974871) (lf 974871)) (lf 138554908754148)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356211759) (lf 1098994318964588586) (lf 35738356211759) (lf 35738356211759)) (lf 942183) (lf 9445881521099734106334)) (node (node (lf 352291) (lf 11274715176) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 8781451897892126474254) (lf 15503843527) (lf 15503843527)) (lf 108807456308923179341512744) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1941677) (lf 983092) (lf 1941677) (lf 1941677)) (node (lf 62127843385361) (lf 1153025969352065062) (lf 62127843385361) (lf 62127843385361)) (lf 9372026984762366017710)) (node (node (lf 94567664795780) (lf 16107724912) (lf 94567664795780) (lf 94567664795780)) (node (lf 64324987412517) (lf 116009886015530) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 8781713142954398154832) (lf 1777753) (lf 1777753)) (lf 1693419988264583272)) (node (node (lf 3691241495) (lf 9371702681051725103134) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372719) (lf 140753327874156) (lf 106115691372719) (lf 106115691372719)) (lf 1990819) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 131952670539816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1153014973027663892) (lf 114912455598217) (lf 114912455598217)) (lf 1925227) (lf 3391821))) (node (node (node (lf 10134610055) (lf 10200834072) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 12214796342) (lf 61027123585067) (lf 61027123585067)) (node (lf 1080978823360086160) (lf 9003074050948594499626) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 13577312605488242360368)) (node (node (lf 113811198713999) (lf 92368640737296) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388723) (lf 116008409235476) (lf 16577388723) (lf 16577388723)) (lf 104576584825608356753915930) (lf 16980599019)) (node (node (lf 10268876937) (lf 819741997492781086) (lf 10268876937) (lf 10268876937)) (node (lf 4362592305) (lf 8707601867903835865096) (lf 4362592305) (lf 4362592305)) (lf 15906676933) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 819749694074175532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 1153049057888632852) (lf 15772278987) (lf 15772278987)) (lf 68727060930637) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 11544059948) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189365801) (lf 113262583201856) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 1062963868517138480) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 9731956873) (lf 6715326495137909162008) (lf 9731956873) (lf 9731956873)) (node (lf 67623924949035) (lf 140752454975524) (lf 67623924949035) (lf 67623924949035)) (lf 8389369941) (lf 16980549869)) (node (node (lf 105014032031887) (lf 927828392710619166) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 1153019370268934152) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 3375413)) (node (node (lf 15637749927) (lf 819750793585803310) (lf 15637749927) (lf 15637749927)) (node (lf 14832771277) (lf 882795691481890852) (lf 14832771277) (lf 14832771277)) (lf 132507057627309) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 954868679756480564) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191291231262545068174) (lf 1153055656032239652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735783)) (node (node (lf 10403045515) (lf 13087801408) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 14228062292) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 8560172060188781084734) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956079) (lf 127558314950704) (lf 69823350956079) (lf 69823350956079)) (lf 1925349) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 9371765736944066543656) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 6272631656766815633428) (lf 1646665) (lf 1646665)) (lf 132506789404841) (lf 3473729))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 1135039055815114804) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595533) (lf 855777391849898026) (lf 132505178595533) (lf 132505178595533)) (lf 9372022478413690945710)) (node (node (lf 112161729937540) (lf 1597560) (lf 112161729937540) (lf 112161729937540)) (node (lf 1387172460461703188) (lf 122604673695752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120901705) (lf 1153052362060709992) (lf 8120901705) (lf 8120901705)) (lf 1693419988130267224)) (node (node (lf 10268893319) (lf 94568603549726) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117039) (lf 639585917098639368) (lf 140200686117039) (lf 140200686117039)) (lf 7852597349) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 9372026945722454507560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443769540) (lf 1098959680723877908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7181262891) (lf 3539277))) (node (node (node (lf 13356032135) (lf 1144003925751349272) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1144019866924613690) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1745107) (lf 882803388063301680) (lf 1745107) (lf 1745107)) (lf 132507192074449)) (node (node (lf 113811198697607) (lf 864770297587728400) (lf 113811198697607) (lf 113811198697607)) (node (lf 16577388711) (lf 1098959680724262932) (lf 16577388711) (lf 16577388711)) (lf 2056413) (lf 1711436586065756268)) (node (node (lf 1269787) (lf 864777994169171998) (lf 1269787) (lf 1269787)) (node (lf 2105537) (lf 8560036922513145774088) (lf 2105537) (lf 2105537)) (lf 15369543845) (lf 3162407)) (node (node (lf 26940786663461) (lf 1144008871808286764) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 747687701318516772) (lf 59928820162629) (lf 59928820162629)) (lf 110016824881924623630630988) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 11678277678) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189333009) (lf 138551351017536) (lf 26941189333009) (lf 26941189333009)) (node (lf 9002984002601856041108) (lf 1071984262045827120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 114358941237384) (lf 86871619387416) (lf 114358941237384) (lf 114358941237384)) (node (lf 11585104751532957843482) (lf 1044957720237375526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1024093) (lf 2089087)) (node (node (lf 999903581552427150) (lf 138549069316126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747289221) (lf 8560226073697495678984) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 3522869)) (node (node (lf 128104447385737) (lf 864786790262194222) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 1098968476816900132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167116) (lf 3195245))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 32438613270539) (lf 112161863598126) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929432590) (lf 7674701308757696561188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298240007367613317292)) (node (node (lf 110512261177481) (lf 548916) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055115281) (lf 138551887888456) (lf 26941055115281) (lf 26941055115281)) (node (lf 974937) (lf 140753461166128) (lf 974937) (lf 974937)) (lf 68727597867061)) (node (node (lf 12013723795) (lf 95667712540696) (lf 12013723795) (lf 12013723795)) (node (lf 16913006764) (lf 950363986388828202) (lf 16913006764) (lf 16913006764)) (lf 1040479) (lf 115457101795695841518534718)) (node (node (lf 2080579601) (lf 6715398561528040243240) (lf 2080579601) (lf 2080579601)) (node (lf 8412670172895966150788) (lf 6272631653468280750094) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 13690830900) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 1044926379994775590) (lf 44535523156041) (lf 44535523156041)) (lf 132507191861423)) (node (node (lf 11611021451) (lf 13825761358) (lf 11611021451) (lf 11611021451)) (node (lf 92487031301390908245950482) (lf 16107110512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728663) (lf 1153051259730493502) (lf 1728663) (lf 1728663)) (lf 17114783987)) (node (node (lf 954846693886673028) (lf 10201530392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576082975) (lf 1071972722542493758) (lf 34638576082975) (lf 34638576082975)) (lf 1990887) (lf 141304291885296)) (node (node (lf 88255274414894044227608610) (lf 8855301938875533361192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877828) (lf 1153011674492731412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789159081) (lf 3293509))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994319) (lf 105565330604086) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 8707664936990316838954) (lf 132505178579145) (lf 132505178579145)) (lf 62129856913489)) (node (node (lf 96216999387275) (lf 6715299469142098378768) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437512784544503578662) (lf 1004396184921784334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 119311240331416) (lf 8389615675)) (node (node (lf 12282224791) (lf 7084333437505344225310) (lf 12282224791) (lf 12282224791)) (node (lf 140200551768223) (lf 9002677715489687502856) (lf 140200551768223) (lf 140200551768223)) (lf 7852564517) (lf 3359007)) (node (node (lf 100616656707719) (lf 94561892728876) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443753096) (lf 7674701299961603538964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3490127))) (node (node (node (lf 79790579942186610048679940) (lf 10940039198) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384938639) (lf 14227767354) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 140749434142768) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587536)) (node (node (lf 7600842271574514024582) (lf 9371810759746200797200) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12282306713) (lf 950357388916310052) (lf 12282306713) (lf 12282306713)) (lf 2056403) (lf 17249050875)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 8781415865796572561416) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3375405)) (node (node (lf 57727112241161) (lf 131952938975276) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153092) (lf 765702099828031524) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127639757) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 11677925422) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 1153029267752779812) (lf 114912858267791) (lf 114912858267791)) (lf 69826572574799)) (node (node (lf 7379454313395251101828) (lf 12214362166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446953) (lf 138552156323916) (lf 62126769446953) (lf 62126769446953)) (node (lf 679959) (lf 1153025970157371442) (lf 679959) (lf 679959)) (lf 112434676543674628493180980)) (node (node (lf 5704425491) (lf 819738703118647320) (lf 5704425491) (lf 5704425491)) (node (lf 35738356244527) (lf 1062965521945559082) (lf 35738356244527) (lf 35738356244527)) (lf 1826975) (lf 141304358953151)) (node (node (lf 1335331) (lf 8855220874082240544808) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 6567806580245934718990) (lf 13893181639) (lf 13893181639)) (lf 66528037642281) (lf 3473723))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 1080980466318344244) (lf 15906218155) (lf 15906218155)) (node (lf 44535523123217) (lf 7010564480006927826982) (lf 44535523123217) (lf 44535523123217)) (lf 140203773452463)) (node (node (lf 13758505093) (lf 14227767363) (lf 13758505093) (lf 13758505093)) (node (lf 1089971177395601554) (lf 17046683768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 8707908152260916215888) (lf 1630359) (lf 1630359)) (lf 16577781943)) (node (node (lf 1677910023) (lf 756691602709479454) (lf 1677910023) (lf 1677910023)) (node (lf 69823216672815) (lf 140753059438696) (lf 69823216672815) (lf 69823216672815)) (lf 1925315) (lf 3293443)) (node (node (lf 1026915284316102818) (lf 8855364989270316662824) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 7010528441314304147476) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368) (lf 3457353))) (node (node (node (lf 10134560903) (lf 89620398637080) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 113261912113206) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080978823360118984) (lf 8707718980185845383210) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129722695729)) (node (node (lf 113809185431687) (lf 6198817656675055681552) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819292339) (lf 950349691261059092) (lf 12819292339) (lf 12819292339)) (lf 1007699) (lf 8255266875)) (node (node (lf 10330573011789929414664) (lf 864777994169122846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287591070) (lf 6567779555349635563528) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15638241477) (lf 3490079)) (node (node (lf 127005338427527) (lf 11543150636) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893214411) (lf 8707745989688981749780) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071952929991475342) (lf 17046683706) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 140750239547440) (lf 134704738771141) (lf 134704738771141)) (lf 111830139851395719213236274)) (node (node (lf 5435957263) (lf 138548129792016) (lf 5435957263) (lf 5435957263)) (node (lf 12215189656) (lf 1044957720103157796) (lf 12215189656) (lf 12215189656)) (lf 2056347) (lf 17249050869)) (node (node (lf 4228112399) (lf 112160789856286) (lf 4228112399) (lf 4228112399)) (node (lf 97926681079912863791333380) (lf 140746615554056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 3211569)) (node (node (lf 57727649128457) (lf 819750793317351470) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 1153014974101405732) (lf 15906480331) (lf 15906480331)) (lf 132507057823917) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438178) (lf 12214255668) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 131405532717199) (lf 1153049058962374692) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735787)) (node (node (lf 1269899) (lf 548922) (lf 1269899) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 138552290541646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038938879508502) (lf 1153051258925187122) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 138554908754132)) (node (node (lf 3556941829) (lf 109961363914776) (lf 3556941829) (lf 3556941829)) (node (lf 35738356211743) (lf 140751649718314) (lf 35738356211743) (lf 35738356211743)) (lf 942187) (lf 9445881521099733975230)) (node (node (lf 417827) (lf 1080956277062271016) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 1153019370671587342) (lf 13893165191) (lf 13893165191)) (lf 108807751488355205487591464) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 16912449588) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 8560226090190170095654) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8855513644349823500462)) (node (node (lf 112159850840196) (lf 983075) (lf 112159850840196) (lf 112159850840196)) (node (lf 64324987412501) (lf 1004392885984198664) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 1153052360450097232) (lf 5973385289) (lf 5973385289)) (lf 1693419988264583256)) (node (node (lf 3691175943) (lf 774706000816341022) (lf 3691175943) (lf 3691175943)) (node (lf 106115691372703) (lf 140753461166163) (lf 106115691372703) (lf 106115691372703)) (lf 8929278100447367282850) (lf 3293449)) (node (node (lf 1368103) (lf 11275272232) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 801722100888240148) (lf 128107668906181) (lf 128107668906181)) (lf 7449976939) (lf 3440973))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 138550679928886) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 1153051258388316202) (lf 1728595) (lf 1728595)) (lf 13577312604388730732592)) (node (node (lf 96217938911371) (lf 94567664025616) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 1062965520469164052) (lf 12819292327) (lf 12819292327)) (lf 1827037) (lf 17114816755)) (node (node (lf 14563877013) (lf 7084369466302363254814) (lf 14563877013) (lf 14563877013)) (node (lf 175926223028272) (lf 9002749773083725561864) (lf 175926223028272) (lf 175926223028272)) (lf 15906676901) (lf 3260709)) (node (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1153051256911921172) (lf 13893197963) (lf 13893197963)) (lf 68727060930605) (lf 3539285))) (node (node (node (lf 110511187370119) (lf 11543273516) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 1071971067906097200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846348531)) (node (node (lf 14026940559) (lf 711652307900809240) (lf 14026940559) (lf 14026940559)) (node (lf 11584834533905444192282) (lf 950352991003951142) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 761941) (lf 16980549853)) (node (node (lf 999886538786652302) (lf 116558836432926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 8781505937789120135176) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3391797)) (node (node (lf 128104447402121) (lf 7084369475098456277038) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513101) (lf 1044925280483147812) (lf 15906513101) (lf 15906513101)) (lf 139104127590605) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 12885426228) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 765703199339659302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063)) (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 138552693194836) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023641) (lf 8707746012778725933118) (lf 2023641) (lf 2023641)) (lf 8121147507)) (node (node (lf 117108257235077) (lf 8855392002071987912728) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 130856849883184) (lf 69823350956063) (lf 69823350956063)) (lf 1990885) (lf 141304359002353)) (node (node (lf 1466531) (lf 900812289283145768) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 738671705970737172) (lf 57729796874309) (lf 57729796874309)) (lf 128108608430249) (lf 3522881))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 61026184060971) (lf 864791188308705334) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858316945) (lf 1062942977795948586) (lf 114912858316945) (lf 114912858316945)) (lf 1974385)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 1387172460461588500) (lf 1044957718224109576) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901657) (lf 1153055660595642472) (lf 8120901657) (lf 8120901657)) (lf 2056315)) (node (node (lf 12282175639) (lf 9371720695450234617886) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117023) (lf 7010402333927667777544) (lf 140200686117023) (lf 140200686117023)) (lf 7047258149) (lf 3440925)) (node (node (lf 88859811120685952419553314) (lf 6715398563727063498796) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7969930299079227113608) (lf 140747420860436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 756694358199435294) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 13422362682) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 936846584397054000) (lf 1728707) (lf 1728707)) (lf 141303419347177)) (node (node (lf 113811198828687) (lf 9664102416) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841239) (lf 1004393987374891044) (lf 105015642841239) (lf 105015642841239)) (lf 1810587) (lf 1711436586065756252)) (node (node (lf 253979) (lf 954849988058759198) (lf 253979) (lf 253979)) (node (lf 1597507) (lf 9002758780282980319240) (lf 1597507) (lf 1597507)) (lf 9003074085041038983332) (lf 3227943)) (node (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 6567788577942053109796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824881924623630630956) (lf 3490135))) (node (node (node (lf 110510650499205) (lf 13087653934) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622097) (lf 139650862661696) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002017000365523092) (lf 140753058463792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 3422740499) (lf 7822176175558769311768) (lf 3422740499) (lf 3422740499)) (node (lf 11585104749883086422042) (lf 140752454991910) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 14832804045) (lf 14093884496544902529118)) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 8707908112678497615880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 3359031)) (node (node (lf 15637749897) (lf 11677417518) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806795) (lf 140748494602276) (lf 61028331806795) (lf 61028331806795)) (lf 9298240007368016167084) (lf 3244397))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 113261375242286) (lf 58827831877675) (lf 58827831877675)) (node (lf 100949364644899552838074382) (lf 8707718976887310499876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1957999)) (node (node (lf 110512261243017) (lf 1597492) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 140753863868464) (lf 729111) (lf 729111)) (lf 66528306044981)) (node (node (lf 12013756563) (lf 10200973336) (lf 12013756563) (lf 12013756563)) (node (lf 2064556) (lf 950367284923760682) (lf 2064556) (lf 2064556)) (lf 778271) (lf 141304358985975)) (node (node (lf 204817) (lf 783718698031890472) (lf 204817) (lf 204817)) (node (lf 1630279) (lf 738668407435853838) (lf 1630279) (lf 1630279)) (lf 66527500755017) (lf 3359035))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1351139265060642858) (lf 1135019264605519924) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 62127843434573) (lf 1062940778772693030) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485263)) (node (node (lf 13758505099) (lf 13826023502) (lf 13758505099) (lf 13758505099)) (node (lf 133602945163411) (lf 138554572243056) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827015) (lf 1153055657777070142) (lf 1827015) (lf 1827015)) (lf 16577880247)) (node (node (lf 116558232961156) (lf 138548666662936) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705583) (lf 140752455188542) (lf 69823216705583) (lf 69823216705583)) (lf 1892547) (lf 141304291786944)) (node (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877768) (lf 9002758786880050085908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080992019110461640) (lf 3342661))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (node (lf 61027123601455) (lf 9371810780636921724982) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724066449) (lf 9002812842170206535722) (lf 114912724066449) (lf 114912724066449)) (lf 62129856913457)) (node (node (lf 113809185431691) (lf 684626312090026000) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544503578646) (lf 122605076348942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 761931) (lf 8523833459)) (node (node (lf 12282159239) (lf 95668115193886) (lf 12282159239) (lf 12282159239)) (node (lf 864796144030826654) (lf 6125057697579801018376) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778560549) (lf 3408159)) (node (node (lf 127005875314855) (lf 900814488306352172) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8781505944386189901844) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3539279))) (node (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131404458745999) (lf 16107044922) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632900) (lf 1062953972912341040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011731837136)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 12953395353) (lf 1004400584444756004) (lf 12953395353) (lf 12953395353)) (lf 1728667) (lf 16980599029)) (node (node (lf 86871821664394) (lf 864777997927317534) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 855758700152225800) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3457325)) (node (node (lf 26940786647049) (lf 11543707692) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285802504260) (lf 6567806592340562624548) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 139104127639725) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 138550143057966) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 8560226089090658467876) (lf 131405666967695) (lf 131405666967695)) (lf 69826572574767)) (node (node (lf 7379454317793297612932) (lf 13087719478) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695639569) (lf 139651667968076) (lf 62125695639569) (lf 62125695639569)) (node (lf 974919) (lf 1153029268692303922) (lf 974919) (lf 974919)) (lf 139104664576213)) (node (node (lf 3556974613) (lf 954846689523875864) (lf 3556974613) (lf 3556974613)) (node (lf 35738356244511) (lf 1071972721200316458) (lf 35738356244511) (lf 35738356244511)) (lf 843877) (lf 141304358887615)) (node (node (lf 303139) (lf 9371729708147047514152) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1153014972625010702) (lf 15503794375) (lf 15503794375)) (lf 62129453998121) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 1417381) (lf 1135023662652096564) (lf 1417381) (lf 1417381)) (node (lf 62127843434513) (lf 8707664934791293583398) (lf 62127843434513) (lf 62127843434513)) (lf 140203773255855)) (node (node (lf 13758734481) (lf 14228676692) (lf 13758734481) (lf 13758734481)) (node (lf 133052920774802) (lf 139654889193596) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023575) (lf 8781695128555888640080) (lf 2023575) (lf 2023575)) (lf 1144050111280365750)) (node (node (lf 3691192343) (lf 7084306415907579953182) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 1099008065611399276) (lf 69823216672799) (lf 69823216672799)) (lf 1925283) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 9371873823335123632168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 8707628896098669903892) (lf 128106595147913) (lf 128106595147913)) (lf 1080992019110232232) (lf 3490121))) (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 116560447045686) (lf 61026049810471) (lf 61026049810471)) (node (lf 941365585509941392) (lf 1153025969620500522) (lf 941365585509941392) (lf 941365585509941392)) (lf 62129722499121)) (node (node (lf 96217938927759) (lf 711647909451644944) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388647) (lf 1004392886789505044) (lf 12282388647) (lf 12282388647)) (lf 1007691) (lf 17114833147)) (node (node (lf 10268893333) (lf 10603626526) (lf 10268893333) (lf 10268893333)) (node (lf 1144019320927797406) (lf 7231862342004387381256) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15638241445) (lf 3178789)) (node (node (lf 6715398561535624495238) (lf 94566053478444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 1153035863748902932) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 109964048269376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 140750642249776) (lf 119311307415701) (lf 119311307415701)) (lf 16577896691)) (node (node (lf 3288473609) (lf 139647641436176) (lf 3288473609) (lf 3288473609)) (node (lf 12886278296) (lf 1098994318561935396) (lf 12886278296) (lf 12886278296)) (lf 9224371956932425629850) (lf 17249050861)) (node (node (lf 86441664369572064459407374) (lf 918821193455861790) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 7231925392399170682888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3244337)) (node (node (lf 11342766245) (lf 95661404356654) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 801730896981262372) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1144014369366392884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 9003074047650059616292) (lf 131405532684431) (lf 131405532684431)) (lf 132507192090831)) (node (node (lf 1400971) (lf 1597498) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 139651802185806) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777875) (lf 1153052358436831282) (lf 1777875) (lf 1777875)) (lf 134706416615636)) (node (node (lf 5704425477) (lf 112160387203096) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956087) (lf 116011227922480) (lf 69823350956087) (lf 69823350956087)) (lf 106994141370981130044981282) (lf 9445881521099197104318)) (node (node (lf 1351843) (lf 819747495050919976) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 1153052356020912142) (lf 15503777927) (lf 15503777927)) (lf 108807751488355205353373736) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 17046683700) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226405969936) (lf 9002947947960004640806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9372026984762365821102)) (node (node (lf 112161729937546) (lf 1335416) (lf 112161729937546) (lf 112161729937546)) (node (lf 64324987297813) (lf 1004393985495842824) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 8781713156148537688168) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 10268893331) (lf 774706001218994206) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117047) (lf 140753462091886) (lf 140200686117047) (lf 140200686117047)) (lf 1876069) (lf 3522841)) (node (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 882786895388868628) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763) (lf 3457357))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 1153055656434892842) (lf 696403) (lf 696403)) (lf 132507192107241)) (node (node (lf 96217938911367) (lf 783705503892357136) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454263) (lf 1098959680724164628) (lf 16577454263) (lf 16577454263)) (lf 1810643) (lf 17114816747)) (node (node (lf 14563877001) (lf 100066161770526) (lf 14563877001) (lf 14563877001)) (node (lf 1581247) (lf 1153011673687425032) (lf 1581247) (lf 1581247)) (lf 16443547845) (lf 3309861)) (node (node (lf 8486322024707295297670) (lf 9371765739143089799212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 1153052356423565332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722466349) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 13087637548) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695688749) (lf 131954281152576) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 140751447654448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 7379409281792660979736) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751532957909034) (lf 1004396186532397094) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 8389369933) (lf 16980484317)) (node (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 1153025967338799112) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3424565)) (node (node (lf 11342749833) (lf 100067235512366) (lf 11342749833) (lf 11342749833)) (node (lf 15906480325) (lf 1062939679261065252) (lf 15906480325) (lf 15906480325)) (lf 139104127590573) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 13422362676) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 6567806593440074252326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058031)) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 63225610018867) (lf 139652204838996) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777815) (lf 9002947961154144174142) (lf 1777815) (lf 1777815)) (lf 8523817079)) (node (node (lf 83572884127876) (lf 954846691940007960) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576148527) (lf 134154579509296) (lf 34638576148527) (lf 34638576148527)) (lf 1876163) (lf 141304359002305)) (node (node (lf 1351717) (lf 11274764328) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7231862348601457147924) (lf 44535120437257) (lf 44535120437257)) (lf 132506789388489) (lf 3547567))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994343) (lf 12214288438) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 1098971775351783466) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946281)) (node (node (lf 43433863553039) (lf 16913031292) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 950349690858405902) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1153052362329145452) (lf 14564368585) (lf 14564368585)) (lf 8523849851)) (node (node (lf 10671546515) (lf 783713200071098398) (lf 10671546515) (lf 10671546515)) (node (lf 105015642808479) (lf 6051198663690790535176) (lf 105015642808479) (lf 105015642808479)) (lf 7315693637) (lf 3473693)) (node (node (lf 88859811084653856798556166) (lf 783720897055146028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 7010564470111323176980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3408207))) (node (node (node (lf 1122313) (lf 89620801290270) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 1080973869248479290) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 1062947375842476080) (lf 1990867) (lf 1990867)) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 100065222246416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 950352990869733412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056415) (lf 1711436586065690716)) (node (node (lf 483355) (lf 10603675678) (lf 483355) (lf 483355)) (node (lf 565315) (lf 1153012773199069192) (lf 565315) (lf 565315)) (lf 1892455) (lf 3326247)) (node (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458500) (lf 8560036937906308562980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 110016824881924623630434348) (lf 3359067))) (node (node (node (lf 110511187370117) (lf 1144009973803499566) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446959) (lf 116561655005256) (lf 62126769446959) (lf 62126769446959)) (node (lf 729171) (lf 1071986461069115440) (lf 729171) (lf 729171)) (lf 66528306159669)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 16980123821) (lf 116009885630506) (lf 16980123821) (lf 16980123821)) (lf 16980353237) (lf 14093884496544902398014)) (node (node (lf 253977) (lf 1080950780041494558) (lf 253977) (lf 253977)) (node (lf 7822338331541218279556) (lf 1153055654153191432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 3408183)) (node (node (lf 1044928033423917192) (lf 1144009971319914542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 8560090981101837107236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8855504637150434525356) (lf 3342701))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 116559910174766) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 9002866882067200196644) (lf 114912858300615) (lf 114912858300615)) (lf 62129856929871)) (node (node (lf 6198790635083801870468) (lf 12214255651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446957) (lf 116561923440716) (lf 62126769446957) (lf 62126769446957)) (node (lf 680007) (lf 7674701316454277955634) (lf 680007) (lf 680007)) (lf 66528305913909)) (node (node (lf 7748434236364146507923) (lf 7822239225953552613400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 950373881993625642) (lf 1564735) (lf 1564735)) (lf 1827023) (lf 141304358985967)) (node (node (lf 532505) (lf 7600842277067709333544) (lf 532505) (lf 532505)) (node (lf 5302198343) (lf 1153011674090078222) (lf 5302198343) (lf 5302198343)) (lf 66528037642341) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265060642852) (lf 13825065012) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 44535523155985) (lf 1098969576328527910) (lf 44535523155985) (lf 44535523155985)) (lf 140203773485231)) (node (node (lf 13758734475) (lf 14227767331) (lf 13758734475) (lf 13758734475)) (node (lf 100067571941522) (lf 139654083887216) (lf 100067571941522) (lf 100067571941522)) (node (lf 1826967) (lf 8560226106682844512324) (lf 1826967) (lf 1826967)) (lf 17114783975)) (node (node (lf 116558434312324) (lf 139648178307096) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705567) (lf 1062965523690389572) (lf 69823216705567) (lf 69823216705567)) (lf 1892515) (lf 141304157569216)) (node (node (lf 88255274414894044026257412) (lf 112161460944936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 765693303735009300) (lf 114912455614661) (lf 114912455614661)) (lf 1080992019110461608) (lf 3408201))) (node (node (node (lf 2617368583) (lf 13087408144) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 109963377180726) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178579089) (lf 1153019372550635562) (lf 132505178579089) (lf 132505178579089)) (lf 62129856716849)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512780695877238806) (lf 950363984509779982) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1007709) (lf 8523833403)) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 1144019871287656622) (lf 6272631650169745866760) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15906709733) (lf 3440927)) (node (node (lf 100617059360903) (lf 918828887084269612) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 9002866873271107174420) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3293521))) (node (node (node (lf 79791760605869320014209030) (lf 13087522846) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 855780147877691534) (lf 983098) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762089264516544363790356) (lf 1071961172301299760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153054011731804368)) (node (node (lf 26939175854089) (lf 131951059927056) (lf 26939175854089) (lf 26939175854089)) (node (lf 12886393000) (lf 950363985986175012) (lf 12886393000) (lf 12886393000)) (lf 2056395) (lf 16980599021)) (node (node (lf 156136825372692) (lf 9371810767442782191646) (lf 156136825372692) (lf 156136825372692)) (node (lf 46734412161093) (lf 1044909887320358920) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3506477)) (node (node (lf 57727649128485) (lf 138550008840236) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432139) (lf 7010528450110397169700) (lf 14027432139) (lf 14027432139)) (lf 139104396091621) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 129204227498123) (lf 139649654702126) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405532717255) (lf 1153035864822644772) (lf 131405532717255) (lf 131405532717255)) (lf 62129856700463)) (node (node (lf 2885804043) (lf 475171) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446929) (lf 116562057658446) (lf 62126769446929) (lf 62126769446929)) (node (lf 581655) (lf 1153035865762168882) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 5704458261) (lf 10201022488) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 1071979318270083114) (lf 69823350956091) (lf 69823350956091)) (lf 876647) (lf 140204310388927)) (node (node (lf 319523) (lf 900812289283096616) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 140747018207246) (lf 13490512007) (lf 13490512007)) (lf 66527500509225) (lf 3522875))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 15906218149) (lf 16107044916) (lf 15906218149) (lf 15906218149)) (node (lf 62127843418185) (lf 1153019372282200102) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742)) (node (node (lf 13758734469) (lf 16107462768) (lf 13758734469) (lf 13758734469)) (node (lf 29140480991253) (lf 1135039055815180400) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 1153049061915164752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164312)) (node (node (lf 3691175955) (lf 92369580261406) (lf 3691175955) (lf 3691175955)) (node (lf 69823216607263) (lf 140753326932051) (lf 69823216607263) (lf 69823216607263)) (lf 1990851) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 116559507521576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 9002776801278559600660) (lf 128107132035269) (lf 128107132035269)) (lf 1080992018976014504) (lf 3375437))) (node (node (node (lf 13355786375) (lf 89620398686232) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743823) (lf 131953610063926) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080978823360118928) (lf 1153029268155433002) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129454063665)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282388631) (lf 950352989795991572) (lf 12282388631) (lf 12282388631)) (lf 1007643) (lf 16980599027)) (node (node (lf 10268893321) (lf 1144001175226843166) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 8560027915313891016712) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3195173)) (node (node (lf 8486322024707362447522) (lf 1135001672419278892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 9003056024455457079316) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 3473749))) (node (node (node (lf 110510650499207) (lf 11543085091) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 112163071557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 1044949469739221040) (lf 134704738771093) (lf 134704738771093)) (lf 16846332147)) (node (node (lf 44533509398537) (lf 6198817661073102192664) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 1099000915631702052) (lf 34638576115755) (lf 34638576115755)) (lf 6241820749) (lf 17249050845)) (node (node (lf 87421577519247) (lf 113260301500446) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943859833552900) (lf 8707664918298619166728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577798375) (lf 3162419)) (node (node (lf 11342766217) (lf 11677368366) (lf 11342766217) (lf 11342766217)) (node (lf 14027432133) (lf 855774093315014692) (lf 14027432133) (lf 14027432133)) (lf 139104396091565) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 475188) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1153051257985663012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090799)) (node (node (lf 1663115) (lf 12886237248) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645356941328) (lf 131955623329876) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1827033) (lf 1153055656971763762) (lf 1827033) (lf 1827033)) (lf 138554908639444)) (node (node (lf 5704687637) (lf 113259898847256) (lf 5704687637) (lf 5704687637)) (node (lf 35738356146207) (lf 116011630624816) (lf 35738356146207) (lf 35738356146207)) (lf 1892581) (lf 9445881518900173848766)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 6125057704176870785044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789404873) (lf 3440961))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 34637904994347) (lf 131949449314356) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858317001) (lf 801734195516145706) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762097385646)) (node (node (lf 112161729888388) (lf 983107) (lf 112161729888388) (lf 112161729888388)) (node (lf 1387137825643986964) (lf 950352988990685192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385241) (lf 1153051262549065832) (lf 5973385241) (lf 5973385241)) (lf 1693419988264484952)) (node (node (lf 10671562903) (lf 7822194193255813709854) (lf 10671562903) (lf 10671562903)) (node (lf 106115691307167) (lf 6272532570977943535624) (lf 106115691307167) (lf 106115691307167)) (lf 7315726437) (lf 3375389)) (node (node (lf 56628540203047) (lf 139649252048936) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 1062930883168043028) (lf 128107668906121) (lf 128107668906121)) (lf 8255266859) (lf 3490125))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585039) (lf 12885426234) (lf 61027123585039) (lf 61027123585039)) (node (lf 942163) (lf 855781789896425520) (lf 942163) (lf 942163)) (lf 132507192107217)) (node (node (lf 113810124955783) (lf 95667175669776) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282290327) (lf 1098994317488193556) (lf 12282290327) (lf 12282290327)) (lf 1810635) (lf 2072701)) (node (node (lf 972861642219094152) (lf 9371765731446508404766) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248559295) (lf 747672308155727880) (lf 17248559295) (lf 17248559295)) (lf 16443547813) (lf 3326245)) (node (node (lf 1384489) (lf 11543199788) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1153055654958497812) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 819750800632234030) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622121) (lf 12885884992) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 1062977062656868400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 14026940553) (lf 7822131139562495524888) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 122606686961702) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 761933) (lf 9445872513900345131228)) (node (node (lf 999903581552459918) (lf 10604183582) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 1153029265873731592) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047) (lf 3506485)) (node (node (lf 15637749925) (lf 9371765740242601426990) (lf 15637749925) (lf 15637749925)) (node (lf 15906611405) (lf 1071946878650023972) (lf 15906611405) (lf 15906611405)) (lf 139104127393965) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 1080973869248479284) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092016033906830) (lf 1153014974235623462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759)) (node (node (lf 11476885643) (lf 13691543628) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 1080980466855444564) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728711) (lf 9003056047545201262654) (lf 1728711) (lf 1728711)) (lf 8121147447)) (node (node (lf 954846693886673028) (lf 9371900836136794882072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 17181696048) (lf 34638576148511) (lf 34638576148511)) (lf 1876131) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 1144006672785031208) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 8560027921910960783380) (lf 57729259970569) (lf 57729259970569)) (lf 132506789388457) (lf 3195205))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 1080963973643714614) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858284177) (lf 140748897255466) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946257)) (node (node (lf 43433863667727) (lf 17046986878) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 1004392886386851854) (lf 34638307680295) (lf 34638307680295)) (lf 14564368537) (lf 8389615731)) (node (node (lf 12282159251) (lf 6715398556030482104350) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833775) (lf 7231790284410349322248) (lf 140200551833775) (lf 140200551833775)) (lf 7315693605) (lf 3490077)) (node (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 9002812830075578630164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3440975))) (node (node (node (lf 40134925950983) (lf 878307491057238046) (lf 40134925950983) (lf 40134925950983)) (node (lf 131403384971407) (lf 13690830906) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728659) (lf 1071954575231434800) (lf 1728659) (lf 1728659)) (lf 141303419314385)) (node (node (lf 7600770206283894702214) (lf 9664151568) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953510057) (lf 1004396186398179364) (lf 12953510057) (lf 12953510057)) (lf 1826971) (lf 14020088513050675347548)) (node (node (lf 3959676955) (lf 1144001175226892318) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 765686706665242632) (lf 1614019) (lf 1614019)) (lf 7449944167) (lf 3244331)) (node (node (lf 26940786663433) (lf 113261241024556) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386436) (lf 9002758795676143108132) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 110016824881924623227781164) (lf 3391835))) (node (node (node (lf 92919001391241) (lf 426019) (lf 92919001391241) (lf 92919001391241)) (node (lf 62125695688721) (lf 131954818023496) (lf 62125695688721) (lf 62125695688721)) (node (lf 778329) (lf 1099008059235991600) (lf 778329) (lf 778329)) (lf 64329148440629)) (node (node (lf 10403094675) (lf 774702702281457688) (lf 10403094675) (lf 10403094675)) (node (lf 1573036) (lf 122606955397162) (lf 1573036) (lf 1573036)) (lf 16980353229) (lf 14093884496544365527102)) (node (node (lf 253969) (lf 1134993975838441502) (lf 253969) (lf 253969)) (node (lf 8412634141899923931268) (lf 9002677718788222386190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266164902) (lf 3424567)) (node (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 8707664933691781955620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368015970476) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p24134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x357a696c507071612ba58ec50b1a59203e2318b1c8f9b1a243e647a1901e1e823dbc7e70f6d1f3622a84f90f99374e3e8882a8f9b1b6c08b87cc8f4f1e9c1d14dd19aea1ad26e7c0c1018e008a6bcc4bb09f235e26e6c69f0d65372e34e86bd09f21a0c6c286da9b93204c35747ab8f560d4a0d5c1950355371e68e83529b8b12e42c786b68da31b4436785329b8710ec1fc47a9902e1ea26e0c5e71b811d063ce87409b8317842994dbf889236926a5c1370102055a670c62319c120be41782771a9536f636683431b3936ee34e86c7061e36e635b88111062140c41786fc9a3f1b1c28183210d421bf23c3cd1f0f0d36de36383211aad36d609b850b019a03e40b9806b00ee05841e14db38a12187c388871509521aa41a280d11aa13506285838b087e35026d8c69f0d6d345e28583411a2d36be285861f019e1c442548d5099c3142c6704dad8156008a670c0db19c1119e22a84669b570e1c1d2472b8efe0b22002c0050fca1caa23bc45909fa11da6d4c081089203e26d3c15702760b9a6d2c4c1010203e404880b7007600dc1dd8da38956055a3e8c7e70fa11eee41887ba9003194469588009b3b14246ce4da1890a120c1644d9f88aa12d408b868709e611a269dc4591a7515f622c857c9b3b1c6c3108714900b201c4024d9b89fe17b437b4d9989da1bdc6a785ed07a9365e27f86f688e70dcc2394d95830e24026c9c1b50591361635988239b0a208a6c8cd270f29363e25d84f908aa043c34084691b1b35d43594d7988aa043c6bc4d8b879613b26c4c6210e4d361e34685329b0b20944094d838e7e1f9c4154d818d8635fe34186da9afb1aa46adc5090e3a356a6bdc4551af31a042344d77819203e2697c4db09a634ba6bac593102535ce03b806b004535c634e8d229adf0b146b6c2f71ad71df46b4c8250f0d359e22a836708c91dee418877a9acb189c6af4b5396a61dea6b1cd2b102135861c387d590621f542494d5f8d461a9c2994477897e11da3cdc79d0f35357641b87c1900e1f026adc6cd0e25356634186b2999b1a7c6664d57853633726aac4b90b121ada6a9ccc300453546220841c9a9f178436886f6835715340d54d4d858a1dfe40b877e9a9720c46a54d1d9a3a20ba6a5c79306a53526284833b0e2613ac0ba4d478daa1b4c2994d45806e047400c80b69a87117436986789a83033c20c4d3f88b213ec23b4d3d88b211da69dc37108e534e622c8472820304041534d378a120d0c31087169a6b05041c784ae8c57189c31585329a67184c30c85329a63142c1998d2f828605d2696c163018205ca3c1c79d0f0534ae418882e9a530c746454d27904a208a3e6c8271a4a11a23e5c7cd0db6205c41347a78f9620943d34d25902e1f32691c5030d7a346c37e8d219046347e41288328e971f9c3a54739904a1ce268ec8310f25346e35e86da8e871d0c41887369a33058c0ba41a5805a06922bec4fb06e211d22bdc57d0af612ba68bc6a90e2533de0cb857d19ed34360cb82e705b212bc2be8d0c855b14a42968105055908ae0cc822a9a2b00dc05b4d13869e0bfa675c199012a08a410b422b8b82025411582168c0333ac3a740b98de2153c30040b5816a002405c4b638af2171c5b181d49a1f066c6874d118aaa1a42687c1010c05023e047824b0411343602c81d09a170d3c17347a38fca1e8a684c3eb07ee13b2683c037023934161f484ec9a0715bc29947e98c7a1fa2680c38f00450db61ae846306d933fe0808cfd83360ab267dc4bd095d33e62a385a699ef01640e94ce5807e33925a9c83110211d7e3af872916a533d612d8053042a14840ea4cf3869e0ba2407c80f0ff5207601c81b1832a06c21c1c35f07ea0e0a3b7c35d0a82118c1b74735903a1dba398c7310e691fa62d9855f0fd11fde0ca8cf28fd3176c28a87f7103a1fa2679c54d035d33c61af8382901b016425747ff8ffe2032677c195007208b40d44ced80a60742675c81f0ed51ff60ca81aa8e5b1cb43fe4759903a1d625b9c195008215640d7475b8ada169a394c7290eb51fc628a872d0fe116fe1b08055082a15dc1cb45bd8b7a16fc2764b698e1a1c925b2c4fb07f12d8e008821496c3203c3d04751901e1d425afc5cb0142085a301c671055917fe2ff85190c052d4e0c88047049606f25a7c8310e852cee2a886f6967301142b281bc84a32ce459d8b6504a22da259dc23b046e2dca59ccb5f16c609145b04b3796722cdc5b0823916752cde1218237166d2ce65b28b39049e2d7a5a1c5330c3617f23d5c815102e1e5a2d7c8070f5516b62d785170b592cf60f081d9169d0ece1d98b43055e2d4a1d9c2b305622cf21d4c3b3075212ba674c5950c5d19ce25784ed0ce614cc36a86ac99cf335c0bd83c382c6008a1dec3c309320ef2672c35f08e215541c145c38e161c922cac5c50b8613b22c9c8250f9514362ca850d0b25338e52785d114a51f0e1e383dc8e5f1cbc3e14ce18716107266fc677055918de2e382188c6b18dc290863490731d2c3f3883899bb057417b4cdb813e085a66cc5b50bb5335e09e816102f5335613181d499a715242d24cd18bc617cc29945f58bca17d42994ccf8612333614d82c499970a6c15c4cc989761aca663c157198b01fc1734b6f82ea058408e4b4196820abc5b74cc38126025c2764cc1831a069265fc0370165) (q (ReplayFast.packedGroup 6 0x3aae1ea84ec880702fc201816c9d531a245e347cf89de0d9c3e74ea7863e33323efc7df10553a9618e820118993a8e2348e759cea0ae2750c25f04213a7e531829b14993a762eb86dc9d37168c22483bc9d3328c46658a669b0b1a0c6c24e978d061a045144e958a461a52749c55703613a467488e93065e0c944a84e93927e0c9c4f84e919d1e0c8419689409d1f0ca418e832b12bd3a3601f8cf09d17034407c4e89896a12ec48c45718ae215bc2574e87853623720c8c191043a0692742c5531d091e0e3c187d29d0b08bc0d8434d8a1614241a64e83825a3332740c4b51cff1a1c2778e2a9cfb0d9c2334ddb9ba6346a37ec6830d7a376c37e4e7b8d3a1a7c52a4e7985ca048273bc4b50d0213c47154e758fa21dda6b1cd631a3d36166c28d809a9b1a7c68f83210536353441a4e73825a35ae14d83210d420b166db8d6b0589363e34f8d8e9ce30d641aa8bc89cdf188438b4e6d8c421c52093c4ff0bda0fe2090c12700160482735c6810d650f6e25983da9cd3183438047ed81361fb2201c7490805399e36383250df939963f28cc89cc70d8c2764e618c3e105a72fc4ad02f538561928e149cbb1a7435945a18b3616842994c6d8b7614ca3d2c7a50ead18a663684631775189631486250a650dfe69e8d390dee046c2a8837e9cb71a7c35a4e59822e1e9a72bc397095d1f3e23287cf07c9206e36187dc8fb71f6c40d4e558a461a423c7c2f70f1e20b2729c6cd09fa12fc69e8dd70e2212b46ea815703f61982337c66f0d2139462f685e706fd393e04880b09c9b15c46694e4b8716105a668ccd10da21bda724c0710272055a723c4cd07c137562f38dd49c8b0f1c3ee4e43893612b40ab4e418bda111c3344e3f80760df271ec387167938ee06580229c73034c06a80228547014c1514e378b1e36c26f4c6a11bd138d62ac8cf09c670d942334e3186ca19ec69c4e2f8952107a716c34102e938ae6c684689c53181437d4e2780760dfa712c3fd1aba1bea711c4ad02e9388627881110d1211a20e2c1c50d5615fa70fc6a906821c6270ec7b50e79386e35e8e118d3a3842044c0891c33004c08e47498f821d2270bc6d109d9385630686fe9c2712443594e118c161bea707c0370161383666883cd07f1185629983d10c2a105a705c8331a4e33d2704c4bb1b95381e35e8e058d3a1bea701c019023938063638dff8d3a1bf26fec59508260f526fdc38b083137e61c383fe8fc31f843f94df78106168c07c83bd007637d604880b69be700ec05b4df18dce13b26f7c7e50d6d37b66ae83fc87b70d9c23383db0f9f1ed43e748098ef633323d3c4ef06ce1e9c233472f8e5e20226f5c69d1bd31af437e4de789d2107a6d9c55506fd1a5e1e584168d271a5c28d86928c03330430082969b5f04f408347e38b2a18ca002c0050fc5354635487129a6b152c1bf4cf589f2339e36186da99ab171c10b4b6f808215640d84b638d9a1c425a1cdd70e212cf61e383fc967334e4418c03f06fd20961e58418903f18341958700902f00c401a8474902b16ec5a1480b9b5e36ca403c50b19cd1fe62858b6e8feb141c6a841a58a8a06923f7c50b1a691fb60cc8cf4811f063c04747e783322d8a3cec1df16790dae0f18b388373063c0dc42a3832e33520c9c193054506f60c781bc8377063c0dd4209832208221aec35d06d50dbe1ae836e834706340d141a7831a069a1ffc50107fd11a622a846888cb115423246fd8a061bf20b6c50502d91bfe28186fe8df7140c37d47038a061c0a202c5010809100e280840287fb14041fe44018a0210023c7c79d0f1d1de63ce87788fbf1f9c3ef47db8fce1f6a39fc7e70e7d1eb63f387ac8fc3207c3f0479f903e1e7a3a7c81f0e9d1fae40f87f88f6b201c3da4765900e1d92249c81709251f9640b88148eeb205c3ba47d9904a1f623d8c8250f611dce41287728cd720c433547dd90621f723c2c8310f091da641887688f231e443fa47a58f221e923e3c7e50f8d1cce3f287328cd7202c33545158fda14523f1c7ef0a291f863f5851489a31f8426847df8fc613423eec7dd09a11f663ef84d089271f6424947db8fb6124a3ebc7d7092506fe0c781be9bcb19c408182cf055534ee25e84fb1a75378e09b81748e03140c3804cc98d3e3322239c4fd08e5352e2608d4a99c310f46704d9d8d9a367268cc50b1a3104060cd81008edf00ac3b74ced832e33b2301c19b0c05337e0cd8cde8c6f066431b41af832a06ba1bdc35f06f50e061af83808cf3117433c4cdb8332336a083c45f020d06b60ca81ac835306540d441d3832e074a0eac19703a908460cc821083a3065c0e841cf832e073a0e6c197039911ee22c847a88eb116423a447988b211e21eac36307a90df61af837c86ff0d7c1bf44198a0e10621cbc361072d08660cc82188427066410942178332085a10ac1990429106e283841a882f141c20b441d8a0e107220fc507083d1c6628487188e23142438847158a121c52155c19b05550a9e0cd82a68553066c15441798a1605e20b9c50b02e505d628581748e27142438947178a121c5a6bec3351af9350e3518d4296bf06645af4cd78a16335a6f0c13502ad05ee285817a871b0e342574ddf871610fc1e04ddd963a008a0bbc50b02ed376e6b186b29bb30d04697447388b21a3c2394dd78d1e1a346994dd58bc2) (ReplayFast.packedGroup 6 0x1b3438a85bb1ab61a9c25084ad0a12366c2f98ef51dfa16ec68480b102ca3be40bc4efd803e00846af4efb895a126c68a80b5016e01dc0ab4ef99d7a033c31945538aa61ff277bc03702493bd6006800f1abd1df63be8d6905e53bce27b8166854715e4151456f8ade1ab2778c11d00463bbe1af84749ddb13f42f38eeb8d1e1bda774c33b18913b9e04880b28fc31f842c84ee5807a010423a4edd8a3e0034298811d0d2234f2512c1d50d4e15e438c49cf939e174c2e889c6939f28942ea89ce87fb13341fe4e9f9a723a7c69e4eaf855219dc33a87129d3f00fc08e4e9b88a215f42274e858956050420c83d30045107620e841b095613a40bd457d897a15f273cc5210b4939c60558a229c6700dc01d84749bdb18441c383c71bda1c0a624cec31891373e77089049b7b0424056816709ee288a23cc2e5120a28c425d82df1426221444082b706aa05f40c2894d11b63b0c23c8c499b9e0f0a23cc69f006e02ac054803b1446272c27b84790152272c0558a230012127425e8ebd02f2287450b821113de033c079831d0402289c2118c4888f311e423a867b09fa3a7c51943c39d8605e40bb81410785363e6af87169acb030c064802280f301e403680228bc700e474242b7856e178c5188a2905be284c0a58d8f14652f1604880e08fab1c4c6b287148e63020c07c45e3856e0b94482414b856e0b940a5890488cf1ec43e1414b856e0b945188e89145213cc08785e30e4205f44a6814b106634ac2c98e3308cd052e2f18721056e28a416f8a13025a28c434f845505ca3a240a584670e6236f451a85030faa3b841c283371d36033450e8177070e13a45138623083d119e08784f30f9211a423381850cf6236c74d8a1d06ce288c27f85ed1b36111c5e1c4e707f11cc615b89ef0bc628a427982df142604b4518869f08aa0b947448731146a140c5e2832b0faa289c1c28a1702ba1b1c3ee8703078a181420b84411dc1207e04d86368e63178c39082b71452043c16f8a131cf20cec50b831d1791052e3908a29021e13cc096888511020d9423387d30e62052c0c2805d11b6207c06680cf13de289c5e28a350d9a0cec75a871517861a9c35186130aaa14ca5e2c61106561c0c3638a16903f03e41f784491c7d178e15b8a29021e13cc16f8a1305ca28c47448eaf0bc60d9423387c91a5605f44a68bc506760cdc40f89ee978b22144408bc3146a347c50b4bc38e3a1b3476e8eb50e2a16ec2a88d5e903f28bc34f881f1469178e15b85e3144628a408784f314620b7c509869f05ca3a240c2817d11b625347388bc3143a0d9c233859310261ada5e1c08317860cdc75e80cd095a3b8c07c8d5b03e2166c21f826f04ce171c3174bc381060adc51782df142639e44f78bc3093a12ac25683bb087e289c30783551ab62f125e1ca2f142e0c7477280f9019e289c212835517853b961aa80f302f139c615b8a2f05be284c5188e790b02162450e80831dc63af450b89ef063a39c2771c49d09560efa5e2ca3513de18d45e24eaf856e28a408784f305be284c518869f05ca3a2433d8e2a8bc70adc5178a29021e13cc16f8a1314621a7c73c85e30cf63abc0c285810b12236c50e8083088a0ef22f1c10f06b2178a770c18511b5178e27f8a170bc61bdc73886cd064228d22f1c8851102178c2f98e710dce0c7c190894d146a357c75a4edf87f2139c6cd4edd8d9a1c7475b86f69db70e4c065841897cf088c5f34ed98a521a5274dc0831d353b5e0988d4c9d9b1a7c6c24ec382c204f40ba4e9f8bae23c2710c7a506b936be0b08dae95ab057c3618ebe91e70c7c0988ea702be1e043a5816c91e31acc41186e0856f0b7c47882e5056e05f448c8909121e1e0e6cf87831d4d23c617282b7058b05f449142b79cf20b9416f88f11d8623cc1ac835512ee294454c84f3096e2b5417e89e514ce0a6c710867b1d3e0adc76682c506422aaa766c2fd1ab61b3475b8715095a1a8c37b85bb02ea0aa466d8bb3043a2ea274fc15d0eef1ddc74cc73f02cd388674f846895ab2a6425b8aa90d1238843e987791d31247e0c288e8858b2aac09682c514cd23ce47882e5124523c61ac82e505be2b5447888f3067625cc08686871b3e1f4c3bc895d121b0ae447bc29b12a923ce16f82e515aa23c40868e8911e6247c52648f38d0e13cc73d8e2a91e323c448686871b3e045c48487d3121e1de466548f1867623dc47888f31d931a1c6cf81171d3f0a6c73a4df7889237da56ac2df05ca39e456a81170d0e13cc7448ecd022e1a1c73d8ec895ab2b54526890d123f298c0968d6b15392436483891f121a2b666db87871a3d2b5656a8d5b0d460aa448c8d5b095a04344b98a4d14c63a7c5de831d15af3b1c75e8a0695ab1a4c2848919021a25cc5268a9b14c63a7c75b868309f2057466586c3177e2b6456a8ad70eea134415482a7078a19dc76ac16109d93b4e206844e9da300bc0594ecf878e1002766ce2b17ae1a646ad86929d97061446e4ec99d1213cc7154ec7830a2392762c4e70e293b0e086811712393b060668176858b1a8414d82c49d7f0a6c18f8d6d1d4d2f161958bc49d7b0cdc75dc0cd02f13ae624d849d1a911f6e3ed86b69d6f136c26c833b1c463ad619d87129d670cdc0bc4d618a023582758c6210cc13abe25a8dd19ba211a2756c6c30ba21b72753c1311d4d))) (q (ReplayFast.packedGroup 6 0x2acc55d81e515d52ace0f38ab28cb715cc32d4af78af2074a32dc65b19f12b860be8910839714940e5802295732b8455c81e9163129662b981d292cf29644b34adb864e28ea564c573158701340e94abf95862afa559c1eb15652ad62bc81ce93fb014c0e649f793ee2bdc55c81db15c127de4fb81d903be2aca4fbcab503ca2b6a4a3c5090a163a444a389fd13ed2b0e2858f00937301340e849ad95862b224d5c9ab135a2b6c0f38af8935b07840ec8aea93572b8458c81dd15ed261e2838509130e26342838509130e183c4d6498b817e26a24c3c60d0c16261a2dcc5070a1226e44c58611135516de2db85b90fbe1b7a78ac1811e2706244674f118a1606044974f0f86360c5418789509e1b005c2994f0b865a0c844ac4567808a159a52cc31f14b106fe02281be961f14243924ac9961e08e45644af58c8a157c2c84ac38a0e142c119823b0482091c57a8ac300a6024407149fd863e27f2494c985131a0c9c49445678ace06f2748c5090a163a42784c04901bd3aa67838ea8830724bc47e818311a13c1e0be88fc9d53142c49744918af233b2161c1171d510b0616184910581085604d825b04293b9e10e8ec1804e330270bc3371d81385630886fe988300bc0788ee6986f0ddc1fc4c2189fe385a1dac3b50a9600d41c047cf89661f3a60ec0ff0132008a3f4c5370fd12d5e3638e149693014c5124b4582860ccc0bc46b58d3e163c35a4077897e01dc08d8156858b0b144bb49938332065c0cd8c211882307411e8c36931f264c2c4898e83c7078c0f381e103d62d120f1c1e303d207745ab41e383c62d22782c00b01653c0e30f844d0cd13c060b589448c4f1a9c0e781d30c4e3bd277fc01d001e02da77ec8b90b12227277ac015002e357a6adc8b1113a10a44524d05833e1de63438778994700e40d44c25856e0baa60ac47905d52fa604a8cd4927b0c7c18e893c967713f43478b3b1a711de66cf81170fa61de415d49c1840227025f1cbe9182a087c5fc414b8e3a1b3438a814b147f171c67542a385622f5a0a5cd5b05fa30946be871d05d634141518be30296284c5c586cd0e2a328c4ca819f17f62fac11b828513e2188451f4c25984a11e2778cecb121130961518be30296356c17e84a10e3a1b3438a8d7d0a120b9415b84fd184a336c6518a3c99b72d7c2e38cdb09d9328e5c582ef187e310e5f582b1044631543788c52984b13f424d81951dca06c428c851d18852e2e6268c6b043a087c60485e3194524ce13a8c38854724cc23c893317c6052c6ad82fd0e3a1b3438a86a7095a35f4612862717160afc50b831f05de253468c8179042e0a8c60f4b8b971630c40e9825d18d6001c62681a9043a30225c5c1b305d631ac6828b8b043a33ac6264c25839e3bac6128c4d05d631ac682821d1715309615f8c1f05de30a411b89ec97b330941108bd89ddf27bc1008a169dd7171c1094d0991b632260bf894c9717302415f8be09267052c14d8d5b0936224444a893305ca0adc48784fd030a05f446f895d138738cc624493382960a6c5f1899d033e356c4ce8be31386052c17e86a70e3a35f41758d051716073c4fd81b512652e2e4ce889511221b3438a86210c4e29946af82850b162fbc5f982bf0a8e2e2c5ec4c4389fa1b346af868f1a121bda5f1c2fd13ae052c17e8d7d17c6274a0f1c1e317b12f8e14d89ca938735f42dd814a938309c45f1493384e22f622ddca3114ce0a6c528414b9ab635f438e8eaf05fa128425686cd0e2a14242dd81ff16be171c10b8cdb0012346427684fd0dea1bcc0a581a9126624de6318c010446324a499c9e5126e24cc4e089c318570c7c6454937926e275c4e9877d82be3a9c18f877c97ff30ac6218c5d043a2ffa621c21f04422fb2616c019024930ae6218c3704462f925c5c6a7095a126c3668197039e074c31380070026005c0268c2d1abd16ee2dd8d5b0d4e12b424d871d0d9a1c546be8b8b1856065c0e781d30c4e001c0098017009a357c1758c2d82ae049427e8eea98572e2c2dd8d7d0e3a3abc17e8d5b185634146168be5188630dc60e8223191130b66ad82fd1a0a35f438e8eaf1dde31746168bff043a3222777c2fd1a0a1c7460082211302318c0ec8c2e9a0b12b424d81a9006600f40ab4c8983b22602615cb8b1afa0baa5c5c5bb1ab6126c6be871d1d5e0bf4366871505ca0adc27e86f70d1e30ac6208c43186e2e2c60e823d1dde088c71981b117c92e2e0f682a317ca2e2c11182431ddd30ae38e8d7d0d9a1c547578d5b0b7612b415b84fd0dee1a3c1728c89046630840cb82a3144a05e400980110942142477881650b293086615823704923082615cc57046a30aa644c71d1afa1b3438a82fd1d5e356c24d85bb056e13f437b868f05ca12842848eff1dde330c68288791de214ac7198ef518ae087c6444ef5989225144fa831f13f53bc624d8ef51dfa357c00b8ef09a0b14242508cc3095a126c75e86271dea3bf405b811d02ca341423a4eef8d1e13f424d8871137e189c77a8efd1abe04747774eff8d9a0bf46ad849b056e13f425085091df7330c71980b09df3235c0c289029a13126c77c45bb8dea1bc438e86cd0e2a16ec6ad849b1a120b9415b8ef99d3e34e42a88efc9a131bd46ad84a10d9a142466182fd1afa0bac6ad8d091df524de49b8687192d342617e86f10e3a) (q (ReplayFast.packedGroup 6 0x108c71e4fd58c563ec26bdc4f11af53f4e2c786b09fa310a43284fcf893e13b27e6c7ab0d613f2e13e83529f9307d4677466f8d26139c26c866f06ee153c1fc4fc78c423ec2709c4851c253f163ba82b89a2311d46888d3c9f8711243344aa1890a2a827c2c58909721f9435c848d1aa92b6e25c8f8494bb0cb456d499b9336162c52e4fc18b16293a7dfc139071d3ef617189909f673ecc74b8a32871b1aac1c6437b8aa20dea7ddc71b10153ee6366871b1e620d143894d919b220d4a7dbc69f11e13ed66458bc9055e30227d9ce970d0e2a6a718c58b0d61122e24587d895431f947094a398c0a3ec2515caa1145628e2680c3611a011ae63f287a90d7238c41d14fb18d520cfc38c4faf8d520cfc7374fad890e1f623e5c6a90e21044608887ca9f573eac13e8287137d3eae504827313c53ea634086da9f4f1a6c0024fa5931209cc4c04fa38d4e1c626c4c7131b121c627d0c68f1a793e7e24687c90f7610126cec33f1b393e7621280bf1ea91d2621280bf02da1d247aa4f9b81060f02200c16b08013e661e387bb0fba3e5e2438b3c9f2b3e5452b831b14d53e56186832714f53d9630f8f649cab145c72a478f8f1e339a7c9c51d0a5e1a42550ca2b0d0e2a827c8c57b03a53e3e292852f0d5a3d2a7c6c51d0a4a16927c5c5710b4918c629283610a560d8c3184e8d8a2e3a32715c4b51c553e2656a8a4c9f0f012406e4f858b123a2a71ac0411c693e0e2c58e8b8d3a1b1c1938db88ca717543294cfb887e3a2a370c2010baa1b82262c6ab0d4a17d21f2c1cd039e015c2bd40a1814208621c7c38f19f50f7e1ef84c507c93e067c08327063e29527c0ca6b065a28f27bfc63b0b16263a69ac3af1a6935ee25a8d7a9eb713b42ca8f5a9efb0e3c03a83be9ef701240434d51866a35427bcc49709d93dde2a7855108f5206e282881a9eeb2b544ce4f738b82084a7b8c60504dd3dbe06580f89c77031471d4f6d9a4a13427b5c5d70db13da62ab81ae9ecf3d9c193832f13f53d9e5358323141d1bf634e86fc9ccb39944134f658882106a7b1c507071633ea1eec7b107b93c0e78186609ec30c9c7004f5f8bae0f8217ac38b05e93d762ab86909eb718b41ea4a2b8d021a0c5154ed98a323b627acc33902953d5e10082f89e1f205c0ab482390461ac2520c27d0616183c1a98651100a1e624afc313061a29024abcf0f12ae257a7aac60f1d9d391e2638e469ea733f416e4f518d06174436c4f4f8b32167c6a34f4d842e14640d84f4b86c2116c2574f498a12116427e86cd19853d1e05180a90045378625f81191bc13d161c9844a98ff03240e38f3698a31254251815697c72f8c63f8223043a314263fcc7f044230f27a1c5190a4216aa7a0c135020d3cfe09c805a9e7b032455cc38f15713cee2a987fd0aae1bda654c3670b1e32a279ccb5f04da188c30b83d49b4712646d14f37871e016a790c0811e423c7a4abc30d12ad3cd61e083bb0a9633c2799c049005e022a798c6cd0c421c6c388472f8982055c04282e680d320cc6b482f680cf3b3c39786508003019c00080688d631ac424186b89e5f1c046ae8ece9037057c40d4f2d827201cc0ab43ab897213bc1b38687075537ee21f8dfa9e571a74363860b1c493ca636687130faa126c59d4f27850e0d4a792c143067a05e2398c4490e613c8e27481729cfb13bc73e4f0b8a4e065c0cc852d0c5e09a24abc309061e255a3bec29b0ef93ab627a8eac9d7f057c75f47a789661e9a773c4bb1cb52b860c08ae0930f0c5478545b9930e16e2313c6a90c4d38b609e81728fcf0794773466b9d122a6222bc4570cd506960a18e2c831b06340d2425d84ba1f9a33ac6750a52148c31986770e3111ce25e84729bfb1b1c1878dfe9b1b1a9c3518d471a661c5267dc45919f50eae6c68464813b13b404e8dfc809f013c1d583969dfb0d7c1b085250a3a12f477e4f218a4a14742d58b670b4d1f2e34487cb08d13bf61dc83bb0106169a682c445184532b61af852f0a3a12fc655c6911a712d666558c6f0c8232b2318c631083d2c6e58d8f1d16b201fc43682fd1dfa22e444288ad1a0a21d277ec35f09fa12fc0a8847496b32c6c1728b5897bb3bf44584b599e3a2c6c00785250a3a005c4368b59035e2d9c2d5879d05c2074a5b3c44918452d664368b1b001e149428e80170b4e0b840e981af0f3b078c5b3879d17ba07945ac4f1f86be0d8426083be9e3b05fc4234f1b82fa219a78cc185108d3c5e007801d016202dc093c447024d3c363a081669d43142422d83611ac71aa46b14e618872049e1af8363024d308e1af8361010213041dd4bf388820d8c1b08e6096cf078c5b38bf303b6308a6b1c13b095d30ee0c38856963705f442b46e184ea30ea17ac0c507a61062179c2f5099e0bca36cc6d9098e1b8257fc09b1d412b1625d8d631b6126b64d68aff1636094c56249d1865a0c9c4e84e91802202c2747c93902fa24021c1c03b0aa20e0a4a3c61d0c2e14ca1b5c5090a163a444a3836b1d1e0c8c520436b8a12142c4a38e8f1d22255a0c7c18f06d52ae60e0805a95672acc55c4cf98332085c29580229633003405b41ad812a085c01c851903592be604a821095d706044bd4ac9830e23e255dc2d30bfb15cc0e7420d8a9a07e401981ac83e707cc564420b8a4217f20e5c20d0416072c78681d29567) (ReplayFast.packedGroup 6 0x49250fc6f51be1263e7bf898f0b1e287a63accaf18f6190c63a4caf8c8e19146574f0f897e046c787500f8ce20aa2806c0ab1891402e09b8b1d02e603e40b08d72a013057c098831f02d9401e366871b1a2d361e27e8eed1b0e1bda802c00901c13e1e25e8e329e8303c4048808700463e1c0b08f408b93172410b500385be074220bc41708360e4c06e4047808e08fc0de4a2188c60ad45104ff98af6395a7edc4fd0d9a1bda7e7c0ff023939a618c8e689f770d3c02e4fb98d3e154260acc1505d13e6e35487189eab12ac0b94f3d8c4610ea6aec7011aba1012799c13702f101460288055095e054c174443194da10c453a4c25984a0ba255cc07515713cb60418f3c92bf10947aa495792be255a35ac4b90d691a5e19c86969df711247cd4e7d896639f2729c0f11e6538b62608f2c8b97058471640a18b9602826f7c4b91bdd36667318d988397065c0e545b78e36394a2dac5b50b6d3b7622c8efa9d0b007c76e437f89fa0dfa6f6c4231bd904f609e8e849cb312cc72c4e2f9c5e1c5a1f6c66707da1982714c3cd0b9912361c2848d1c52107a2f4c5e90cd13e7e7498fdb03613e7635e86dc9f2b117c22e82aa9cdb18b421d46978e3e39b221cc507079610e47e786968d0b1a1400245758aea1ab217ac43f05e93a2e2ce8e8a9d57127416e4a3b864628ea745c5970a65398e22d8e629a7f1aa469f8377093a3fec6a34e7f8d320e3a725c6cd0e361c4430f86190a12116425f8dd7095e00541cb443b81a210ec6c5c3cb083535d63438dcc9aa7174c36e4c3383823cfa331c4430cc530362838d8a96f30de423a47f38b5a1e723cfc79f0fe52d0e1e584371c9528e635483350e2d21a6100825890331a1c40c4839833e304a40ccd9f0b26194e40986b080bb0174312c0ad05fd16be5bc8c0d03b630ca200cfff1065078e34384b51b9a204c2c98d9e80bb060453781e300ba060450d8a4314e61a7c73f41e383c601745708181143629cc3438d9f0b26204c7e983a585c626821c8c4a30272354a02ec3a503c612e402e8181143629d452185890d3e0e4435b43d381a209b21d2c05d0302286c5218131074a100453d43a583020c0402e8a4303c612e41cc8ae1143612fc27e86cd0e360dfc33d8dcd072320443bd8ea714ad01760c0805d14dd083e1c884ae80bb017457081e309720b8c0c089a114f6163c7458a5680bb0c0427e8ae1027612fc0f18399097201dc171818108b2142436686a91d42225c4d084af10d20e1441c8a75085e3e143df88031472194c53889db07260e445a188190b5e0e941d1805d06ca378469c80230d1a1a3c1e985f50a66189410785cc968710bc4d084bf1f0a200c32989db112e3f4c33d8d3d02323d1a41cc6cd097e13f441c48698d9a12fc27e83990b12163c43489a310731c6c5a1837e83c706046ba8a6f14f6286c34e8eab030235d453d8a1b03c6290c09884019a9a295a0f1cae1030229b4180847308b235d453d84c1010229bc09d82e303c61214240840114ea3e745388425078e3cac52b440195c206040ad8da901763e547dd883902d9078e570818114da04ec17189a1060211cc22c8d7514f61a74260808114de078c53a858b0d6e20443dd8d2b1f3a29c4212860b078e10043804f9d8a0e377c77ac5710b4d078e570818114da0204180847309fa3ff417181af134237846ba8a7b112e22642248da91b4a3d1c52b805303c63a2a6cec03f077535d60c08a6f14da286c6ba8a430d3e3674755ca731cff12d48014d9d830205a41808ae114de35d47dc8a751486056c0408897113213f46f084731ffa367459e81310a123fe44ff83290e9229c40658dfb02720e3c1e88ef49b3b0b9c6bacae1098202040c08a1b0276055c0848d9d14ea39fc53986871ae939fe0c08ae1010204ec354889711320c0428484fd1bc23ff41c78b3d9e92008a51cc4251f3a2cf451c89fe9b3b1aa40c08a1b14de0c043668ae102d21c6c6ce8eab0e2216844ff8a730c0a29c405f84b51cfe367c1e38f9ea007045c73f4eab9bc212fc27e84590e361b3428486a91d421c4438985a10c260b2c800801b02ca3aaa800c6cd0e363bb46eb8d431a653eee53d8f951c02295a6dcc6c71b7138362c58db09b1b003400f811c8b431b347dd459b8d9a1c6c7768d8c877b13fc22280831a760dc434683bd0b3638342d04d8d9b1a1c4a7ffcd6905f1194e1428652862f0d9c45041c38386016a189c313062d36ce23a8db31a7936e634e8db8835300f40d44ff981023fe27fec4c11c653fee0cd819705b93fe609c8f3c9fef17bc17f4fb988923ee47cd82e692bf0c6c4af4ff58e3618842f684470cc9159e0ef85669fe70a2c2c58fcc98ff070c79b46518b160a2c328406f80de051463f4fd58d1a3f526bac2e3134235d450d4ff19fe238c26bacd9f1aea38c27f8c8131a4e3d427f7c69f096a1a0427c88f09e1b3c343e94fed81963d1a7f5c05303a5364e6f080228aa304c41948d928a9f15442a78d389fd31a0c6e64f9b8952126c2d18f9a904b10ec412411189e204427f3c04900453f96260844507813f8e05d8da89fc311241dd4e37897238da7efc15f02622d3c3bd878502da0b2417c80bb036607fc1354fdd87de38fa6c4c06b1e8d0cfe354833f1b110c5e18b89f09fb70ddc23d4e6b896a39aa7ecc5d30db13f5e71980b29c7b)))) (q (q (ReplayFast.packedGroup 6 0x2bc0114ce3828605d265ec3251b711d7e7cd86a909220b72047c75f011d30d67bb847b1a7a0fd425e8e26984f152c1c0435d87b20e741ae476199ee074c02b84ae8ebb02c40498172885729b42158a70841308240c0817f11c108267898962837b0044004808a80071d743b081bd000608225e2c54b0b5501ce2608d01004601cc1dd4b5b8676052a5a7c0cf0882402a502c049178904e609c80c702e5280e04084c109f60dc42be84451ffa0eec08c80a51a01264e1aa82e89317231c0c4891092fb236c0c48a1a92db1b3404e871090370b2c15341db83b60794614478391be3a1c46d45558aaa389a3a1c5490d211c8e009801901c11ace322864b19790d5e0038013024a38b20e5c2e51e420b8435981cb010202b426080a913161d0c08481250026206c391835712da253462483070f0525b63918081015a072c35980a913160b94790874302120d5c50b82e114261304092801310360c7c3c1c35520250d5e1728f2105c20d5c6248a13129a28c45148a17202a1a7c73b8a330e421c745178f8314691c8e1ac82e50d663c84054896d05c2072c0568723151229244b58a5f0f062a1a391c1cb0d660b94790874302120204056898b09820b844bf87228f03059c39f87808e8702042608e2d02ae04d47a34723815202b43a1872312db0d54624474381523ba417e8cef0462264c2778a030b763ecc4be896d0b021d0a501cb7118c60794600497d9f6625f24c9c99312e525f62778e8112da1a7c7e0472392fa1c8c73d8e81149a298c76b8a9c8e47294453387231555264e5268a9915362b54531498b85ca26bc4d389b31322267427781171b3e0574786497f854e0404081815692fb25544bb896b12e625ec3508e809037074c746881a92e303fc0b2496d896a11a46e88d250d3e209c5298ce71479206e67b81d30ae60efa3a1c4490e3e19a2391c1311ad51ace0e58081015a130428f8527001a007c1728cf10d6604940ab46b3810213042558ee31fc2169a0e5c6b31b5202ec0e588b505c22204444872310c604dc75e889110f20a6c1aa89928e4723cc44846b38102072c1728195032e149c28f886b0aa3169c3ce41cb83960b947904481912a223445c88bd110a2b5443341cb85fa02b40e581e989ee13e454541cb810202b46f080a9014634047a38e2d02120b844be874305ca15444b6815b0d66072c23e81670e6e1cec39e8b4f0ef61eec3f287b503d212045138a3314460f1c40d8a16890302040568de10152028c6808f471c5a0424170897d0e8615444b6815b0d66072c2408ea714d202040568de11e8e25f43a189710e46280a4b8c5510d0602046f080a905ca35946d4899d1c622992391ca05078e0f841ff85d1017636a450446b394a6292427c86b2839725b40ad8081015a378405480a31a023d1c716810905c225f42a8874312fe13dc0e586b39c3a25c20e5c081015a37847a38e2d02120b842a8896d12fe13dc0ad81cb1026189e39c816683d304c419481e8839725b404080ad1bc23d1c17085510152028c68082e512fa056c260901908b2072c5ad41e982da3ee44c541cb810237847a3813905c215444b680a9014634041728355054e1a7c26090191aca36a479f81e90a120e3c0e58373077e160435b41cb8d46072c31341e98d3e1c8c7c08c090d6e1acc5ba8c8b056207a44c84b5b82621a7c04084c10d6e1acc2c083c1089203cc80b8f3f0d060f9455989908c4f189c136497f82b629245118a8b0d0613e40b3873b0fca37324b8c0810982292c1e387c307c20d947f08ce28e8725b42a880811bc23d1c2608e2d0152028c68082e505c2042421080f9078202ec6b28743141a294c4b889b48e8725fc4cb898902620ca40ad84f902da1d0c0b3497f8b0225fc509815b09f21a0c0b3873b0fca1ac24bfcfa512e304c4194901d1f7125b62a880811bc23d1c2608e2d0152028c680813905ca40641708459015a25c480d896d084203e41dd805319ca25544a6894512f224bc0da8683184e2f7c0f28b5a92db020471684c112da11246d483bb00a633944aa894d128a25e44978683036a30d24bec43f1edd25c61728ebd1aca36a44b6c96b12ea25344bc8ff1125d154626080811bc23d1c71680a90146340409c82e52032042405685511d7a33ec6b280f91b52108473f896d12fe25c44be84f5078e17441f087b90f6a1d044148167099e1b7273fcaa915222a24551815b09f20f1c2e883e11c3b38740b3455185c20b9422c80810982406c4bb855107ca073c2b98ab31365154609c80811e6e02ec4d98a5113ee39fc50581310652154480ec7810e96056c0b6501b8a16031c1f28f3ea0332dcc0d7854d077d405e5068329202d3fc63418ff0a02f2a94549874915153e964fd89ef15aa283239ac31d1add14467d28277050226fa0c9c7590e6a06fc2888192a02b12d45145011a02a126c1708137067605d427286f90a16284c80b8233063a11e41f2901106b230c280ac33b029628cc80c8a3105c240545095019826e0cec0ba84eb0e32139426d8d191d86142c25f8f0f095e16fc4408d00a02f04dc0ba84db1d8628d4442888113de052c71c8a3314623c3c80ace970d3e28a4735ccf5104e1f94735501398d630c40f081df03b232845ba8c09006700cc3fb5011942627bc0da89909eff11e44c84df181360842657c45f08b2) (q (ReplayFast.packedGroup 6 0xc5e03088b100c236ec45c8d5b08963e341af889d0b12329c18b88ac9b7732ec27f889900c23e344528bdd1ab622c46d885090d9a398c0c48187108e215c09b8a4110f60d0c75d4db18a56149445888a5118218bc392860b197132ee0308727117222f44428f8d0d063e4c5ee8cba8fbf1b0c28083c70fbd2d96066894080c3227444c88b900c222843e18127088e22f4361815d015a21d45b288210f0a36c443d830b1ead36c62238127117a2d94295801d015a085c6d84b6589f21b0c1af836319ea1b7434085cf16ca22b26d8c8211a5637f446081810c42219c1a180cd04d91f0e0fc889884ab13ec6564061914a22640fc88b909720954436858f0302219c0308e3d0c0a1f0c6dd88c08f873e9417340619172163c21184b9070e1efc3e087e50f5220dc6d88dab074637f4446806106ce23046ec900710ae32b445647b188b60d8425f831284ab22e40c0886708460f1c1c3852b003a149400b815d030e215c03f81370f621ef44198e3d07fe37f430280bb11823e940bc8343043221ec0ea82548f631ce43d884f70846059c3e1810906ce055c25f88ac84ab108c1e383871c7a09541ff4c1b8d0239aa12ac255048e094c60d5035821e374a819c6cd1cc5372636d8d271b9140c613180e0a05f2c6c4334f1d9e3a219a816c4eb0ded07e60c48846806707e4019502b941e0c2c535502989fa353c69c835f0a65409e27e8d38a00b14e41cf802a9c170494003900499ab37ac3408e0a8faf27d466a8a0e88cf108c1c3845509de0d9c23387d680d30ccc19b833b060e283c4fa89fb00d227ba66ac9031ce627ba3b0c50b019a385c75e8cd509ca058c24e84ad0ec214842bc821704d933560668e1704ce09bc0b18cd4937b26f415e82eaa04b06640cb80cd066e099a4dec9bd0dae0c124dec1371d7a279c5ad89bd13d1408e0bb81790786136c24e8e33056d408627f8c0c937b26f44eb89cb00d3057436380689c0b20dc3e08e3c87fb0e1c214860b07fa381280fc10d09e628aa557c11709e62aba7d6c3431e6703347994e258d7a1a7421283c71c36182c7d68e24a03b182c7958e048fbf1f7c756501b90423ab2795cf2b1f5b3eb441950198d0623c280bcee51d253fe634a86f69f7b20347fc4ed588be3b5273ac6871ce913c62788fbca02b1dec66749bd86560c844de408980620222805c091197d39d66cf81171ce917a635182a88b3b16742f44b3780c22cda7dec4b308d13ebe2758174956b0b4c55a437d807e0df2711c33b0d2e34dc2758e229adb35b416049fd82f205dc25684eb1d69073e0e789fd039a149400383c29ce312fc28581371d663c3c7c78e389cc7007401081651cc534d60bf88e499d3148c2d54375897a34e469e83750ff11e860c288d28cfb0fbc69a45d989da1b34674436d897e34e2015c02b06d9012e025814f010d115e3d085d8853b1a7c33e829d08ad1e963d2818c851339c448282891dc139c67de82e114350a267d189ef051228bc7d78a35142e2d5c41b87c102863ef450d833302f202ec44088851e263124513895f1ce13ef61a7897d051228bc7de899105163ebc51a8a17061e3e8c4f78fc19b8e2d5a7dec2e320290a267e0833314360a2480a4ec59d8a39f2144cfc1066625f419e89ef060e285c7d78a350d8e22044428a310d3a0a248058da9088e110450e8a231bda289a144cfc1060e285c7d78a350666286c5188dfd10761e6c7de828906a53f060a181791f82033446d897d030a0b844824fc1828605e47d78a35142e220444289ef202e286c1708905030a236c62480cf144e28c419286c70d3a3f0449550179f5e28d450b83250d8e2204442834f12fa31245188dfd1f8320cc6b48e7f0152272a7d7c1a509d6345c7d78a2f200e1c7c1804faf82860d040bc8fc11f5e033c0d284eb1d8618ec7f0875f08f20b8c50d9015830e24127f0c67519f93f061a0814302f2285c06688db03123f027d7c341028605e446d8a171f5e3f0650d9011030a24127d7c18911b53e960d284eb1c3d3e8e0668f249f070f1c7af428984ee0a244f780cd11b53d06024802f1e813a7627c8e9c9d8b1f243dd8e3c883b181420e4e2f9d8a38ba7b7c4eb02e53d6e27e84ec9b07360c0b34eb3826e3aca2e2c5c507a924ae19286110d8e1c0a197c32f06460c94498432f92560cbc4cf4ef58a9a3bd279bc69d0e013c860e78ab51f4538ae27d837107f1358e1a180db0e32139c275841f095605ea557c69d14552a8627886811ae12a7e38f8fae946f357c7984a2b8d0e38aa059c0930165254622e8cfc928304dc0b948098d861a0c14d869f127e13246bf8d8510421214404493f8d3e0bdc6b78aa10f110c36186894112a20c2c49f494186120c444a043138a12358a186c30d062527e65158aaf146e1a2454f49f393f2250c18f89f293e30bbc12482bf13e10e4609a83908e0f14243838f5a9e27033c5a24dd38d0233d46e98d7a9dc7251476bc17d12053a3628483350d5212bc27187129d0f07c452c4d0d87ca0b5c6864d5389f2354a73bc0310249100e1c384028f0f0c9473b87871ccd3a06363832100d30a6c0348d1e9cff05747ab4e778d863d5a66ec6c319b9397e1aa835918d5387668b8dd189d60692243c7d90f82121c202405980b207423c7c6c30f1d36e6361829b0f1d35ae72f871899cb205c6d940af814e) (ReplayFast.packedGroup 6 0xb40c644f589ea1822446c4f91f3920f638f8e228a7b0cec4fe407180e230ca1aec53d06b90dbe2a2836e84c3098455a454185960aa2015c5410055207e0f88aba8e8719b43a14075828a01d2318c63100bd20365f9805e84b7398402f421584b633b429082148fbf0c7c7ef46b989721ae23d6c35f1a7d1c7617181208e0b308c7a347019afa0bfa033c42500cd0dfe25f837e8d5f13ec7cf44ef89ea3d7a1edc4ef07b518a625a8d7480db01b46bb407580ea31fa303c31b14b900f601e811c86df00b41b74057869a075402b880c8bf704dc03b8c488bbb0d540bc45c1805e393a2d8c1f71ed106362a28e210319124613184908b2b041430142ad855a16522d3c18511d514ae4738185124111ae15782b3183106b627d8b7882df18a464240d5845205bc0eb835906aa026c06a8211042e146429085c10b8e09bc0d6802f0f3a181c2d34457819a37c206ac1991d86026c67c8211002e03541e1444d89fe0c12151c2a31745026e0cc8009003a026c1e142959d8633f20d0cdf10422058c0bb416f84522d7c1aa8ec30bf62bfc6f8809b01b6035406682330b92085c67c85210a5216c42e0852b060a3b0c67e835902961b5c012850b069e11e417282df056e1ab4230845909fa13b437b8f8702de0e5c257846b0d5e18ec330866503ee07ec22683d703420a5460b8bd3055e324a14ac5dd052a1fec5bb8c0b0ea214fc76041a183420a5422b870517e22e7407681490e011c161118c59055e2ed222bcb3f169a0abc5b642958a7a115c1b741a18e0a06845a08b50834303b4380829502921db45d08bcb16c206841b7470598ba2fd41578bb68e0323144648ad911851abe74d83f9016918262138f828c0f033433286610b56110c05a452b845217ec04d82170b8214a428c83551d8637c406a8cf90b9214ac09b8de309b63c3c1ac8ff9060901f6260807d02ad14ae11485fb1be2033429545fb86aa08a4285817709b61394275816319b617e613782108a5723440c288fc84bf097c40f44d186aa3b0a232c2b519090ff65708ac912c50fee3168d6287e70d0c31680db1c5e358c3828d6a879318b409b834301b6358c0bd84a91bcd0da6366871b0e290d6e02e820880bf017c44a41af8f7e20d41fe41279f26047423d410f8c220c64380405f80be22e2085c509163501863638e1080bf043c03088a50a0222c40ae8127035e22f436184f907e6230426886090c0e183c43d83390a5622b422a84b50d02374c67a810b022a208441588270fba1eb43e887e507920fec232805f1b9a223202fc4b5107a0d6c22d836106260b8c260886d17ba22746d586af06d2017c7d3452b917a22c4295851d0f620954656888d114217e426d87df0ba2378c590831f10cd13460d788bd09f21b0c093815d021e22c4452850109a222b412a88a1084a3e6480d44d1835e22f436184b50f9a22121f9c8bd0a02386c71288331142349c12a86db0d0222b20d7c127021e22c403088a506be0fcc46081af0d8e38444568835097e13f43f28d39110a19ec56c8e31111a0b8c43643f391622294295801d0a4a005c38e8b5b1eb2219c319887b01c6183c05f8b94835f043c45888a511821b1c70888330b2632aa093c10f116201844528857035e049c46086c70d3a384441a83f3148222b480f888487e71f9425d8bdd0d6d06be4528061021e06bc42b815d117a1b0c81a88ad09f63c6445e835f06c614ac28e83f307f202b42fd43f389f222c42228f8d17ba02b407b83f310ea354c2e9882b16f61cfc0a48166835f215c0ae852b1162147445083c7084a13dc0d788c1024e22f42fc85d10fbe0d6459741af8a021b1c80e412796b63c6a087c061114a14040d7885702ba05f40c28867108e043c45083c709ee049c5ad88c10d8e1a7461d8b33115a11542688d251957367c442412789ee0f1c0ae88570a0222f43618127115a11547b68d78824f22f442b817d10ce32ac4608e091109043e0ae835f06c6049c22388bd0d8613e408784fb197632ac1fc88c10b9e37ac69086dc821f22f427c8857115a35e40878f0c99570d7c297851d195532ee1af852f0a3a30ec4608cab8e3e3adc75c8caa98770c84192888d1f4621ea599c62f1482127444e8ebd1bda21ea58dcb5b2065290625e862f89fa0d7c0078021023a11d20fcc1371d7906be03081af114a07e4317886716361202317c2e1026e3af443d888d0c5e1c7c5ad833b1d6e32b44fe88ad1d924042317c88d063a1a7c09b850b16ce22744608f8f0d8e24ac6f684bf106622844568d69024e02b466a8e7f13cd07e61708060835f3c7403081f9026e142c00785250a3a005c17282e1035e3e3c0e984c102aa16ac31741f9803a005c38f81f88f870cec6f1462f8f3a21b20fcc33b1c4603844fe406180c222643178c3b16ce07e2317c89900c21f0c45c88a51162057465d88ad1dfa108422288a1078e13dc3178c3b01023c7c2c081811482219c7d6887a8c5f22c444c88b9114a140429585250c5e230439286c71bfa182c4198b330fb132ee0ae850108aa13cc65d88c10d8e37f40c3883310ae1f6468283c7114132ee65d84c1187532ee0c388571d4222347648884994f0624472431789820c4a030c8b919760c5c27e835f194e12fc69c867b08ea04240308f8d17ba22146d887b10d6222346adc8130ee6332a653cc3b1131))) (q (q (ReplayFast.packedGroup 6 0x6c60be890e834f2d4c7dc41a3853634a20c7c4bb025a0a6c34f831d1b0a13246b740038fe2000a0c6c1fd05d5060e0d282c4823f13ac26c81751d86127474f40fb86763b0c75c8e9e81df153c0c140e789d6047c07387c301dd039e08f86cd010e039c07d8a78830719840bdc54b0a9234e2095cc951926190463141298bd6198208fc129023e1b340be8978825304a427581a505d104a6073811f0d9a13ac35d833b14d22aa40ae812b1c2e06940ba8a0d14a604a418e829b0d3e35ba095c6cd0b4d047e366892481f71b3435d82e114d225e45548ebf14a503be04386cd14f103ae28b84e309b23a7c69c801301fa0dcc72b40e78d9a28ca02bc57b00ad022e4cb829b1339021e3668065869e0c02031c18112ed011e0d2895c808b12fc688404389f205746c18cf4806b0b8c686402d88be2542015cad3165a118c593400180022b747e4800115ba00ac0fb8cee80572c2457e8ab703d6000456e8039045a0e0c67785e3118a06c47498b6f03da2c2c567853516222c14579864b200a15943cf8590805307dc3fb402788b2127c24a83bf07820fbc71a4001804e2b3c0df8000804f00b4584853b000203ec272845b08be128c0148027158205cc57e81e701d200bc287874d0eae1d643c8802b15e6065c0f7804d00463d1c0de88cb073205ac57a8b0304c22c32015c565008d009e0138b110002117422c80630d29009e01380fb043600a40168b090a760ad40d387550f46000401a8b0500560e6c07b8b06806b000407d845b08be00d45798197009a3d1a013c0fb043600a40168b090a760ad40d38043160a009c5798035805a2c242b281dd000200d43ab87910e9a1d6422c8afd008e2b04031838107320ec4022864f160d018e28f88c2804f000401a819703de013404583b1160e018c075802680c7116c22f8001006a065c026802303de03ec22c88c3014e33c428b8001009a139425181d305a6021c170817b119a060446c40458a7607742b28590808703ec10d8029005a2c2429d82b5034e1d543d1800108b2118c3b7802b11ca0e640218459056e062450c404387ae018a016c00101f6086c22c81fb076a2c14016854500860114567819316220ad40d387550f461dbc01583d70732018e0de8ed0808b010c00081fb09ca128c0a88031010e3dec0268af315fa05cc0ec81828087000407d80ad01ee2c1c118800108b20ed45828b0b07b206fc567800108b20ed4582819314422c42013c8c31581000657e8ab7004e03ec10d81e50a1e1d343ab874f0eb21e443b58043160e03bc0008b0d0c8e04ac1498af304660914581881f161214ec1d08af480032adc0218b07004e079428787570f221d543e387331562114c02280011611011655b8043160e03bc01381e50a1e1d5439984590ada018c5208197001a2bcc022806507320e746138b0480c72adc0218b0701de009c0f2850f0e9e1dac3aa87330f4603ec10d845908be127c24a8b0b06ba193458282970a9600ec33e834f07023cd40a380ad023e068a021cab7004e0794287874f0ed61d54399874d0eb206341cc83831612063c2028ac10086039c03181b908662bca0dcc14701f6086c11f81b905220af46794405956e06341c18b09031e19641cc840d01e611420c7cab7031a0e0c5848399004e0794287874d0eb22c340958af303e215cc20285130c822c2a0c6cab703ca009c28787550e662324560874d0eb203cc0c78b09031a143428986591da5144e5848ab7004e0794287874d0eb22c340958af3162607c432f89b08a1b18ec7698b0d025619045798b13161607c432d418d81f6086c0c6418f83ca009c28787550e66232456087570f221d343ac853b15ea2c3444e8af3008a15940c7806504fe16420c6c3d707de0634582443583e21242219c65903e216b2202c5470cba16a2095c2410acd000607781e5004e14ec32783a111921644286843300ca000421a855f0ac6158425d83c70256124c3df84048a1f03ec10d8cc10a8614ec588819316110e0e22c89f2837f116422f8e7683472adc56784a3092a055c0a4898a8327117422c87fa81f7116407d8b1116261bac34940fb95fa03ec1118b0b0346064c1ac8b1283470ad44628ace8327064c36b8302832711641c18b05118a2b3c2318a2d0dda2c4a07dcafd037e260407d845905620ad45808acf0e3a3e5207dcafd037e26042a181a30e9a1d644628193161207ec0f88ab715e6011428782bd01f606e411e8b028a1f128c24a81571829064e2a18afd037e068c3ab87910e5a1d4c3ff8b130326279c3768b0b08b2192c2ed85df0a1e144c1eb85910d160e641b38e3f160906fe589835913b6079c0ec81e516122bcc55b81f305a60d4458141938dae2c4c1ac830281f71d644c08ab108a6116415e82e3059606fc47f89c9139a2c042b58569096e064c07d87da9483117422d854718d927f6017849f092a023404380f7077127ce1cc839f07422c147ee8b069193010c07380648cfb116401d8c270cfa0e6458380ef0001231601b8cae918700bc22d845f01223f9a06ec4951ef1005e00b801d01b922c62598d66914b141c24f841109d90d2e1a287cb06951fee2a486948e531ca43fd428f8d4a340a13dc8a504f60a3c50448a591ae09f447348a1914224440c288e09143061c4c5489d812203cc20680532061182618689f2831b) (ReplayFast.packedGroup 6 0x50447c814106ba005c1c1829101ce011c27c818f1242248c3418d81104e1f9471882df11f9063e0a0835d0706039c023890915aa248a0a0c0e7008e0a441ae814102fa047c00b818d85be07b20a0c11f06ba011c07386bb02fa25544a2818f12ed047e148833b07061b4c3668dd109d613640ba8ec3023e12740a08e550d223d742a48d1103aa047440b818c86bb100c1c184eb06b9100e1c183c1878225320e8c93d03a2252215cc31d128907b64bb8975125e04a634180fb8b160ed2070c9bd13a5005e1c182910da61b3427584d90e3e005c19d81291ba203ec75c817502ee12b40a087170c3e017c0f680e105263444612412985220e0c54f8129184906f60cb819904d104a6148871f002e34dc24d84eb07e6017c1c186cd09b23a140de40fb8da60a4400b8dd10e3e0e0c36684d90a3e1a4407d8c24802f005c148871f0706011c07386cd09b20c142018433081a10d40be8955021a057436a86bb053604b44bb88630d061a7c15c8d6f0ee60c1c18e8813128a3b9c3108581025110d647c82c515aa2422219c021001e0d7c093440d8706005c60a4403802e0e0c61243a186aa2ef210cc29b0741074618f832313d5005e148871f0706039c36986cd09b21aa419a80170a3e36347fd849d1d0a1a440e8845b10c50746425817d10b9021e5e38baf05de2efa00bc29109ce2a7c00b80870d9a0e0c09f8145060a3d1c05fc0bf0819021e148871f1472186454f83350d520e0c369808719fe0b7416f81d1000e3862043c6d305221c7c51c84e7153e005c69982190706011c04383231dad02fe0be8402810f1b3436982910e3e28e430f84e7153e005c6998219086a114c2198605070605f404380bf0cde111c201c17f118d02fe073817d0a0a0e0c023815d09f21aec48b89031226245405f84231d9e0f1c201848b0f79021e26c8f770a6a0a4438f8a390c320cd41c180e709d611ec3d685590a96021c261c6830305021e148871f0c76021c3668bc7193e301c0898305043631a478181e701ca1802219c2910e3e28e430c861f09ce2a7c00b86d31a66086421a845308660e0c261445385221c7c51c8619153e0cd4354838301ce1b4c36684d90a12114c090869308b705f448c8689022e2f5a229c38f097a344467f900305b910d61c183c088670cd435484e30a123a347de839705ba004c66f43c182fa241210cc94d05221c7c51c861f0c322a7c1c180e7008e1b341e08683081a0b7c18285eb043223bc1da85810b1e3f0c47a421985220b7c19a86a90706039c36986d50d9a1364284810d128a24bc219843505ba337c67f80130032002c688821901c612f44b4808d166d10d6497894519da07444dc8011071e086459b896888671a0c09089730d262ee41618779047a090c0f38ba516fe10d45e7440d91f210160c288ce87830e0c2758182825304a46c743b1822e3a8a1d0c31d036a35b21c1c4d905220e8444284eb0f86253444083830e3e039c02386d30daa1b3435d8a3107620ce454f86211cde284c6c7849b0d3203bc74b83050bd619847458f4f143a264435a87df10210ec61d08291146213ac3e1894d0706011c27389ef05c2284c0bf88db076240243a3877f1f723dfa1d8c0bb017e3d9451343a18522136427587c3008e039c36986cd0762042408b804505c20e821d8c3830522011c07383b109d61f0c4bb83c107b30b844aa43c18d0613ac3e1886310ce1aec7648973199612fc3b887851aae0c740de894487630e0c14884eb0f86011c36684e70d760f0415e8ebf063e05fc6ab878d0e96402405d83b1097e120445a88e91eca06f454880bf14150ec602380e707820af435d8ebf052213ac3e186cd07421a241d843c185220b84148838301ce011c528868307b210cc2028a4d0576136436684eb0f8612043698045081a0f02219c15d09f21dda206c1d7097e22242718509033a06f41f281510f390f6652888890d9a13ac3e18481080a0f64526440582ba13e40df43d98da61b3427184d90a1212fc022817b1a8e05342b843b5904633d21cec15d05360c7c17b8fc50f110e0e073804705220e0c1ce84d909d61f0c36986cd0d760b841da80450212057427c83d90b7629444bb831f05ee3a643c643d989f21a0c6c088270eea1f94718890d15aa0f061728996876b0e8434481171ba60ec60ae85bb14a225dc18f817f060a0bdc47481cb0f122a0469284f087432a647c48972873b13ac3e182e106e50e0e14883590706011c14884eb0f861b34170894d14260c7c518830502fe236c0e58479131e16b4650439b8212059a1c1c35505210dce5518a4f15aa25d21aec1a518290a4e0048e0285231b341804261841229dc02e8962848b04dc09c8ddc83730a6c5214047810e295c02381b914c908fe0be895c8373039c50b81b902fa22544ae889103ba07b619d86cd1dd23b0c0038f47060907760c288de8373299c48784f909d61f0c4ae815b0372298c0e9c117037f3c346cf41b989d61f0c4ae815b112a224425f82e1147a04c40bf88df037a27ec19481bf02da1d1c3bf8fb9037106fe27380bb017e3d9453041bd8e3e1b5426c83390c4203bc6c7401786c2017c40680170c3e107a023c08714ae285c07384f90d76011c53386830db6209c3f28e3103730b944ce404789f213ac35d8a670d061b6c41387e50362243c66480471479)) (q (ReplayFast.packedGroup 6 0x38e41e1411f86b2285c144894d1eb228d419383c11a120bf408f84ff09fa28a42b38399064505b624584c2823f0a24684811f110a22044a683c1142e05740e882e10102280c26080ab088a284c07c8a2906ae04c418f80bb012213cc0b680230e8a04d439c839b02ad07462ac8a1d142e0a244a68a3515b628c208fc289142e0bf410983c11446047c51481d113de3d6451a8399129a0c9c191ca231452175450e842f0f9e19ec1b287af06ce28d436380d102ba0c8c71f835519350e6621f8da486cb10bc1b383de864728d42818a2908aa288c27b8d2b0fba0f146fd8a1d06f610bc1b383df0f661ea46928e7d021212cc0b7848d0dfe19141d141d18baa13dc50b815d05120bf4119820104ea08943b187670f0a1cfc3db87d11de607441b286f71ee60c8c17c84cd07c6118c61e4323860e052c19143658d761b341918e7e83a313dc14483c1142e0bf433d86f11162287417082f503a208441aa8c4a823f0a2451185d50782141c50b815d05fa116425f811f13de080413a82250ece1cfc77981091a7a11d43728cc31be5047e25f85d509ee285c0ae80d1023e34f4813810906ca3bcc39e87b507c60f7c1e2842f1bf6287208fc2fd08b2141c372811f097e11d41cc808119c90e6667d85548427288c1448567078228a425f8459144e017c31d8a1702ba0bf427b85d5084a0f1c1cc83e10f721d047798109143a02047168ffd1a7a37840ab86e50de20d54253814b042627bc6618f0b0045084e11982130dc10e6621783990baa13dc1e383e10f721d047798109078228a425f80eb1c4e11d22b3c4f308aa285c0ae8a270a02288c21285d5078e0f843d787dd0d8e158e1aa814b14691586332866108923d0a2acc35502950c8e1918325129d0a261aa85590512373c7d18c148ab3285c17e8559034227bc10083251872157e1388f7e8ab32d6c51a4557805e17043ae428986aa0a222a7c15d0801143e04f817285132214440828888031b1c10083250802399a144c13702ea056426d81791d862d6c50b850f051228d451889ef142638e47388d1f145220cc41a84f30e721f940b3810905ca01f44c88e371439143e09b8a1716b6346417e8233042208041ac82e1189a3a942878a148a8f0af42828321065a24d2282c50513b1151627e8b6f202e409a29dc4fd08f514d610e821f182d144e28789ed064227aa287c32506562842261c4c317dd1436206821f1741141649d89d5053630aa278c22317a513762b885aa8993006400580b0898731941108c38897b002461644b784020c94499448b8916301410e8c4a8917087c5f344538aae2072109cb5f0426084476c809f08a5057e363815f064e3d845c5883303fe3ffa236c2a9054e14a400c821688b7134c26e86f688a71164276443384422eda206cbad174e088c5cc43f39f4a12440bc43a180323c121aec35d125d0e760ae878e865f0cbc49443838706260c4c2832113190e0e1c18325063a26621c1c9950656267a1aec17f11a10ca61868137067605e43e1816102b2136c4cb899d13662644436886b09f204dc3418ec91b7226bc18e8f0f1c722622186c92f0dae05a4161c9b31322265c4da8f75125d0a463918e0a8417174480c41ed8796370a0d2c0691bc5022e0458990831b0c34304818d063a0ca44ac418d9476254a0c1c1871245047e6618d1481d713f47d040e784ee0d4a043c5170415011e27580e7008e0a4400b811f06ba021c1f981a501d605f40c6818281d7039c0238383002e047c1ae808709d60fcc0d2862d052210d416f80eb16860e820d2c11f010e13ac1f983830589021e1ae8383008e039c1618087086a0b140c1c4f9097605f47668954810f0b0c1ae8291002e0e0c02380e70da61b3427586bb09b20b7c043839d081a060c34181ed0349103626c86cd0da60e0c14882df010e0b0c1ae8017008e039c2758d11097a060c1d0c68303da244c4908589076906963e681a4873b12c4688819d8cd63a2425b892281d724544908ff111f9021e1c181210da633fc084839d0d52017c1ae80870522047c19c801701ce13ac075849d097a11b423782dd0b5a07246a3855b033a130c1ae80e7008e13e415d8775104e339a075c0e7008e0a441c1811f06721b4c67f84d902421b3436a808700be1aa41d0850901d619ec0848042880725d40be892087430484299869103923a7c07e82dc873b017c0438291023e0ce436986d5073a18ac1ac8d8e873b173c16180e7008e057427c839d0212059c1ae838301ce13e427586bb0e8220b426186de873b0a4416f85cf09b23ddc1ae838301ce13e427586bb03061a0c36f882b0fa20d7414880170706011c07384eb03061a0c6cf81a503db05f40f642c3823e13ac148833902ee017c0438ec31c7205d424e8dd1070613647198c2483ab139c26c8c36834b13e448d891d1b02209c3f28e31056e23ea0c7c6d30daa18ac6c7408791020e0c42980e7008e0a441c18d8d023e0ce40cc851f03361b4c366810d0d22021c34188b482830a6c18e83a0823f0e0c08f812106ba0a4402380e70282063c0be81a5120e2b5448e41a5822e06946e9890a834b045c34486bb0739063e0be83350d9a240c48c83230d260b0a0a0c38309d605040c781a511f1063e1ae8141023e039c275818f034a25ca0c7c6bb022312dc08841418706309408fc383023e) (ReplayFast.packedGroup 6 0x640058d9b016d0cbe00682ea80f71bcc3728f170e4204846a284711dda111c1fc8251079a01ea124cb6f0e4233bc40e84530a9a39046a2824885b3001c00880b685af01e40fe42498a760ada109c363042508f611985fd047a30fc614824918d508f611e8c31046e307a11ec235047a31320f9c57303e63fac07c40e181c23a3a152c1f70355002600680091849095e7c0895512ba0c844bd409f823e272a004c2fd03fe00340048457182a027c484890f11f21df4491409f801a30541aa814b047d00261aa82fd16be13f4147800d0e42095c37886e50d1a1a3c09f809f05d61124330800903e217e212bc72109fa0bf46a78256847f08fc0be89551ce625ea147c721088e17b45f4866484af025410b4253839a1e7209fca3f0cc9027e0cc813f1dd50026004809f052603746d942518cca15b4334421386c20f1402f41499a8a30d209fc62300be251a00dc01b163103d61098f67128a0c944bd400d86aa0032062c019001602da061c50d1735025e07c879d0892137203dc1211b1a0f7a01ec4591eb500363908097001a1994079872105be0bf404b800d0cc206ac1f18d7d168a09b416c400d812e1c8417e82df07c635f437a86f10dce17b42a9800d168a09b4747811f007a030c197819f157e3c0455e807a8187047c061807b1d52067c57440c380022b9c10e8b1480f71c8417e80c2807b1c8408f826d05fa00f44d6807b0187330c05b800b005e059407c84411b3101ee0008b2304a62b1a01ec32f033e09c45fb82571709003617e85ed1bea1c8404b800d007a15cc0798666807b0034005872105fa0b7c37886f5012e0f8c13483ad093a050c74f803d1d1e0b1408f819f051d0036007800d0bce1c8437386f1012e0b7c6e086a50cf20b3406180f500f616ac33340c3812e1c8417e82df07c609a42a9803d018626fc809825103b62f8411e8bfa8187047c0cf8b5517c2077c5fd403d85fa0b7c6be8981023e26244c0803d1339025e17e813f0bda35141db82df0292031430e80970186188c02f813f0bda171437386f10dea032408f8c35054a067c75482d707a6370442d817d10910f4e29886a507a6008a16bc00d001637040b2845d143d0a9614782c4827f1c8404b813f01e619a2147c779051325cc0a2c17d123104fe06283b70e42052408f809705fa0b7c1f181ab058a04fc37984fd17c61a1c0e3819f135d04fe16282df05fa06ac32c862300be030c30e8617023e1c8409f84e70dca1b3c5f18687028a351405b800b19fa2ffc0c9c2b105662e8a0a2c3f9178a0dc44548e8a827f03c432c862300be030c30e861709221bdc0c985490b5605140558289003e04fc1478947054a0b72144cd65023a14c42be8694828b171405b800b0076059406e809d094a0eea062c3b70292025c39082df05fa35f40a28441018a0a2416b81ab0cd10a2630d85070dea1bc437385ed0bce398c20c8165013a1284016828909463fea20cc01f102a1a941e9c2a50cf105166be872105be05241db83d3012e124417e86390a2e15b43fe8e4105ae1bd43738145075a004c00c80e2828b128c2538145013a026407143d385fa14642f087fd05ad0ede39082df012e12446be850b1d8634c469781431f463c4c272805f075a18e429682ad1a9e3b6462482dd09360f4a0a4c72105be025c24882fd1afa26047478ec31a6234bc0a18fa31e2621d42758f3b0292353c31c83ad8a461aac7a941499f46050c6978ec30c060b7424d86ab0c7214642968ed918923e1c40b85ab0f39025e17e82df1afa2d140a48cef012e0b6674782d78e420b5c08f40978dea1bc437385ed0bce195c32a80f91a8a00bc61a8cf1016e00440498097011a27f406e84ed094a0ee216bc3e302da0b5c19741498e420b7c1f182670c4618740cb82cd05b2017c1448148864730fc1118c5285af067c0e3cbeb0a6a2fea0a4c2fd168a3a3c39082fd05be0f8c1338cef05b20b340e382d70466047c191816d17fe052417780f90cd20004017808d076e0eb42578ea9033e2b7a144c6f10dce0a220a4c44701e603dc6a28b451dc609b41338657059a2ffc0b682ef081a0abc5a38b83029205ac47c43e399d628fc1158560807b08041f183251ece249c4db897b021a067c1388ec3138200f45d343e3987209c443588fd10da04340be8bab125e00dc62443d389fa38ca1e2c44108310c8e44a890f112205f44ae8fa3019a408c3b041b183622572144c6791b81047e1ac8a170ac61b1c08f8323078a0c9c518869d051227bc7778e7f0f1635a43b288330e0624ac3028a27088219942e7855f04490a262b183c5023e0c8c1ac828914621a7450b83270782057436382fd08f20d541708a1302620f4c1f181ab02da07fc17c87890f1a35a43bf874b10660b248048703036602ec7b843d3878a047c191828907820b84509813108f226441aa856306b228c434e8a17064e140c17e86f10dce17b42f0848b1446369450e837f0972163c514837b06ce119c64c8a270caa33ac1e9448b94460f042248441143a0dfc51384b908ce28a21f1ce4114463f0c3348661143a11043028a271c0a1c0a1efc6d11b0d0f16144894c86470a24684411f945e285c2b182fd023e08cc1aa8322823f047c4f743a38026001c0924365812a33e20dfc11709e606fa191c325096e09d43068eeb18cd084e7b3895c83a3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a645268a2915b22a7454d8fb3076a162c15b8328851f094c526828f05522a72147c21b0d8e2b6414742a98ab20a5e10d830484a70b840a4424981b605e20a4c24904a60522147cd1f013e20cc54d8d271aa5052652689e112322a640a48a9d039a1b1c1908d1f158a027c72f88330c962a6c69384f90db9052645688a902fa25cc5ad8a9b0d86354c4108785027e0614503814911c9094e12489e11232057454c8253153a0a2434e814308022b5a129c2491afa0c12124c919024228a40868249149a073414d817d12e60cec76182a706b22f02124c249153a1aa419a804704a30d64389424985fa28a454d8e09153108f656a8a2883f30b8452681f395b228a20f2cd3512e5075615b89ae839b246454e8e731499064e472818512310646056870082db3b0c71c8178811f0a6c6ab8ccd05e60b0426686cb091e023c1ff4149866e403204bc4471e7a017c8128c49019a025a0a0c6a9066a1c7c0238712827f0c7473f413d888e36d207ac2211901038e0528dac811b386404640e18666312205ccfbd0af61ab2012c061078e3caa00fc7a506dd006e06782130882007c00d8025012f00bc07c4083842601e407c401f8c3e01ea00dc0cf088203e400f80cf003612ac0a18137078a13a44c981768037033c0b984db09d20bfc6a080ad110222fc44f889b112e22d434e81870756214c00d88a8803f033c109844101f200bc012807b0c3e007a03dc0cf0882106c3fa84e91ea900960678023027a3c8c76d401f819e007c09b85dc803f110406780f9005e04743118f13054e220400f884f10b22b64426401f803e27ec43e8e7310ed007e448810d0282222200dc4bf02a2339200ac66d0d59003600482e5001a1c842238e410bda094400a400b801a1c84004800b088e39042f682510bda1c8417280148017002c17e872100120d5417282e1029a05440a581a90202006c4c0801f03f201ec0bc80c704a5007e4e5801f16ea397c0f28c0880371c84004800b05c2040417e82e503520d540a5815102a6053400d80c505b200dc68a88c51dee37d404a84fd17fe05b4045802514b205ec4fb8096804b198457b80f48037002c17e800d0e4200242f080b90dce0dfc00cc4bd1a29002e00482e1004a17b400685e105fa02e400487210dce1bd41d682e50aa6006c0628ceb05b2002c00c898101c2038c1aa814b010607e409b8b1d039a35cc3ce401985fa0b64062801b05ca154c37386f5023e04fc04582e50aa600640a4821d17660ad463041498aa6064209fc19f027e05246618d7303262d2c5f681eb03be2ff452c8bda83270ecc0c982b3173607ac0ef8b9f14b22e5a0c9cbf903d6077c6088a5917bd06465d1846b180105265658ae305662bb209fcae5159a0acc57740e385fa17b42f080b90e421b9c1bf837b138e27244e28ca91399009639080e30cc228fc01240e5811624da012c0e50e42038c3308025088e002417282fd06aa052c67780f301ee0b6457b879d01ea05b44c040f584ce0f7a072c2e10011038e00482e10012003407182e51e8633aa071c72100120bf417281ab001a0384071811f004a1964220805f088e2ffc00d80c501e603dc6d18c5106aa05b4136836b0bfa106479f80c305662f8c37286f30a92330c2d580231d2a12fc71940e3a01e002a070c2fd05ca06ac1aa814b00f6272c04182a90a3633a2041c01f1f6901ee0fc81a1137a08f44dd402580120b9417e800d0e4219a43328251027e06ac2d58f430a36147428f854906aa0b840a581f3055200944c0901300f6007c4e5407b969e07e431c401f8a8e274a00ac4ff0b562f142a48ede801b007c3908449001a17b43328e410b2e00240558b67002a2d6c0fc863906aa14b46244015803e002400680ad0e4211242ce881d051e17b433282e1098202044bf8da90122020c00a80e31eb2099403d88708107007c004800d015a1c84224859d103a0a3c2f6866505c239042d181f3098202044bf8da90122280c1ab80e31eb2099403d89811396141480989d1127101ee08f8bff02da3e0447b895c803f002400680ad0e4211242ce881d051e17b4720859705c21304040897f015613fc6d4809116ce141c06781ed07960e2c1b8807b029a04944b888c5003e19ca03dc0cf09fe055c628813502ca38ec60686e510e2009608f8bff03262f8a006c009039636fa004c2fd00120034390834f0c76039436b824900f6027c07a80e11d1e075c0a48c471802318c14b876d0ed61d443f581d503221f9c6608cd9191a2dc40128c93010639420eac53f0a86324c64b85ed0bc202e20a4c4d1054d03d64eb829b13a501ee197807b01ea17b437a8149056d03d6390800d00f6002c197811f049200245f18bff05620acc06182b71a8a00dc2238d9b023a09440ea83b680f73c5c197811f0492002400687210de2403c03d8bff056e0d54347868d029605b41f184471c8202ac33281fb03e203e407a8457019a3e0443140f59892251c07a43e380120924378811f001a403c5ff807b06aa05b40a5832f056e1a3434784590de61b9478b87211bee006c062855508ea125c66183e301e619a433281f1128e115e0e38419855e10344f8821d17b10f8e811816509da3ce407a43df8f3a0e0a1dbcf17003e03143688d9a8017002c15443ad80be084c28380cf1cc500665f28c45056a2ea2005c2a70d9e) (q (ReplayFast.packedGroup 6 0x282c18588b5117217ec171834113662aac36380e71a3a0eaa243c0630306064c54c84bf116a22e40db834f026e17ec03b8b1d068e019438d845705fe040408c81510bde40040118b630cc2031c254881f1e7d04f653388e903262a640c181b7027a018a1fdc57313ed04f60ae84bf116a22e409b8fa31b6a04f45b28fad14a21124544807709b62aac6d984f70212059c51883fb0e6d083e28386ab041d120e299868f06ee0db21e7c3cf0afa0dc4221811900e510061e38400849b1aa45b186190c261b34125cff71b0d06de5518483141609f40c188b51172064c033818911d2018c2fd8307036e2aac7e08a66836f2a8c2418a0b04fa060c45a88b90326019c0c488e900c604dc58e85fb060e01dc25f834f06820d4c3c9877b0f0a092c22b85bb036d092e5288a67060e12fc45a88b916d2115c2dd811902020bcc1608023049a092c0638b908907060c031818911d23e8c7d6846994ce29445558ad91461119e1a18f2888bb116425f83131d421aa409d8509027e0d042bb8ffb008e345c39384fd08ba0ab431984150726335c4038603023634f222ec13b006b00d416e4457826e331a21cc6cd09fa03ac7ea8d3c831f063c3ea441b917e0d1c46085fa87bf0f7c792439d89f20e7220cc5cd1c52135c59c8d3c8803108c6fc41ad823606b21ffc60f1fa10fee3c28db687cf061c1f1cad912090aae1558a6887bf046408d8e38879718447028e14878b298471e8a5a876f29ac507820113d10ece0cb819904cd0cbe2808e448327018c0c488e91462064c533830f0d8e057408b84f315b229447d18a0b065e2a8c1d5862710650cbe0c98a67061e0cba1d6c4ff08710eae70a86ff1522181403d419383262aaa18dc3190636251218ac319062a27d21ccca55136e06d4507437f86320c3c4fd437b86a63474087436f91b6237456c88de86d7062446b432f84fa3f02194c4ff19a10b660c3892080b312bc2bd80588567062447642ab95b228ca147c33d19c507566ed84688327018c0c488e903063eb4518811700ca1b5c02384f3069e22dc4598a0b14ce0a3c551871b200e202c3128a5103262a44544827304ee0f1c0ea89e5136619fc2f782a915020e1c21183db0f4e1fa476242a98b463f0a147c1831f5a282c533830b146204dc1a7827d03260d040bc80bb019e2a4417f80ad1512257c3e2879b05c6039c4d9419394ce0c2c08b8a5106a61e4c3ca87850e72064a144c34305123b0c02f81d085130d0c1fd80db095a05e213ac6ed0e4d081e24d849d040d04fe35483410e2e04fc38c425f96c617946af42538c6e097c287413587ce0fc42764013802604d472b423d86820ff2112ca27143a3b1451142079f5e1c4a0fcc5011c8a24520f9c62d00be18aa0eac29b19963a8c3b88485090640520dbc10118c506761a788a0829317dc6cb412f819e2092033c067152d03461e3842509ee1834281815d16ae1b1c0a44067953203440338ca68227064c16082f30d921b2c09781331c26044c0db82070d09019e0688067033a281c0348a4d04fa06044b983110d3e298c1a987930f2a1e5c3c287390fca355453e8d4b021228a40c9c15d0622355c263816680cf03446538193033a0344034813b12e6281c13e8a630616075454382e3135e0d4c2c587931a562d5c54e83411f4a05e430280bb019e019c54741e5868205e20eaca63061609f409d83530f261da46958b57153a0d047d280ad02f218144f080bb10d10736063805a833b03440348193194e067452689731f5a2a740f98a62833b3e8c4b941938302034209fc6cd0e4d03460048a72804b1b1c281802480d300245398187123100365a98e368013298c004800d00d203440fc8a9c81a304dc3e1871f05c205846a486a305561c7c41e82e10676293450381a3145101a6006806900160792034ca6300120b844b98a9b149a08f454c400d952e298c00481f900d200345ad8a9c80d3002417082a900110036531800903f2298c0f28a9712e62a740c980d100d200345438a0702960c1c6be8a4d02621d24547819d027e0bf44f0413f8baa080413a82250ec61d9c3c287b71c8e04fa0cec009001a2a1c0ce81cb0731064e5318a9700120b840068a871536073452686c31d5a20843c28d57145103460688f59153903460f28a9b001200340c980d100d22a1c5318a970d862a7419c862d04da07fc75688210f0a0be417081cd92e60c7c526419d885e29f20c9ca8f15362a1c531819309ee2a5c1e385d11d5a20ac3db83e08327109454b4149906620dc3ec87c11f2d051628183c70c2238544198487106d01a60ad815d12b5005e0238d508013005c5318a9b00d22a5c004819280d300345438a99123228a42ac8a9d039a0a247638f1302922a3c3e0883700c1005e48c8a631532005c0a2871f00d22a720a2ca9912320034543819d152e3ab441088270f761f940c288e5028a25cc0a48a4d1fd2383423c89ae802f1b5c54c8017123105267d18f13168a281c54780bb12bd025e27c86831b9100360068a62802f048451486931f6604345eb400d801a2a740fc801680d338245144017923205740068a9d02922a5c54c82890d3a3b1c05689e10802281c0348096801b052454b800d0e3e0a5c4f080ad11ca005c34b8a0715321a4c7d98c8504f20752006c00d16b607920a4c14904a60a3c4f082fd0553) (ReplayFast.packedGroup 6 0x1402d8a6b118222fc4f48137031223b45b280cd09b6058426684211e8e02b454684f714aa0c240318e7b02ba0d3c51a84c3153a12fc66382e70212075c0388f2d02ce0e141c98a850e6e1cec54a86b90ef61e143dd8585011d016e09c805a831701dc6c941398436344a099c0b509f63b72089c8db0266237202dc00500b60b8c02d8189026e0d3c08983410d520fcc0bc8ec305ba0a6467e813908ba19d403380cf040a236a09cc34f200e0c02089c05b0312018c4f48a0f091623b44db827702262a9c073858b1fe61e644028a350cf604dc58e88c1117e142c03188190d062a745568459097e01dc2fd84fd05aa34f425781190256008c542839307fe2a52089c18911da29ac0ae848b00c628d408981bf1539044e51a88bf11822d3c54a8137163a26dc507850b08b212fc03b85fb05aa12bc1c2812b150a163c13b80e71f9a1e5c341811309fa2ab2095cd4b02323402089c4bf0b1e1ae421180ad1519016e0c482d9026e067458e820300c6142c1a78d0b00fe016c4fa887b137e21e44f784891d920a6c5068a07097e01dc17b8de10bf625fc5048023018e133405681390d4e1a8c2e1870f0bea04aa032cc950c82324a02dc19d0406342c0ae8063069e0c2c032811313a6284c02d8a4f04fa0d4c3ca87390b26367c52684bf08ae0424056816709ee292202dc9d31112222c44386d700fe018c259871b0bde02b452582a914920f1c523805b08460e1c52684c3022e396476283db0d361fa2089c20306160674685815d00c61a7c089818b139628bc13e83530f2a1e5c39c87e51aaa28746de8d4a83170c2c03f8063069e3b2414d8067097e25fc0c5819710de21cc7d58225846a0d4a0cbc137097e089403f819683170c2c0c588af107e08d47e542258a160d841b1805f1e96033c20f870f02f1065e6f0813700ee12fc58e850b0bf6008c06380f9015a04e42e1870f18c62e4c1238c94827311641c78f45095d044e101819d1a16019436b807f09661c6c08988811396289c2f780ad0552288c50e84f7078e108c02d8a2906ce04e424d8b630c0a38f41ee87bc827328a45138a1d070e288c21183c710fe220c031869f02ba0d3c22b827b02120a8411281390f4d016e38d880d00b5044e1a782ff0536018c764871b0966203434f807f02ba17bc05682a9032e2a3c45588a714fa2a1c13d849b16c6181471e87bd0f7e1ce46b487e50efe044a13dc4d100c60d3c22b897f02120df45b88c8d073e37bc39d8166846b1e4c3ca87970ef61e1439c87e50225065e14d871b097e0bdc4bf81970332318c6178235188d06761018189069e237446d88d305ce018c76488e50266210c42388d707660bdc13d83530f261e543cb877b0f0a1ce43f2819c85ef1c6c2f785b71fb6042433d8dd7199619843b983aa840706244fd89d70036237a09cc7e907b5006e09b8b1d147a0c44031869f142e224444a834f0986298c25f807708ae0b9c0848119004604e40638159015a297c27b81670e6e1ce43dd879506a609f4532801b0e62080a16cc063069e295453588ed08362a747648a34853f17ec526420589e6018c25a83b080b704dc58e85fb00ee3f6c6f08e4b1bae008c2548661018e207c02d420394be298452d84010789067646f8841108a044a099c8df091223aa08ac4f91b01020e3cb87e50f2a349c3c9877b0d0635fc7f486d90d621b0435f84b91b4214dc2b287e0800b0d3c1fe819d09ae3e8c48783e702ba020c18786c700c637f44198d6905f2081410182f710761e6c41a87e51a4e1ce44288855033a135c066869d0a06242479383531d020a7c15082d90502087c47e888d0e62244c25c8e5d0d6e14e42c285150ffe1a2c22a84f302ce045400281330712124a26bc06301061a741f383039206153c4874083833a33cc7d183e706060a1c31d8cf301060d3c4938903121e0d0409f830b04023bac61c43b18d0e0ec2181c08319e60d3c4938921200e0c0a1f3cd950107018c0ce80831f7623e2041c19d09ae020c031869d07ce3e8c18c89028107018c26b890f061e37f441d879b069e22841fe83e71f46240c07388fd0286057436388331ad20be441b87c105b20d4c11d82390106033c48b80ad122a13dc0a24083963a214c0b981610106006c0568421122e3b3c48a43e7921e135c1f3890889af0d3c49388a107fa214c26b80a90511135e48789030616135c13e885110ae2154429834f07fa2284493890506a61e4c3ca87970ef61e1439c87e502261414484411380c60c2c14d8ccd0226355a26bc34f15c2135c493892111f2401c67944d7869e22841fe885310ae249c26b8505868202a462444d789ae018a26ec4011c79135e492890f1212122448244d189e613dc54344cd9b1203e20eac4b50d020752263c7ab1b99130e279811714550c6613e8e690632371a25bc5171d29123619b848c8967002c2d044ab81e217020d6c4bf0359129e30c86130c3e017c29944a18a1225b21c8c4a70721123e0eb9012891b3e8c3b0448b86fe40aa0e7c197039d122618488088803091c200448799863f5a1e7c4a90d4a18521d9c309062223521d5c5810ca50cbe244832e84b302ec12c41b7819a0ecc4e141939e1e05b2031c18900c5060e09d833d02d904f62f68443079e38aa031c183036e064c54c88e9027a121c1d58062849b1c6c12643ab94ce))) (q (ReplayFast.packedGroup 6 0x7545288ad914cd06265358a3514aa3b2455541879122222445f8ad91101060619e81371a5e3c3c0c1413989f2346a031c063021e0b840028a7913fe286c53d8a57064a016c53b410f924e243c492890512060c9402d892280c7018c0378083021e294c50989f5147a0c9402d8a50821f020c15580e71462285c35089ef1cce20cc2898d6919ba20d43f2812b021e236a095c1cb05ca287471b808a821f27bc172899104f2397a073c4f915b227ec1958de91066349c68d868314cd020e5568a6b146a2954507829b063a0e743418aaa80df249c48483e3121d018e0028a7913fe286c5218a7b09f20cac6f488331a4e346c3418a7680b71a0c27c8d70800b061c002403f80f2070c7a3401b8d1e3f52002c18100b600fc00d8005129a257456c82e312a9016e6858063003624bc02d8863007e1a74002894d098625cc041895d1bfa0c3c41a883b0fca1e6c6e2835312d20a2c140808100de25d449c8de108921c12041c01b1e29016e041800505c6006c4a2803f0636018c02d892e810700fc00d8955129a019656c895c80b725744178dfc80b306cc395403f8302001401f805b0312006c031897b119e1b3402c8fc705c625d4497858b00ca25cc40c894c80cb0b8c49786cd1f8e25d47d8862d12de1814433886308b212fc27e84390626046408d806512d201b67a48d0080cb10a47c288030ca1016600282e30036251449780630d52142443180050276253403289750b1620644b98459097e13f4189805912ba0c2c7f980e70cf61e5c8138d3d16e60544036896b14061fca036c4590b1601b44b48d2d07520e9c4b784250b5d01b62178f8480cb09dc03186cd0036219c4318005069e1c6c12684b312ba06443e5897312de05741858e7512d613443028455022e367c28083c71d8a1f243ee89690ed20bc412c8da8807f060402d801b12f6062446780830d9a14244aa886710c60014031894d1a1601fc4ae829b1d9225cc22c84bf09fa043c4ba897f1bc2330c0b284ed02560a1c49c803f0d1e1a340f986eb04be019201fc07f1bc213f425f90271a7a00fc0a680231aca02b4796806d00e2101c225412b86120a6c34f834f18c60d4c62b870d0f261e5c13a8c5f0ef61f9462e863d199e121435b410f89fa25744a686cd10ce218c798871b1fea3bb435386a31df6375481489691d6219ec25c8e330b0236cc72d81091ab5020e00d894500c6255434f834f129a020c13e8975021e130c4b9410f90ce218c1a2859a8107006c4a68955128a0c444328861044a257203dcc63055e2fea02dc18900f606040318047069e020c19f801b00b62552041c1810106006c0028945021e09dc171892e821f006c4a28979129a2574031811506163642041c50900360014031818110c6219c4a688cf12f225144aa84f90d3e130c4b9808304fa09cc13b8975127224bc03f8de1015a25ac087896f025625a477d8fbf1e8d04ae25c8d5910221eec26e410f88823fb426640838d3e0c44341886310ca21841a984c70f261e5424284b90ef6349c4b482c9140606d44b58f51010501ee00d8aea80b725e44ae84891299006e02d8005003601ec031869d1f460cf409b8063069e06244be8f251d8634bc4238843098638e478788e480f704e40c58b6502b2018c34e834f022601ec5098a3d098637f45268833015a12fc39c8a4908ae13dc1cd407b83160334799830716ca136c0ac8063022601ec36b8161026e342c03f80ad021e37f456c88331102221451187391e8e13dc0b380710212368a087c07f01f2108405680630d3a2254448888f1126285c52f8f47098613dc796807114c6296c24c83851b460e4c0848a6102ce0f1c39b873b0e7a1eec69586b90f6a38f46ff83e10d8a1fa203dc0ad03d201ec047c2ab14a501ee031869d1bd6348c419867b1f661ce425f839b1a79006e031805b000a006c10d808f021e0dfc03d89fb1bfa20ec3cd835305c6144203dc06304e61a7418c83531a3a01ea087c36b00c61a742a7818911bd023e37c8137069e0c541a3818b163a043c0bc80c7019e023c4fa89fb15b227ba047c0630d3a04ac047418b83120dba095c27306f5023e031834f144e228c261808f151d006e02d801b0009043e02f80cf042618c200dc18900c61a7409b850b0036043c43d887913de27ec46b84c31bfa2c74503883508b212fc03b85fb0fca0b8c16a8989095e37140958a00821f006c1bf818900c6062c08789d71bfa20ec3cd82e301ce2602087c2e300c60dfc34e831900f620ec3cd835301ce20cc6b481370a16264443689b110d62674261815d0d8e2d3c4d782f91352116425f85fb047608e416a84af070a35741e380ad134d01ee34e8dfd1e6e043c532860500f629820c5c06311be37f441d879b01ce0b8c468401b83121be41a7834706de378c0ac801b13ea27bc74089fa8037378c0ac801b0227274c4e58e8113ad006e09b8179019e017c0638ec30036044c4408f46822704dc0bc80cf00be018c34e8ad90986222414f408f998a062a02dc139000a016c047811305c63eb4031834f008e0cfc7e3819d00ce062446d88d111ce162c40c419d868604dc3548ffb0792017c1ef84bf0871044e0898004832f136c78741938be2198a089c3c900be0d0c7d6813700c6062442188df11ba236c0898ec911ca13f40c9408f80b6023c7d182b2811f) (q (ReplayFast.packedGroup 6 0x164073894d14621a7450b815d0f0e27bc170818a81cf0344021c2e101a2011402c806112ee1a74261804300110186068804508d2062c02d80e7022227d2021c9770d06372c09c84b9104e25a43ba857d02120aec0cf8112804b231c0bf8043122a231c47c810f12460344022869d00c2011434e84f7120a034402c821b09fa01bc48783031a62057479284eb01b60b7c48b88fd004a067c141812b1241043e47c8043122a231c068804500b2249435e8e9d10561edc27a891700de0ccc0a18249021d010e463817f008623e2030c1930011010e46389230086249427f80450d3a24140688059043601bc181890f1a623c9427580db05be245c47e819f050604ac49080610c1610b42c5880082571c8479d8bfa8087011434e805910a6241442b80d109f2016c3418307027220ac3e88d9f001213ec761812b1212050c181890f02f238e4021837902123614258847482570af403740d1800a03444b1812b00bb017453b412b8412034602280d1000a286c5398aaf14ed03460028911008a01640028a1b1132225c53b869d14ae0574740854f148606044ff40a78a1604cc7278f6e8107086c17f40458106249c51a800514f62aac02280091b3e164c409862901a1011602c8a3515560114053817f11da001453d821b097e15141ac8a6b02560b840408a551f0225fc3be829b1cbe0874600412b85ca2aac5538a850b1226dc2d6883881a30b8452a40a7800a29ec005816c808b2aac51a800514f6056c55684f902fe23b402281d30011011651a8aab155a1a0c0028a7b00b201145538fd9104e1f9471882e5136d011651a8aab155a1a0c02c821b008a2a346df8f6b150a209c3f280a6808b001453d84bf146a2aac556868309f222fc50184fb088e2a1405388130e72349c0b386d90212173c022847505ca148c5e283590cd1029e25c8fd31b9a26dc1718a54810728d40028a7b124e020c00482e10311020e02c8927000a29ec4bd8137118222fc10d82e1010613f478780d105c22954535829b076e283c18e82f30f121dfc0534083800a29ec4bd818b0105016602c817d025506465328e81149d05a60bf819c825705a409581908327130c482412b82d201640c982e105fa04aa006c00d1d4d06761b788ec825711a47c0817f033a28cc51a8a1311b6285c6f58833106a35a43f2812b19b906767c0819d14d6295456a8aac833b016c0474193924e2414491890f064e016c17e892482db05fc4764169800a01640b0ca77028b05a41ad407588b2121a031c58f0769016602c807500c60bf44e5406380b201d403182fd127102f6032897a80c7018c02c807505fa27a405e83330286051c4eb8d311a5e279427584bb027a00240a282df13023cec0b089bf1f461e820b0c325197a397c0f38c08828b1a740bc89d70e421bac4f1837513ba16246aa8cbd0fca26fc0d780db13bd02f602c80bd00e9035e4ce8325131102ee27e8ebd093a18bc0db4075800a286c00289db00c6258c03a814705d2001453d8a7705da02b453784f714ae02ec53880d7088229d40a2843f14d9051625d80050b1232f47d189fe81af033c363869d01ae1cdc6958e010df60c1c20e40d782ba04340b340bb8d8e057427b869d000a009453a8fa313fe0c940a28ded01761cc4536407580c6051c4504025884a009202cc06300ea035c519894d146a272c27c86bd00b2285c0ae8ee1168a3e8c78980bb13de289c19280ad02c10166509812d0d4211e44c8835906aa285c1908d1f091e016441a4161828a288a088c325065628f2070c7d713f5035e031807501ae25e44bd8e0912ed035e0c280d713ce23ac5548aad027a002445d88bd14d20aac3638a5306663e8c78980e11a5e28345498f87064a2a0c1e580ad1515035e0c281610d7a382408889e5116a22e44748009015a2a2406b8a8108d20ccc0708d2f1f0d035e2348a671f463c4c50580d71521058627c89e9155623b425d80ad151a058454a8a6b02ba1b0c08a8d85065e20820b0cf131cf63614535413d8d3a407a06bc325079501d6031800514f2286c53d8e0914ed018e031819301ae01d2032c06512a9044e172892e81af0b8405ec2fd0179034619b816c817b27a44eb815d0225029e16082e5073101d60c98063000a276c50d896314f629dc34e819d000a286c53d8a5715b2290c44c8897030213f425f8459000a29ec52b8ad914861b1c0ae8a770d3a04dc2858899112e27fc1928e67106620d46b487e505f207fc05e8a750e4a355453684731ffa0e3436880a714de03445388f630d4a131429986f707a219ec01e8e3102c605844d0802301ae01d2053c4730da213f47fe85f7029215f41b8868d0232029c29980731c5210dc31a40bd89fa12fc22c869d026e142c0028899112e3c3c0d28a6d08e60e3409e8a6f09ee06cc53880bd028a3f8c47041b3887a0f3c7b141a58d3a37141d2419d898629ca05ec611084e02f4797419380c6240400282fd1221018e002806313b606464f4890113ae0574170811280c7018c180819111f225344bd895d15b20f620c8c18b05c2062c493890f124a248c16f8905022a20846958e070c0a209c3f286830d3a13e40ae86bd11fa372c1da8e311b8a11f42c08921122633840c981f9122d062e119806f034a136c0b081871ce200240c4808f0316285c5098a3106422a820c5c4f9022e) (ReplayFast.packedGroup 6 0x65e0cb815d0d8606d45188219141506d60d382eb0a121a7c60d800908b212fc1f283550211069e18f82b8832f296c4ae89fb14ce069c71b410986b2123a073c1411fc21d7a03ec07d0212065c07381b505be3b2a0dac99702820092073c197021201f417e8147040611e40ee8e730536039c38f80470d2e0d54389869902ba04b40a385a71df21b0c39a419780fa065c0c2c18505be0b94484419785fa042403e8197056e11e41728923124a243c341829b10ae2494012839d01de0c744814197857a26d4161899d1322022c4d98683136a00941ce883d063a26220c2c8fd05c2265a084c2fd00fa086c001814704060b7c23c8ef1123e12ec34f818511d6237c27c8d848007000c17282e1032e26cc4ce89b5132204244cb400391fa214442a8925120a248448782df09f21b0c0ae892312121a0c34f8d81053636e41da8d8510420c742c1858708fe121423e877b0f0a0a7416382fb0b6a000a0cbc2e505c226cc4ce82c3136a21ac4db89910116265c34186c302ba04dc3e18ec9127e136c004831d1e1e0a244c440d983ae036203ec2fd00f904261908d4d090a1bf203ec07d004a0b840a08205041604246e781850a5604a4491407d80fa0092084c185121d01f60da81d705d601f453488eb117622f45298a3315523b24004817f12f204dc0cb87c280fb011c34b8339041601f42dd8aa3051a05fc4bb8ec3054e0d64631407d808e1a5c0eb82eb0426089475983c9026e404402f8683022a0ed4413858b0b1e1dd44578a4f14fe332c0af810900f9089664480fb8d0603ec1b94213912222545328a3d142e3fc40f18a5f001206b40bf815f12b9082e46f88db11ce04a447441b5836a005e1ac8017004906d61aa835903ae082c01280471d5e3c8424781db036a27ec4fa8a0b13de1a0c14d83b503c230ba0dac27911ba06d46148c3104f20c7446f420b86aa0d6472f8025008e3abc79087150e26318c61484ad0f060afc4f8817f12aa094c61f41db94d2283418e8a5280cb084c10581db00c9084e1058b5503b22d72105cb6b03b62fea102c5a71249080e0c288d0840326440f1899683ff3c1c49741f992aa1a7c4bc8975041625aa06cc58f133501c606c839300e1077e25f8b3b0bde3f6c34684a704b608a406b4075808e01d20e6c0231a0207320eac5fb0011065e0cb815f866e057a0e9c5ad09823bd20e8c63d18e5069601e8ed881830cec7618b5b008e203434b871f1d6e354475a853d1d720bac61286a301822d2474f8e851eba1d0c16b4139866e3af40d28e16809b0b940264093812604e20b4c00902d1070e28c841880af0d3402b401388be004a0dec02d055906e629783d2836f1c6c366834b06d1039e07388ec8367001444c41af800a258a0d4c00514ad069626d849d036d06867328cf4833b10941e384ee81df188419c81bd01dd063e121824f187d03be38f86210d2e0ce4737818f09b203ba0c9c17d12ed06463f680d483172e045c982af170d0626100877c830f1bc4640418196fa2dc41588b5482b7255c0ad416d9aca13320b4c00512c1059e28c8e7882b7056c4b38a4482b7181c0ad415f9d8607420adc98712a505662e884bb1f6d03be24d80ee827b03c4502413989920592081c103054d04ae00580b48227001444b41118b960ff2046c0310119039e0c28926809b01340a782e102aa3e42070c0071d21035e3888e291abd034600289a28187001453a40bd800a27fa05dc0051341029e2318008811f1abc15b406f8372295a01dcb5f07f200ec1c0851919d50186061840d043a10ca02cc4f31af61f4c6928741104e059c2678fa8808b001450d402580b2086c0128061023e0bfa012c025028e01640868045011e01841ac806f001204840be82df06aa029c162813d0ef2067c49840a7843634c4697815909d63cec5d1819f037e26ca037c04500c201641ac808f004a043410d84fd05be0d540be8185014e01bc497800b033e25d41428bbb03522fea053c2df004a04340a380590436050c69884eb1e76029c01b87f8814f2f245d1819f136e23447d180d6811f0114012810d028e016410d808f02420d640c2819d02fa02f415b8355091a2f245dd80e104e20e0a047c059004a01140308147132608fc1ac8147043606140ce80bb01c206845c5811114aa3a94535406f82fa1012032c1df17c1018614b8058808b020c02c402580b2034401280438436047c182402581a2010c170805901a2086c1828359004a002c021804508d2061c34e82e506aa130c004806100ca056c0af8f81032226741428e5e80c312fc28581371f1e17ea021c02501a2011402c806f1246243c34e83031f460cc447c835902bd0096012804305c20342021c1690086016402dc21b0169010e068802505c2010c0688059023e0114032802501a2011402c821b026e11a434e84c3001212fc0d680a68087009406880450086016c0bf88ea80b705fc47488db0226016a021c02501a20114047802501a20b8402286bd00b2010c01280d100c204ac467406181a2011402c80610316039c509412b929a25ac2eb8e9d10521d94172892f033e0a0c11340e78d42285c2a789ee80870094068804501ce23a446d88eb00b6010c089c32d05c22372087c19f0575010e01280d101ce236c02188ea81cf0094068804501ce023e170808e81cf00940bf80d1008a)))) (q (q (ReplayFast.packedGroup 6 0x116c06580c108b213f437b85c9052612fc1aa8011029a054417082e51f22019404d40c1819602c4001830506b2116c25e82170b92146429086f709aa04841d180c102a605340a882b705c23e442a840cb800601b41ac80b10196067c5d1846b126d032e001830506aa052c1ac80cb09fa34f437b849d0b92346404d82df04ae3ed2065c003060a0d541ac82b70136172437b84db0182032c69881fe8197000c182835906aa0adc04d85c90dee136c06081ff032205da060c2b700060304036409b800601b404d81ff01830b8407240b1800617fc2ac8024814300c46ce40998132044a04fc46b054502661ac8355012e000c036811f033206545c58099013e2fec61f82b10442061c642409f8332065462182ef112102660cc819503363004623821d18c5010e001804300d9025e001830480bf13645e140598726032c79f4021850a264200ec0051436000c04f400f803a003c27e81b302160092007c1b3000600741af800f00423bfc12a84fb024d00760d9801d117a22e40048885022e016200ec8b9000a007404b902f003b003c00e81b3000602c4001805f06c204bc77f4097828a217a036c06d012e05f4480800513b6026417089d28133279c4f289cb15aa275a04bc06d000a276c4f289cb004a052c6be8f59060e274c4eb89bf11e61df411c8e5e80db0c1400289db1272013e5ad8024807b09140b88c48806b033c06c401b9afa044c6be800d09fa116425f83130d5204ec01e8f6300360d0401a8f4912e211d4171804e806b006c01e84bf012e1164189803500d901560028a6e806b04ec08c82cb020d006e3668f9b0d52142401e8fbf02763d8c23987b1001a030404b8035003607cc7a481b8806b1b347cd800d09fa142431981bd006900f607d84bf0f62003406086cd1afa025c27e84590626142409d803d0726015404c870d0c5a103c276803501d6041405040eb8a12116436684fd09da3d244b840359afa1aa4284813b097e116401a4099807a1ec422c84bf0626025c1c9809902322cf204cc0fb007a04ec3d88459097e0c4c04b8d7d001a03041c98055013213f423a8db307de362a04cc09708b212fc18983930d9a003427e87b1082a102c20888a5183a02647d8841708ee03ac6d9868d0dd202b429982110b99015609f83410b7e201a01ec00d08b212fc189813b072e01540f2803c8143180c23b403d88b212fc189800d072e1aa42848011002603ec3d884fd0d9a028400d8fb106da059401e83e90e0d028622c84bf062600341cb80110a121aa400980fb0f62030436684fd02ca00f405087e302120f542418459097e0c4c00683970022142436686a9002605943d880c109fa1f8c38c868d059619e2084c5090d9a12fc22c84fd0b7a1bac0e140fb8d9a35f468b80d1835e00140b0404f809e369a060c6cd1afa401c38d8fc7036e184c125407d89fa1a3c0bd83770ab5003625f84590276083c35585270a4a145c04b84fd05c20b8c006807d071a15c42bd84af0aee0e54060847706da04640a8883100461e7407d80e301a103ee27e84590dc6330a068c3ed08a2034463a8c831972193c65940c18276116425f86ab00fa12bc2bb86eb16c6009203ec4fd05c60034170855d057a1b5c03e86eb0de2030407d856d16622c7c5788afb166a14fc32085b3044609040ec85db0e5206ea07dc9ab01dd03062bc85730cc22c7c0608af080fb13f4171800d05c211dc0a8807d01df142c4d98f11028a24b2073c0e718de31dc31f8c7881cf039c324864318f9039e0e88c7081b32d64323864d1969033e322864f1961030659a84a50d5607142bf8b2b0392079c2dc409789fa04ec787407d87f62aca031c4fb06d9003625f8b731dca3da41b640078232041a001c07d000e0adc16f847905ca000c005800d01820092006c48103620574006819302fa25544bc829b0d3e04b436180251ade03bc0d3400d886a2492001c2fd000e0b7c23c807d056e003410d81d7000607a404b8063004a0cec76182a701b2033c45c8a510272282c1ac81a281b3001c16f833b1d860a9c03e82b708f222f452981390536076c1ac8c8a819f086c00381d7000612ec16f8479001a018c012833b008e07a404b8d850d32094204bca6914ca299c51e8a5f0d060562031c1e9032612ec0be81f8801b02b403e400785fa009403e8007136a003419d8ec3133a011c0318b451e26050c7d180e680c726444d9886d10d6265c1758ec903a9003618682e103fd001e03e804700c6001c1708335124a05f406c8978800f018c45e88bb008e01f4529800d12f20cec77482eb000e3eb451280ce801b29a45198a5302fa24940e58aa9001a2a0a031c04700fa018c1708141066a025c06ccb451f463c4c0a18ec301cd025e0d883c1058a04a4201406380fa025c19d82eb03963eb40e78063019f01f419d813702f2033c02f8fad02120364808831d0536282c43c8e7503a9036609b8179019e017c4488a1714ce17ec0f18008812f011c03e81970d2e0bac0e585ad012e28f450980fb14a1025e02386970672025c0da813112ee2a0418f858d01b104c60da80fb0b16253418f80d986b2328204bca5b142e257453380d914ca12e471b81310d3e025c7f888110996297c6b08e6d14c1065e03e82eb032e072c031ca3d14262944523868300c5065e03e82eb0396065a0dac373145d) (q (ReplayFast.packedGroup 6 0x20c070801305ce0a3c10480ad0b8a13b407789f71566098c07140138c4218741718015002602141a48265128102166f1820880271884311861d16ca0aa40ad8349164a004a03ac3071f360632020c3ef004d00ce14b81468057058c0698172805310ac47040098012238a013c50900e9002637c80248003000402080290002009c0fa8b72800300e424f8495000200a41df4001893e125401983b901ee000402d80e08003065422c845f093e12540638445016e00e42f18131015e045c2a683bf1efa021400e8123012a00040158009033500ae015821f011502de0ca845908be01b41ab8003016d031e270849f09aa12541fc83bb0772043c07d40b789ca138c27084a309aa22841fe8173018e02da0cdc4e509460824450817302523144048814083331c3c2ba408f81d6039414b40538a32014a03ec08f000501ae2f9807c80b301ac02c416992ca05a440c894a832f126c755418f831e2e3411b8b8e8327050c081419185ce0ba40a881fc8313010c37886ed013d061e2a08294830b379433885950a8205d20c1cbfb08ca2eea0bfcbfb190a0ac4631417d966a1914595401f95e2007c594417b820a0a9a03dc07b177505260a4826c82db1aa416e409f813e30040b68c9682f315b42b9826882ef329460482b5179105be6078bcd055e323a0b6c2b51781058664e8c030562321a0afc06300aa10940028a7082b3254c0f189648297001402e414985a609aa073c119003901161a4826e8087010c02240d98b8e02c201ac0e7006a192c06c40538a420f34029414780060c0205bc50b1daa065405b403d843600f2057c21b194501b6057806c828b077c0364003800601b2065c0cb00d9024e10d8092811f086c04741418436383a01fc03f00d90306060806c82730524036413384360a92098c21b08a504be10d84aa825b086c264412b843611b2094c21b0aad049e10d8af8823f086c5b741178436207208ac21b0b91017e02f806c8227086c7a6410f84360832085c21b1b49042610d8d44820f086c5af40fb845e01b2075c23100d90386116806c818708a403640b18436085a051c0a300d902a6054806c815b02b403640638186000c05f8a6500da2a9403189210162293c517810d1546045434188270eea0b7c08789b0816302fc55280631242299455181a10d0628ba031c0c3000e02c403140bf81860d54061814b004902c60bf88e680c725d401280c300062994003850b0f860cec0a58aa309d60b845528a4f09f21a7c5178ec91b0a2a5c2588132809f0d7400381fe8043000c65180170042001c1754021809e0d7405f809900060d6407284c901c2008467583650a32148429481ad0d2a02c2010c003099201b408f819f017e0d640e3800301ca11341ac86f107ea018c0048ef700410396001812b0031038e32c80f8807b09740f88660801f003c01e40af801e02ba06bc00f02bd033e00781cc8197003c0b640c5801e035a01fc00f007d030600784cc8173003c0c140b5801e119a058c00f065101e60078078814b003c51b4097801e3ba2043c00f1e8101ce00780728103003c6c34061801e0ef202fc00f1e8d014e0078c20809b003c624403b801e0f0a011c00f0a6500760078022800f0b9400e80990076001c0a3800300da06144d88991136626d42e9869f0d0613e47f78fd911e200244158827096212e43db87e5134a1ac40408a030b02269c6ef819d13510076003801d004a2d6c001806d1eb235f4497899d1312265c0c489b28077003c01d802505c2002c0038099009a06b477482c2809b001c4d9800905c2080201dc0031b7e002c0f48007028e01b44da89b313221a0c0c289a7134a1a7c2eb84b911e1001e001806d012e047c0cf80b10032001c0eb855305c20d640438bfb18262bc40f081eb17c201345aa4007801e0d641aa80b10032026417081d7000601b467780a500a602040a88155029e03dc7298d7308be025c08f814b09fe067c0e3803b15f228fc23684770d1a001c137843b09be02e2029c0b1003202ac05281d719de000c1708359010e2acc3ce8cf700a60fc4182800f03ae33bc1ac835500320264170800300da047c0a5819f00be0e446cb80b519d614842948ed90d5a116425f84ae80bf000c03685c9038d014e00780b10032000c1708359010e075c677879d19ee3f9405280ab013201b407c8053042a3fac24880230a2e148c0308de10d2a0e045f1805f1b2e27e2043c09903ae06ac2d6808114060d5c7438064809b003c04c82e10162075c001806b009a2b0c22f80e3010d02de00780e280c30a14073402180c20082058c00b012d026e38c84090ce9022e58b880f15a10186001806d186a00240b7821d1832302c2318ba2804331545d88463189d006600c8003060a114c677800316de0adc1728d450a75006600c800300da047c51789cf016211e41ac802119010066001806d016e026c04580b1060a03141ac8cfd0c0619dc37b84fd0032018415a8be2816f026c05880b586b2000c0e3806c8137022c0018ceb0a52031467e408b813602c4001806d06b22ffc0e3819f016e351417082e50115026e04d80c1016902de15784f1177502d66758095000602d424b84d3016e38cc76c40b580060c14007809519d6000c57c8b5f016a03140d28165091a04e415b40c18136000c37283048137000c058830506b2) (ReplayFast.packedGroup 6 0x10c00e82e7041202e40c28e1d010e002401e80e900f500760aa8013004e3924104814f005e02640c28daf025201b40598c411281004e7e480270002010c04f8083009a004c00e82e302f608240c389410cee310409c8032803b0134450401385da00bc026804b008600040138fc90306027c04c815505ce0b3416582d102ee004c04888c30092394c00e8d2d1d863c22009c0110132000401d8267017600c400981d917110136041809901ee03c4051804d05da03040a585cb035d013604c807f022201e2018c0110002099c0098b86804f054401382e907fa054468380fd024200c47e7828f0b961fe4078813d05aa3d8c044402782a2341c008800100060d5409785cb1716063c013800d1dc5009e001812f002200041aa8b8b031e054468385cb0212009c0f7804184ce3b8a01ec0010316010a01bc0110002071c29a80f4802300440614035806e32e465b864118f5004e121816b06a2250a008c083045600440728032802300cc00a82b709fa0b7c09581070002010404a8ceb147e049c08a85211b2e004c2be801107de11d406e8035001600f406a8092806b334c01a8062802319946698010808300e404a8112807f00040218a5713fe068c52140358002010c01a803719220abc60940378d66320431e864b190500d65e98bd50c7a2f42016c4db2059009e0908d3b0119007e04b8024803701bc021400180660d6437786eb0132010c002801f005a009438d81a914ee02fc0ae81bf00ce0db423b84bf0236006c0808289148602f414d800111c20104013827f0862316a000c09900020132016c35901a1007e002803506b2026445083fd015202b40268025060e0d64488834114ee290c021810d035201540ae8e8309ee1e02000c3590e36000200ac02100650006392870b0e4e1bac000801508ee006c00f808300590056068872506820052016c4bf08b204dc1a182e702a2015c028402b9dee03fc65f90210521008e08d80e680030174000835900561c940238023006e0b2c2a0899300a60404291872f0b49008e00083590e4e00b43778725008e2c3c01580990ada1c243ad8b69037a16940fd8023007e18cc1c5805909da026c20980f9005a1c94034831711410166015856d0b4a00041ac8b0f0e4e1bbc0de803f0c660e2c3928047005a330c274810502f6059418b8d41114100fe1ac87270dde1c940238001006a00b4587802b0eb6330c2b685a50e12026402c810502f6059417182cf1142017c0668499007d01661ac87250e4e1bbc0238001006a00b45878cc316d20164383406985d20404081872e80b302b4104819302e900d61ac8082800300ac1ac800100ba1c9402387270dde2c3c01a807100b204dc034801508b212fc7c580279a76009a034c2e30eb6387a02cc35900020822022cfa5004900d6034800180e60d6402e872500020bb417481f1047a0112000c35900ba2c3c015803502a6053400088c51f150006015835900ba1c945878727006a021417181f1029a054c0a886ef008e01c4000809900861604002808b01021164787811906da34ec02c83a9075e042c0af870b0e12032c03a81608117026400a8b1d1e1e046406740858b021d6c173801b027e021201ac35900ba1c9c03884770b0200d202ec35900b902160028081829605a2039c0711a860092038c3590dd60c0202fc7ef00bd016617a838b087e0264050811d00b20072034c3591141018600288e080a70b6c08140378e323e6c2f4400186b20c041ac81f705da0b9c09d805303ee16b400081f7161e074a015c58106b200ac01b404587fa061c0a1816c806f0d6401b854b0a92146c02282ed0b3e07c439287270dde01845b4806908f634e467f819680c304fc1fe404586b200dc022805d8602014e38d8024808b1c94393801b00cd00de2a585490b020d6417382e90b3e1c9c377836d006b019c015c043000a206453b4011806a018a006c0110026020c061800c8023004c00882ed05ce026401b80b901a1007e0a581ae8023004c04180c300210056021800500ce29dc0f18a428023004c008812105c600dc0908043024a03fc00a8b65000a019c02e8158802b0264104828900490046009808300661bcc04c846f1c6600540a68119003e0044015805f0411007e009846f00661bcc719801502321a3434786eb013200740e0801f016a07cc13580c90411007e009808308de00cc3798e33002a046404c801d03820b8c0a681510d1a1a3c238845908c2007c022805181c207f2022cf8b0b4a142c1a48178803f026400e807105c605340eb8013010600cc3758f2d1efa2ae4039844f0ade16c402883d7003d005600982e91f9e0a3c1fe401380661bac04c800306aa3d6401082b705ca0b7c46280370212341c14980d71f9e04b4009806100c6005412b8b8a802b02c406c805302ce05f458f40138006002c0a0400d801a00ca004c0050011003604c86e50de21bac00986610cca005404080f3008a00341764081829209ac0f882e6801b026402282e7029200348058e2901010116330859903e202041358e292015005637586f1002619842a486650dca231404c8121097a0e8c77b8ed9096e03fc0528015197e0eb409a84430a1616ac06f82e303e2011200acb6501e60524743804480271bcc37586f10dca231404c861d0c46185c0408121097a3bdc0a8815301fe))) (q (q (ReplayFast.packedGroup 4 0x1ec09b8157005205c401e80e900c100a600082070049008e00a8009000208240098017001a314428580330dca1bcc661813702ae12fc76c8e4302ea250406e8023013a12841ea80db008a0d1a011c015004e005c1048137001200040218013001a061401986f30dca055c2608c510a16303409a816f000a00a2006c015004e005c0048209026e020c07580330002010c016809f02ea206c2a083a10cee04e2004c0150412020c0758033004e005c0098001008600340168941201604e402386cf001233fc0bf80ed0301003600b8153002a2314104850b00661b943798cc3001a008c77b802b0b95008e0118025002a08240068d0f0002387400a8005007d008e019868d002a020c07588c50412142c37280270de6330c65f806b0132005c011800d026e0044000802f1c3a03140a2819900ae12bc3f78e4d032100be00b8015004e004c000834705a60b8c03280ba804f020c0704015802e0b9400a40179142000c0968d07004e007400b82a7031200ca013c00300b633bc01c807c8027004404c8001008600bc009800306aa2e2c097803b031e009c0cf804f03de0b9402040278026000c7e4801d0002009c01886f1006500c604783f518162e8c1fb8c35014e306200ec0110002071c01b83228027013445080131f9200bc01380990002) (ReplayFast.packedGroup 2 0x2e002800700060982003c08300660024005801909fe008400380ab001a00741f586f107ea1b9c15b902708f63f3c06e400d801200cc0058019015613fc0038099000204c42f18117023e04cc00f845b005a1bdc0f6851709c6139c20185d9006900260118015004e002400080430412004c00b800d030a)) (q (ReplayFast.packedGroup 1 0x40218005004a38745218a7703c629cc00580011c3a001c00180090026004404c82e9026e12fc7d68de100ee006c4bf80bd001e311c5c9823918c5) (ReplayFast.packedGroup 0 0x580070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24134 : (runProg 6 (evenMask 217) (s24134,get4 s24134 0) p24134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h70 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,(R (R Z5554 u48 48) u112 112),Z1044,Z1044⟩,⟨Z2020,(R Z7443 u64 64),Z2020,Z2020⟩,Z2785⟩,⟨⟨Z185,(R (R (R Z4450 u48 48) u90 90) u112 112),Z185,Z185⟩,⟨Z1212,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1212,Z1212⟩,⟨(R u43 Z2212 43),(R (R Z7684 u64 64) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2958⟩,⟨⟨(R u65 Z440 65),(R (R Z4961 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),Z6406,(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,(R u45 (R u43 Z2393 43) 45),(R Z3236 u64 64)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R Z5322 u48 48) u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1781,(R Z7052 u64 64),Z1781,Z1781⟩,Z2628,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R Z5626 u90 90),Z1102,Z1102⟩,⟨Z2049,(R Z7501 u88 88),Z2049,Z2049⟩,Z2822⟩,⟨⟨(R u65 Z239 65),(R (R Z4632 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,Z5858,Z1267,Z1267⟩,⟨(R u107 Z2233 107),(R Z7811 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5047 u48 48) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1585,Z6613,Z1585,Z1585⟩,(R u113 Z2511 113),Z3305⟩,⟨⟨Z901,(R (R Z5377 u48 48) u112 112),Z901,Z901⟩,⟨Z1856,Z7198,Z1856,Z1856⟩,Z2670,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4029 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z5662 u93 93),Z1155,Z1155⟩,⟨Z2085,Z7580,Z2085,Z2085⟩,Z2844⟩,⟨⟨Z328,(R (R Z4708 u48 48) u112 112),Z328,Z328⟩,⟨(R Z1381 u28 28),Z6118,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2277 107),(R u45 Z3113 45)⟩,⟨⟨(R u107 Z556 107),(R Z5224 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,Z6760,Z1617,Z1617⟩,(R u49 Z2530 49),Z3458⟩,⟨⟨Z968,(R Z5431 u90 90),Z968,Z968⟩,⟨Z1888,(R Z7247 u64 64),Z1888,Z1888⟩,(R u113 Z2714 113),Z3684⟩⟩,⟨⟨⟨Z161,(R (R Z4233 u48 48) u112 112),Z161,Z161⟩,⟨Z1192,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1192,Z1192⟩,⟨Z2155,(R Z7641 u88 88),Z2155,Z2155⟩,(R Z2888 u88 88)⟩,⟨⟨Z349,(R (R Z4863 u48 48) u112 112),Z349,Z349⟩,⟨(R u92 Z1445 92),(R Z6304 u88 88),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u109 Z2322 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),Z5271,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6810,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2577 49),Z3525⟩,⟨⟨Z996,(R (R Z5494 u48 48) u112 112),Z996,Z996⟩,⟨(R Z1967 u6 6),(R Z7410 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2762,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R (R Z5577 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2025,(R Z7467 u64 64),Z2025,Z2025⟩,Z2793⟩,⟨⟨Z189,(R (R Z4494 u48 48) u112 112),Z189,Z189⟩,⟨Z1218,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1218,Z1218⟩,⟨(R u43 Z2217 43),Z7708,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2965⟩,⟨⟨Z459,(R (R Z4997 u48 48) u112 112),Z459,Z459⟩,⟨Z1573,Z6430,Z1573,Z1573⟩,(R u109 (R u107 Z2420 107) 109),Z3242⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z5335 u48 48) u112 112),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u43 Z1793 43),(R Z7094 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2645,Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u70 Z1129 70) 94),(R (R (R Z5638 u48 48) u90 90) u112 112),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2055,(R (R Z7511 u64 64) u88 88),Z2055,Z2055⟩,Z2830⟩,⟨⟨(R u70 Z285 70),(R (R Z4674 u48 48) u112 112),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5866 u48 48) u112 112) u124 124),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),(R Z7826 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z512,Z5194,Z512,Z512⟩,⟨Z1589,(R Z6652 u64 64),Z1589,Z1589⟩,(R u113 Z2515 113),Z3322⟩,⟨⟨(R Z930 u90 90),(R (R Z5398 u48 48) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1866,Z7216,Z1866,Z1866⟩,Z2677,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,(R (R Z5682 u48 48) u112 112),Z1159,Z1159⟩,⟨Z2094,Z7606,Z2094,Z2094⟩,Z2852⟩,⟨⟨Z332,Z4750,Z332,Z332⟩,⟨(R Z1385 u28 28),Z6160,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2301 45),(R u45 Z3124 45)⟩,⟨⟨(R u16 Z576 16),(R Z5235 u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1621 u93 93),(R Z6781 u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2550 113),Z3464⟩,⟨⟨Z980,(R Z5437 u90 90),Z980,Z980⟩,⟨(R u45 Z1905 45),(R Z7271 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2725 113),Z3707⟩⟩,⟨⟨⟨Z167,Z4274,Z167,Z167⟩,⟨(R Z1196 u88 88),(R (R (R Z5745 u48 48) u93 93) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,(R Z7665 u88 88),Z2178,Z2178⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4895 u48 48) u112 112) u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),Z6320,(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,(R u109 Z2326 109),Z3195⟩,⟨⟨Z724,(R (R Z5280 u48 48) u112 112),Z724,Z724⟩,⟨Z1745,(R Z6826 u88 88),Z1745,Z1745⟩,(R u49 Z2590 49),Z3536⟩,⟨⟨Z1005,(R (R Z5502 u48 48) u112 112),Z1005,Z1005⟩,⟨(R u70 Z1976 70),Z7421,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2772,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1089 u93 93),(R (R Z5587 u90 90) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z2035,Z7481,Z2035,Z2035⟩,Z2807⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4534 u48 48) u93 93) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1222,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1222,Z1222⟩,⟨(R u43 Z2224 43),(R Z7726 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z475,(R (R Z5016 u48 48) u112 112),Z475,Z475⟩,⟨Z1577,Z6442,Z1577,Z1577⟩,(R u49 Z2496 49),Z3258⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5347 u48 48) u90 90) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z7125,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2651,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u70 Z1141 70) 94),(R (R (R (R Z5644 u48 48) u90 90) u112 112) u124 124),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2068,(R Z7545 u64 64),Z2068,Z2068⟩,Z2835⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R (R Z4696 u48 48) u112 112),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1316,Z5903,Z1316,Z1316⟩,⟨Z2242,Z7837,Z2242,Z2242⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u43 Z531 43),Z5207,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1603,(R Z6700 u64 64),Z1603,Z1603⟩,(R u113 Z2519 113),Z3339⟩,⟨⟨(R Z934 u90 90),(R (R Z5408 u48 48) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1876,(R Z7226 u64 64),Z1876,Z1876⟩,Z2681,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4101 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1163,Z1163⟩,⟨(R Z2100 u112 112),Z7628,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R Z2865 u64 64)⟩,⟨⟨Z336,(R (R Z4794 u48 48) u112 112),Z336,Z336⟩,⟨(R u92 Z1390 92),(R Z6186 u88 88),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2312 45),(R u109 Z3139 109)⟩,⟨⟨(R u92 Z605 92),(R Z5247 u93 93),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u16 Z1633 16),Z6789,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2554 113),Z3491⟩,⟨⟨Z985,(R Z5443 u93 93),Z985,Z985⟩,⟨(R u109 Z1930 109),(R Z7286 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2748,Z3713⟩⟩,⟨⟨⟨Z175,(R (R Z4350 u48 48) u112 112),Z175,Z175⟩,⟨Z1202,(R (R Z5769 u48 48) u112 112),Z1202,Z1202⟩,⟨Z2201,(R Z7674 u88 88),Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨(R u70 Z380 70),Z4925,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1484,(R Z6348 u64 64),Z1484,Z1484⟩,(R u45 Z2335 45),(R u94 Z3202 94)⟩,⟨⟨Z764,(R Z5295 u124 124),Z764,Z764⟩,⟨Z1768,(R Z6838 u64 64),Z1768,Z1768⟩,(R u113 Z2604 113),Z3563⟩,⟨⟨(R u92 Z1024 92),(R Z5521 u93 93),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u70 Z1984 70),(R Z7427 u88 88),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2776,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1094 u93 93),(R Z5611 u90 90),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2044,(R Z7488 u64 64),Z2044,Z2044⟩,Z2818⟩,⟨⟨(R u65 Z231 65),(R (R Z4572 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z7798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨Z489,(R (R Z5042 u48 48) u112 112),Z489,Z489⟩,⟨Z1581,(R Z6476 u88 88),Z1581,Z1581⟩,(R u113 Z2507 113),Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z7189,Z1837,Z1837⟩,Z2661,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1151,(R Z5648 u90 90),Z1151,Z1151⟩,⟨Z2078,(R Z7570 u88 88),Z2078,Z2078⟩,Z2839⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (R (R Z4700 u48 48) u112 112) u124 124),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5984 u88 88),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2250 43),(R Z7847 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5217 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1607,(R Z6736 u88 88),Z1607,Z1607⟩,(R u49 Z2524 49),Z3452⟩,⟨⟨Z957,Z5414,Z957,Z957⟩,⟨Z1884,(R Z7236 u88 88),Z1884,Z1884⟩,(R u49 Z2700 49),Z3679⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R Z5716 u93 93),Z1172,Z1172⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7636 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2872⟩,⟨⟨Z345,(R Z4828 u90 90),Z345,Z345⟩,⟨(R u92 Z1395 92),Z6227,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u109 Z2316 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z618,(R Z5258 u93 93),Z618,Z618⟩,⟨(R u94 (R u92 Z1664 92) 94),Z6801,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,(R u113 Z2558 113),Z3498⟩,⟨⟨Z990,(R Z5463 u93 93),Z990,Z990⟩,⟨Z1955,(R Z7399 u88 88),Z1955,Z1955⟩,Z2755,Z3719⟩⟩,⟨⟨⟨Z179,(R (R Z4402 u48 48) u112 112),Z179,Z179⟩,⟨Z1207,(R (R Z5781 u48 48) u112 112),Z1207,Z1207⟩,⟨Z2205,(R Z7679 u88 88),Z2205,Z2205⟩,Z2942⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4932 u48 48) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1490 u30 30),Z6384,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 (R u14 Z2339 14) 45),Z3211⟩,⟨⟨(R Z775 u80 80),(R (R Z5305 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1775,Z6869,Z1775,Z1775⟩,(R u113 Z2614 113),Z3570⟩,⟨⟨Z1031,(R Z5532 u93 93),Z1031,Z1031⟩,⟨Z1990,(R Z7432 u88 88),Z1990,Z1990⟩,Z2781,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1050,(R (R Z5561 u48 48) u112 112),Z1050,Z1050⟩,⟨Z2021,Z7462,Z2021,Z2021⟩,Z2786⟩,⟨⟨Z186,(R (R (R Z4451 u48 48) u90 90) u112 112),Z186,Z186⟩,⟨Z1213,(R (R Z5809 u48 48) u112 112),Z1213,Z1213⟩,⟨(R u43 Z2213 43),(R (R Z7686 u64 64) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2959⟩,⟨⟨(R u65 Z446 65),(R (R Z4974 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z6418,(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3237⟩,⟨⟨(R u16 Z782 16),Z5328,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1782,Z7069,Z1782,Z1782⟩,Z2633,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R (R Z5627 u48 48) u90 90) u112 112),Z1108,Z1108⟩,⟨Z2050,(R Z7507 u88 88),Z2050,Z2050⟩,Z2823⟩,⟨⟨(R u70 Z276 70),(R (R Z4654 u48 48) u112 112),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1278,(R (R (R Z5863 u48 48) u112 112) u124 124),Z1278,Z1278⟩,⟨(R u107 Z2234 107),(R Z7814 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5048 u48 48) u112 112) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1586,Z6618,Z1586,Z1586⟩,(R u113 Z2512 113),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z905,Z5378,Z905,Z905⟩,⟨Z1858,(R Z7201 u64 64),Z1858,Z1858⟩,Z2673,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4030 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1156,(R (R Z5667 u48 48) u112 112),Z1156,Z1156⟩,⟨Z2087,Z7584,Z2087,Z2087⟩,Z2846⟩,⟨⟨Z329,Z4739,Z329,Z329⟩,⟨(R Z1382 u28 28),Z6120,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R (R Z2294 u112 112) u124 124),(R u45 Z3115 45)⟩,⟨⟨(R u107 Z557 107),Z5225,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1618,Z6762,Z1618,Z1618⟩,(R u49 Z2531 49),Z3460⟩,⟨⟨Z970,(R (R Z5432 u90 90) u93 93),Z970,Z970⟩,⟨Z1889,Z7266,Z1889,Z1889⟩,(R u113 Z2718 113),Z3686⟩⟩,⟨⟨⟨Z162,(R (R Z4234 u48 48) u112 112),Z162,Z162⟩,⟨Z1193,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1193,Z1193⟩,⟨Z2175,(R (R Z7642 u64 64) u88 88),Z2175,Z2175⟩,(R Z2889 u88 88)⟩,⟨⟨Z352,Z4867,Z352,Z352⟩,⟨(R u92 Z1447 92),Z6306,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u109 Z2323 109),(R u94 Z3188 94)⟩,⟨⟨(R u109 Z659 109),(R (R Z5272 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6815,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2578 49),Z3527⟩,⟨⟨Z999,(R (R Z5499 u48 48) u112 112),Z999,Z999⟩,⟨(R Z1968 u6 6),(R Z7411 u88 88),(R Z1968 u6 6),(R Z1968 u6 6)⟩,Z2768,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1071,(R (R (R Z5578 u48 48) u112 112) u124 124),Z1071,Z1071⟩,⟨Z2029,(R Z7473 u64 64),Z2029,Z2029⟩,Z2795⟩,⟨⟨Z190,(R (R Z4495 u48 48) u112 112),Z190,Z190⟩,⟨Z1219,(R (R Z5830 u48 48) u112 112),Z1219,Z1219⟩,⟨(R u43 Z2218 43),(R Z7711 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2971⟩,⟨⟨(R u14 Z466 14),(R Z4999 u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1574,Z6434,Z1574,Z1574⟩,(R u109 (R u107 Z2421 107) 109),Z3244⟩,⟨⟨Z830,Z5336,Z830,Z830⟩,⟨(R u107 Z1815 107),Z7096,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2646,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),(R Z5639 u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2056,Z7514,Z2056,Z2056⟩,Z2831⟩,⟨⟨(R u70 Z286 70),(R (R Z4675 u48 48) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1304 u90 90),(R (R (R Z5867 u48 48) u112 112) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2239 107),Z7833,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z521 43),(R Z5197 u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1590,(R Z6688 u64 64),Z1590,Z1590⟩,(R u113 Z2516 113),Z3325⟩,⟨⟨(R Z931 u90 90),Z5399,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1867,Z7219,Z1867,Z1867⟩,(R Z2678 u124 124),Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4070 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R (R Z5688 u48 48) u112 112),Z1160,Z1160⟩,⟨(R Z2096 u112 112),Z7608,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2853⟩,⟨⟨Z333,Z4768,Z333,Z333⟩,⟨(R u92 Z1387 92),Z6174,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2307 45),(R u45 Z3125 45)⟩,⟨⟨(R Z589 u28 28),(R Z5237 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1622 u93 93),Z6782,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u113 Z2551 113),Z3465⟩,⟨⟨Z981,(R (R (R Z5438 u48 48) u90 90) u112 112),Z981,Z981⟩,⟨(R u109 Z1918 109),Z7274,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3708⟩⟩,⟨⟨⟨Z172,(R (R Z4294 u48 48) u112 112),Z172,Z172⟩,⟨(R Z1197 u88 88),(R (R (R Z5746 u48 48) u93 93) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2195,(R (R Z7666 u64 64) u88 88),Z2195,Z2195⟩,Z2916⟩,⟨⟨(R u16 Z362 16),(R (R Z4896 u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),Z6332,(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,(R u109 Z2327 109),(R u94 Z3197 94)⟩,⟨⟨(R u16 Z732 16),(R (R Z5287 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1754,(R (R Z6828 u64 64) u88 88),Z1754,Z1754⟩,(R u49 Z2591 49),Z3546⟩,⟨⟨Z1008,(R Z5509 u90 90),Z1008,Z1008⟩,⟨(R u70 Z1979 70),(R Z7422 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2773,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1090 u93 93),(R (R (R Z5593 u48 48) u90 90) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z2038,(R Z7482 u64 64),Z2038,Z2038⟩,Z2815⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4535 u48 48) u93 93) u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1224,(R (R Z5845 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u43 Z2225 43),(R Z7729 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u14 Z476 14),(R (R Z5024 u48 48) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1578,(R Z6446 u64 64),Z1578,Z1578⟩,(R u49 Z2499 49),Z3260⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5348 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R Z7127 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2653,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z5645 u48 48) u90 90) u112 112),Z1148,Z1148⟩,⟨(R Z2074 u48 48),Z7552,(R Z2074 u48 48),(R Z2074 u48 48)⟩,Z2836⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R (R (R Z4697 u48 48) u112 112) u124 124),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1317,Z5972,Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R Z7841 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u43 Z532 43),(R Z5209 u90 90),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1604,(R Z6705 u64 64),Z1604,Z1604⟩,(R u113 Z2521 113),Z3357⟩,⟨⟨Z936,(R (R (R Z5409 u48 48) u112 112) u124 124),Z936,Z936⟩,⟨Z1877,(R Z7227 u88 88),Z1877,Z1877⟩,(R u49 Z2682 49),Z3674⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4102 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R (R Z5700 u48 48) u112 112),Z1164,Z1164⟩,⟨Z2102,(R Z7629 u64 64),Z2102,Z2102⟩,(R Z2866 u64 64)⟩,⟨⟨Z340,(R (R Z4808 u48 48) u112 112),Z340,Z340⟩,⟨(R u92 Z1391 92),Z6218,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2313 109),(R u109 Z3143 109)⟩,⟨⟨(R u92 Z607 92),Z5248,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6791,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2555 113),Z3493⟩,⟨⟨Z986,(R (R Z5449 u48 48) u112 112),Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z7289 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2749,Z3715⟩⟩,⟨⟨⟨Z176,(R (R Z4351 u48 48) u112 112),Z176,Z176⟩,⟨Z1203,(R (R Z5774 u48 48) u112 112),Z1203,Z1203⟩,⟨Z2202,(R Z7675 u88 88),Z2202,Z2202⟩,(R u113 Z2930 113)⟩,⟨⟨(R u70 Z383 70),(R Z4926 u93 93),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1487 u30 30),Z6350,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (R u14 Z2336 14) 45),(R u94 Z3203 94)⟩,⟨⟨(R Z772 u80 80),(R (R Z5298 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1771,Z6860,Z1771,Z1771⟩,(R u113 Z2605 113),Z3564⟩,⟨⟨Z1025,Z5522,Z1025,Z1025⟩,⟨(R u70 Z1985 70),(R Z7429 u88 88),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2777,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R (R Z5612 u48 48) u90 90) u112 112),Z1095,Z1095⟩,⟨Z2046,(R Z7489 u88 88),Z2046,Z2046⟩,Z2819⟩,⟨⟨(R u65 Z232 65),(R (R Z4602 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1255,(R (R Z5855 u48 48) u112 112),Z1255,Z1255⟩,⟨(R u107 Z2229 107),Z7799,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z500,Z5043,Z500,Z500⟩,⟨Z1582,(R Z6484 u88 88),Z1582,Z1582⟩,(R u113 Z2508 113),Z3292⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5364 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,(R Z7190 u88 88),Z1849,Z1849⟩,Z2664,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1152,(R Z5653 u93 93),Z1152,Z1152⟩,⟨Z2079,(R Z7574 u88 88),Z2079,Z2079⟩,Z2840⟩,⟨⟨Z300,(R (R Z4702 u48 48) u112 112),Z300,Z300⟩,⟨(R (R Z1333 u28 28) u30 30),Z6012,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2252 43),(R Z7848 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3105⟩,⟨⟨(R u107 Z548 107),Z5221,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1608,Z6740,Z1608,Z1608⟩,(R u49 Z2526 49),Z3454⟩,⟨⟨Z958,Z5419,Z958,Z958⟩,⟨Z1885,(R (R Z7237 u64 64) u88 88),Z1885,Z1885⟩,(R u113 Z2708 113),Z3680⟩⟩,⟨⟨⟨Z139,Z4190,Z139,Z139⟩,⟨Z1186,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7637 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2877⟩,⟨⟨Z346,(R (R (R Z4833 u48 48) u90 90) u112 112),Z346,Z346⟩,⟨Z1398,Z6296,Z1398,Z1398⟩,(R u109 Z2317 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5262 u93 93),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1678,Z6804,Z1678,Z1678⟩,Z2574,Z3501⟩,⟨⟨Z992,(R (R Z5468 u48 48) u112 112),Z992,Z992⟩,⟨Z1964,Z7400,Z1964,Z1964⟩,Z2756,Z3722⟩⟩,⟨⟨⟨Z180,(R (R Z4404 u48 48) u112 112),Z180,Z180⟩,⟨Z1209,(R (R Z5782 u48 48) u112 112),Z1209,Z1209⟩,⟨Z2206,(R (R Z7681 u64 64) u88 88),Z2206,Z2206⟩,Z2946⟩,⟨⟨(R u1 Z420 1),Z4946,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1491 u30 30),(R Z6400 u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2360 109),(R Z3232 u64 64)⟩,⟨⟨Z776,(R (R Z5306 u48 48) u112 112),Z776,Z776⟩,⟨Z1778,Z6874,Z1778,Z1778⟩,(R u113 Z2616 113),Z3572⟩,⟨⟨(R u92 Z1035 92),(R (R (R Z5537 u48 48) u93 93) u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1999,(R (R Z7433 u64 64) u88 88),Z1999,Z1999⟩,Z2782,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R (R Z5567 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2022,Z7464,Z2022,Z2022⟩,Z2787⟩,⟨⟨Z187,(R (R (R Z4452 u48 48) u90 90) u112 112),Z187,Z187⟩,⟨Z1214,(R (R Z5810 u48 48) u112 112),Z1214,Z1214⟩,⟨(R u43 Z2214 43),(R (R Z7687 u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2961⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4986 u48 48) u90 90) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),Z6422,(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3238⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z5329 u93 93),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1784,(R Z7070 u88 88),Z1784,Z1784⟩,Z2636,Z3589⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R (R Z1119 u6 6) u30 30),(R Z5630 u90 90),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z2052,(R Z7508 u88 88),Z2052,Z2052⟩,Z2827⟩,⟨⟨(R u70 Z277 70),(R (R Z4656 u48 48) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1296,(R (R Z5864 u48 48) u112 112),Z1296,Z1296⟩,⟨(R u107 Z2235 107),(R Z7817 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5049 u48 48) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1587,(R Z6628 u64 64),Z1587,Z1587⟩,(R u113 Z2513 113),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z906,(R (R Z5385 u48 48) u112 112),Z906,Z906⟩,⟨Z1862,Z7213,Z1862,Z1862⟩,(R Z2675 u124 124),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4031 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1157,Z5671,Z1157,Z1157⟩,⟨Z2088,Z7586,Z2088,Z2088⟩,Z2847⟩,⟨⟨Z330,(R Z4740 u93 93),Z330,Z330⟩,⟨(R Z1383 u28 28),(R Z6124 u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2299 45),(R u45 Z3117 45)⟩,⟨⟨(R u107 Z558 107),(R (R Z5230 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1619 u93 93),Z6779,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u49 Z2532 49),Z3462⟩,⟨⟨Z971,(R Z5434 u90 90),Z971,Z971⟩,⟨Z1890,Z7269,Z1890,Z1890⟩,(R u113 Z2719 113),Z3688⟩⟩,⟨⟨⟨Z164,(R (R Z4235 u48 48) u112 112),Z164,Z164⟩,⟨Z1194,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1194,Z1194⟩,⟨Z2176,(R Z7663 u88 88),Z2176,Z2176⟩,(R Z2890 u88 88)⟩,⟨⟨Z353,(R (R Z4889 u48 48) u112 112),Z353,Z353⟩,⟨(R u92 Z1456 92),Z6308,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u109 Z2324 109),(R u94 Z3191 94)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5274 u124 124),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1731,(R Z6821 u88 88),Z1731,Z1731⟩,(R u49 Z2579 49),Z3531⟩,⟨⟨Z1001,(R (R (R Z5500 u48 48) u112 112) u124 124),Z1001,Z1001⟩,⟨(R Z1969 u6 6),Z7412,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2769,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,(R (R Z5579 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2032,Z7474,Z2032,Z2032⟩,Z2796⟩,⟨⟨Z191,(R (R Z4496 u48 48) u112 112),Z191,Z191⟩,⟨Z1220,(R (R Z5831 u48 48) u112 112),Z1220,Z1220⟩,⟨(R u43 Z2222 43),(R Z7717 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2978⟩,⟨⟨(R u14 Z471 14),(R Z5006 u93 93),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1575,Z6438,Z1575,Z1575⟩,(R u49 Z2490 49),Z3246⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5339,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R Z7106 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2647,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u70 Z1138 70) 94),(R Z5641 u90 90),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2059,Z7518,Z2059,Z2059⟩,Z2833⟩,⟨⟨(R u70 Z289 70),(R (R Z4676 u48 48) u112 112),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5868 u48 48) u112 112),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2240 107),Z7834,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u43 Z522 43),Z5198,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,Z6694,Z1591,Z1591⟩,(R u113 Z2517 113),Z3328⟩,⟨⟨Z932,Z5402,Z932,Z932⟩,⟨Z1873,Z7223,Z1873,Z1873⟩,(R Z2679 u124 124),Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R (R Z5693 u48 48) u112 112),Z1161,Z1161⟩,⟨(R Z2097 u112 112),(R Z7611 u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2856⟩,⟨⟨Z334,(R Z4771 u90 90),Z334,Z334⟩,⟨(R u92 Z1388 92),Z6176,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2309 45),(R u109 Z3134 109)⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5242 u48 48) u90 90) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1624 u93 93),Z6786,(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2552 113),Z3488⟩,⟨⟨Z983,(R (R Z5440 u90 90) u124 124),Z983,Z983⟩,⟨(R u109 Z1924 109),(R Z7282 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731,Z3710⟩⟩,⟨⟨⟨Z173,(R (R Z4296 u48 48) u112 112),Z173,Z173⟩,⟨(R Z1198 u88 88),(R (R Z5756 u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2196,(R (R Z7672 u64 64) u88 88),Z2196,Z2196⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z370 16),(R (R Z4897 u48 48) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),Z6342,(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,(R u109 Z2328 109),(R u94 Z3199 94)⟩,⟨⟨Z750,(R Z5289 u124 124),Z750,Z750⟩,⟨Z1755,Z6832,Z1755,Z1755⟩,(R u113 Z2602 113),Z3547⟩,⟨⟨(R u92 Z1017 92),(R (R Z5510 u90 90) u93 93),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1981,(R Z7423 u88 88),Z1981,Z1981⟩,Z2774,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z5597 u90 90),Z1091,Z1091⟩,⟨Z2041,Z7484,Z2041,Z2041⟩,Z2816⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1226,(R (R Z5846 u48 48) u112 112),Z1226,Z1226⟩,⟨(R u107 Z2226 107),(R Z7731 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u14 Z477 14),(R (R Z5031 u48 48) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1579,(R Z6462 u88 88),Z1579,Z1579⟩,(R u49 Z2505 49),Z3261⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5352 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),(R Z7171 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2654,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1149,(R (R (R Z5646 u48 48) u90 90) u112 112),Z1149,Z1149⟩,⟨(R Z2075 u48 48),Z7555,(R Z2075 u48 48),(R Z2075 u48 48)⟩,Z2837⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (R (R Z4698 u48 48) u112 112) u124 124),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1327,Z5976,Z1327,Z1327⟩,⟨(R u43 Z2245 43),Z7843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z542 107),(R Z5211 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1605,(R Z6708 u64 64),Z1605,Z1605⟩,Z2522,Z3439⟩,⟨⟨Z941,(R (R Z5410 u48 48) u112 112),Z941,Z941⟩,⟨Z1879,(R Z7231 u88 88),Z1879,Z1879⟩,(R u49 Z2688 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4103 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5701 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7632 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2867⟩,⟨⟨Z343,(R Z4815 u93 93),Z343,Z343⟩,⟨(R u92 Z1393 92),Z6225,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u109 Z2314 109),(R u109 Z3145 109)⟩,⟨⟨(R u92 Z611 92),(R (R Z5253 u48 48) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u94 (R u92 Z1652 92) 94),(R Z6792 u64 64),(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,(R u113 Z2556 113),Z3495⟩,⟨⟨Z988,Z5453,Z988,Z988⟩,⟨Z1939,(R Z7291 u64 64),Z1939,Z1939⟩,Z2750,Z3716⟩⟩,⟨⟨⟨Z177,(R (R Z4352 u48 48) u112 112),Z177,Z177⟩,⟨Z1205,(R (R Z5779 u48 48) u112 112),Z1205,Z1205⟩,⟨Z2203,(R (R Z7677 u64 64) u88 88),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨Z386,Z4928,Z386,Z386⟩,⟨(R Z1488 u30 30),Z6352,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u45 Z2337 45),(R u94 Z3204 94)⟩,⟨⟨(R Z773 u80 80),(R (R Z5303 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1772,(R Z6862 u64 64),Z1772,Z1772⟩,(R u113 Z2612 113),Z3566⟩,⟨⟨(R u92 Z1029 92),(R (R Z5527 u48 48) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u70 Z1988 70),(R Z7430 u88 88),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2778,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R (R (R Z5620 u48 48) u90 90) u112 112),Z1096,Z1096⟩,⟨Z2047,Z7490,Z2047,Z2047⟩,Z2820⟩,⟨⟨(R u65 Z233 65),(R (R Z4604 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1258,(R (R Z5856 u48 48) u112 112),Z1258,Z1258⟩,⟨(R u107 Z2230 107),Z7806,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5044 u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1583,(R Z6486 u88 88),Z1583,Z1583⟩,(R u113 Z2509 113),Z3294⟩,⟨⟨Z883,(R (R (R Z5368 u48 48) u93 93) u112 112),Z883,Z883⟩,⟨Z1850,Z7195,Z1850,Z1850⟩,Z2666,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3954 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1153,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1153,Z1153⟩,⟨Z2081,(R Z7576 u88 88),Z2081,Z2081⟩,Z2841⟩,⟨⟨Z310,(R (R Z4704 u48 48) u112 112),Z310,Z310⟩,⟨Z1360,Z6110,Z1360,Z1360⟩,⟨(R u107 Z2270 107),(R Z7850 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z551 107),(R Z5222 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1615,Z6749,Z1615,Z1615⟩,(R u49 Z2528 49),Z3455⟩,⟨⟨Z959,(R Z5420 u93 93),Z959,Z959⟩,⟨Z1886,Z7240,Z1886,Z1886⟩,(R u113 Z2712 113),Z3682⟩⟩,⟨⟨⟨Z141,(R Z4202 u90 90),Z141,Z141⟩,⟨Z1187,(R Z5721 u93 93),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7639 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2878⟩,⟨⟨Z347,(R (R Z4844 u48 48) u112 112),Z347,Z347⟩,⟨Z1412,Z6298,Z1412,Z1412⟩,(R u109 Z2320 109),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R Z5263 u48 48) u93 93) u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575,Z3506⟩,⟨⟨Z993,(R (R Z5476 u48 48) u112 112),Z993,Z993⟩,⟨(R Z1965 u6 6),Z7406,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2758,Z3733⟩⟩,⟨⟨⟨Z182,Z4418,Z182,Z182⟩,⟨Z1210,(R (R Z5802 u48 48) u112 112),Z1210,Z1210⟩,⟨(R u43 Z2210 43),(R Z7682 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2950⟩,⟨⟨(R u65 Z434 65),(R (R Z4947 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1560 94),(R Z6402 u88 88),(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u109 Z2361 109),(R Z3234 u64 64)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z5307 u124 124),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1779,(R Z6883 u64 64),Z1779,Z1779⟩,(R u113 Z2617 113),Z3574⟩,⟨⟨(R Z1038 u88 88),(R Z5541 u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2017,Z7439,Z2017,Z2017⟩,Z2783,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R (R Z5572 u48 48) u112 112),Z1056,Z1056⟩,⟨Z2023,Z7466,Z2023,Z2023⟩,Z2790⟩,⟨⟨Z188,(R (R Z4493 u48 48) u112 112),Z188,Z188⟩,⟨Z1216,(R (R Z5823 u48 48) u112 112),Z1216,Z1216⟩,⟨(R u43 Z2216 43),Z7706,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2962⟩,⟨⟨Z455,Z4996,Z455,Z455⟩,⟨Z1572,Z6426,Z1572,Z1572⟩,(R u109 (R u107 Z2419 107) 109),Z3239⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5333,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u43 Z1789 43),(R Z7081 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2639,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1121 u6 6) u30 30),(R (R (R Z5633 u48 48) u90 90) u112 112),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨Z2053,(R Z7510 u88 88),Z2053,Z2053⟩,Z2828⟩,⟨⟨(R u70 Z283 70),(R (R Z4673 u48 48) u112 112),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5865 u48 48) u112 112),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2237 107),Z7818,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5050 u48 48) u112 112),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1588,Z6638,Z1588,Z1588⟩,(R u113 Z2514 113),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z908,(R (R Z5392 u48 48) u112 112),Z908,Z908⟩,⟨Z1864,(R Z7215 u88 88),Z1864,Z1864⟩,(R Z2676 u124 124),Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z5675 u48 48) u112 112),Z1158,Z1158⟩,⟨Z2091,(R Z7587 u64 64),Z2091,Z2091⟩,Z2850⟩,⟨⟨Z331,(R (R Z4746 u48 48) u112 112),Z331,Z331⟩,⟨(R Z1384 u28 28),Z6138,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2300 45),(R u45 Z3121 45)⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨(R Z1620 u93 93),Z6780,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u113 Z2549 113),Z3463⟩,⟨⟨Z979,(R Z5435 u90 90),Z979,Z979⟩,⟨(R u45 Z1892 45),Z7270,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3694⟩⟩,⟨⟨⟨Z166,(R (R Z4236 u48 48) u112 112),Z166,Z166⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5744 u48 48) u93 93) u112 112) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,(R Z7664 u88 88),Z2177,Z2177⟩,(R Z2891 u88 88)⟩,⟨⟨Z359,(R (R Z4894 u48 48) u112 112),Z359,Z359⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),Z6318,(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,(R u109 Z2325 109),(R u94 Z3193 94)⟩,⟨⟨(R (R u14 (R Z696 u6 6) 14) u30 30),Z5276,(R (R u14 (R Z696 u6 6) 14) u30 30),(R (R u14 (R Z696 u6 6) 14) u30 30)⟩,⟨Z1742,(R Z6824 u88 88),Z1742,Z1742⟩,(R u49 Z2588 49),Z3533⟩,⟨⟨Z1002,(R (R Z5501 u48 48) u112 112),Z1002,Z1002⟩,⟨(R u70 Z1973 70),Z7415,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2771,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R (R Z5580 u48 48) u112 112),Z1078,Z1078⟩,⟨Z2034,(R Z7478 u64 64),Z2034,Z2034⟩,Z2797⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4533 u48 48) u93 93) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1221,(R (R Z5838 u48 48) u112 112),Z1221,Z1221⟩,⟨(R u43 Z2223 43),(R Z7722 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨(R u14 Z472 14),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1576,Z6440,Z1576,Z1576⟩,(R u49 Z2495 49),Z3255⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5343 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z7117 u64 64) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2648,Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1140 70),(R (R (R Z5643 u48 48) u90 90) u112 112),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,(R Z7521 u64 64),Z2061,Z2061⟩,Z2834⟩,⟨⟨(R u70 Z292 70),(R (R Z4694 u48 48) u112 112),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1315,(R Z5869 u124 124),Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z7836 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z528 43),(R (R Z5203 u48 48) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1592,(R Z6697 u64 64),Z1592,Z1592⟩,(R u113 Z2518 113),Z3337⟩,⟨⟨(R Z933 u90 90),(R (R Z5403 u48 48) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1875,Z7225,Z1875,Z1875⟩,(R Z2680 u124 124),Z3671⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1162,(R (R Z5698 u48 48) u112 112),Z1162,Z1162⟩,⟨(R Z2099 u112 112),(R Z7617 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2859⟩,⟨⟨Z335,(R (R Z4779 u48 48) u112 112),Z335,Z335⟩,⟨(R u92 Z1389 92),Z6182,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 Z2311 45),(R u109 Z3137 109)⟩,⟨⟨(R u92 Z599 92),(R Z5246 u90 90),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1625,Z6788,Z1625,Z1625⟩,(R u113 Z2553 113),Z3489⟩,⟨⟨Z984,(R Z5441 u90 90),Z984,Z984⟩,⟨(R u109 Z1925 109),Z7285,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734,Z3712⟩⟩,⟨⟨⟨Z174,(R (R Z4349 u48 48) u112 112),Z174,Z174⟩,⟨(R Z1199 u88 88),(R (R Z5763 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,(R Z7673 u88 88),Z2197,Z2197⟩,(R u113 Z2924 113)⟩,⟨⟨Z372,Z4921,Z372,Z372⟩,⟨Z1477,Z6344,Z1477,Z1477⟩,(R u45 Z2334 45),(R u94 Z3200 94)⟩,⟨⟨Z761,(R (R Z5293 u48 48) u112 112),Z761,Z761⟩,⟨Z1756,Z6835,Z1756,Z1756⟩,(R u113 Z2603 113),Z3553⟩,⟨⟨(R u92 Z1023 92),(R (R (R Z5516 u48 48) u90 90) u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u70 Z1982 70),(R Z7426 u88 88),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2775,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),(R (R (R (R Z5603 u48 48) u90 90) u93 93) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2043,(R Z7485 u64 64),Z2043,Z2043⟩,Z2817⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4570 u48 48) u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1227,(R (R Z5853 u48 48) u112 112),Z1227,Z1227⟩,⟨(R u107 Z2227 107),(R Z7732 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u14 Z478 14),(R (R Z5037 u48 48) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1580,(R Z6466 u88 88),Z1580,Z1580⟩,(R u113 Z2506 113),Z3262⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5358 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z7188,Z1833,Z1833⟩,Z2660,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1150,(R (R Z5647 u90 90) u124 124),Z1150,Z1150⟩,⟨Z2076,(R Z7567 u88 88),Z2076,Z2076⟩,Z2838⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R (R (R Z4699 u48 48) u112 112) u124 124),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5978,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2246 43),(R Z7845 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u107 Z545 107),Z5216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1606,Z6735,Z1606,Z1606⟩,(R u49 Z2523 49),Z3451⟩,⟨⟨Z954,(R (R Z5411 u48 48) u112 112),Z954,Z954⟩,⟨Z1883,(R Z7234 u88 88),Z1883,Z1883⟩,(R u49 Z2699 49),Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4104 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1168,Z1168⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7635 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2869⟩,⟨⟨Z344,(R (R Z4821 u48 48) u112 112),Z344,Z344⟩,⟨(R u92 Z1394 92),Z6226,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 Z2315 109),Z3158⟩,⟨⟨(R Z613 u80 80),Z5257,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1658 92),(R Z6794 u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u113 Z2557 113),Z3496⟩,⟨⟨Z989,(R (R (R Z5459 u48 48) u93 93) u112 112),Z989,Z989⟩,⟨Z1943,(R Z7292 u64 64),Z1943,Z1943⟩,Z2754,Z3718⟩⟩,⟨⟨⟨Z178,Z4374,Z178,Z178⟩,⟨Z1206,(R (R (R Z5780 u48 48) u112 112) u124 124),Z1206,Z1206⟩,⟨Z2204,(R Z7678 u88 88),Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨(R u70 Z392 70),Z4931,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1489 u30 30),(R Z6356 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 (R u14 Z2338 14) 45),Z3205⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5304 u48 48) u112 112) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,(R Z6868 u64 64),Z1774,Z1774⟩,(R u113 Z2613 113),Z3569⟩,⟨⟨(R u92 Z1030 92),Z5531,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u70 Z1989 70),(R Z7431 u88 88),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2780,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,(R Z5621 u90 90),Z1099,Z1099⟩,⟨Z2048,(R Z7500 u64 64),Z2048,Z2048⟩,Z2821⟩,⟨⟨(R u65 Z237 65),(R (R Z4630 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1266,(R Z5857 u124 124),Z1266,Z1266⟩,⟨(R u107 Z2232 107),Z7810,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z507 u78 78),Z5046,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1584,(R (R Z6492 u64 64) u88 88),Z1584,Z1584⟩,(R u113 Z2510 113),Z3299⟩,⟨⟨Z894,(R Z5372 u93 93),Z894,Z894⟩,⟨Z1853,Z7197,Z1853,Z1853⟩,Z2667,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3955 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,(R Z5659 u93 93),Z1154,Z1154⟩,⟨Z2082,(R (R Z7577 u64 64) u88 88),Z2082,Z2082⟩,Z2843⟩,⟨⟨Z320,(R (R Z4706 u48 48) u112 112),Z320,Z320⟩,⟨Z1371,Z6112,Z1371,Z1371⟩,(R u107 Z2272 107),(R u45 Z3111 45)⟩,⟨⟨(R u107 Z554 107),Z5223,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1616,Z6757,Z1616,Z1616⟩,(R u49 Z2529 49),Z3456⟩,⟨⟨Z960,(R (R Z5426 u48 48) u112 112),Z960,Z960⟩,⟨Z1887,Z7246,Z1887,Z1887⟩,(R u113 Z2713 113),Z3683⟩⟩,⟨⟨⟨Z151,Z4216,Z151,Z151⟩,⟨Z1190,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7640 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2883⟩,⟨⟨Z348,(R (R (R Z4854 u48 48) u93 93) u112 112),Z348,Z348⟩,⟨(R u92 Z1444 92),Z6300,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u109 Z2321 109),(R Z3183 u30 30)⟩,⟨⟨(R u45 Z634 45),(R Z5267 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6806 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2576 49),Z3521⟩,⟨⟨Z995,(R (R Z5489 u48 48) u112 112),Z995,Z995⟩,⟨(R Z1966 u6 6),Z7409,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2760,Z3735⟩⟩,⟨⟨⟨Z184,(R (R (R Z4449 u48 48) u90 90) u112 112),Z184,Z184⟩,⟨Z1211,(R (R Z5807 u48 48) u112 112),Z1211,Z1211⟩,⟨(R u43 Z2211 43),(R Z7683 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2956⟩,⟨⟨(R u65 Z437 65),(R Z4953 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R Z6404 u88 88),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,(R u109 Z2363 109),(R Z3235 u64 64)⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5310 u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1780,Z7051,Z1780,Z1780⟩,Z2626,Z3575⟩,⟨⟨Z1042,(R (R Z5546 u48 48) u112 112),Z1042,Z1042⟩,⟨Z2018,Z7440,Z2018,Z2018⟩,Z2784,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24134 ok24134)
