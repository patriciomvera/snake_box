import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s34702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 139651399532616) (lf 5302181895) (lf 5302181895)) (node (lf 136904835899593) (lf 792721504877281294) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654337392778) (lf 105563317338136) (lf 128654337392778) (lf 128654337392778)) (node (lf 131955221397648) (lf 1135020364117164108) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974385) (lf 1062942981286101034) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 136352529055772) (lf 26939175854093) (lf 26939175854093)) (node (lf 1378164161560985618) (lf 1144006672784883740) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711885001) (lf 116011094638640) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 138549069316126) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1099008064067895404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 9371810759746200797200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512009) (lf 138552693194836) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 7449485355) (lf 9150449835259330035736) (lf 7449485355) (lf 7449485355)) (node (lf 8117540287063797563540) (lf 950340894362599432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194289) (lf 882806692772347960) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715087) (lf 954870333990141982) (lf 10805715087) (lf 10805715087)) (node (lf 16443220153) (lf 1080969471201902620) (lf 16443220153) (lf 16443220153)) (node (lf 1810635) (lf 14966833214) (lf 1810635) (lf 1810635)) (node (lf 1121530463204868280) (lf 8781695105466144456742) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7969822190145161576584) (lf 131954482479180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 9150593953745941037086) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 792721504743063564) (lf 7047258149) (lf 7047258149)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 9372062961325334003728) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 9150485886046581620800) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 93468420816916) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946296333) (lf 89620398440472) (lf 1946296333) (lf 1946296333)) (node (lf 7449600015) (lf 9371873814539030609944) (lf 7449600015) (lf 7449600015)) (node (lf 1777875) (lf 950360685974847502) (lf 1777875) (lf 1777875)) (node (lf 13724936103172250681444) (lf 1071984265401319528) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 138546787221532) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 747685508200841224) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 134151828045866) (lf 2072701) (lf 2072701))) (node (node (lf 1279072873654419468) (lf 1135043458626453624) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7121298999747529801888) (lf 7600923341861002149928) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7986864231) (lf 90169349013516) (lf 7986864231) (lf 7986864231)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 86871619387416) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165199) (lf 9371900858127027437632) (lf 13893165199) (lf 13893165199)) (node (lf 7449960527) (lf 1044925284241702948) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080497671) (lf 1008913529116033048) (lf 2080497671) (lf 2080497671)) (node (lf 35737416572945) (lf 86866519113756) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973385289) (lf 950357388916310052) (lf 5973385289) (lf 5973385289)) (node (lf 16980549845) (lf 6789167521225479897124) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 16912449603) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120665752) (lf 1144046255204073500) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1826975) (lf 6789149491433807593480) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 134152230699056) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 927820693310242832) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 9298239969427482083368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1044938477039058956) (lf 66528037642281) (lf 66528037642281)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 16643981388) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 1098966279539032078) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 2885984269) (lf 116558433779736) (lf 2885984269) (lf 2885984269)) (node (lf 679955) (lf 1144052852273938508) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 828759099197292592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1224988445433233416) (lf 756694358199435294) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685090995) (lf 13825064988) (lf 12685090995) (lf 12685090995)) (node (lf 761931) (lf 116011094655026) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 93469628776486) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84628054252196339615170568) (lf 1144019869408149568) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2072765) (lf 7600923336363444011038) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 720654015100207116) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 134153170223166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 927820693310636048) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143177) (lf 138553498501216) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 747685509006147604) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 107212047613968) (lf 11476770955) (lf 11476770955)) (node (lf 4228259855) (lf 8265042148516679974936) (lf 4228259855) (lf 4228259855)) (node (lf 729171) (lf 950367282642059272) (lf 729171) (lf 729171)) (node (lf 16175145137) (lf 12349341752) (lf 16175145137) (lf 16175145137))) (node (node (lf 97317584773261) (lf 1144021518340046878) (lf 97317584773261) (lf 97317584773261)) (node (lf 12684927125) (lf 109956263641116) (lf 12684927125) (lf 12684927125)) (node (lf 1826971) (lf 1071986467847127148) (lf 1826971) (lf 1826971)) (node (lf 8389615723) (lf 8707655929791062081578) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 954876381639639118) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 9372062969021915398174) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 855771899526365196) (lf 15906709733) (lf 15906709733)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 10200776728) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285601153036) (lf 1008911876090331200) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135039063399416036) (lf 855787293226024980) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000833945388945089052676) (lf 10939990040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 925745) (lf 9371900836136794882072) (lf 925745) (lf 925745)) (node (lf 1777815) (lf 950349691261059092) (lf 1777815) (lf 1777815)) (node (lf 139104933028083) (lf 1099008062188847212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405189058732695576) (lf 1135020364117164060) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8389369885) (lf 1044923083607834632) (lf 8389369885) (lf 8389369885)) (node (lf 1711436586065690716) (lf 882808892869345328) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777399822) (lf 7084234350616960499728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194036617376) (lf 9298023796645367906344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257831) (lf 6789167508031340363788) (lf 15638257831) (lf 15638257831)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 8264852997332330070040) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 9150666030031676768320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 792724804620124198) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87420906365063) (lf 107212987154460) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 1080950779503951900) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967257) (lf 950367284521107492) (lf 8120967257) (lf 8120967257)) (node (lf 8121147507) (lf 6789194542823244169252) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080579607) (lf 17046683715) (lf 2080579607) (lf 2080579607)) (node (lf 12685041835) (lf 92369580261406) (lf 12685041835) (lf 12685041835)) (node (lf 1585320401457348696) (lf 846770197561163784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884494345342271550) (lf 12617973816) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454623) (lf 1134986279256293392) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 113262583201856) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820840) (lf 104463000387596) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 138548129792016) (lf 15369314469) (lf 15369314469)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 6494001589552452780046) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315267621) (lf 138548666662936) (lf 7315267621) (lf 7315267621)) (node (lf 1728659) (lf 9372081009808703979598) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 1062946279820984368) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79724190736521) (lf 13087522846) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041829) (lf 16643981340) (lf 12685041829) (lf 12685041829)) (node (lf 1007699) (lf 1062965522885083192) (lf 1007699) (lf 1007699)) (node (lf 13872496542763149099064) (lf 8560081975002093977638) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 101715631349911) (lf 109964249628744) (lf 101715631349911) (lf 101715631349911)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 78074720927756) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 129757942218856) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 1143993478645645328) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 139654083887216) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 103364831641620) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 13624270987) (lf 13624270987)) (node (lf 2886000655) (lf 1008889885857775640) (lf 2886000655) (lf 2886000655)) (node (lf 680007) (lf 122606285062156) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 134153036365940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 12886237248) (lf 10805715081) (lf 10805715081)) (node (lf 846777896962130068) (lf 1117002666804314140) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2056347) (lf 6124949611188743929864) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 1044938479052324906) (lf 16980599027) (lf 16980599027))) (node (node (lf 1302683) (lf 1144030866671910996) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 116559507521576) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 1071944681640542220) (lf 16443613413) (lf 16443613413)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 927825091356753944) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556295) (lf 1144019866924712000) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 127553281785876) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9664831626) (lf 878307490654584856) (lf 9664831626) (lf 9664831626)) (node (lf 4362477585) (lf 9298239960631389061144) (lf 4362477585) (lf 4362477585)) (node (lf 2023647) (lf 1071972719723921428) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 16375873652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981044251920580612) (lf 16107044931) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 1117009263874179100) (lf 16711688377) (lf 16711688377)) (node (lf 138553499295956) (lf 6125057697579801018376) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664527069) (lf 1098981674983522352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282391) (lf 9297843639466133225488) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 9298059825442386935848) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 6789194529629104635916) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16175079631) (lf 9372062987713613070400) (lf 16175079631) (lf 16175079631)) (node (lf 140203773485263) (lf 1098969579281874982) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955783) (lf 109964249595932) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995911824) (lf 11274616860) (lf 105564995911824) (lf 105564995911824)) (node (lf 8120901657) (lf 1098994318561935396) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 8707655926492527198244) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 105564055633984) (lf 10268893331) (lf 10268893331)) (node (lf 12819194011) (lf 105563719991326) (lf 12819194011) (lf 12819194011)) (node (lf 15101272225) (lf 8560081958509419560968) (lf 15101272225) (lf 15101272225)) (node (lf 1148555359906676926) (lf 882809993186279486) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123708011454609) (lf 711647911062257680) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 8781713105571002810380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 127004935774343) (lf 7600923328666862616592) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527523827993837576) (lf 139651802185806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 8707655914397899292686) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1351139265060618252) (lf 7600923333064909127704) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 102762089264516544363790356) (lf 9372026969911710318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 1044932980823097394) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417992841) (lf 900827138461597726) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443138213) (lf 105558217064476) (lf 16443138213) (lf 16443138213)) (node (lf 1007643) (lf 129756533588076) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933496) (lf 101166210285606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6789122479188201341064) (lf 1135017070347386952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114341567) (lf 7822347315643144585246) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 134156257230956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9150666003643397701648) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 900825483691229248) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 1098966279941685268) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1155085) (lf 1155085)) (node (lf 7449436175) (lf 1143997876692156440) (lf 7449436175) (lf 7449436175)) (node (lf 974919) (lf 14161117196) (lf 974919) (lf 974919)) (node (lf 68727329415253) (lf 1062957274937262148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 1597516) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675118133396) (lf 116553870311452) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510321741) (lf 720654014831771656) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 12617859114) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 138549740404776) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 6493992581253686394892) (lf 16443547813) (lf 16443547813)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 1116976278524887064) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322920488879339945998) (lf 9371873836529263165504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523751535) (lf 765702107344224292) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080514063) (lf 107212584878104) (lf 2080514063) (lf 2080514063)) (node (lf 3288670225) (lf 756691601501437980) (lf 3288670225) (lf 3288670225)) (node (lf 2023575) (lf 1310803) (lf 2023575) (lf 2023575)) (node (lf 16712114405) (lf 8560036937906308562980) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408787) (lf 16643981379) (lf 14295408787) (lf 14295408787)) (node (lf 106115288604825) (lf 1135030259721961500) (lf 106115288604825) (lf 106115288604825)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271)) (node (lf 1139548161054572732) (lf 8707908134668730171440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140627843104910) (lf 9663905808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9371873823335123632168) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 97865930522636) (lf 66527500755017) (lf 66527500755017)) (lf 3162419))) (node (node (node (lf 79791760605869320014209030) (lf 3277175) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118009301034123400) (lf 7822176175558769311768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15101141137) (lf 8855392028460266979400) (lf 15101141137) (lf 15101141137)) (node (lf 1080995317913796814) (lf 828755800662409258) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394321764490) (lf 116559171977244) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1080969475564830864) (lf 927833887449874460) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14564368537) (lf 1062965521677123622) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 101166076067876) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 855787295240175770) (lf 116558836432926) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1062957276816310340) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079184) (lf 7084306408210998558736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 123158724870216) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 81373390077966) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 14227767372) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899561) (lf 103364831592462) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288686629) (lf 109961363914776) (lf 3288686629) (lf 3288686629)) (node (lf 131956429406352) (lf 1117015860944044108) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 1098971778305130538) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 138551552344092) (lf 26939175854089) (lf 26939175854089)) (node (lf 1378164161560985618) (lf 12885426204) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 14564270233) (lf 122608164405296) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393785) (lf 8781695104366632828964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428896601853558792) (lf 1135012670153392192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372394033306) (lf 139648580960286) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1876163) (lf 8781695088973470040072) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 15839232108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 900799095412162576) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638012101) (lf 139652204838996) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 4228259879) (lf 9298023787849274884120) (lf 4228259879) (lf 4228259879)) (node (lf 9003002018649834406036) (lf 950349690455752712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 1044936279357980728) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879456911) (lf 1080971123556745246) (lf 11879456911) (lf 11879456911)) (node (lf 12416491669) (lf 1116998268757737500) (lf 12416491669) (lf 12416491669)) (node (lf 2056413) (lf 1062965523690389572) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 136352529055820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356228145) (lf 9371954882630858309662) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 801728703997820940) (lf 7852630117) (lf 7852630117)) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 9372080975723843518480) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153092) (lf 9298059838636526469184) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630988) (lf 846773496901402644) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143965709) (lf 107212584484888) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 8265096191712208519192) (lf 1450033) (lf 1450033)) (node (lf 1827033) (lf 116011094360078) (lf 1827033) (lf 1827033)) (node (lf 13724918087124272316500) (lf 1099005863165591656) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 139646433067036) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 765699906710355976) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 8560118009296671146032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 8265006128515753967656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 846767998806310924) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 7084261376612771282968) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714383) (lf 8855446067257749012544) (lf 16040714383) (lf 16040714383)) (node (lf 8523735143) (lf 1062939682751217700) (lf 8523735143) (lf 8523735143))) (node (node (lf 5301854223) (lf 1080971123154092056) (lf 5301854223) (lf 5301854223)) (node (lf 62126769446953) (lf 927828389891653660) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901717) (lf 950360687451242532) (lf 8120901717) (lf 8120901717)) (node (lf 16443547861) (lf 846770199440212004) (lf 16443547861) (lf 16443547861))) (node (node (lf 954846693886673028) (lf 16913031292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341491) (lf 1135043453861691420) (lf 12819341491) (lf 12819341491)) (node (lf 1843297) (lf 846767998537875464) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 12617924658) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863954585) (lf 1008885487810871312) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115941660810297348) (lf 9298275998224501112872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 1062952875548573708) (lf 62129453998121) (lf 62129453998121)) (lf 3309881)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 16912449612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 10738581518) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315218469) (lf 123155503644696) (lf 7315218469) (lf 7315218469)) (node (lf 1745107) (lf 8855392031758801862734) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 103365905481776) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225005488064806924) (lf 10603487262) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12416606373) (lf 14227767324) (lf 12416606373) (lf 12416606373)) (node (lf 1007709) (lf 1062965522482430002) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164280) (lf 6789194543922755797030) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832560988168) (lf 1144019866924638272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980123837) (lf 7822284265248361283614) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 846754804666581004) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1008885487811264528) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 139653010145376) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 765699907515662356) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 9663963152) (lf 13624254603) (lf 13624254603)) (node (lf 7449600049) (lf 9298059816646293913624) (lf 7449600049) (lf 7449600049)) (node (lf 729159) (lf 1044951121154342920) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 107764757299268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 900827139132686376) (lf 10805715085) (lf 10805715085)) (node (lf 16443220133) (lf 927851479636181020) (lf 16443220133) (lf 16443220133)) (node (lf 2056403) (lf 1099008065611399276) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 96768432144426) (lf 8523833459) (lf 8523833459))) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028272) (lf 105564391079976) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 882793497290637324) (lf 16443580645) (lf 16443580645)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 864774695634042904) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 1080969471202000960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135039063399416036) (lf 1062952876085444628) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 10201096216) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362477609) (lf 9150593950447406153752) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 116011094409236) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 15839002732) (lf 16712114419) (lf 16712114419))) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405189058262794264) (lf 1144027563506122780) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101305045) (lf 1062937482117349384) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 1044938479454978096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777367054) (lf 684626313297985552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869298094524989600) (lf 9371810772940340330536) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16577847527) (lf 846770197829599244) (lf 16577847527) (lf 16577847527)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222793) (lf 8855148807692109463576) (lf 101716705222793) (lf 101716705222793)) (node (lf 15101190345) (lf 9298239982621621616704) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735787) (lf 828753601639153702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431687) (lf 1335324) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607913) (lf 1116979577059786780) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288921) (lf 1044951123033391140) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 846773497975144484) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910023) (lf 17047249022) (lf 1677910023) (lf 1677910023)) (node (lf 12684976283) (lf 7084306415907579953182) (lf 12684976283) (lf 12684976283)) (node (lf 193520556818524) (lf 6789194527430081380360) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 107764488110136) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106113677861009) (lf 1143993478645252112) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182341) (lf 116561118134336) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807456308923179341512744) (lf 107761535320076) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 139647641436176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 131955220676686) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 846767998940528654) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267597) (lf 139648178307096) (lf 7315267597) (lf 7315267597)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 1071953479075741744) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88520417992845) (lf 864780749256523806) (lf 88520417992845) (lf 88520417992845)) (node (lf 12685041813) (lf 16912449564) (lf 12685041813) (lf 12685041813)) (node (lf 679963) (lf 14966784056) (lf 679963) (lf 679963)) (node (lf 136905775456441) (lf 96768163708966) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520954912905) (lf 954873085252239432) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 9371810767442782191646) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 720657313635139596) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 130857453863016) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 9298086833846011674640) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181279307) (lf 138555109113976) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 882793497827508244) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 11476885643) (lf 11476885643)) (node (lf 7449436199) (lf 1080947480969445400) (lf 7449436199) (lf 7449436199)) (node (lf 679959) (lf 116011094343692) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 1540256) (lf 2007157) (lf 2007157))) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (node (lf 1098981675520901284) (lf 1135017065582231580) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9224371956932425629850) (lf 6789032397843495747592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 1062952877561839658) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269907) (lf 1080987068958376032) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 123156577386536) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 1098966279404814348) (lf 15906676933) (lf 15906676933)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 7822347334334842257472) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554573168868) (lf 129752305074196) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9463480452) (lf 900809545872900120) (lf 9463480452) (lf 9463480452)) (node (lf 7583834161) (lf 9372026936926361485336) (lf 7583834161) (lf 7583834161)) (node (lf 1826967) (lf 122606553661476) (lf 1826967) (lf 1826967)) (node (lf 139104933028053) (lf 6494001601647080685604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416524441) (lf 1135023662652096540) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 6493992579054663139336) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 12617908272) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282383) (lf 9371630615761105649680) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 846773496364531724) (lf 15503777959) (lf 15503777959)) (lf 3326247))) (node (node (node (lf 79790579942186610048679940) (lf 3309941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123428) (lf 7084306412609045069848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101190289) (lf 9372081002112122585152) (lf 15101190289) (lf 15101190289)) (node (lf 140203773452495) (lf 11141382182) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 711647915559436422) (lf 5100560412) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131954281685160) (lf 864783491727163420) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101272277) (lf 14966620196) (lf 15101272277) (lf 15101272277)) (node (lf 13798732086666477846630) (lf 96768029491236) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 10671562903) (lf 107215269232704) (lf 10671562903) (lf 10671562903)) (node (lf 16845889707) (lf 109961766567966) (lf 16845889707) (lf 16845889707)) (node (lf 1013431976714764448) (lf 96766150443016) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148553160883421374) (lf 1071961177536184382) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 864779649745617040) (lf 9297870661063897497616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 138551351017536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 129751768203276) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 92370185240710) (lf 8855301925681393827856) (lf 92370185240710) (lf 92370185240710)) (node (lf 12101532535098123534344) (lf 123159530176596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742795) (lf 1071960074937548814) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288686631) (lf 7822284261949826400280) (lf 3288686631) (lf 3288686631)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 1062947379332612146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015049) (lf 89620801486878) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443138197) (lf 927847081589604380) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608356753915930) (lf 134154580099188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521802424) (lf 1071960076548161574) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969714099905612644488) (lf 1144024269602144328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117023) (lf 9298086841542593069086) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 738678309214519308) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 134156391448686) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 9298239956233342550032) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 7600959383852160712768) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 10738630676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 15944059559947) (lf 15944059559947)) (node (lf 4228177935) (lf 7822347312344609701912) (lf 4228177935) (lf 4228177935)) (node (lf 581655) (lf 14966423564) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 1098986071956291652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82814444134824463330082835) (lf 13826023502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098981675520786580) (lf 123151745384476) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8389402717) (lf 78074452492296) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 104465013653546) (lf 2089211) (lf 2089211))) (node (node (lf 1279072873654468628) (lf 1117024662070427760) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557171361) (lf 139649252048936) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369543845) (lf 6789140486433576091660) (lf 15369543845) (lf 15369543845)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 1134990677302804504) (lf 128104984289447) (lf 128104984289447)) (node (lf 12322920488879339913230) (lf 8855392024062220468288) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 792723705108496420) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789811215) (lf 927831143637172248) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 10603446300) (lf 4362477585) (lf 4362477585)) (node (lf 9076798002143725928598) (lf 1728672) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114389) (lf 8781397866791225835556) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876933) (lf 16644595832) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184553) (lf 1144037459110920220) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 8781388844198808289288) (lf 1843423) (lf 1843423)) (node (lf 1139548160517701820) (lf 127555160834096) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140627843072142) (lf 864770297587531792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734143692805) (lf 9150539916047970631720) (lf 46734143692805) (lf 46734143692805)) (node (lf 57731273269289) (lf 846777894411108364) (lf 57731273269289) (lf 57731273269289)) (lf 3309875))) (node (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034107016) (lf 8264898033328603856920) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174882961) (lf 9150539933640156676168) (lf 16174882961) (lf 16174882961)) (node (lf 1144046262788374734) (lf 103365502828586) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927828394321764486) (lf 116561319460892) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1080969475564830864) (lf 954855485616750620) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272265) (lf 14161330214) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 1044938478649671716) (lf 17114783987) (lf 17114783987))) (node (node (lf 711652314142883974) (lf 1008913531800387648) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065187498) (lf 123155906297886) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 1044938476770623496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 13154877508) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453030032) (lf 756683907336044560) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6912811079) (lf 131954818023496) (lf 6912811079) (lf 6912811079)) (node (lf 128108608430249) (lf 738678309348737038) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 9664299024) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 15033172044) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 1044923084010487822) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288686605) (lf 10201169944) (lf 3288686605) (lf 3288686605)) (node (lf 131956429357200) (lf 1135030259721961548) (lf 131956429357200) (lf 131956429357200)) (node (lf 62129856946225) (lf 11409817642) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175837705) (lf 139646432731164) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466515) (lf 13422362652) (lf 1466515) (lf 1466515)) (node (lf 16711884953) (lf 14161412144) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 127554355527716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573011789929414664) (lf 1135014321366990912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581245) (lf 7379562407478526738462) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 15973449838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 9298059812248247402512) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 131956428636256) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 134149948997646) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 3288653839) (lf 9371810764144247308312) (lf 3288653839) (lf 3288653839)) (node (lf 9002984002601856041108) (lf 950360685572194312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 1062950677867495480) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316510998665) (lf 1134996726899245086) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187365) (lf 1135012667535654940) (lf 16443187365) (lf 16443187365)) (node (lf 1810587) (lf 1062977069569114216) (lf 1810587) (lf 1810587)) (node (lf 8523849851) (lf 6789194546121779052586) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 138551552344140) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 9298239963929923944478) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 828750301762093068) (lf 7315693637) (lf 7315693637)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 711652306021744664) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052438445024641036) (lf 9371846814931498893376) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091627) (lf 96766955749396) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5167521805) (lf 734173610880778264) (lf 5167521805) (lf 5167521805)) (node (lf 532529) (lf 8855392002071987912728) (lf 532529) (lf 532529)) (node (lf 1777863) (lf 950363984509779982) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 15570567272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 954876376337989660) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 792721504474628104) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 101166881374256) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960965571011592206) (lf 684626310076760080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305118368) (lf 8855301938875533361192) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 7379409281792660979736) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 9298167925027583557696) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927759) (lf 11007164452) (lf 7449927759) (lf 7449927759))) (node (node (lf 87420906365067) (lf 1135014318682636312) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 954849988058529820) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385241) (lf 116011094540324) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 8707628904894762926116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 1144050653250650140) (lf 12819341483) (lf 12819341483)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 1044938479991849016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910161) (lf 1080943082922541072) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 1098981672567603212) (lf 66527500509225) (lf 66527500509225)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 131951059927056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 17046683724) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 6493992582353198022670) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315218445) (lf 131951596797976) (lf 7315218445) (lf 7315218445)) (node (lf 1728707) (lf 9298113889528636407886) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 855780696961564720) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1225005488064806920) (lf 10940039198) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12416606357) (lf 15033171996) (lf 12416606357) (lf 12416606357)) (node (lf 761883) (lf 116011094704184) (lf 761883) (lf 761883)) (node (lf 13872496543863466033208) (lf 846773498109362214) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10330573028832560971784) (lf 1144021520621748288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 8855301933377975222302) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8707502790911056789516) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 130855037943876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1116971880478769168) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 136355548954736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 792721505279934484) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 9664225296) (lf 10403045515) (lf 10403045515)) (node (lf 7449485327) (lf 9371846792941266337816) (lf 7449485327) (lf 7449485327)) (node (lf 974937) (lf 1062965519663857672) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 127555966599272) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879456909) (lf 1080971124227833896) (lf 11879456909) (lf 11879456909)) (node (lf 16443220117) (lf 954873077803057180) (lf 16443220117) (lf 16443220117)) (node (lf 1728667) (lf 720652915320127496) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 101166478721066) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579283) (lf 1080980471888609364) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 109962437656616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 1044923083876270092) (lf 15638241477) (lf 15638241477)) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 900803493189877784) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601103884) (lf 1116998268757835840) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957302051044) (lf 12617678868) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 13087473688) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288670225) (lf 9371954879332323426328) (lf 3288670225) (lf 3288670225)) (node (lf 2023635) (lf 1044951121959649300) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 1099009161700474990) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509573) (lf 16107044899) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526441) (lf 1008922871206674460) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 1098966279136378888) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 1062952877964492848) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86441664369572064459407374) (lf 8855121781696298680336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 900812289551695912) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 8707628891700623392780) (lf 16040911047) (lf 16040911047)) (lf 3260709))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521225897) (lf 9150296712871999160344) (lf 128105521225897) (lf 128105521225897)) (node (lf 16174932169) (lf 9372026958916594040896) (lf 16174932169) (lf 16174932169)) (node (lf 140203907735783) (lf 103365234393126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124972175) (lf 1597468) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030800529) (lf 1134993975837704220) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901705) (lf 1062965521542905892) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 7010555471708161441828) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080563219) (lf 900825489529700416) (lf 2080563219) (lf 2080563219)) (node (lf 16845873323) (lf 7379454321087469649950) (lf 16845873323) (lf 16845873323)) (node (lf 193520556818520) (lf 846773496096096264) (lf 193520556818520) (lf 193520556818520)) (node (lf 1148555360443678942) (lf 129754720993336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863905425) (lf 86871082516496) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276696404162) (lf 123158187999296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 8707908114877520871436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 7379562399781945344016) (lf 6912548903) (lf 6912548903)) (node (lf 12101532535098123534404) (lf 136353267253326) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150666052579047833768) (lf 846770197963816974) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315169293) (lf 7379562404179991855128) (lf 7315169293) (lf 7315169293)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 1098975076840013872) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 97316511015053) (lf 878307491057238046) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443220147) (lf 17046683676) (lf 16443220147) (lf 16443220147)) (node (lf 1007691) (lf 116011631607876) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 846777896155938854) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349897) (lf 1008916280780783688) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523341855) (lf 7822320294045380313118) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 846758103201513484) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 134155988795496) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 9150593946049359642640) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996939) (lf 139654620758136) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 1044923084413141012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624500363) (lf 900827137522073616) (lf 13624500363) (lf 13624500363)) (node (lf 4228210703) (lf 1116976278525280280) (lf 4228210703) (lf 4228210703)) (node (lf 778311) (lf 122608164110348) (lf 778311) (lf 778311)) (node (lf 68727597867123) (lf 12751994942) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11879587985) (lf 13087801408) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675520901268) (lf 1144024264971190300) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810525) (lf 846753704886501384) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 1071960076816597034) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 1117015865977405536) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 131952670539816) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 10738565132) (lf 15906676901) (lf 15906676901)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1008889885857382424) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879339946054) (lf 9150512907644345892928) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 130851816718356) (lf 1957999) (lf 1957999))) (node (node (lf 9664831620) (lf 900827138058944536) (lf 9664831620) (lf 9664831620)) (node (lf 7583703057) (lf 9298275989428408090648) (lf 7583703057) (lf 7583703057)) (node (lf 2023623) (lf 14966816928) (lf 2023623) (lf 2023623)) (node (lf 16980582645) (lf 6789149506826970382372) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 16643981347) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 1144030862041055260) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 6789140484234552836104) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 104465416306736) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191075032088930599054) (lf 711647907975233552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1080956277062467624) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391789))) (node (node (node (lf 79791760605864921497911300) (lf 3342709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 7379454317788934766616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174932113) (lf 1080973869248512072) (lf 16174932113) (lf 16174932113)) (node (lf 9372026984762366017742) (lf 792727003643379754) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600770206283894702214) (lf 10939367452) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131953274978448) (lf 900812289282998300) (lf 131953274978448) (lf 131953274978448)) (node (lf 14564368585) (lf 950360687585460262) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 846777896021721124) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 12013887643) (lf 10603823134) (lf 12013887643) (lf 12013887643)) (node (lf 843877) (lf 846777894142672904) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 1098982775300456510) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008894837821472912) (lf 9371657637358869921808) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 139650862661696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 130851279847436) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 126455112851618) (lf 9150449830861283524624) (lf 126455112851618) (lf 126455112851618)) (node (lf 12101532535098123517960) (lf 131955623329876) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040960235) (lf 12617629710) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228259883) (lf 8265006119719660945432) (lf 4228259883) (lf 4228259883)) (node (lf 134704470204565) (lf 9372063005305799114848) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 11946688562) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 107212987531294) (lf 9731956873) (lf 9731956873)) (node (lf 12685090981) (lf 954868679756480540) (lf 12685090981) (lf 12685090981)) (node (lf 1827037) (lf 1728700) (lf 1827037) (lf 1827037)) (node (lf 9187586568371679461560) (lf 12617826342) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576596) (lf 116561319460940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 8855392005370522796062) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 747685508469276684) (lf 7852597349) (lf 7852597349)) (lf 3391763))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 9372026932528314974224) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053955576127045770) (lf 7822320312737077985344) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 6494001592850987663380) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946263563) (lf 1135014318145765392) (lf 1946263563) (lf 1946263563)) (node (lf 7449600039) (lf 9150512885654113337368) (lf 7449600039) (lf 7449600039)) (node (lf 974871) (lf 950340894765252622) (lf 974871) (lf 974871)) (node (lf 66528306045013) (lf 13154648132) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 131948912148508) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 720657313366704136) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 107763548586026) (lf 2056435) (lf 2056435))) (node (node (lf 1279072873654468620) (lf 1135039060579942512) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557105825) (lf 7379562412976084877352) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449944167) (lf 846766899294666764) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 1143997876691763224) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 9150539929242110165056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 828752502127525924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301739535) (lf 954870333587488792) (lf 5301739535) (lf 5301739535)) (node (lf 7583834161) (lf 864777994168942620) (lf 7583834161) (lf 7583834161)) (node (lf 1777753) (lf 1826976) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 91270471270436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235077) (lf 16912449571) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184537) (lf 1117024657037197340) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827023) (lf 90169080578056) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 129754184122416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 900799095143366672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042086981) (lf 9150593959243499175976) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 101164465455116) (lf 66528037642341) (lf 66528037642341)) (lf 3326259))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 9297915701458217795608) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 9371900862525073948744) (lf 16175079569) (lf 16175079569)) (node (lf 1144046262788341966) (lf 882798996190953514) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1187857) (lf 123158389325852) (lf 1187857) (lf 1187857)) (node (lf 168228701880338) (lf 1116985074618007580) (lf 168228701880338) (lf 168228701880338)) (node (lf 16711950553) (lf 14161362986) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 1062952877159186468) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187482) (lf 131951999451166) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1892581) (lf 12617580552) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1062977068025610344) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 9297915697060171284496) (lf 303139) (lf 303139)) (node (lf 4899528711) (lf 136352864600136) (lf 4899528711) (lf 4899528711)) (node (lf 136905372803301) (lf 747685508603494414) (lf 136905372803301) (lf 136905372803301)) (lf 3293509))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 16107044940) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 1071944681774759950) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267627) (lf 113259898847256) (lf 7315267627) (lf 7315267627)) (node (lf 696403) (lf 1144050653250650188) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 801737501433020464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035244958226898321416) (lf 139651063988252) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1990835) (lf 622620) (lf 1990835) (lf 1990835)) (node (lf 9150593986187708924056) (lf 14966718512) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528306077753) (lf 129753378816036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988180) (lf 1144019866924613667) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980123837) (lf 864777994974527518) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 16376103028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 9371846788543219826704) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 136354475212896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 738678309751390228) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 10403029131) (lf 10403029131)) (node (lf 7449485351) (lf 7822320290746845429784) (lf 7449485351) (lf 7449485351)) (node (lf 9003002017000365523092) (lf 116011094310920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177905) (lf 1098979474886524984) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731940489) (lf 1135014319085289502) (lf 9731940489) (lf 9731940489)) (node (lf 16443187349) (lf 1144019866924613660) (lf 16443187349) (lf 16443187349)) (node (lf 2056415) (lf 15570985064) (lf 2056415) (lf 2056415)) (node (lf 8389615731) (lf 846773498377797674) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080612379) (lf 139651063988300) (lf 2080612379) (lf 2080612379)) (node (lf 1441187619047669808) (lf 9298275992726942973982) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564549) (lf 103364831576076) (lf 7852564549) (lf 7852564549)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 756688302966538264) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124496039062568972) (lf 927847081589702720) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091621) (lf 101165002326036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167620109) (lf 10200834072) (lf 5167620109) (lf 5167620109)) (node (lf 401425) (lf 9150539907251877609496) (lf 401425) (lf 401425)) (node (lf 2023641) (lf 14966439950) (lf 2023641) (lf 2023641)) (node (lf 13724936103172250566740) (lf 1071986464424575084) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190509587) (lf 15033720928) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405158271937216536) (lf 1117005965339246620) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6241755165) (lf 103364831543304) (lf 6241755165) (lf 6241755165)) (node (lf 1711436586065756252) (lf 855787295105073200) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399830) (lf 83572547584016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 9150449844055423057960) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257863) (lf 6494019602851450667020) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532684431) (lf 9371954901322555981888) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 765703206855852070) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 1144021517937393688) (lf 113809185431691) (lf 113809185431691)) (node (lf 62126769446929) (lf 1008893184392282140) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288969) (lf 122608164306980) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 17046986878) (lf 1677910035) (lf 1677910035)) (node (lf 12819341467) (lf 1144052852273938460) (lf 12819341467) (lf 12819341467)) (node (lf 1585320401457348696) (lf 8781397851398063046664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 1062952878501363768) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954577) (lf 1116971880478375952) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 12885524544) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487820872) (lf 12617613324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 11342749829) (lf 136349106503696) (lf 11342749829) (lf 11342749829)) (node (lf 57729259987013) (lf 116562057658446) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 846766899428884494) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288637453) (lf 136349643374616) (lf 3288637453) (lf 3288637453)) (node (lf 1990867) (lf 9371900865823608832078) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992432) (lf 1044931881311469616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1225005488064790536) (lf 10603749406) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16443187379) (lf 16107044892) (lf 16443187379) (lf 16443187379)) (node (lf 680011) (lf 1044951124375568440) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 7010555472807673069606) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520954929289) (lf 109956263641123) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592287) (lf 9150449838557864919070) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 9002650696090946486284) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 134153572876356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 1134986279256686608) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 828750302298963988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 13087408144) (lf 11476787339) (lf 11476787339)) (node (lf 4228210727) (lf 954846689524023320) (lf 4228210727) (lf 4228210727)) (node (lf 729111) (lf 116009215295500) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 129754989854828) (lf 16846348531) (lf 16846348531))) (node (node (lf 97317584773257) (lf 12885426211) (lf 97317584773257) (lf 97317584773257)) (node (lf 16443023509) (lf 1080973869248479260) (lf 16443023509) (lf 16443023509)) (node (lf 2056395) (lf 6051162634893771505672) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 882808892466692138) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579275) (lf 1135023667417153620) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 11274911784) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241445) (lf 1062937482385784844) (lf 15638241445) (lf 15638241445)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 83567984214040) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 1135012667535753280) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 9002893894868871446548) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 79174300680324) (lf 864780748853870616) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583703081) (lf 9150666008041444212760) (lf 7583703081) (lf 7583703081)) (node (lf 1728663) (lf 1062965520469164052) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 15973220462) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182728842672787832836) (lf 16107462768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526425) (lf 1080980466318344220) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 10738532360) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 1071960077219250224) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014166282395) (lf 9150269686876188377104) (lf 105014166282395) (lf 105014166282395)) (node (lf 614467) (lf 7600959370658021179432) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 40134926016521) (lf 3195253) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 9297870665461944008728) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181585) (lf 9298276011418640646208) (lf 13893181585) (lf 13893181585)) (node (lf 140203907735759) (lf 1044926383753330726) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 107215269134364) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607889) (lf 1144001175226662940) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973286937) (lf 1071972720797663268) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 8560081973902582349860) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080563207) (lf 900827140743299136) (lf 2080563207) (lf 2080563207)) (node (lf 12819259563) (lf 9297915704756752678942) (lf 12819259563) (lf 12819259563)) (node (lf 15101304993) (lf 7010555456314998652936) (lf 15101304993) (lf 15101304993)) (node (lf 1148555360443547838) (lf 134152767569976) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454617) (lf 7084261372214724771856) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 131954281152576) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487591464) (lf 127552744914956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 864770298393133072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101460469257547055112) (lf 138552290541646) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052578913616040) (lf 93468018163726) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1351106279309082636) (lf 864774696439644184) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 102762974726248130400632900) (lf 9298239993616737894484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 11812470832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956877) (lf 900809546275553310) (lf 9731956877) (lf 9731956877)) (node (lf 12013838485) (lf 900825483422728220) (lf 12013838485) (lf 12013838485)) (node (lf 614427) (lf 127557510332520) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 8560118003799113007142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119309428072601) (lf 1080973874818842696) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575583) (lf 9298059819944828796958) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 7231790286609372577804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 130857722298476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 9371954874934276915216) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214667) (lf 139654889193596) (lf 5302214667) (lf 5302214667)) (node (lf 8389501035) (lf 1062937482922655764) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 107212048007184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449600043) (lf 1134990677303197720) (lf 7449600043) (lf 7449600043)) (node (lf 778263) (lf 9395920908) (lf 778263) (lf 778263)) (node (lf 66528306159701) (lf 1044942876427747396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6493974569610265067656) (lf 13423370312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098979476094877844) (lf 113254932774940) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 1098981674580869162) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279038238836817932) (lf 1135030264486920288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 136350717116456) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 6272631652368769122316) (lf 16443547845) (lf 16443547845)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222823) (lf 1080947480969052184) (lf 101716705222823) (lf 101716705222823)) (node (lf 12322848423038629232654) (lf 9298086860234290741312) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826572574799) (lf 747687708834709540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 89620398833688) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 9372062965723380514840) (lf 4362477609) (lf 4362477609)) (node (lf 1630359) (lf 129757338665068) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 846768000416923684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108257235091) (lf 16644333688) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 1080987063388209180) (lf 16711622809) (lf 16711622809)) (node (lf 1040479) (lf 846766899026231304) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703804) (lf 107763951239216) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140627843104918) (lf 756683904920027152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1144006672785178664) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (lf 3457325))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 756688305382555672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16175079625) (lf 8265096218100487585864) (lf 16175079625) (lf 16175079625)) (node (lf 1144046262788374758) (lf 801734202898137130) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927820697673220230) (lf 13086851100) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131954281685136) (lf 92364077334556) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885013) (lf 116011094556710) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 8560118002699601379364) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546515) (lf 954868685058244672) (lf 10671546515) (lf 10671546515)) (node (lf 16845791403) (lf 113260301500446) (lf 16845791403) (lf 16845791403)) (node (lf 942181) (lf 8560117987306438590472) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 12752224318) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079192) (lf 92368640737296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 134149814779916) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 9298023783451228373008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 136353669906516) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 104463134605326) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 3288686607) (lf 8855301930079440338968) (lf 3288686607) (lf 3288686607)) (node (lf 9003002018649834406084) (lf 9372081019704308629600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 103366442352696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97317584773263) (lf 954852741804097566) (lf 97317584773263) (lf 97317584773263)) (node (lf 12685090965) (lf 1008911876090232860) (lf 12685090965) (lf 12685090965)) (node (lf 1810643) (lf 1827004) (lf 1810643) (lf 1810643)) (node (lf 1121531562716496056) (lf 104464745218086) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7969822186296669536392) (lf 123158389325900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139650863194270) (lf 9371900839435329765406) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258181) (lf 765699906978791436) (lf 7047258181) (lf 7047258181)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 9298275985030361579536) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 8855337980866691924032) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 846770198366470164) (lf 7584194637) (lf 7584194637))) (node (node (lf 15944059559941) (lf 1144021517400522768) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449403407) (lf 9298086838244058185752) (lf 7449403407) (lf 7449403407)) (node (lf 103367511432038938879508502) (lf 950349690858405902) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 1062977066146562152) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 136347495530524) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 738678308946083848) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 127554758180906) (lf 2056427) (lf 2056427))) (node (node (lf 10478164980977407000588) (lf 1144046259834699888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288670369) (lf 864783492532666408) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274535) (lf 8707601870102859120652) (lf 7047274535) (lf 7047274535)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222821) (lf 6198817661073102192664) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714439) (lf 9298113881832055013440) (lf 16040714439) (lf 16040714439)) (node (lf 8523735147) (lf 103365100175396) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080497675) (lf 1008895936929988632) (lf 2080497675) (lf 2080497675)) (node (lf 7583703057) (lf 900806791724777500) (lf 7583703057) (lf 7583703057)) (node (lf 6510288981) (lf 950350791846445092) (lf 6510288981) (lf 6510288981)) (node (lf 16980549861) (lf 6494019616045590200356) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295441557) (lf 16912769148) (lf 14295441557) (lf 14295441557)) (node (lf 136901614182553) (lf 1135039055815114780) (lf 136901614182553) (lf 136901614182553)) (node (lf 2089183) (lf 6494001586253917896712) (lf 2089183) (lf 2089183)) (node (lf 1139544861982818492) (lf 130853695766576) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88521357598865) (lf 79169937702928) (lf 88521357598865) (lf 88521357598865)) (node (lf 46734412128261) (lf 9150666016837537234984) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642313) (lf 882808890453426188) (lf 66528037642313) (lf 66528037642313)) (lf 3178809))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (node (lf 15771984011) (lf 9371702677753190219800) (lf 15771984011) (lf 15771984011)) (node (lf 123159128375440) (lf 9372062992111659581512) (lf 123159128375440) (lf 123159128375440)) (node (lf 1144045712696983758) (lf 1044928582776586282) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9346855575561) (lf 131954482479132) (lf 9346855575561) (lf 9346855575561)) (node (lf 168232929878050) (lf 1134999473395925020) (lf 168232929878050) (lf 168232929878050)) (node (lf 15101272217) (lf 14966669354) (lf 15101272217) (lf 15101272217)) (node (lf 1144050661371822310) (lf 12617809956) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 31337759301641) (lf 1116998271643877440) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065121946) (lf 136350046027806) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1925349) (lf 104462731952136) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 15570796648) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 9371702673355143708688) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 138551887888456) (lf 6912860231) (lf 6912860231)) (node (lf 132506789388457) (lf 765699907113009166) (lf 132506789388457) (lf 132506789388457)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p34702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6424b511b90fa1c3288cd09510f520be44e882f097d445e37d86fd0b2d427684e83ac8fe31fcc3f8511591422076433881ca2271cbc3b7511180da062a887c6e10a9e1d62886c54d21a1442e0a48186a213030c6da5107869e0662882c38b069e0f2a881c4e90a7a15a2880c765212e15a287fc561073a3eaa251c15f094543f627685df0e1d43ee3278e90a1f3155c1ca908aa1ef123c29950f59f3e008a879c4b9083543461c390d0a0df1324877503d837640f483750ef8ac243ba2b3c4e70acd43c626884d921df0e5c7d550ed8a9e128a858c53d0ac9210e3f387ef113a21143df88432162071a875c6590d25407e245901ea1d315940b48847038e1f263f987c8a1cf14c43ac50e58a7a13ac2b290e3830e438641f90df91021eaa86ec63b1f31436e37c86f50b2d436644e906ea097412c0e350d79122223c3a450d587121d62869c54d21a31cd43ac50cf8fce1fbc44e88450f7e210c0e3850d0ad1411e823889aa19b157c1cd81d70a621dba853d0a70f7d432e23186788e6f1ce439b8596a137123c39b86b08f8f1f1c84d83aaa193157c39d839d0ee9431e24584a2a18b14ec861c553107615aa860c7ef20a6072285fc2d3075d42f6245849ea177211442150b98c3a1a5c813504183761ed43d447a7834e05a482081c6880b1e9c0c3409d82f2101426d409b8136001c04e50b78a9a1d6285ac2d1075541762fe905c8443170c2d48220a167156406c81caa16312bc2b450af8d961b642cb50ad829241962439064a15719ac3368596a15314140ce50a58aae4292853c89d107541be2ab906ea14b15a441d889d20df1efc44d906ea113155c84450718a9241c2847c55b211d428e0d780e503a941d6272848720e942867d3909f87524276421909b908a1fba84cc5010c0e1c7a84bc83b212b227444d509381fe06e2848c83b1f4d41c61c99070a11f13dc2a58572a11b1d9444d889d0fce0ea2845c6590ecd422629d904320ee223c2568891107a15a2833c55b20cd421e16983aaa10b3ef43a350839122223a840c83d1f4d41fe061806d1a5941f620e8825904a200e4488802a0f73ef47d348279102209a83cc543090e137c24d85f11f4d41de2ab872520861d944478891113d41d624d818720e7209444887a8a0e3155c3929043111e22443e0889f20df071c25e8764a0db1cec37b906b8abe0e643b75069904a22443e0506789fa4142832c49b20c7209c44087b7037541862e1876ca0bf1d1c2b48fbd9f7a223a82ec6f70abe17cc2cb87390cd61db282dc0db0219416628c8746a0af1acc3a350558d921b442cb5053908a1f1a3dac8910f6941462a68572a09f136438d504d90862114442504b875241263df9047913a1f9a822c55f0dee1dba821c7250e8d41060dd903f8f7e40f644e87b2a07705cc7d550398dee40de36d903589ee1c6a819c3f9082d40c605486528ba7174c2e884daa05f18a433b4061840a174c030502d8082034a815c885108a1eba814c5a90c1d409e2d4864ca04b045406550118b9240423a9c7530b62194206ac5b10eb10346068800901a91fe62e786290ff2088a811c4d9033d096e2e4825b1ff140862e18676a03f152c251501d8a02182c38e501b815e0a0280cc3cd08820f923fec8390ff9405e1d982f8a02b10140114875879a12541f142218d2e1842030c06104411276024849c8f071b04390c78310e91c6638c84c70e41404e0da81b30045404602e82228eef1ddc002500f83660df2806c5b50c95402e34385e890df21bc4458852a0130f342d3849507c9401e27a84a2a00b1e7c3ecc8890fb11ec60c587878f0e1ec2801c77f10e51d5e3ab85230ebd0fd61e883f4a003018426d4fff8b8618427fec5c30c1d3fee1e683e50d8a21c63fd877990ba21c2180c1390d5a08043fa87790fb20c027fcc05d043d1f3e44487ce9fef19247fac61f0c4214ca43bc24f04063fcc109857d0afe21da7f9c0070012087c2c382809fe3188c1404fef82720bf27f6c7d911121f7a7f5c3d1009616ec1f84fe987a2012c2dd83f28f4705443bfc77f0f453f36311864c8007080411b8fcd00060c0243bc21f0ff30044140478f8f1e21dc3fc4fe78406012c2dd82128ca718a4140464f8c9e15fc3294fe58f223f8e44e87be9fc316b430640fb8b661d5207cc0f9002203ea7efc341068629c27cacf951f321a0c7cd4fdd816a14ca7edc3ad10fe22043f5461790ce201a30ac6170afa18526acc233044e35627ecc55b09fa15ca7ebc0a901953f5631486788c5718ac14046af89b614cc35785970e721bfa7e9c3811fa31cfc39e85969f673ecc0ee8fcf835e008a7e6c5bf042d12761e8849d0b6e0fd2312c6270c4a14ca7e5c503033d3f2628181a08be320f42f7c891104915d62f885750bdd3f1e2a1849903723f164138fc391021eda7e0c53d0372159c7dfc7b51f7b224441e481f886211123c2c785103d3eee1a98fb982be067a25bc4bd096e1d927dbc73b0ee119f66af8d6b046e35c233dc67d0b0e19ea3d3c7bf113a1e9a7dac76506f71f1c42288a2834718b42994199834613240cc437986f614c41bc4fb382ee06b40ee4fb18b5618327d7c2e71f5b030c0854fab8362075a7d4c4d5098e02442164fa78aa6137c29b85689f4b14e42224fa38a723e862a9856589d615927cfc0a7015614ca7cec0410199) (ReplayFast.packedGroup 6 0x15643d348798a8642b2421c5531085219e2d38ffa90bb15847d9485b890e3f1a42bc5531f81213e2a49042909b154c881409d8ac20272425c5a520311fe610387f8909308c46ac484584023fba41cc2071fe51dae27c8fba839315640e4456d8aa615b217fc20105fd0c0e100830285fb080417e43e1879a0f821f1c3cd07c50f961e683e488af155422b449b890e126a24bc487092d15ae2a9856a8ecb155c3b241cd8ab207320e2c5590389072e2ac81ca8ecf155c3b347638aae1d8a22ec5570ed5116e2aa845c88b3155422d44558aaa1152106c55508b107f60fe820c8a37211428d4799908a1e623ddc8450f751e76445879c8fef222c3fb47cb91161f2a408c86710211f5e43387d68f2f219c3cb44bf910212fa41bc88110fd1dee448877a8277224409d480d912220323eac8910fa91e0644e87808fcb1f9442b47ff8fca1ffa3c6c8390f191bce42e86f28f4321743d04833911220ca3bbc8890eed20d6444885a8de721e4379457b909a15ea419c8490af520c6427857a8f3b212c2bd451b906e146a3c0c8330a351dee41a851a897f20c425f413b8f3a04ea002c7810009085e3bd800483ff07fc10b45678aa6159a0e3c559038d1da62ab876887cf153c1f350618abe41828d6c503235941462af9050a01300dc8045011840a404280dc20720353fe61028ff8a063081c818462b840e18aa7dbc55f1f6d0fb61e883ec87e70f441f946b1891e1ac20a1c4910285084e10182128447081411145738ab615ca10fc205043d0876102821c8437081410d44a78916129a250c48b0941129624584a4887b0f5421e43ef87a20fba1f8c3d107e1102e1e9840a8503081c14044698aba11a23bac55f0ee91db62af876c8ee3157c3b841db8ac2076a0eac56103a93eae2b08faa83af15840eb41d98ac207623b7c55f0edd1dce2af8772a3a71cbc822509b8df6426a12dc20504b547460b8819aa39f1404303871c83bb15840ee51cd838a145c22b51cb89d615962a9818b21c215928e4c501238f181c38b5119a2321c321f3c48b0dba0f9a830c6fd20c1127e2f2849ea38b191488b475f8c8e1b7c3af50a38ac2428a431c2e50d25201634988631009470e44b8813908a204a8e0c82b112d42c61fc881f082e200e401880c910b16bc30848838dee0d5c403c71b0e3e1b2c82e47af904a10523d6c5532161127e245807109e20d1444184bd0972062c3d687af10ce2114403888508321c441eb86b3093d46fe07280e9004544e62788549227140ae0b990fe8ad3154c2b4488f911e1d1a441c48b09e20d142f2902b0e1e12ec441888510ce211440387af0832060c1eb8145094140ae278834500e217940c5902b0e1d46f60f1819ca077156c0f1903aa37715640b481c6a373195434947bf8bc21efa8dbd047075946d62f2870ea3671f9c1d547338e661cc42cb51b1910220128d7c59720aa1bd438b47f38c8e46ba3dec7f30f7946be3228596a35b05cc0ef808d033546ae190832d0339226e44e855711361d928d4c55b20a1469e826870ea117155c84550a5a14a12bc2568fb4a34b1b548d1c3570e31128e27c84a29003205c4004499890e12628d0c0c30379467e8b783aea33b156c2b9919b88fa07ca89ac55922691efe2ac83ad0fce1fac44e88810f7e21fc0e39199897a1c3a8cbc7b50fd1465640b8790a297151c8a548639102218a776c4f71dd941962a19064a3271b5438d519184060cca8c7c71f0b8e136a8c6c7ef075d462e37b871aa3130f6420a517f866645fc19a477d800a20e43be51878a7a069c874c55921d1128e37084a28ca7081c329518582d2061a8c1c06b031546062438145093545fe0238212a2fb1ed43c951638c2e1eb26b3c54722c520ae422882a8f371fcc3cd4d5b9b06356c1168d66902f227440b517b8072032a8bbc5570dd645da7f8c2071fe143562a6818d8e6a1b5486a4183831a12bc0c151798a9a44b62ad81e3225945de32c86930ed245d684a885ea2e71c5c84d905ca2e3146428581baa2df061c8b6d0df0fd53bb62458eeca2d70fe420d5169908e459e3f883aea2cb1a4c432c86710c9458e06181c0a09f132482751618df217cc38b515d89b61c5c303840aa1db154c8ae43e787ce127a803c48b0a9e1b848034f0f86ae1b543ab91610e353bb636990ec9adf35bc787822b1dd9442e272910a8947122c2a784a2a2bf05cc2b081df03aa06840ce80e522bd19f6788824d0cf94586323864521b5457e0aa9122a2b70d048ad515da13a440a8adc2cb075945660a481baa2af05a48aac38f2097156482551538916128a8a8c39121194516386888fa28a223a860c55905a2036486083aa9f87420c3f44fb58aae3ed23d5c1850a8e030c3d58fc303714496892870ca11b155c8465139890e052489c514f82c20564011514d8a9e1d728a5c0c3037145261c89100a28f056c01151018aa614ec3929100a28b224443e51438f76211444b51418a8605240b49074a1e743cc3844fb59f6a071a89fc4f90339444e2af9112a27b148c292837ca277121c89cc6bb093544de2a484f10d7642b289ac1c7209341241d651338ab644b2898c5df0c763afa897c46301f144b627f8572a257411c1d55129871e0ea2893c08d1f9144962f7887ca247021403e8022a2430bbc1e5511f8dd641da82fc55309d214ec82f511d890e)) (q (ReplayFast.packedGroup 6 0x485a93ac3f924e94dce3208748a6e313242b9536ba6d64dcc9b88f26a6e70a0c1478dcaa6e30a246e9536b9dd64dac771536f85060a44799536d85163d329b5c2851b794da62ef9176a6c313a49b0440582d210148dd536780920fd293ac06d24e94d962858568a6c71da484bd0970ad14d8627184f115854d7e29f849aa6bb171c2e284daa6b714dc24d4c95958e13ac64a5359901a112298ac5ab26294cd699a8568a6af1bac50950e3a1c63e8a9aac3d909314d4e8e09042a2331c9488c8764a09b1c348268568a6a31bac549534f86fa18ac1bc534d80120a029a5c8930e954d260b48b7ea68f0f6496b534589f615ca9a1c4131d794d0629e884d1f7e4ae299fc76f0ee21bec8e290ab267b1b7c3ab533b81860f646f553398f6a06f299bc38b0ead4cd644d883aa66717cc38c533180d6060a840c7b521014cbe1cb83c2a65b0524440532ba5261162994c6bb0e194c9e82e8718a64b1724111532385de07d2990c0090129424e0b481a709ca05242a191df0936208c4168fe30f7a424c0e251eb8d6647aa98fc4e124314c7684187468fff030c05d800587c21ffc002531b8086032a875c2d521d54c660578022a62f1b5438c53158b521d5a319c63323cd4c4e17483c2a01b188c80653118e4a0e54852530fa4a61162986c38b0daa0f0c9848756a3070d148c1530b81520a02984c6a50e314c1e1ea8532a60b0e141e153038b721b92980c34d04f14bfe17583c2a5fb038c0e252fb871a0f0a97cd0bb1f4d4bde3118650a1670e5485952f58b861cda979c4d903b94bc631680b505014bbe375870ca5db17ec3028596906320c43fe83e0a5d71cec1be528b81b64a2c10652e98c161c7a973c517089140663929018a5cb036c08452e381b60712970c23d1e8939167ab84951c8919ce33986710b2d4b7e2d983f0a5a71db43b78655071a4b4c22c41af835e03bc0ea52d58bbe13b4375855708620fe432b84551036207496a88a10a221d8a96ec1a7038d4b6e20584daa5b3036c3ce5217892e485c22652d78a7e207c90b8496a5ab20dc8d884bf0e1e106c0b2833d25794b4e41087c903914b463d98fe3102e4a3e94781c4a59f3eb43428448a59b03640e452cb9fc60722964c15f09414b1e2db83eca58b3efc2b452c3a17615a2960c175012d4afe32383f0a57b01940d052bb8a2a1122934c63b24d2110a95cc1a703754a6604081752531471632391c48f0310c43c052b7808a0fba95ac4d903394ace2db83f2a5630fe48ea52af8a0a18241af871ea55b14dc26f83d9242503ae0758022a557017411152a98e0e3a92953c0dd08ad186e30d8780a1e701bc2f290f2a54b1bdc38f48078dee201a951c35f2543022c0cc529f8e5e4a7637b876ca537180c2cb52998a0a0d7c0cf51fd87f247f294bc5bb07e94a5626c81a0a5272074420529182e60682947c4bb08ad4a368f58448a517145c0e252898806120a943d095102e1c9432b876309721162942c61d0c993f062798fc0a5070164139524981864922940c6090e3149fe1eb8444a4fb170c33c507d87b214fc83e8498a24b449424d527b8caa1d8a93cc04507e148fe91f88a0a4ef115488a8762a4eb05a406d818524e7437c4445271814a033a937c4d903ad49b630483550e3149ae1fc80db24d622228efd1df093549ae8d8841aa4d314543a1526781ae0772932c0dd0211498e224926190221ee292fc60b0c060fc292ec7350ea9492e39286eb2495496e1ce9256a4b31b6c1aa871aa4af1cec3b752558ede1db41c6865503960834929c81d0f89494639a8532a3031acc8c0524f8e4a1d8a926c4bd0e19433e867842ca497195c3b152498a8e1ed440681b9248f145c2225245a0e6060a921c5150ec5490628c8764a47f2074106523d8e4a48ee3758762a47316243724825904a125a91bc0af0ca522263e1881b111148d625d8416a467125438452318dd61d92917c6670ed111963128465087948b637591008f3b0fe422b45e98bd21e74429522b807e0fba914d0530395489e1ca9186a44b05a40d381c4a44706c40ee52218e4a1d0a90fc5370d7617c67d385f1092d487629e8569034e486e41d8fe3038948661ec84990886485e4088828a42b116488a8766a42712642f79211907a15a23d7c53f07b21ebc24c520f8cb6483622a868b0f0b1e144344803882a200c221520b8dd648263928764a40f06c40ea52058c761a428e6c5010c164734216520391261d1a900c6e1094d47fe2db83f0a3fb196c22c511b89ca1aec2a0849b20ea17bc25e911aa3f710c422b51f98a2e115a8fbc5370d7647d62b485f1093547ce0bb8142a3e3209420b51ef8b9e088a8f6c38d03b947ae3188756a3d31cbc3b84fef8a8e052488583d91fdd479e3be8830a3cb19643b451e38b5a0fc28f0c68308a9466686f883709e2466488551dfa0e606128eec0a901a547668ec8708a3b718ec345441d8bbe10728ecc4b90829475e397876ca3ab10c422a51cd89aa1c72881d0bd218e05841f850e58c161c62867c4d50e3d42b602483f0a03319643b14ffb8dce1c727f9c6db218d3fbe83984989f8f195c22a46f3a12a43e22bdc6f30af53f062a585729f7743843d64fb38db612926acc03b007e128244ec1450949224631d844308aa222e40b880a911315548e648838a0a220a440c55321c921fe2a990ce8f4f) (q (ReplayFast.packedGroup 6 0x128294dc5f9253521e627288788e9b0b7ca1b47458e8a142c3a654378c7a1a42917c4ff20a147de27491f6a14f069ca1d4d138ad6429c0e44d078f92229491743f5808a16cc1fa4cff98e2199c62a4cf381b203745cd45298a52347a66ec209040e0e02663c0a91fe132d635885968a5314a41d0855b0ac2331c65a8cdc998f14a41d0855b0ac233cc1b28cdd1a0e33fc0fc8113053e331a679cd130742156c67983530ac250f2679ccf30a520e84178812919b950c62c38280a7cb0eb4823876899e70b146834cd7801a034a66ac04327c9334e2bf8212996b04a40fc4cb18b5e157602182128a53157429483a12862344a2aeccdd074250fc2ae811f198d14a62ae8cc70a5251841d0943f023e33cc65d828f1a0d14a665a830928c250dc29485271962334c14a8383284a335a65ad46119aa0e84a1f811f19695186a1b85290a4e515618e94549a07047c07c4ce78d5a0c0a65accb51a06339a690c0110501340e1478d028abb0e84a188d2107421572908c4ed2421517e2d78269288f00f4109425d84ba511a689cd211a0e0e8c689545d8b0e1932a2dc6a505f551665c583d91709515e2e7821ca8ab0c2c1be5453860e1ac2a28c5c90439513e02e821a8abb15842ae8391072a2dc22aec55f0ac22e0c2ae855f071e038c62c544d8076025aa25c059043d512602c821aa88f0164a22c5c9043d510e5dd839516d1464e1a89192a883139c61e543f8ab615840fc543d83ee3372a1dc725214907fe02881fea87303f407c54378abe15841d0839ea86b1a1ca19c5bd0bd550c62af8561073d50be0d3853d037150b638f871b0be642baa15c7e50fa550a62e78ff8a84f141438f478f847e09146b540c980660f843c780c8a84b188c80d50cb8c3a173c34c90caa84710947f554218cce1d9aa0fc039283b0444938541b8c3a1922213c4f70a9e1b4c85e403f884e16b401f83f2a42f138490b54198b5216c438b40ad827a02b4011541789ce4e9aa0ac4e70ad9504e02e93aea82312ac25d8569214e071aa07c8a11146207485d8455095615a2a06c4f9010a05740cd540b9ba63bac14a8f4ca813180c38e53ff807e16b421383f0a7c7188c2da864c9d8f3b1c74986891d81357e02180d28dbf0e1c9f18d5f0dbe1cbc3ad8591003a50029f1cd5f0dbe003c2c8801d0b060e1c39787710c9a034c34d93e30502084c9b553f98d3619329fbc31906f14f2627885430292126c41687bd03724ea606088ae9e9713a47a5856c9f5321944204f4ba75221026afc207070e08241bc4d538b6616dc3ab4b2f965e178457a4d519aa608fc119824b1aa1354e6a98245045a357a36fc72f070e4ffc2bf877122261bf47d483c3069a3d2c1e384d90dbe1d643ab85250a9a471433c834f27924fdc81893cba7f23d4a6a9d3cb1aa54fe677f828f1bcd4f260fa93f903ba03bc1404f4b864a1d5c30e93c89e633cc477d82831e95501e77d8de1051e3d2aa00c281273d3ea69ff9113280247147d49405825a03427d4c72f070e50042d8857f262a444c26380fb0b6a16cc7d493dba7b63bfa7d4c72f070e1d642a691130502002400c940305ea12141a68fa902c60ceaa01c1351d6550061c3933ca7ff0e1c889872f0ee24ffc88b53d3a8024f4c6e5828b1b794f4e14693d2a803378c77e82891e654ffe30e8629273e1d6a9fed39f0eb14fee2da8756a7f3034417a936aa7ef0f1c095936aa7eb002400c8162a7e7001c0098162a7e308b41198eeaa6270d3498953ef803a003c06953eda27a1d6a9f5c9b50bbe26529f4c19301254f262da93c904254f9e01e93e58b6a084a9f1c38727c30bac1a683c2a7bf1e6c42353dd8186043a9edcde705123ce29ecc5df1efd4f5e0f791a8a7ab031c0608a04a7a70a5477146dd9f3e3e7207dc54f0dba03ec85e53d19f7e06f29e7cef31b820a4c78353cd9d960a3474253cb84723b4a8d3c4e90bc2469c2b453c9801a003c88b52ab8a8e031c0df41c18b9e4aaa0dbc1b70a1a07029e3c76126a22a3a9e2c4e90ad14f0e2a786470dba1d529e0c20d0a1215a29dfc5390ad14ef607880ef00454eee0229270a77308141018274a76f011c25353b5808e012c25053b38b16164433c53b18afe19e29d7c2230dfa173c3ba53ad83ca43ba9d5c12b1bad4ea64328690a6b34d6441e53a78a7615a29d2c209040e0de2287c7c5103a1f0c2ac80db07f212fc2878456830f13c40c353a38a2a11529d0c1b103e94e7e291852506fd4e762c3860ca37f010402284a082ef05dc8df539b8b5209d28dfd1bf1f9f05dc0ed81d902f23f3a043c08700fe008a9ccc0a501ed4e5e3a180c5257541ae39d906aa72b07949c4521187b214dc40f880d24214e4e1cb81b106f94e460d881d8a71f132426b842ca71b20fc3d6538b82d24cb29c4c397078d1976396865d0ec505de0d6817703ad47d629b91f4a3e706b48f95387872e07628f5c16911011ffe26f8543018615a442b883d0a2e20342f7844923d6126a05fc0bf0ffd4e162f5807527071e3442a538188c6120a9bfc4310419365e06183d91b2d4df632b8768a433036416a810a9f8f10c41fc8fc6a3c310c48f09218954f138c2768aa6a4df196c64750cda4de15cc26384c9219949be2928523073649bc1cd876ea6f719543b65379834e46ea9bbc58f0c994dd6071930fa61e073290bc53f07b2) (ReplayFast.packedGroup 6 0x43044e3513b89d24e9a63ac54122752f56ac18c750bca2f52ac1c5e10bbe2f32ac0c343080955fe4219086aafb14342b4504d89d24132965d2cb0fcd55ee349878508b144d61c782d32269459e8b38886a49b12bc926557986864612abbc641018a4aecaac520f88620fe42ef920eaaeb038c3ce5573871e0722ab8c5450e9255be28a8442aa830f5caa052d181b610c496881bcaadb069c860556b834e0e3c0e3556985c60ebaab3c34322ad498e0619263234121ae34a879b10d555961ec9560aac71e6c41651d98a7e0f642ef91d8aac3138c29f8496aaab036c2189554aabf0d045d9555d8b660fb28ecc4ed23b1556e0718456aab315149b955578c7e36baaaad4b50395476624b88290bde185c43e91d8aaa717843854fdb9fb61c32316c62d0879554617383aeaa9f0b4408551b785a246daaa6c3d70829520635d94808897470c225554baa62112a96cc43125b1407e279901eaa9312e48ea554782d2412280ac3d32029551616283acaa870b54a5f5541828a50f2a9fc4f3237e5422a9ec2f71eb954ee0628df2a9671baca59547f871e0b4c1d691350fd21464a3f487b868613c4375839310f554e6062863f089154de7f2810aaa6b12c43bd5533a1561db2a98c3d72a5f1acca3e552d85063bfaa95c5a90c1954a61c98c2aaa4f1aec3a355258fd2146486b47758dfa1dd2a91c395241541261689048aa43205c22d551f8bbe1a4aa8ec0e32971073607181cd24a652e2a7fc57d29fd546e2c585950dfe4ad2a8cc5830b161832a8bd35d0c194046138901104f551be2c583d30b220f54a37512589c64492a8ac26129f54a5e0259296aa2701b46a74d539aa60fb2a88c5b11f9921ee386887b1fc6425492091baaa1f0294079550d8b0a164c326550b8436087402f85d2aa1313cc80f91ff2879541e2128d5907e152961ca94a4a6ef16049bb444d8c7e3b2a223c4470a121132a82d0952461540e13d82710b923ec2a67c399299e15caa80ca89068a2ec28f1c42323c544ee271913aa9ff161c32454818e4a5202a7ccac907b22ab2752d4f91d4953f62bf858f0dc953ee2dc855ca9f338dc0c08d4aa9ef100c23454f3a9e653aaa40d481241553d62618532a9e716042c78648a9e310c492a4c7789c613b463b54ef8862199ca07876881d7199c06e937e81cf039c07554ed85de0f22a75c5b10dc953a61da8eb2a9cf1cbc3ad54e587323eda941d28304f5538e5ff806d14214a0e9418094a9c30e641e254df81b25376163810aa4431aec3209220a9b70d341e054d98c82031422454d787320f0aa6ac6eb1861534e4a7895300454a26944842ca9a3071406b8468a99f131c92b45f187b217c2a66c2c10215532e234840309093f762af873b1fba0dfaa64c6410e89531e3208ec8a72f420c40685450c824e5aa62c2030661530e28c81c8a98321943f651b7872246dc90554bf8cb652e43c28690a97b0b4c375865907224f92a5dc65b29721e1490254b98cb64dfa7e1cfc3075552de003800901e5412606c838f2092072a9bdc6e726f552d69298456a9670e4c8258519211952c63a492bb8a164aeaa57c63b0e8952b63758bf4a56b0f4c24684daa3a318fc348415789f2055c8e84f75a05216a4a2e4143860a050a7b8c57f0b0e184a0a1c17102853dae26392b49c873d247a884951c8539267248f71092a3dd2723cf6f1c8e12547b554ab80aa00e404b54a9890e14fc3bd48f991f223ec01154a791da23ac0114b2f8d02177c5974825a6fe1e14349407b904a105203cc15f293d000603c800100f51c2e38584ad0e215296375865729471da4a50d11526fd527e1a992a0a93b24344888022924b24944938022a6e307640ed852526e14fa6375839320ed483631d85df08620fe490653558a7e4d528d0c5472341460e2789182a0fb138483e47af89c21eba860c38f21814db601d93e88f1f090c3c7530d85064db264ad36119294ae61a8930ca43f137c90f525989ee4962244c53d257104ee244813aa0e3069c83854898abe5222a4dc38b290d357e0548d5e954f13c4553518b89fa462a425c0331095484e26f853724251bee0b986faa87b13cca1e53d789fe4f5a866c1e921990f9e27a83e6a9331cd41c4910ea92f0c1c84d53a38cae4e8c3b354958e4a0e4c85254938f8e0722a48c567291f210443286948df7078487744658dfa1bec39b90ab0ee111561fc8454816314cc0588464a91b1bac8a29042912310c42a28890a8e31134a388fa6a917077c0b981a12146448a3cec4310f39522624683d30a0a1bdc26d54878daa1d5aa41d483134a18fc4de548581161842a41c6410c7a2682a40c89f28ff420c3a1547d89e6152c85e4edb818e485a6c1c8a911f623dc47880c5242d356e6c18d5b0472091476d547b87a24b2627c92c8a8f347043a2546f8cee11a29f5c00f0b063c8613082129e07196c33389be9b07360c790822b1e0535469f589b290933544a3788491db208f46b25477897a071a8e5c06b239551d617583ca86e30dc429954738e6a1d6a9acc53908624d647d3547190222102a37cd511ae23bbc1158f10a8db14dc9e88fa6a8d7098c658546982f6136aa33c6d50a0a0d5c8c5546592e60f644bc5463934e266c1ec89b0a8c30d0c0c3543fa836192430f876ca3c30fe42a384ef07b2052424c87af1046205c8f0543d8a96)))) (q (q (ReplayFast.packedGroup 6 0x56f61a18a48ab77210c1d555b98b760fcaadbc83b282947fe25091ff218d56d61fc94152b6720ec40b91d4a5874b0c3f755af9a9e39941158e72828705540a1558f87262c529a0c4e92b1d05760a29340809b140c0ae804cab1f1f9c3f790952176563a03cc0792b5b0e2475955a78fd21ed48b855a1871e3ad2ab5cfa90d25444e370901ea0a341442639112aa9b1acc80f51d9829a479a8a6c6e1229940a60b4956a80f300d403c8bf299b3148c3b74bc38cf63b3a54ec065028a06623edc395039101e601a8be700f200d454e87db0d7611e45e191d917dd2f0e01a8be48fb71f6c01a8bea953b11f403c47db9f8201e601a8bed006a2f9c03c87db0e0200d454e8ed129e63b2c31d8bee953b00d435d8bea8fb701e401a8be708f613a429d8beb0d7617c45f247118eda525c855407999b21c0438887db006a553454e8c4900f218ec5e18ecb0bc253fc814554d8fb61c4401a954d067a2a0403c815f03320234ad08be4ab4b16cc2d890bcaa9b13a49d3883f106e569c3888cd90a9200d4754954d06a65694a5690fd234e56bc5de55a5806a2f9c5d5863b0bc2469c7658ec50dce16a4a1f4cd98e2200d45f747118fb600d42ac8711067a2fb427493a72b4a20fca568cd9150213e40af819d08f605945f284bf07f211d45f455a5ab4e1c4419e81a7006a13a49d3883b1fc6205cad284f902be06747b5847b02ca2f940e3838d0ee619543378be725622fa2ad2c7db2b591c4601a871117d955363ed80352b4a2a72388c4e9274e20fc8d888370fb600d454084f900f2057c5d5847b17ca1794388870f0d6612e4aa684a4aa630fe40719530a2c706248b1916a8fb700d43ed8bf2ab6301040b1520f90421f240e247dba41e069c89b80350fb62faaad1c8172a391f6e7e087daa41f00d43ed95a3164211e42398b190c762c5c9078b1aab4711f43edc7db006a2fb2930d59d20ca498495d559d8a921904832958da2861d223edc03517e600d45f395a70fb6069c27493a710763f8c0b481c5230e20fc86f883d0f6a14ec01a958d068a568c5d5558d834e5674ac655af89d24e9c41d9095178a2f2c925846f1781568e17695a2ab5b00d454055ab81c64dfaad4c6b3094940a68148ec4ab4f00d4581527f886249faad2c03516062a045f384e9274e20ec7f181a702d2461c0e295a5018e36d2ad2c12d2b470aa474b55a18e02185476285df0bca2f12acfc64f1d95567605c81bcab1b069c0b4818b038a019406b81370d4e5632acdd0bb0acd43a629d90e8a653138c99455998d764762934c54524d1565e1d59197037956560b48a90ab232d4c59983d91681563e9b29230828706cc0a150ed86822ee2802c2d105a628ea01ad005006a2c4c876838f034e0eac3f487b520ca302aac4c509037954de044815b033143b687682d108fa2842876c2d3185d21b6419886ca0cb151c06381bca00b401401a8c28a00b419401a9005034e213441d8fe3071e071c0e4816521da0cf41a08bb901b2284403c949f224e30840a28bff255a302a876d005109a20ec7f181a7071e072401a90ed01c603641698c17142211d46175155808602a46698280a0cb00d480290491521401601a8b12910f54dc0e44035ab1e401401a9591034e221c0a2815f1836138c35d9064910f5644ac79005006a221c19e834103322ecc0459596910f00d4ac79591034e565460d84e30d7645543869589110d455625e9154ab2b00d4802958f2b2256545d980792b2f55b45055595806a563cac881a70fb60e3cab682cb2926282c071959388ea3042ac8d58f006a2c32ac7c4e9274e211c3f8958b871e211616283aa8f47211409c87a28bb317648f355898fe244a2802c035200a069cac49567151556268028549034e13a49d3883d0f6a06f482494c7818e2a12824c38f230d401601a8b0d14921f6c27493a710763f8c0b48343071e41240e580e31d3b11d458447db8c9e562c765414f88d6304a01ad4c7006a070c23e89d908e20364ab040358fb6531c74e817d0d76193c5838b0f0c763abc764832d062a0cac71b8e9b1cc600d409c82fd200a053aa63ce9d0fb6069ca63847d01a24f546da54c789261aec32784e320ca0514a6381992b1e03449ea958d2b1236baac7c479293e049c38086152b1a2f54603863d1d7d563632080c71b5d531e3808353298e11e4ac680d127aa36caac6d4f306423abcac5c6412b1318f460354c78e021854ac48ec317aa193ca6355898e021854a7983211d5e3ab43208bd48fb73f043ed8b0aab070d4c75447db9f821f6c23e957baada28223edcfc11806069c60e9585141211ccac18c0e8f471e8c3ed556181f2382aa98c65b2af551fe8b683aea18303040de4e9d9d3a430458353b58c7a1d12860ce9d21824ed423e834302d241229dad0c11d3a3f04587863b02d20d0c2a28b0b0d7651fa824d04913b11d0e22195310e8501361f48d59237e4ed402650c194923a760d395671d3a2a123e3c7c7038d3a760d38e9d0686558423e90c0aac33a741a181a72ac24302ac2c63b0a92030c0de87b90f7a204444c94b0aac3561431d8e9d06863f0454486bb0e8a225c415956107b2561e23c8a82ab0b3a741a18a8c9d3b3a748abc1a722ad3a767598ea906120c7c190831d1d3a38ec7688e6502721aec35a803502a240141815583871e038c1699492a183) (ReplayFast.packedGroup 6 0x5a342b49101107620f437886ef212a420c3b387490e8e197c2d1886d0d855a7e359884ead3b0e3cb4b569b8972116a258c7c10f8a1dec40e84b108b55a663048716ad2f069c3e3536983c640aa0edc2d326d102b60f184ff015a076aa5ec34329795a5637b925aad271bdcb1a40ad815a075a9b2c3572151431639290c5212a422a920c7e726ca210c84a84ad24815a4632c961cad1f1d6438c871b0b8a1ccab46c6eb06864232b45cf831dfe0a2c79c555b8f66205caad56898cce49dab43c3932c3a46cab42cd5923fd5a0e2a58d592a115a0636c85a90e3120c61e68830acff1bdc3b9567d8b923fe2363c5a70d8d21c621183ec8d8f125443a88710d8d018624a887510e21b0a02fc061043e017c26d567ba40e0e7ab3ccd930d8a368ab3bc0110012025ab3ace5f1d16089c736409380220024049567382720542b38c5a103f959be7598eb507623a5ab36c3930f4d59ae0f69132a22313bc888439b87361b7ab34c63b05a652fa0d6c11d035a075286bc63b0a921c947e390d71031599e0f79132a48b49149aa55db902e3f8c0d395daaccb038c1c781c9282252d2960c17503be03a40ea5003833a4b040cc46c582721254356815120061b12afcc1512bf20f92433c4950d5a219ab2fd65f25121212b31cd7d08263deab30c01d001e033ab2fc50109fa121221cc43908d1597634386891f2d596e29b85390a7a2ce290dc1a7243615aab2cc15f033132162a38549190950be29e942f0f6a20f42b5565789d24872689c1a71a25441e0f5808d220d5956b1e9653a7be042a82bd057203d59461ce81b124ae3edc26c923703b9593e3e787d903fe15e418140ad8342067402a803b01595936027802701fe01d2b25c26b032a024a96dd14f203d36f696d8dbca5e702c4979564983621cec864923706fd504e9d7941302f207720bfc4ef097605fc20d515389f2454a44dc7250726069c3e383ab097a226ab23c817212a4f92b22c5412c5155360a2954cac1f1be437a859720aa583ab21d095102e199caa4d5490ec55906311861f06fd502e282871a9def3ba477b82331da94b6e96d940b051e378a96dc2950522374a6decefd1b7a502a2e9c5d325b558fe39790b6abb3205c7f195d8ac7b14e42b5420d8862037410694f9a32a3eb255cd4f9157158ee1c891e4ac73078c0b99206ac470e8403c4451896211443bd53e588b2083425c9242a22b199c1c882d127c91426af2883b2c46142222ec1cb039212ec25e85170a32116c88a845cac6f58349e0883b2af94b3e21880db0a8e030c0d381c5241e1f043e2880d0f2e4b3a0edc17303c6076ab1ac73b0ed958ce013859b088258c620983e0ac5f094410d5315870e1cd4868852519ba1d5c282835d0e361c6426c86f9262a58bc0f583b701a258c4351864cac6316443118fd326d6517c18b819eac5f13641e592950d4a09bc17a91270c21522e1ab915fa2be06b4a4552af8dee4abab16c14908094c0e9818334ac5714f42b4562982921e9a25bc393096d53460b284d729a1589630085f70e6d12de84a8fe3096d55f60e581c9095e55f2af2c8171fc657929e0c7c52782207425584588a1315ac2b685092c4957de29d856aa517036c7f188172c1a0e343b9865525154d6e26f935aa957137cafb4c7789d231da9aac4e126a9044608894aaa2bb45848ae50f389da43caa4ac53b29293fbe2728feea3bf13948ef561f8caa1a3a859c395216549ee1fb84b924f611a2a61c3950cb2587a859cfe3298642cab13c39318455896257920ea9870364a6156238a1a15aa907c0db241e083286cc39321b112de0e481cb0a3212da43fc87f0755577607195dca63b146498e87e8ac43182438f489b91361f9ab0fc83b2c3b3f8c84a87670ed21464a3b536587261f9c3f7887f212a42ec9b284b6a16742547f18395096e42ca6dec2931b7943868708184ac371c943a45617872a585ab0cc0e318254e8e3b484b92745585e39294212452228c25790bb274d48a6a1088a301c648a2b0ad29308ad584e31e87489ff71acc7fd5611872a5082b07c5fd0e31583640b8fe301b6072c0e484bb23f1582e0b481caac1313ac9d3560786a20f0ab02c2d1141957ce1a995f2ac070364aa7441d87b210727ebc0431fad580603282cd021944d60b4913487e7012c1f955ff868644d2983c48d260d554e1a09552a6074c0c19855fd8a76410aa62c2092989020e0418fcaabf73ef43a455f98f421feaafbc537092d57d616d83aeabe702447e555f180ca067a947c8171fc6146428a928eabdf038c51955ed872a4792af5c43523cd57a63fb8852abcf1b9c3b755e581b64a2aaf1c2df23a14a2e94584bb08b1578616f8694abbf1aec38455dd8eda1dbc32a838d2782072428685170ad24a4c10650f78b2e3f4487b55db8862576606d928ea7831f147f1881d10764f02aebcbb90bc230ba962c53d258a50baa9bc3532a6d575606f91e6a1eb133c0ba90f4a2ef0b3c8bb55d38cce4ac29aed35d0c1d53be29c94eeab47568c41d55d18cc6479a94ac4c72529573e32b8b1aab9b052424d55cb9f3e034a9e1c72f2786119240dc0c717cd14467e3865708620fe440d92770a2212faae4d0c7094e13d47f5446588ca1dbaa98c2c92a61571ea8e8c52ab8b0a2c73d55c3ab4e0ea2ae0c3d9133d3ec6830952b1f621d52adfc3431515)) (q (ReplayFast.packedGroup 6 0x14c28a872d0e56059425e816d013e04c41ed8145029a106c61684430e1252ac2de859f2ba9110e35984950eae18c42218c06883714141ab819e87b7137c29e9079258a126401980a10b4e574204fc15d18622c3c0d38fb90a7a15ac41d90d90e561cb426f883f2362253c4a88953129a588c616850506ae068489390a900ca022c8918bfb028a2ed404f8417083641e42d383db0bb6479ab7dc17303be481ab7cc6e728155baeb758b7d02e603f47dc8b0f0a7a15ac42387f124465bde1c6960507555bae07e815d18623ee4587853d0ad620ec7f185630742070c1c981a7038e07e40b284af2dd65bdc0a2819d0a061212b7bcb0f01824b12b75cfb9161e14f42b588470fe20cf41a996eb07595bd606e9646add70b845da548b8a0a522ab71c1a7072606f43d98fe3212a4b7425e9208a68f11ac6098431247d4c563209216a62313b435d93469f7312a46128c0702ba30c45f793d7185e1c94b71959d161d12a67dc8b0f0a7a2fbc0ae8c31095207ac9888c2d278a20ec84a9315185e48f491682c11c154c56b7587b509524c44587853d069e30b40f596e3161e06ec0a292a103322ed40468bfb0c2a17941c58eaca6231bec5be81eb161e14f4b71815d18624c549888c2ea62b0d741c383c50daa4c52b79c089033d12a62548a0cade303643ed54f789b2464a254c4a9161e14f42b4883b02ba30c437d90b316f91dee36d915289535bac587853d2dc605746188557095e12a425684e709d2137c5fd8c2d183a5bc461787250ef615ac217883b0df63f8c84a8b7d25c61d8c609865529ed5bc658784271dda5bbe60396ed87ae051492456eb8df62df441e87c1161e14f40ae8c310ad212bcb74c39525b93ee67dc8beeadc72c3c0d386fb16f93ee606b8b0f0a7a057461886fb16fa0e54689415d82ba3ee437d8bee9f7305740b98fb9184a5b8c50681b1073a077406b9605161e14f4b73c0c12dc15b962318fd4a2d321341a09168adc74ba40ae41ad82e6077c85181ad22455b86b29856aadb70ebc086833d2be14b460608b0e9f734da40aecb0f16fa3ee45f781a702ba283406091b5a59a3f94b015129834e030c96850f3abb61eca0aec73b161e2df47dc8bef02ba30940d381ed245e00d461686f708f211cc5fd8c132c320fe49694fb982ba30943f1c1ef069e1df61c294e082bb05748358bef161e2df4387c38f081f069c29e8843108905765be815d183a103c50686f7185a2c3c0d384a3185e44ec41e87b5161e14f4860440f82be131c26c86e70dee30b42078bef03d60d3c7b5440f89d22c3c426883f108e20dc3f891b522520cf47dc415d8dee30b427486e709b2131c0ae8c2f0d7644ec8fa883f028a20dc994833d1ed6067c2078a0d03d646d45f7440f898e136437b8c2d09d22c3c5be856302ba30bc35d91f5028a1b9c89d883f106e4ca419e819f1ed61c240a188470f3646c441d8147243e00dc243855902fa25444a680fd03f20e843878bfb21e6103c5da8347105e020404487e302de534c04f877c8e1f131c26c833d033e019458795f3176a0924087c0c1021d05762b18b7d2db6057407e95e903f10576b6d86f7185a13a437384d9098e2c3c29e81a7141a07ac5f7884d107e20dc8da815d033e0cf41a9870f176a17945fd846f1826301cb6fc4312cc90576587815d185946d6046808b17f62ed41a091b4adbb022c0cf56db8dee30b42748b0f2c5620ec7f196db141a2c3c0d395e917de4b361c792ccadb757a403c56d9a0ce30b2b6bc39129dd5b56036810eada7061424d806d0d6640745fd46278c4e10f2b68d1cd1769472e19e91cb2da1438e2d68716893b30946038a0d1f4620fc86f84eb028a438c0c2833d00ca01b40358bfb176a140480e860b093a4a229d6d3ad16f95b465f7835b17695b3e231867a815b05cc056535d8b5e4d7266cc6f719b23f62b18c59f2c615b360d8873b073a0dfa347c63b0d1d55561c981692aa953e621894f908ad361e6c38f9308263e323bac21d28ae1dd2b65cf851e720acc78e511f8a821aec88f56c98e4a44ac91852e781864b9c42b56c7872a43e41bd92dc9f930d4c0488fc882e305c40aa9364ad8b0cfc0a4807124895b0e35990d2aba7205cae948638bc2218ab60c6d524d9427e84f87acad7f03fc0c256bd828a407a869c38921a55aee1c69256902b205440887bd112a41640de56b98412081c1c156b7943a0b5463449bb85a228e2491c923006a26eab5aca1705ca312a064c41301914dbe9b78e5a9dbf0a3476f536f9cea0a246d050f582e243d29a0c393034e1c94846904b897a412a986c0c31b211d7e1c4875e9dfb4d041d54eeb825204540ea4ee39dc64dbc9868f269dc73bac77e82871dc55ace7b48eff04523c72b58cf870e0e3dfab57d4250ead57a61cc86dea67b191c99e530f87f2036c98752e983be40aa7f6c50506be4ba2681c1d31a050d2e1a58fed19cd0f8e014859d082612541f195e90bd9065e0cb819109b54e1e0f49386a47f199c06e923f0ec51d7e397854d2c7e1d6c3af86cd238a54caaa4c817212a5522b09c5492c255ab60fa83c4ad57031cb54c6411bc54dd61fc9374ad1f13f41a8854d0716526c36a96812d1d422e392908a9e1f141478756a7873a474ab52c6eb2c755a8e42387f1217d48b6274922ca5874b0c1d556a1872221b6392853b09d6) (q (ReplayFast.packedGroup 6 0x2a345878c250a7a13ac3d6883d0bde573460e8a0d028a401c9cb8c2e837330940dc8484807300e404a843b802203320dcc06700a62a34587853d09d61eb441e85ef2b9a307450684f5037230bc2a790c72dda42f20dcc053151a2c3c29e87ad107a283440687b50372145ca6c41b9a0ca2c3a033cb0f00a62a34506806716fa05a40d381b90876309429e87ad107620f47f187b5038a03fc0de443b941a014c54681b900da2fec0338b7d0d66301c58781a700a62a34061843b183a06ac3d9846b2bb6304a21dcb0f034e51f480f83d7028a452c2fd814e83732c3c0338b7d034e014c54681690d6628340dc8c1d180e10eca3e901f07ae0514924914b0f5217ec0c28c1309de436221dca0d161e301c061854700ce2df40d38053151a30949e887ac83732c3c0d38053151a05a40a484e5030a1ea43da914b180d06ae2a18149037100162a187b50bde06e424c81a90356169c00240698dee4072033ca0d0876127460e8857184a019c0348bef161e014c546814901ae2c3c16d80c1021a10de8be81b680d31acc0348bfb086e44346174437961e014c54681490d661aec61683510e32175c302406983d21acc27d91cb185e1aec6168351209e43ba033c857184a127460e86b3141a014c546806d00d62fec5da84fb00ce2fbc1a691cb185e1aec8728c2c80cf28340298a8d00da2fec0338857184a127460e84e5161e05242a1843b01ae1acc4a8894d00d2484c3c887930f2a205c2f790df0932481c2d384bb02ce11ac05f8c1323f206e2034c053151a01b45fd806700d2139458781490a861acc4a8894d0f661edc40b90df104e481c24c84bb02ce10da909c43b01ae484a21bc5a708d6304c22b8431086e0012909ca0d161e030450696050215481e0298a8d00d62ed40368bfb161e0524a30910b185a0cf4872485780a62a3424e8c1d09ca2c3c0a4843b01ae28344a8894d1f4e484c42385a70f36481c060810910ae01a40368067035206ac0025207961e014c5468a0d093a30747d3883d0f6a05246b3449d8876035c506849d184a014c5468b0f0f5a211c3cd8c070186537224ec6b328fa407c0a283d708762c3c506894f12a612740db85fb182603bc07892daa39707a48d4449da5a2283221dc6b308761d7424e50d988d62fea3aed01f028a2c3c506875d20fb06dc0618c068ebb06c4a3e83d70a96122c2b08a0d0f661edc3dc9095236220442fd8c13180e2c3c061854700a62a342228515085e14cc235873b17f630c4277806d24f6105a2fdc7b910222c3c60384d78a8e030c40f449d8876307424e8bef0d66283426b8c2d00a62a3458781490bf60cf419f8719176a175c3058bfb00da181683e8c068bf72c3c0298a8d02925a5461885fb17f601b49228c068bf72c3c0298a8d029211ac6038c13018606dc0298a8d161e1ecc3db881721be442c25d866723a9135e21d8c1d0d661aec8698c2e893b1acc0f4849d1fb230b435d8c2f23520e2c26487590a62075224ec1e90d6614942a681d5185e1aec6168351209d10ee3598b0f00a62a345068c250aa614f42758569107620f441f90950f6a437c21d8c1d090e052490983d709ae0e5c24e92230a4205948858185067a0194036806b17f62ed48e68c2d0d761c0c617882f2bd230c460384832296146493d44d7941a30945878053151a052429e84eb0ad220fc86f883d0bde2fbc0fd920702ca13648859461067a0cfc61696d31769127660e81b1161e014c546814924260f5c29e84eb0ad220fc86f86b3129e254c1cb922302ca442c0c2833d00ca01b40358bfb176a47349c78c2d0bf6181435d8fd1185e0e143ae837d2c820c1c976443ba1b22fbc1cb922309b210ec92d8c30887728343598053151a30942758b0f0a7a15a441e90d917de0e5c91191cb180e153c617817909ae13240d8883b212a158424e8c2d0876304c95ec7252c85472e2648b0f217a5bbc863443b929e254c8e585210876453c86351cb8ec2535424584690caa48f43b18c2f0e46451e2a78532893b309426c816509922834587853d0d66014c54691cb0e3a014c5468485093a108c25250d9984a2c3c0298a8d0a7a13ac2b488470fe20e840fd81b12dee0762854c1a729293ee633d8c130887199c767415d836205cc0ef81d6813f10c41fc968880a73ee404f9605161e3ee42218b7d034e014c612815d186207b46039623185a419c61785db8e4a5672221c09f00a6309427f8fb9129e254c1659605176a0d4c8af409f8286014c61284ff129e254c04f81ed08862df40b99639214606b407491470335110e0f68fb902ba30c4587889b2c465b64617409f9f7205746188a0d013e2df41c980d9161e069c0e487c50f2e0f6e060810a813f3ee4506814300a6309427f83a102ba30c40b981e32c72035cb6783db013e304a1edc053184a078c0b98fb9161e283427f83a1129e254c07780f1180e008c061815b2a6e066c17c941f1b41027e33396471d261e4417c810d06a64af2029cfb902ba30c4587853d0ad620ec4238817212a1fc402980d7096e2df404f960507220eaa04fc0d701da304c33393e480a72c3c7dc815d18625bac50696fb16fa0e4c0d38053292a30ba029c4a3183a137cb758a0d02ba30c47dc8b0f0a7a15ac41f8837107a17bc406883b1fc625444a6814307125bec5be81a7282212dc86c81c72c3a) (ReplayFast.packedGroup 6 0x42e06d81a701820b6c08587910f2657643da9588984b07b403c4c1d871e5602609c1492235301e0d392cc97f7069c29e95ba97df3f9c2524bb5828a444a5bec3932c392c3e3e488a50f8a207406d865727c92a36b78837b21f1254628090ce929f39a472d822b1a892536821935490fb012c9db485783f607e40b99222902b0e4cb6446618a0a19823d7c0c50c82111a3d4c2e9011604da3c3c6672429199621894d88cc30d7c0d0465d8dee45ca22ac6eb0735114e27184018d761bac88c43df8a924dca087c2c7021d0e6e2b386671076205c84a924308a9061e29e80c105b65b82051c1490931014e0fb8078800b014c5468b0f000a061c0a480a2800b061c0338b0f000a30942a6839b17de07c486c847923523f046168bfb09ba30742398c070a86304c9aa83d908620fe441188290f5e205c30b88110bca115c819881f176a035c03280b905d204da1cdc187000a3094033839b18620f7c5be81e707ff0e7482843df871e2c3c0d38053151a0014612818700ce0e6c618847917f613bc2029581067a30b436a918a87372c3c0298a8d07362df460385472cd90e6e3b08005184a019c23981e71f7102f61c99186800b061c00280a3a9323072034c2c5075d00160298a8d161e3eec0298a8d161e4e344138005182601a43328bfa80d311bc033400580a62a34033800517de01a40b28169275901a60028bef00d230c43c3882726b62c3c29e8053151a13ac24c85a7090e154c03380fd12a225348858185005a028c61686b70e064f141a284bf10760ffc200909500ea1e2432e883281472c3c0c3949b180e18c40639358800b1e1c5fd8b0f0a7a014c54684eb104e12641eb935b0d660014885818528c20cf419f80652da230b2002c053151a2c3c3d6883d0f6a14f427588270932001401981b6800b014c546816b02ce20f4413935b161e14f427584990f52169c4a8894d014600141f087f5017a1dda034c78717f6209c9ad86b3161e14f40298a8d09d6126440a883b102e061c39787a9089e169c2438c0707be028c996833d0cc2114c9bf839b17de0d0c19f8c2d00d22ed21cdc1870736253a229c053151a2c3c29e81870caa114c94f921b185a2df4a30839b17dd19862a991d526f612fa051c83d0f6a20ec40b8053151a2c3c25d816702d6475422b80a30cc11ea62188c068f0f209c332d355180d028e05080a30355198632a818712a22534332866123ce1adc616929f0f51061e0298a8d161e30bc2a48857183a05242728187184a4e9c41e87b50bde420c8b881b709321d242208c068efb013c0b58184830f2c3c0298a8d10ae30740a48c2f00ce061c61686bb227220b42f7878710fa1d745f781f1030e30b480e8c2f10ae30745878053151a1aec8668b7d22820cf43be501d985e215c60e8b0f00a62a3489c882711261aec2a4901c830f061c6038523161e014c5468857183a0524033914f186211e45fd847326aa304cae98822a29f2c3c0298a8d0292019c94e84790caa2fec23993551826410e41188172561061e42b8c1d185e019c0298a8d161e410c61690d917de453c0f38b7d030e5914618916d871a455e37b9256a29f410c7ec8c2ca1b307c47ec5043961e014c5468857183a0524617854900ce1aec89c882d0bde209c3c3887d11261d745f781f1299e40768218c3090af215c6178067203a43640f881e717de2df40c38c310dee11e4872c54b09e61b6ca3e90e32205061e587854900a62a340c3966ca1b3215c2a58fd920393ed60b481a707263ed283ec1f11f81407642b8c2d1f82014c5468b0f00ce07c40f38bef16fa0d0c8ab5007a3861d227f9c7b90f7a204444c87490e8a1454aa54a0da0ca1464aac494fac322df242bcb0f00a62a346178c2509d64e9c41e9083101a301c2a48641018e52c240ac053151a1eb458747ab8242488a3d4c66718611e562a195cc8ebb0d0c92694608bf7209c28c9202829f45b40c14067829e30b45068b0f180e030c0dc806700a62a340c385fb183a13949af882d0f7a06da2fdc1b9029e30b427e8a0d161e301c06185fb00ce152c36d90c7217a1d740b093bb23c6379418f8718830f13f40298a8d161e05140a48c1d0a963fca0a7ca0d161e301c06185470372019c0298a8d0f2a01b45fd814f028a052460e9007287a11ac61783d71826205426b414f941a014c546814f17de0d0c5878c070186019c0db87b7106e437c92681868f2b053c5f78053151a0d0c5068b0f180e030c0dc879503061ea43da81b68f2b014c5468343161e05140a48c1d09e6152c80f943d0dc6541c6bc83211af917ee0a781b900ce28340298a8d161e2df40f990931f8230720a7cb0f141a014c54680670bf62df48498c1d034e05a40dc8c070186053c5fd84ef00da1eac2a584f3028a5a0ca9f8d36829f28345878c070a8e17ec5be81b92252053a302c0c32bb61e4497245fb8372019c5878053151a28340f490ef0992472c61785490bf630740a484e5093620b43de907c8bf706e48668c3103d243bc26491cb185e1c940bc839703620764506908f185a53546039347141a2c3c60380c30a96014c546894f12a62fec240806d01de453cb41953f1a5906e60dc8c06893b1e6c06081088373019c0298a8d161e309429e84eb0f5a20f42f795cd183a06e4506880d093a4b9c3708641185d1276242806700a6))))) (q (q (q (ReplayFast.packedGroup 6 0xc2098001051a0a1c3188da118623512001ceb300020a1c75380031cb60cac194831d1d2a38b40148e888007000c7598061000100a6383802880c30a34a0282b51b520ec417882f30aea36742df82b11b12046c696802d047201822bad44f1b120ae43508db0856b0abc15b82b51b3a36c4a148d8887c70494068400380020a347538003004a00b41f182590aea366c69f812524e20ac46fd457587c60964146828704c20ac436043e3851a0a1c72d8d4504a61c841588e6880073acc00082871d4e0f8c2bc85bf0006396c734825104a60cac74485751a89000e1f185bf0af23acc75382590bda097c1278e6b0656000c73845ed9d4e000414694051b3515d60018e9487c708947598001051a0a1c75385ed0d8615d472d87211cd21b04128832b1d123a5438383e3065238b22bac5ed0d8600041468779049e36742ba8dfc8ef33a9c73245ed844a3acc000828d050e3a9c15885ed10aa1e343bc8259009e01d407e87a5049e03446cd47a581a236723bcc001050e3a5a2f6c2250b4a17b43bc8e5b1cd209441958e890e0e3a523bcce6504be093c7358707065639c212cc2591a82093c69f425984b2098472b47219cb63684700803d28391b0e1128001051a0a1c75382b100c21b0474b82611cc91b0669f8d451a5a34e42bac0431bfd018603080779d362142030c5a50bd618fcb188e9b0fe900a601b85a500521b1c03087fd0c7a15e442a85e680071c1c2d2802d049a000c1f086410c7e1b04437857480071fec3fe877910aa1b0431e85748003000473e85a50d8610347538e59000639ea014c03710e9000e3d28329006e38aa000c6c3081a3a9c72c85bb1fce08940148e790002350ca2f8ea104a639fc73a8e670b361a242df85eb1cf6214419583110f9e1f647418e770d5a000a000c0291cf23a9c72c80011d060cac73d40299d4e396418e8e7a80033a9c72c804b1fce0894361840d0c6201dc733824f04aa30bc73a8e7f185a1a243838e7b0aea0ca442a8e2b0f1a00a40c0800080ef3a9c72c8fe7044a1b0c20680510e4238ac014818100ee1e2453a8e77062239ea53ac1392c9d1c867538a751cb11b0e7538e590d863fac73e434b82720d2a361c6c31d4e396439082631cfe38dc2cd8e7b1a86104c01687a586520cac7158e830f4a21d2390cea71cb218c47f38e7d0e4239fc2d78cb1042621f46cf8047065611047158e830f4a4022390cea71cb21c8453ac3291cf51c8671b8d431d4e39647f38e7d082600b43188e2b0e4221f46cf96330f4b0cac7908e828e433f9c73e85a529f63a0c43a8f211cf51b0e71b8d431d4e39643188c2f1cea30b473d86c319623f9c73f8e7d06520c74209824b1c5639e40cc818114e91b0e7538e591cf60ca41128ea71cb218c46178c2d008639ec1958e830b4638dc6a18e2b00523ae473e95b909260c4418e8e771cf204e4356818102a21e7c3d2964f0e42399c361825521f13ae67538e591cf60cac7418eb91e430c041888e769d7300a47538e591cf60cac74185a310ea402420986411cfe099c73c831103021b1473b4e378c6238dc6178c2d1863049c6184e379d4e396401e86311d4209842dc85bb1d0639f4756887d1b3e0c441948e369d5b04947564eb784d60bc2756d677019537fe0529024800301dc000804f01fa49c46ff4ea785163a1274dc7cf03fd21f688c8da690e7125475e477fab8a3aba2ccc6a5204d054e55a887d203a1dfc88c887328be0984750832b1fce0ca4188831d0b32054c1468e831cfa38de7158e77092a0c0442541539d723b2471b8e9b229e00cc0a948739a960a346a1477f90fa40742da8ea11a9d054e24a86ad02720c0436183e510e6031c3bf81529d4300f4790487d90fa2ad674282891cc92abe73d82891cbd21f680e887d252e2ad43808aaf22323aac2da8ea7008e0cbc1098eb1044a093c13185a71cda3a847564ea790fa4a5c5578eab00ca38c475383251d3e06649014aaf955e2ad443e901d06523adc18e832b0e321a94131945b1eeb0e2c3274eb786560a3471b92971d723ee47644aaf9cf60ca475b8e791cf621f494b8e7d00ca38ac0cc818106562abc7414eb79cf6407412f83b905e13a862df841324252ad680e93cd1eea21f494b8065239645cc7558ebb1d6e0ca418e8e3303323a840c08707156945ce80e93cd1eea16d443e9207008e45cc19482131d623ab4112824f0b4e104c73685bf242707fca1585eca40f3a9c71d4f758d4a098c7ba4ab5956a03144e74ea780ca3ee4758831d03323a9c901c1811397272c06280c71389272e4e580c1149d2abe24a8a09018a2aba43ec87d23970cac759487da03a21f48e591192406433e86780c1018a2cfa901c4f7240612947f3804b24be097c38c52038b6a011c109832304c61c628e5d01d2396153c8fcc3292b91472e88993cca2e7011c19491190b6a084c19182631d3e3ab43838eb090fb407443e93cca29f3b249548ebea2333abc1468e7a90fb21f412f82631d533b4476287071d5121f62da821310fa153c889c6a70c9d43e63838e7ea19f28b406389e6a0a303446da5043a086367c1418d9aa0870a3c1428e58a03b03446da8e97050a3a127ddc58f0ca13ee624a8b39941203040628b38986330bc0688c2c985f30bc149828d1ce930be74082851d2130b66d08daf050e367a330c08b0cc1) (ReplayFast.packedGroup 6 0xf4c73f8973130a14e4213897911de137c0618569107a211c406879b09ae51944b785010906181c216806524c939fe2b1848312b64f341e88427115e5a5495e893b07a6492c90089a7120e3e9c41e8847101a1e6c26b94630a02181c21680651cfd492e4ad93cd07a2109cb2d88af127615ac41d924b2de94f364ad92bd12c54eee168820ca57b24ecb4a893912d614ec2b592bd10754ede0718667072a4f0422e53ad834e59929d1d6f510754e5e0a295f0a71b05244a1537b871a4b729b9c0e30fb54d7e97e88e6a2d7178c8b5535b801e008400e801729394d661c28660a60f19e498352fd82d2069c97e534783624e1a3bcc53d034e036c9e095e50ef1456629e915891030d1444053438d7607bc7684e338d7626aa4cbc8fb1412264c0368604925b0524719492b9256177c2f2892c9257265c2f0892aa64b26b435d89bca61f1aec4cc4f9b8d763e6a983c65b1c0d4be645d847913654bd69df8fa713394b9e0ef92db82e6449a969d5c113554b461e886e128f94b3e0a48e50a56b4ad48d452cd81b63892965cf391ea60a1c7c152a788620fe495352b5898e4ecc8eb52a9829237e293dd43d065e51f293bc0f703b917c626f85f0a4e723940368998a4d716442c594ed0cf1499e2c580170445492e333893a924b0f440078021003a005c49084271249492632b8890a48b25cc0f888b68a3712cc28d45ed83be17b2921c173291148560078021003a005ca5352138c2e40ca903c54d09fa4672762d3431d8948061e889b1084e270a8f8c3d1001e008400e801711f2109c48151cb80e235da8cdc06d08ad4656359833d2315464619f9568a29f0f448a7517f8a9a45ce39a9118a29f1b6ca3e513f83ee00d289ac1450a9e4802890c6db1cf944662b081b1260d44562a5947a9cfb13e473e50f98ab613f495a477f8efe397a0ecc1e503b1429e1ca90a68a4f14ac29384daa1e7594c2b450918e6a4fb2839c1bd021240fe0d292669b4305a46d0502582560342804c0c7018228c2800c4fd0e2d22461fc83d91121220629e91a7097a2202790c04704250e2e1c58f209ba31ecc8d04dc989c2177caef418989c206249aa4dbb9ba236ec1418dc888af0fe41ec84312066200422b4fef82be44fa7dfd3a7095a48227dcc6571d9d3ec619293fb04253e368c8917e9e430d441e54ec384763c4a75cc271264a09ea330c2e929b517b60b9866083b306c439a8397070e07641e2837d0bda0dfa75bc2d31c6d3ab697c88a29d4f0d0c6d84e9b8e5e3ec274cc1a722693a561148f429d13038ca524e8786f65bc222fc45f0cf5076e1c881da9a87350cb1e4e83818658f47df81b69cff0b449ee4e7d82be12925becb7d21211e161fc82d30cb6547c3c291d49cf713f4b104e79818646d273bc6591f1939d684a88170cae4e8a587c393161d39c688f8a089cdf18ec392961b0cae55244464e678e4a1bac218924b0cae399c93b4e698d66454a733d535113d2c3e32b8b0f01b6117272dc2f71d2d396606b94be9c6f44ac3b34e358686304a717c6eb222938b61c986c09c5718ec7cb4e29a0de46a2289c169259d143e2a184ef23e2028a25fc50f097e144c9714e279aaa1c62700c1a71bfb43cc8a54dfb87f255526d9c38f2c8936c61c786c09b53036c1fc816924e644426d1c1691fdd3686277806d24d5174e80085d280f713841ec83f900f5367e0a4806d26aa366eab193dc910f069c06c88869b27069c43c474ba5761d2a6aad01f28fa01248f14d4d834e12246a4d03f038d350e7df91a08347068c1c14d418a4618ba69fce6f0486395a69ec6f90be61c7a69ccd6b1ac2089c6aa4c3183d644820e6c1cd09764b4a016c02d2c61221e16a80c3110d30beb2883892d9930b600b802102f64ad243ac06d07f20374086919508b121be37b85012c4a1c7a3fdcf17047e3c2a3d2c1eb29d91de60e2883b0e4312bc2b446c58dee59fc97a876e8d8701241f746c1834e1394b1645ed861e5aba1d2d2cb0749062683981888af3150cb144575834e4c3a1f2c54722510ee68cd8fc086970fe4a7c4301834e4dd215ac2d104b3199c10640298b521a5c32540038c3a4fe2000cea71cca000c75e8eb3005200041438e970b760c447f3822506560ca41468ea104c650146968da51b5a36cc6c98da30e0e06041a54029800600041438ea70052397c7558e8b04be3f9a001cea71d66000c014c31d1cc9000e7538e650052000c759825906520cac7618ea3005a38d40c082b506223a6215ac4950b4a0ad212cc029005a3acc2d28001051a0a1c19483011b4a364c0c0832b062236cc6d184952cf204e412c4301865200b42d28cb10656098c1888e891c5a3a547438181092a0ad609c86c504b31904afc40298006000414682870ef200a46a28d2d28d63522014d45f1d1e0f8c6d640039d66000414682871d4e000c206841304b200a418e8e5b1b3634fc1dc812d1d6d09661948e5b1b3634fc0968041019649c4b3b8dfb05620962014c00308261034000828d050e3a9c0148e271a7a38bc6c98e2d04c200f4a8a81250136025c8018e3900b214143838e2900c308dc5db40299d4e39940018413081a3acc000828d050e0cac0148e951a9a36cc130803d1d5900a624a8eb3062200dc0018413081a1694000828d005250146968da304c204cc180809b07ca05f432096788053)) (q (ReplayFast.packedGroup 6 0x1276466896312d60d0c27883d1001e008400e8017294e38d424e952f128510069ad801d002e10041ce90ff2446079c07b48f186862332200d35b08021374877893489bb07a449a440180ce1c049ad85612a3615c4033870126b61584a8d84f309ba06c441088c31f560e344b18943119a25ac1a1840091874d6c2b080670e0205cc461831b09fe546a18dc31b1295230e4cd935a86374d6c47886fb06360794461856308fd39be85e832f09410c6e1cb939101ae0c6c878925b00ce13a449d896b25ea20ec6fcc6672c8d0c6e0d890ef09920e5c1e88591003a0e1418d48c380ce230c1cb81e5272243bc2648df90e02162c2c183850cc2183c17793949c43267435d89a49bf30f441e9811d0859230e6fc86b307a2003c010801d002e230c27a84a5028a22bca538e831271230e47688c31bf222bc3d6883d101a14f435980671c42250c35d89629c430e1449c893b0862030c94648c39bf224ec0078021003a229c71088dd1f4e20f440688d9019a058c46184d7018638ae24a8d989c431acc1e884f5094a230c46c8e07828a3a0a6fccdf9070a13d41cb81b107a2164400e831b9c0e0c6ca0084a086370e1418d934e9c0f0e141e88591003a500485e4df980ce2334274894311da365e0a491f491e323c49ad4b0f8a9e45ca4e1c66707221da2478c93511e225ac49c80670dd65b5c49d49bfa61e264a42bc8572721266e1ce81b1003a005c0b992e924ed23ee35d874491e31cec88c8535073a06c403384e91276496c3b884d90caa077406b85691076205c9bf89388aeb199c91e449d8dd6451442744438722447a180c5910b1619e4a72406780ce4d6c4ad899b12760c0422188f1131a1bdc8ab9635093a43e41c6865508ee059423e88ef12de15d445948f18886256c836896a8887266c478856f003a110c00b806701ea1d8449d8667127623ec0718e0691f716442c5867e8887266c47d8761127616442c581f108fa19d422148fb8602266c478854b12f223bc0d3893b0aaa15344c2872512e610c4a54889f103226fc4be847d11f526fe32b91d50972493a478c8f10602266c49d89bf12f2270cb35847d08f223444be88ef12de47844b949c391e226fc47dc93b060222cc06d801700ce007407a899b07a223ec23b896f28ca38824dfc95b229e266a47dc761127616442c5897d0cea195c71148f192b6266c033893b003a005c86c80f5229e23c450480db11f6003c00e80cd261a2672478c95b1336599c86c893b137e230c45484e501b623dc4e1865711fe11dc8cd88f0938714fc49d843102d2266c90795e5034a202c41094d9120526fe4cd895b002e019c00e90d901ea24ec4df90d92cce229c0a4800f0042453c0b180e31bf126fe007899b12b6599c010914f02c6005c033801d21b203d449d80db019a4c3406d92a911b1249e27285430f821f0c2f790df2b9a465488548218ab60f54246854d24a10c064ad899b09fa019c49d800f0b22008400e858b002e0c04a69849d12d619d41c9855b1042233461681690dce4df4451905325ba23b2410c6571d9e2c3c0f688ae893b256c2c8858b0dee19e4b1a430188ee24dc24e896b0dee5aecb1a90f90caa059418088ec893b24e423b893708fa22bc1c980db25b220843e488ed0213069c0e440678212252c24e895b124e26fc0f188af229e0f44007801d00ce230c47188dd08ee033446c933b11a9019e90a88af001e00848a7816307a20074033894308ee052406689391b2e24da4dfc95b124e453c49d85910b161a04b4a867512d6195c00781e30042058c72a88cd271a23b2493c49d115e003c00e80cd242a442449c449d92b624ec24e8939124e266c833847d12a6258c4dec5451cdd266e084894a924f04240f3894a893b127449389a6893b1274493d69512b51276084895b127616442c58583137211f40f389bf0cea419c4e186490cb638aa084c95b093a0424b4a896a8213042424e8939127614e433389192dae53bc1c6892701ae24a6b2390c2924f4e440f28934923314e425684b92b6615a224ec939093a24640024925811a3f2a48cc93b0a724d6cad1856a893b04244ad893b093a246449296930cce24a2492c93b12b6042424e969308f6249c2738925277e20ec40b9574924b4edc4d349199232266c27395b5276e24924cdc47b2d26249e9db899a923311ec48c449d88f624ec32a849d12332474ada8918893b11ec24e899109ce24ec2c8858b124a1d8433f4925934e1bdc39d95dc893b24ec2c8858b093a41b433f449d8caa56d429c843108f612749d6896e893b56d4478410992b624ec45789bd0212037449286551276127437b9257071a58dc48e892726fe4a4cafb449d8caa24ec284891d124e24a4392849c924b24944939693276e270a492c9252d2625aa492d3b70e4a2474302c667093b14e4218940f2a921d8c41d84ad0ad1042673f88af0ac624ec1e883d308fe1404303842d00ca03743a0849d123a249429c84df11d215a406188470f36042224ec3d1084e1d043028fa72496211c24e88f68c0b47c4302899ca4973e9c423879b018a4b9273fc563090526f64ad88af1276007400b92bd03625a5473f86fb072e492c4de80f703ba1324a7b49bd9386269447289bd0a723e8432b93a2a4974af49258962a4cb0e14b03524b872e4ae273fc95b257a24ec457856307a2) (q (ReplayFast.packedGroup 6 0x17c2496c1e91c5124ae37b900080531874014479589ca1e52483c53d190900d63a0803491e351bc03348ef88e6019a316c0b50c59239623a80668e23019c8ae45578e761c42288c5570a21238e2779162817f0f3405f441d89c6107246ec5452441234606e94ba919b14e4a3848c381ba550a45fc1b51fb922f629f931e916f09cc0ca8274916b1a4c7d48fa6915f151c45785170a2a56348d048af8a8e030c22492631022146444a8748914f069c86048a58fde42ec2b5485b86562fba410cf911e0e09146c247c9929e20843e48e56904308c41178d388ff739147b047c9847639aa33ec7c90ff619f412482471ac91fee3e48d611e16092c78b47c98f921fec11882331aed1fee3e48d6b04723d0a3e4c22f046e08d46b8475d8f921d7477b822f046e3bba3e4c7c90ff608ec1218f108f933b5476982491db11d76113822d1d291bfe1038009003a02bc7e746879d8e1bfc34286871d7d1bfe74886831d1d19d65c586bb171d198629e8d128a1f43fc26c90c889330e5c076939083a30e3c5bc40f58722422a067d2c500661262033c067242a24ec0e880f5019e213441d8fe3034e24d407195728a130b5c8b4431b86a65b72067c06703a2033c90a80f5034e0c6c284850f130a23941a186611b6226ba330c8e509e20f44a1e81451839143e07a893500ce485418d850f11e2233460989428a1f019c0e892150a92033c07a831b0a12069c1e8943d28fa051435981bb0f6e20dc86f875d119914260e1913f12f50c6e4a5893b00ce0744067921501ea309445789630a9244a449c40f581ea252c0678963063625ac0e8961712750c6e28781d11276539432a8509115e53941cc831b03d60d3c935450f81ea252a200c39524510c6e49d806703a2485407a88cd0a1e252a180ce33136d03d606780670e0216542c180f50dca41f42ca80cf0b06019c38080f507a21b94a1e8145222a074490a893b06360c0420044fb8e4a05a4b6344018ac648540e881a7019e019c49d8481080205a427d92e31c021f244d28661134e229491e44fb8aaa4be445e88b7117e1524733431b87a250f40a28477080213c418d84311c0222d41fc80e3296a4bf2200c1a7114e37f446c40f5819e258c49d806703a2033c2008821002e070c00e847708f203d42c186bb09f65394a0d92cd1176437445b44fb80ce24ec0e880cf0802208435d801703860074380847708f203d427d855b0b2216542c585830dfe19d461681ef1c123b34330864901b63b2431d88ba90430f44a3e894288030f44a3e8943019e258c03381d1019e485449d934307a251f4007802102c6100446a89bf132605248498e3903e222d2200c3d128fa100471083a11042003c1e8947d0042058c46c81492126491471c482187a251f44ce440187a251f455384011286003c1e8947d0042058c1ec92d71d76393c06181f10292229a200c00f0042058c1e888210d760f6420088e503e224b2410c7010b22160c4d788dd132e07c423e8649264a546489846619342195c4d3431b916e236493a899082170b1440a40cf8cc2042c18d81d10386019c49d801d002e216c07a80cf27de4ea441088ae819f23dc42d800f003a033c45480db018a364242dc85b11de57a447e93b7120d216e49c847b018e4fbc0d383d1118623442a78c7711c624ac4d592d310b636ac0a481eb11c124ae9df883d11cf1ed483248e3818e2654a36899291a30e1c063854708621cd4868875b0d6618c4224880d107a23444ca84e9277d23462769217277e443c4d548c392f625bc908949912f1198618d847d03a2070c18d84770e6a153408580671276007400b80f50cc223bc1c390d10eb64b4435986311b0519869f793a90cc2208606d8d908cc320840d2854d11664f5c86892d1114e1acc9e48a0882170c6c0e8893b0cc2208423b81a5242a230c08588b7116a10c483283f92ab5230e18d847d0cc122e60d396de8cc3252c0e888c312750c6e00288e32bd224d447195e911a207440e1866100ce164403c8017003a03d449d858b0636036c983431b83a224ec45c831b1151238e33085910b16238a468c6610b22162c46888e38cea254c49d8fb912d5234695a866183a2019c49d866111a2238c4a588ed11ce042c45748e791da254c380800f004211e46129519126e4b4446681630bbe4b3c4a148e38cc224d2468c66103a224ec49a88c3863623b2330c1d11276230c9db806703a2230c27495e91276241cb15883b1fc619840f5935e8cc3230c0e895e90cc224ea461c5910b1657a433a83870e6a074446888c3137215349eb81f1120e1d6496888e7117e1acc84989b091a326cc2a693d703e21d6496888e311fe22ec35990931359230e49d8657070e3e12330d3b7117e3c0c284450f82d2038cb2b431b8a7a038c1c78d1283a3074418d449d81ba3872200c8e5117a240c4d789a5133249cc1fc83d90a1d07469ad81b1003a005c0e8899b093a24d20e8c8d1093a24ec033935b118610040e884d90362208423c93b321923c0c330898512e625f4906896e8cc30e5c3809519070a19844958ec091a311f4033935b118606c420081d1093a007400b847711a2266e07b938691a3003c00b8095003a0334468897311de22cc83f896e893b019c9ad88c3133606c4410849c93374d6c20084dd89b2496a0e8c4d9036220840e884dd24ae) (ReplayFast.packedGroup 6 0x111a67ac2d91a8931de63b8cf49b0b153c2534d8385060a3c6e74d719ae23bca6bbc61d0d2e408267accf51aee0a5476f4d779b720a2c6e34d719e560a246eb4d6b9b823bcc1428ee69acb0b0c9e78291051e37ca6b0c57d247134fe1cc83c68c1f41b41cc860f1ffa1bf43b94d3987323ad2695cd2b1a7e39aa695cd2b1d4608a47304d2b845a08dc72e4b6d80da2db24b5c4bd12d534a60d8837e9a4b11ac33d4d238cb608325f0cbe10bbe2f4268dc8970f7606da042c1eb010a0662041c1750105344639d90608f0f03743c343cd8a92226c1e696e30f82420c149894e879b069c1e64d0f85a60012232c73b08c9342e31d8ca09a130d5404791cc99f7079c83341a58a7a430485a8187034a33ea30dc7290c361d2267dc0d723d933e629094ca953b20f4b1e47218f221e5c7f188410e42071220eca9d083933de39d838299eb31dc7788f2905123752447c5410e4a0d0c37586bb111e4ca2678c0c30f76204c92391a08fdf0eac3f387ef212a42ec7df4cef85a20e44b644ced8a92030c31d8ca1234126ae4d58332836b0a0497881b50a6533a626c84c7026a04cc0d04cc5998a3f7c67449a585e61d7466289a499d73e7c8164ce9867e2a3a673c4cd25e5338e1a996f299c3140437b91c699bf0e141e24cd186b64a6c38c4ccfa8fa42b480f4ccd83c605cc9b2418ba8fe062a664cfc526a9266e1ce899a8b4b169401983e081ef02bc07b4cc597563f7c5db4cc388c61202660ca570cb6294265fc57d28b932f655380028d631b243584cb5840e0dbc65a4cad800236bc74082891cc532ae27b84da994b16bc1318610994716bc131860e9943145c28c90070891325637190c6983b32549b084df09ca2b2a5edd271000e4e6253ccf531c3a0a9478e4a75a1024562471c06d27b922961e9806711ca26fc337846890e30abc73945ad8a4615ca2d5c5ad0b5642f2433c53d0acd212e29e88a5216920e67e187488bab1bdc27e918b0b561c7a2e7c1c11e39167623c81f2899701c42f188e289830ac415c8f1a891f16d49cd43cd87260926a3b9208847f07b495042338d0a253a118c1d3024207e2102c355281108062d68870807f10949154031851e00c41428cfd183a08146779425079900c668e803f050a33f4195831d052600c410086230b6a08c2100c2011a4900c614984c1007e0cac266831d0e3a0a1467e8031040a122c26582331fce2f6c11f85b5091e084c41c85d4847f333c69584951a4508ce149831d06560a1467e8369007e08141198d25199e34a46858d2b1a2204e42ce8d39047e2142119c211050a33f4311823187121942100cd2b0e0e344201fc031050a33f401f820106d20cac18e945f05261304267819f197a122c6678cad1a46342c6958d11005e12540c0967314f21e7c12a8a7519f1080601f82931a3100fe351828519fa40341c48d1c8063080411782930062307468c831d1a2100c61008231044e08bc112828519fa122c2e78031199208cc6718ca31ac20c241908ce119e200fc2d4862319d2092443387410ca1173e9f385ce8403080467d43cd855a32fa124c44119da1a8c3119026847f1f646734201840209242e4823f044a512211fc3cd047e08f465543cd9946092c6754249844a0872100c249194a0a1467e8249091e08041498cac840333041428cfd0492123c6508225048e092c100831d05263442100c02f1a32346c6868d17061659f465e8d091986345410081390142013c1e684950eee1fd44254cc186560c9465382471a1932f624584231fd1123e103848f091a188c2da85968493172412482470496343c18e8d168493172465e8cab0492173a65ec2250afa511a650c205050a33f4103848d092233446608cc50b9233341258ca1007a016401180af19793316660820519a208946528ca104963334b3e8cbd855a32f2660c28f199108161028285246e33f2119c22704650816102828519fa33043fc828f19bd330610282a5051e32fa102c28519fa081418e8cc119ee48dc6b54cc184a2515a102c28519fa081491b87f919820a9467a4205850a33f4314833d1aca082c1499237198a0a041b2836f002234646618205054a33da662c28519fa48dc66287f919f535ae1528cc2998b0a8c1528cc49acb0a1467e92370ff20a3c65f82a519bd35861478ce4806300c40178cc89a7316f4124870720150816318861d04093296129944a846708cc67545cf994a0c746534205891e123410285cf043e165c10883370b6233b2689c40d0135332e6658181194d340e26094f4990b3d346e9828d1e4d31de63b828f05260a147724c7798ee36fc1418dcc98ef0a1c1488db6983b0a3c1498cec982713b47ed4a8d834e1c945464aa78afa15fc33b49bf802e007407949b989c244724d8c1a7292526b61db8d03023e074c4d6847103f126b608f83b705ed004e009801901e50dc61b98370935704fc0b1456d8ada14ecafd49a59b76269477482851dc1269614782891e492676821936e933706c4975499981b257ba4cbc3ed258e438a4cac6bb2ac90f6e16f83da9327264c4be82d51165264e16982d111751b1e3509380896b0e4c9204037806e1b1a228c4b508a126461ce964892d714f490d48d185aa23424a9c4df1b2d19962a28664929f1524b0d407b8a7e01ea3d4c1eb0f51028e27280a2927704bcb2545f18a72)))) (q (q (ReplayFast.packedGroup 6 0x3b7464684fb19153d3e9378c989e9b01fc0f883990e76533c83594e50a4a1bf42398fd5070a0dfa6a7c385078d00e66018a09018601b46da80391a9d3d0e32780d12aad3cee37b9419287d3ca67948c029e6f03446f34f298c9e19047654f1b9806193c0688e5d8c8237ca03fcb0b00fe2a220dcc0c32ca901fe78d8e5d0372306c3d688470f360e1c1cb92b900fe282460180c3183e3ca41a68bb100d6043a794c07f0786034417595011bb906e678d8e5d2bd2306c0ec8f2903713cce1a8949b2d023f32794cc0314121eb4420886518463c9e32c95e29e4b532c2414e5d98363c6caf48e5c9e3f18ec4574f1b9512308460d8f198f5a20f47888c029e2f48b4155923c9cbb39746114f11a1061ed45064f0f96f24bf46074f0d88d23c2e290852f0eb13c063928f009e134254a914f078b861c7a3d4c0d70f513c0e7a983b71eed3c062a496132286430277ec0ed00cd3bde29e856a9de3030416d95969ddf164c0114ee7811a5212772c0e323f93b861c887ee9dbf250c49f948b16f13b7632c8b9c9db70e444254ed9984642a4610484390863b3276bc2c51df93b5674e80049da70b2c5fd4ecd9a1e0eaa75fcebf18453b269e58ec7998e2952761c51926713b0623480668f4b1bec5bc40bb8742307c3d284a9109a211c3cd883d0f6a13a41cc893d128214f40be83851d82282416a80d9243a0434b70816d02de009c05d82170f4205442444ec1869e07ac1e247a5a9ca19543378c0f0ef228241a783990f493afe29e81a7072a42943928c2098630d746184ebb907a58aa751c72524121d8c15e82ab1e253a761c782d317f53a5629e90a69d1f136426496988c7309e4a2a82748c6718e43194e819bce39fe049917a9cd7430428c96129ccf0e448434e63899e488a730d38f244539769138b789caf5944b664e4f818206da564d5e9159139161ca96909c730b1c6eb44dd89ba43fa719c73b19cd38860d396f099cf06c42b0839d24b6339c7db4de18d66175c4954dd58cb20b4cb434dcb87123c3a6e1c37b079936fe03c954714112f8ea60868c97c3566c4514bd58cca470caac4bcf9fca4892597c5e117c215645ea8b2f0bbe15140d38bcf1cce2f4a5f0cbe117c536067be8efb052a37826aec62d06e11446276851099233fac737423d8bc23d646c0823d1e011d0e32b87250a8a18ec2189549101622343a144ef89de01c48b5436d8cb2196c648436b86da0dac3168532990b2c546008c19181a308c8f08004958713fc0f1817303351b366be8eff048a3dfa309cde71f060a3479c45d381da5bea2e8d65b0ad11476113875c8933079424c45078e6a0974868429d891646fcae5424785de01fc0f59104843307ac1ac92a080ff0e1c177807f1586010c99e8213069a04ac1e5413d869a335209bc0070022034a043c0510b7e4e1203fc13705de4dac04385b906320a741018613026e0bbc1a6820f0d9a0a1c322874f027a09e403f838111ca404a09ed2670b2e08648098380810f1d5c043804b08f64b7a043c137010e0c5c023949902c604f40a0c735070102de11d8f52810f0a7423d87570406184c1778d85069a0f2c38c81f103ca141c0439267016e086412340b7826e088c2e884750e6a434428e851f0a4a174c1c0814102f5021e177829d0406184c13c833511ca0bbc1e58119026e0c1404390d10a42149405b429d853a0bbc09b8699050d0a7699e8213000e086c177813704763cac7a782b31e1909762928380848f0cd418387f28477321479c422f845e3c7c14e8f08845f0a6c1518f3a844f08bc11d825d048e3d141138f18848f08a4761422f9df23bcc123822f1aba097476e4d7384763be477982471ab908ee6df8d79047635ca6dfc24125c12b0e177813714ab3ce4a968f528c2704dc17786a30c2604ac1e58ee304ce32c2309c6a3026e0bbc14341379b7e04dc309838703e207943ab95e91b76153c6e541379c42526432282ef026e0e1c1e18281001211ec00c816306de07940f886311b7e0cd43598a55161a306c6ea8b7a94ab2b0c52a8ab11db62aa209bc6450c8e36fc1778cc705020e1c0088009026e07c41a6821b04262ecc6e186a3280d370e9f88dc31e1a0a3c76b4dcd860a403a6dfd5e903b236fc6e64e21870e04da6dfcdbf0c2607947104e29a1b64722710cadb2bd22c549db8e9c9c130d4498b4dfda69a084a309c387026e1d5c17783cb08f637f405482810afe161c31486130d5537f63ab82ef1bfa0f2a09bc2ef078e0f2c322847b069a04da6dfc3871b7e191423d949909d614f42b4883d0bde20ec0ec82ef1c420d3409b83c70256382209bc281198e0ed40088009015e026409b4e219fc60f0c1c6828106de4de4004801902c60cd4359879516f1382639a83c327960c94185913d0eb136fe1778dbf070e1d5c8c3838d21220f1c18c812b1b7937f61928dbc9b7f36fc6fe93368c270d3438a86129bfb37f41c382ef272a2de26fec6b312a537560b491410f2a0cf441183c31fc64dea6e6ca9314c211d49db8a869b9730ac5458b7b0d662c340b496e90f8217bc3ca8c1a9b8f14fc4dc4dbf8a9e36ee1c3947299af006c66b4db98f2a41a49bc4db78daa4cca6d7cf511bca0a1479b4c85850a379a143cc85050e36bc1428de29b5f3ccc143c293050e372a6d5c48b228d365e2828d3d20aa583ca054d4587b2) (ReplayFast.packedGroup 6 0x42ba41cc6f724b611c403384fd0abe24aca4b905d002a007c0bd87108f9311c403384fd0dee11dc73d8807122e2424b62891a881f07443e488390d66070c37b969324ae19ac3368d9d071a42bc6c9840f11bd20e60e186f70926495ca4b8d9d071a20e419e86c121422a2a41cc839264d1f263e481d09b3b0f544524d878cde019a486d085274d20e6104800d003e080c0b183368f931bdc92d9257071a1f2419e8838831b5a4c33780670e761bdc1c486d5031a4cf42928cdd0aad20e68508b7a8f935a4c33780670dee0e8492d81f70cda19ac3e48719121a42ba3e4c6f721325a4c33780670cda19ac92d85fd0c121a7ca2b87c9215e155a3e4c015001a080c48480990f9107460028d8703a116262c488389b0f1bdc28283570e3e175c37b96350caa455c1c682d3075645943f647378e6e4a72691d56d16f5339e2eb86f705a60eac1c691b90ee514b629681d4992f450c3a24c0790763f8c4e38c0714c132361c7857894d359146144843a762184241cc58f0cf10746b4a81d08163154405841d183a220e45ba91d3071a15e4542483983a22a145ba81690ba220e44939028907336cc61445d1834e29d20e6c0e3039907462e881d08eab153494f872f0daa462c495875506aa08822e8c5d114c243540d391d3071a150c4218a8a8ba3474c1c6929f0af2435432a86d507121d5c3188b7b0f5a2104432800505a61a420e8c5d103a22e0437b883914d629a416991572c6a0e3432a83ab191718ec3f487ed21062194a578de10d1920e62a1814922ae0e345379171000a1eae169863b107107463d58a91034e150c5fb81bb000a0e3c16983ab03a21fa25fbc38f14df1ed43f48ecc8f57174481481690f56249c61447aba2da59122e8ced50f56124c26f85d1107a17bc3da8543014605245c09171036e11042b647ab8926137c2e8883d0f6a29bc535863b0f560746841880d0c760744a5747aba2e215b20e8c4952ae106be0d780f1004501fe60f8a890f5600e403f81f711c62de41a18dbe80ff238c3d5892d08e20d0c0e8954500fe1f9a3d5cc1f1512322c1ce892d11c62fdc01c84dd24b607ec26c87aa991724b44718bf718460d0c1c8909f18352fde5fb839d08e213747db81e70caa282460182d1041a303a5fbcc8b08fa282416d847706860ebc3f5883721be434c3598bf69917308c6108c7b87221c94b464bf7868649348888bf6973f0e2499f4b958cce528491e492d800a307c496803911c631ec6468b9514122e7c5bc963901ae300c7d78791212a5a946114b9f91c600e44968c7b191a2e669b48b78972b11cc6468c970cf6322c1698b952c72048c7af4b95980607b427f8b99173e4b545ca4c97a5d22de2646cc252af52e5623c8b9498f7238c49680391836300c426883b108e42543cd96a5184631ec50480c31f5e580c06b8a6716f131ee426883b212a5a9461192e916f2213441e87b518f3069c8324ac981d2018a533c39d10ad24b649680048b3b16749a2492d9512307c4718a67125a2b2459794bd18452cbe39a854d19cd2b264718343159124b60028a89125a307a564ce9916f12b1e16a8d2294cf299c60f4abbaaa2465c6764a679512001461088e3125a299c55d8a08958b15247354abb868655443f487b519da300a533c34314ce2aec0f38f289577308c9a08b7894cf0d0c16983af0fce3f8c40b902916f2079c239839d2722303c06b94b9180524b6471834318365a8c3d648e380722faa404d09501e91f8e0b482d32d391ec60d395fe8f4b547492992fc895313bc03887b1101100e601c8b0a822f0ba41e540bb83de0f1201cc0bb0f4a00e205dcc03022e12a405d8247141257a4b1e883b2166308a390d4df01b21c82254c11700721f8c37d8b7918060e844718a09018658f4423879b243212a2471cc032bd20e842ed80c7285e051410c8c2317620e5447145db83d60d3c2ed48e38952307c2f091768fc700e437d8b79017702ec75f8116817700e437d8b79022e41b405d8038822f045c60d8c03007207bc23e8a09018644cc28f84ff0ab60d3c1c283cb01a20bac3548da51b5a542c5d882371b39045e08b803927ae306a2edc5052936464c8d28cbf2d023b9c94a41179842045c60d8005180618ec60185db1412030c78d45dba0da11cc645867b0c9e3e5a08bc039069e176c01c811718360e1401c86fb18060f2c3f18a090186300c32780d11e3632346f947e38072021423c847305d204cc1f7861516f2322c33d8d871f2631e45978c7a8bb700e43f18c1a822f07bc60d408582b6021201ccb0b00722a2203fcfe31e1d00e6471811700fe176c23b803917ed238e08b847d00fd230e1c283ca8bb70e1403f81f1180628240618f3689f7069c2ed443b800e10ea08bc005022e13ec03f81e9125a282460180c31e85045e03f84fb219a11cc33d8c8b268e24b46018123022e4e547ba80c7192e37c227dc07f180613ec2a688c314ce2b1456488e314120e5444348e388e6436455d8e89158d230e0028c0300fe13ec7678a090e6a15341c3875b0c6257a47a68b9f1dba0b544618691173221a4235879911c62e527a6cc0300fe13ec7a68ecfabd207c4239867b1d9e322e7a786670cb2322a27dca89000a13ec6018b791e9b28245e7c0c301b22f3c90c4c978c82323631f8c9689f701fc7a681f108e619ec7678f4f0cce)) (q (ReplayFast.packedGroup 6 0x59499643a3834e0e4c77841a187462a4a03ec17500fa06822e8c7350dea0c1c358457b96f60b746719686874730ac2e88b8286c30b840a742338e4a1ecc3de8232821b0014047857b06c20e8c43c8a11186e04345c090b30fce399a086c14306ae13f481d963902e6078c666838d2522056c03280d7021a1e4473a8c1712be258c0d7410d85ce0432646d181066121e6002899d011e15ec1b083a3142621e455dd56d170521e61ab82e709fa40ecb1c817303c60e3406b81a1075601943f68797021917ee2a185fa874700141d18a910746023c60a8c36874700144ce83a2886f030468d9612874715ec0478a1305ce0e8c1d587e90f6a33b460643a38746023c2a1838d1526052455d833d086e1acc2fdc8790bf61e5221bd04f2446035c21b8c0c95772aec60643a3811e2a4c1d18b82829f0cfc035814f075d2026404888c86c3001464683571b0e023c2bd8361142230a47d3883b10824254432963b1b6743ac37385d7284d361e047857b186e0d862e0836099c7195c6084361800a30ac7d3883d06c2284a646c57b000a0e840fd82dd1cb530560a48b7c8467425444c82330ecd2df6169839114de569c1d545eda0c64d5224dd353093515ee2bd808f0bda30dc5be800505a6196460a8dd5170130560f684732c7219ec0918e9296fb17b42bd8a91000a11cc60b8c0b23c211e45ff457b8bda17042bd46b99baa00122e0c72514de00122bdc08f074215ec0e1839f0b8207b4ad045c1811e00141d18a928af715ec0028b83181a0b4c23996390c76396460c457b892611cc549847919090e8e0d38559011e150c243814909ca364c2bc816903761acc35c86bf12d225943d987b70f721ef486f882710ca22648c281850146186c19e83a3067e01941eb8bbb239a30042088413105e1a4c2e0857a8bdb023c60a85ec896f137c5be8fa7258620ec15684b6982b150c60a8393191a12d47664c8d858a226c6144c159daa30aa5efd0a9152117b62f68543000a2dec5c18bdb89be3232562c3911705267632c83910e4a3ada2f6cac5022314142f681732df6077c1ab814301ca03b496d81a100ce044408d91230406081c4ce4ac5800a2f6c5628543029213948b88bdf1f4e20ec41e90952106305461b8c8d85a60e449614c158e9218ec07a8c0c97bf30a46028c2b07221eaa5edca9115262a2c5cfc39121892b163d987b5212a20f47d38c2901ea30aa537c65907223ada21bc0c3086e3eba0e6c76f071a07324ddc2d305962f7a287c6a705ed07460718e1c811f143c04781d10a8626ec9b48b7e93770b140d3838f2b2e031c6044639898e136418d450f83a218e42a18c2709be0b1428792c2881f103c6c391e8934b0b4c4dd463983a2023c9748639073a06c439d9413141e05cc911891b81821f5e1ce89172ca219bc5ed8de91b9e0abc6e2467d82b6338a31cc00503a2023c0b9839d2446035c974854305a6309cb738a0e8bff0c4463b408f83a2023c54743618f6a420c562408f811e07446468b7e811f023c1b0847103a2137448b81e70caa305450793bb18110d860478b2f03a230cc0478b2f06c207441d085fe84e7496c13989168bff0014161839d05ee079c239863d2722305472c8c0886c30744619839d03621ceca098149011e074400282d30e7618f41b08a0f018206dc3dc87d7053209f4b6687c9062629bc1578e3c86c3079c87d408f83a22a3c1b08db303a22a3c047836183a20d82207c73b173d023e1ce808f03a22a3a047c149011e07442498c1d0742150c39d81b12d72504c6138569107620fc40b90df081e0614996806512b60cf466282790bfe1192207c3a102ca12ec87f922303f6035c0768c1523f63022047c08f03a2103a287c38f16fd103e5478361984e17445bf408f874236b404741d7825e046c9c8408f83620e7439d808f03a20e84a0981d706c2246c287840f03f6046413c867d176d0d861b082650c71246e1d081d1011e269448d923714cd246e1d081d1011e269446b925b01da09ce37e8fd483af0e740d8873b07420744047941304e60d8431c891b03ae143c08c840e9237023c1ce81b10e760e840e8941304e60d8431c89a5123636fc7ea86fd24ad36fe0768131272109ce3ae8273176d26961ce81b10e76504c26e837f0f9207ec184831104e6269408988d6811f023c6d9c3a11b5b13740fd8531823e235a0ebc3a103f61dcc26c81d70a621dc26d2ce311d561254758491b8742236a047c3a1011e236e0fd84dc811f236c04781d11b4a246c090850e9b4b3694207c40f219136960e8808f1237170c9d88ffc811f023c48bc39d1f6d023e04788db81da235e92d840f873a1364911408f8b86103c33c8fd50e72023c18887c9873a06c41c1408f83a2170c20786790afe183404787391faa0e740d8941319ee0c24138440f8b863f54b6641d1881e1f240e848d3832a3aca462c1f920051f2637b8357284e1a74b49440f83a21f24207483996d22dccb628b748f9311c403384fd0dee0e843e481c3233a147c2918525253a1dbc335866d071a20e448b88d2907305a449393788f930e843e4847100ce13f437b969324b619ac336919d118a42bc28f883891a711c403384fd08ee462c95288070d66175c46d88d700f6234a3e4c47100ce13f437b83a12d261cec92d866b0cda467428f85250f92245e41c832119ba) (q (ReplayFast.packedGroup 6 0x6a664683328343068404784df0a861f720d0c10d184d04461c78782811f04340478c34821b06840d48111021a0b843f7847d11c2069c23e81d514224f548da48e18a864f54b7147ef83aa2e0423b847d0a861fbc24989ed16e62dd45b483d900de030c47092b7245634da3f7c3571cf64a0437384b78d660e4483b42e1821a068408881a905c20e4c2a187ef096e29a60ea8c288fdf150c44d96e3079a227c84182932c350b861c881d517020d5c5bd84df2112440435996f883530684088810d011e07541ab8b83034e06a423e82e1191239e452142e188ee11f43f781a7177630345098c0105c2468241cd0db28591fbe23b92810d66303460085a7818e4c520d4cb83035230ac5dd88791da506a61d08c2b1f4e20ec41e8fe30f6a12240a281a902ca21e496e41a98a0a0c6c0fc93648343043408881a1074206a20d0c1a10222023c2d38a9314c20cf49a08a908b4f068419e8111011e1fbc716810d10720684088847706aa169a41cc1a102222dec1aa88388fdf0cf46d88b828343043408883a1034206a690381f72b5906860868111011e06a40d087ef10733e9c42387f1107a420c3da854315562e045308b692c36052419f8ba3075d1fbe047810d022206a40d08a6908ee169c1c987ef1522226c1658a708fdf5914360833f1771169e41c8a60834306845c18abf08ee2a4c5dd8c0d2d8a30020d4c08f021a04443f781a90b4e3e9c55cc8470fe229f22d3c08f021a04443f785a7035306841d080fd03e6124c94086b310f206a423b92c7186e124c75e85fb15712aae85480bd15211fbe555808f022206847d3883d21062b343f78bdf14c11fbe7d3883d21061ed42a18149017a2e043f7961b17470a4c0db4acd87262e04392955916e906862b181a09557023c0868aab0b4f0434088854314d211dc9408e7b0d661b9c1c890770b4e364c5c045a788fa169a534cacd16f629a45454acd87262dea555caab18552afea9481a8955711f450941a99746327cb228acc822304340d481d5022126e606189b89553031c5154a7b852a369a1f9c4df0f0507568d286d507121a8c3ab411183520434088817303c644b429281d508ee11f42828357199a4a4402a944d25020cb475942e185c245f41b04111822206a4086808f07e62aa426f8fa7107a211c84187f114f629f45084a7b909e1acc53d8a7d13ee0b2c7704a7b86ae14143048a7a955330a41ab85051552282c1688bb307220eac3f387e90fd642543da90832362482442786e7095a12e435991cf0e3a2fe42eb806f0832030424a81b695530d5c282860914160e4416883ab0fce1fa484a908324123fec4274a7d872242d253dc71d0dce4522501d12b13850fce6158c3709be4e9c17ec8470fe220f43da8173034a284a088c111035306a486a82fc86c301bc9ee42fd85fa04340d483f306c126e666481b687e711dc1f948df9e221fa21f9c47d0a86169c54288df0d660fcc4e88aab14fa26e4170806f1b35237e23e85a7150a11f424989c70186237c19e87190bfa0fb447083d9150523860688dea91bf150c5418a7107b20b84678918c8b4f49b43598a8507e6274455580c309c20f6496b8471157d0fce2a1884f1506225c41589b886c30bf40478a9285fb052408681a908fa023c2a182fd0d661e54414882d104e185c3de889306c2213c605847707e513960358bb887e71394a718bff23be0f6491a4361981a359c50942fd821a06a423e8477021a49b40a482fd06c2030c0db87b721be209c9aa8bad067e4cc21b0ca032d8a27da17ecbaf06c228120d4c10d07e606a417e8fa7107a1ed40d8873509261b541c4933d19ba1d5c3228f870b4e12547bd83d11c520fb22d3d4c7036d0bf646f88e10362124c1d086d5071217449368ab1267a1d5c53d80c70c8a1fcc16b90db22c247242648aa91aa60f647a48ddf1dd60bc20d4c3f3029206c439a810d0e82150c24986d5071217443ab933d19ba19145ed90791c9a3e9c9b3883d1ef61ed42d381bb036e06a406382fd12723d8c3f9830d1b6d2f6e0a48c05018e06dc3db882726aa252c7148bf887e70434047854307e62f6c6848c2914220e4426f82d1258534261f98bdb1a122a2c1c889c71a370b443f74d09829233b4505839105a20eac3f487b51c9d2f6e5ed8a91151633b61c88ce3858a1fba5edc54309ca2f6c3ee8c2897b713942a186ad0fbb0e443c1c2c525851ab61c88725058a38dc333959287e7150c61b8c2b1526137c9d38149107a1ed42f7908322e206dc051874908823032086c3f321aa04321f9c3f300090bf617e86ad0f061f7237ac3a7208e270a1f9c6f507e63e9c42387f1011e399c7d388470fe2421c43cc38f17051bd61f98fa7108e1fc473386f5021a1cd41c481b119ba15ec1f98fa7108e1e6c3f8808f210e0e841c688571426035c1ed457badf63bf4a4543f3821a1bd4047887918560e841c882d3073e0fcc0fc82f71d190fce36a838906ae30ac5be814506760e841cf86590722124c7b9857b1c922a9c23783f290f31bd4047887894df14648a548799856150c1c8817316fa29bc0a2851926ca077c7788a0a8deb023c08686f50a8621e45ed8a8a90f3023c0868c150deb0e241d08c2b15260b4c37a81fb05ee3a2a37ac5431f4e20f42f780a307ae05247d388470fe21b548c88bbb1a1230049568c0c8d63) (ReplayFast.packedGroup 6 0x66421e43cd8b0a0f342b68b7a86cf053c1d080b103f2023c1b3855103330d5c28286db02be44840cc8f6b12790d9e1b385859daa189a2a8c67b14110d9e0a780b1011e0f341b3870f13ea21e442543cd941230846018f1f17390c6e27b86d70bfa1c5a16bc62f0a42440a058c0b1029e161445c886d2242241c1eb831b079a11ec2a888df186e2ee45ff839309ce0b5c96148dfa152300460684e711472eb49d3455197022e0c5ba872508971904063959d07be145c22543cd91720f345bd451b86ae10fe36d8550879b241c5349529034e15646158c050e4a0f34b71889f1146420c829894f25ba10fc28d431b82be13dc48c831a90db02c40a785851172023c470886d11be42a45d7486d970222e44848b8314c2243c485886c921322e456248e1829e02c42c288b916f617b647089090dce49642f64909aa52069c82588e08bdb17b454548e1985230ac54587251f6922e647286f70abe13dc24586db20721c5c1ab85fd0aae005400f817b0e2219bcb49489d840656bc48446d3871e55fa2c2c0b10db6161436980b1029e22e42b6889d11bf2a4405e8c36913b42a429e84f7113a30322b6cb8114c2001436d84f70f5a20f43da9083101a13ac2b68b749173053c36980b11daa1c3e36d870f067a29843d688470fe2343c1d7470f89ee1bdc38e8a61000a1eb44208865108e1fc467346d381621b6c1b385850c4f00143f18a8a8b0b0d5c2a8d04f13750d9e0a78b7a861b12246a687b5095e3aea058c08f029e0c3429483a1087a5a4c472866f18360d9c44181f701610d9e601853d123e22e44d440b18aa25a4c33786f70e761dbc66d8eb31aba0d9c74280b10a66382c313801123de0ac4739443d98363b645bc430d861a2e743878c92861b2de474e8c1a829f1b4c86a808f061a053c369434b8fd229f20a7c43d0a9644b421e814f06965a5427e86db203e51f40b0858508ee45848f1926d08e2333c7f5809b0afe087433f88df056b302c15a8c1691bf27f451986671ab5161636d88e1203d0d2e21e814f06961c942c245c1aa8206da2c2c4770db643943738d550e320cf48a8443d829e30846018a0911be29f21a5c5c1029f5a540a781e32c72035c8478a0919360b4421e847108ee300c647834b18f910f62a485851931053e0a7843c8fbb1ed484190592341053e3ee854b2d2a13f436d901f28fa05140b08ab908ee49b48f18c9101361c6418f82d1029e1b3453f414f829e2eea55cc7dd2d2a30dc00285490af63032369c6d3061a023c55c809d17452ae6369830d011e2e8c55c817313752c3eb1e8b0f1d0620f41eb814521065a7c2524ab98da60c345ed8bdf14222a4455c87ac97bf0c34369808f17b62f7c1c88d1a97bf22ac45696a1138d2f6e6148a0b14fa237c6024ba39412306c6018ab92c791d1eb1e8e831a862c3c41e81450a320f5c84195a90e8d2c3e061963d1a8620f428b880d1f4926ee36d815f22420d5c4a0c41b27fe1c6249ed3ff0e391b4e047830d087a1b4c5d147ddad2a284a369c7dd2d2a1b4c50947ddad2a3032369c0c309ee58f4741883d028a1ed440691a10a2e3e941eb8fb28d5b0fa4252468798060b440dc467b800a30842a48585980615ee0618d0b2b090c36047830d0af633ec23e876107421ab4002856108fa13f467d854b03621b4c0f3847908e619ec47786db220651f42c285ab07d61a1c0bb81232cf6136410282f28d5b1704610457b861a023c2bd86ad013a1f744dd839119c62a423eec9bb15151ab618687dd0d590276587809c8fbb13ac29e87dc9233136492c44adab8612b2356c08f061a15ec4a58391180a02742a38c290e4a1eac3568004895b42341d484bd095a45ba2e8c66712325b5a2bdc5d118361cd40d8838919ba15ec54484eb1806151c3ee45d1838624f476f8c2118362504b508a88861b0c342e88bc383ce3f02369c48b2b4a3fda2e8c08f087b5a54611430d811e5a545e1874124020274611415982e6077c851856103621cd42e992c10a663bbc21e409d8e6a06c41c48cdd0ac2153c0d8848b0e6a14cc776842700921b4c27b83890ba249740ac92df1fea569486d8597013a17dc011871d016a0c340a04bc3ad2a023c61189bb18562ebe6068a93186e1eb45d6cf11107922765498c37000a1eb441e87b5101a420c44e4ba3ad2a30aa566cf110fd242fa55fc2b11e7126ee0b981df02be4d9244ed4af0d6618ec44e87488adb18ec2b6889daae245c41eb889c8bdb0cfc5d944578a8617b21d1c4e108ad0a5e1c996e3113604046e18108821b4e5c083408f8a8604344dd83a3011d06860a281b6821b2afc0d0810d159a30cc8bc8b7e8417082c14b4acd959a0b141d587e9021a2df67888c08959b0e440474abf9376023c0d0810d157e2a3c23b82d117fa367c6044abf821a2afc5474abd8cae25324e7c659178503a607487ee937704344e78abd141e068423e808f0726069c0868acd13761f1c1d584bd0fce4254b1d8004959b06840f6949f11c305144704abd939e0434507810d16fe050c0d0810d2df603a44ab87ef83da05cc851847300ce1fba51cc35301164a424e7c9cf021a283a4e7c9cf08fa06824e7c08f021a2af44e78c1514712af604781a1021a2afc567839105a611cc55e93c714052afe0a488e196fa00123c0c5550f011fbe891802302b62b0a170c52521cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c8ff800d21565a14317848b000e11c42ad8d5d2c6a136437e819f04460c84b65438385c611c41d08383077118be238806708ee13cc2a58c9523fe003423246279c3a0a947a942e385c600122f6c57b16e90d2e4f683eb14250b8e1a581e303da0b8c5088b81034e39e460544198bbe13b420c42e38a920d2c0f182e30af61616ab68b7485c70d2c0f181ed0ada0b8c502456d871e27b21b5c5ab2a2d0d2e1b5834b000a15b454880b1297a30da2b6c0050a9215ec4ce8c0c8aa30d0c717438383621cec1ce838286d702c41a5836b0aa2274451d94bd148515461a5836b016215442b6899d13a515b60588343297a2b346064551939a31ec51e436b8a9613cc2ad848b08f211cc09a812b1922193c63b836b1b7914a63208d651eb90d2e2a583a1069638cc0f9434b83ce02c40028529000a079c2a88a6106962a122a8c0050fc602c41a1854916ea18ec16983af0fd21ed484194af0e921accb5e91708a532e04aca87b1152108ce0d39567016302c411943838a96122c2ad85330c5a0e0c2ab837e8163526400f8c330aa214a4058801f181230d40618725087a29f22a8c551016215ae2a58e328aaf0c4c18a901e86cf03741b345518a52007cab68b7e8a5314a400f8a0f178602c2294c0b10a961544b3585288aa3007c5bf801f071e069c1d080b10772001454782d326921f1a294c01f141d12d618f8321203d10f60d087e887d715240d3839320e21c94359901f028a40f21b3c66707220b4453e8a031c6e1f9c25c85152a410d2e1c782e385a615243d583ab0a321fa43da908303765534a5741a18a921ed484181a120ad061e0618187036d08fe9298ee4830f1ed41a5414f8a8e031c1629596817b199c49440b1817a02c400f82c516fe0e3c5fd40bd817a053c0588233003e1d84294836709f206c40b9814303be428c960940d2a36255c011414f8162007c0c38c35017a4ba41ce814f03621cecb5c840f02e6488c06b823f02be13e400f83a128260b141d587e90fda1e5c17180c1020e01943b582f11e8e216c6b78bb685c728fc7888a2c847f023c3438a08830f02c405e838d02ba05cc91180d7003e061c5074233803e023c60f40bd803e08fc17180bd159629b456b90a9072608cc047801f079b526403f40bd803e0f341f582e3017a2dfa1f5c3cd05c6007c5d081a702d20e4c96e87c10f6a419464143cd85c608fc00f8ba920923272171c01f05c62a3a19fc6672d36270a171c2e30ac2053c0d880b10e6a023c00f807f0a9e122c370838924ba19140da837f071a13ac29e878285c708fc058801f1866007c0478c3512b22554b50423f847e02c429e801f058a4b0c2758a8e847f02c40a7801f071a023c03f895b12ae4f0c6198a8f0f5a2df441e423395aa461c5d3414f800a053c11f80b0829f08cc0a780b105c60cfc1b3c01f1db6283a19fc5d303be273a171c01f18690a5e1e983d51d8108ce0a780b10466001411fc53d047e069c369423f803e2dfa119c01f25d2245c46b89a503820e741d082f71eaa594417b8f2b055e3c4a0c6c6e307d639f20a7c01f151e02c40a787ad10763f8c00f902916fd053e1d0814f03f6007c4d28e5a829f023c00f892d2932053c058818d003e2b5c56a8b9f159d063600f87ad1076425461a800501ea30ca0a7c73b09ba496c46b89170dfa03b408f81130cf23f5430e96cd0bfe1f22058cc27003f023c0a7801f0162063428d847d1412300c5bc83e508e2303a0c6c23307420ee49038b79031a1acc8388c20831b0634610423387420ee46118233074213f48ce85230a420ee4452929d0cd619b449f90ae84670e841dc8c2309fa0e848ce85210772229449f86f70e2e17f42ab418da6822a24936833f176102c600f80b1031a06662a5877a831b007c058814f0db6407c0b0947d0a9613f41d08fc10b3a07cc095813523c6324496f8719063e36f2058c01f21aa007c0a7808f01622de40c69627034e30840028c230a924d0444d8297046606ec19e82e31412051411f8bb0831b45b437b873b0eda1954610800505a60eac6458c028163023c05880050fc62a22058c14f011e2de200fc01f2932007c058808f029e300c0c68b792c4e069c83287b31fc646ec0ea8a888163007c0a7808f016206641b383cd087a3bb40a284a30aa200141c9853d096a421a2a8cbbb15260cfc8f5443d89462b140028a6116d21eb4171833f21390f3676a8ac517063bb41aa842707ae058425184f70a9e14f436a8a6109d61eb492e925f16ea20f4318871d101a1b9cab7933486cf02c40cc8b79000a589c29e856b10763f8c84a92dd184612f4af641998dee1cbc0cc8eed206e0c7c8874199a8ce474c1c680b116f2461c54440b181622dec35c8c2a81631cbc60d8eed221e0c7c81c401f829e0e8405881f9011e0d9c00f819914122de460d81a70799017e73c8c02803f007c02f843d15561d842f6405f803e2e045bc84f716f627b45878b74803f017c21e85510a7a007c0d38a131a86303200fc6db09ee122c29486f7185a0c6c2ab8015003e05ec388866f253a59fc291838d218e05143d388c88aa330ac36d84f70a521bdc616831b128e155a21ec1a71412306c1e6cd431805017e1d081f916f22e0c36d84f7091614a437b8ce1185a0c6c92c91610136017c44e855686cf053c1d080b103f2023c1b38761079a) (ReplayFast.packedGroup 6 0x19ea207c0bf081e4ba400f82c5081e02c41d081b1073a1cec5339413095a0bdc50580c11cae14c428785091bad14c618496510e1d143eaaf8f44895b12b42074509a83e029498d8270895b06c41ce873b095a0e8400f8a6728261f5a256c01f08330304554440f803e30aa1d3cc2b128e071c6144299a74a103a074c391108902fe07480bf01620e8400f81f700f22982111c7252c2503a605880e907223b5c07483910162007cadf82c5074e1f9c84a92310a32053c55841af818e18fc14c41198a621372074c01f15162a4c33d88470fe202c428480bf003e0e846d68a71058a0ebc19e84dd073a06c439d891711ae046491b901106fe0c4467b40bf81d2271c76d80be81d302fc0748c070cf503a600f83a103f6137454940bf803e2a2a02fc4411f05007e058801f0742088c07481af184a01fc753841901d2375402f407380e602fa02fc3a100be02c4074854d035e309420c8681003e0e24256847915063a6c9ec44ad874202c407481af184a2a4a20cc1af080b11f400243ff9d0e48c21a0c5430a8e300a19fc3410f7d0ad6101936a81d302c407482b50dd60832074c005056a0cfc02f847d01d2030406389f0867f017c8bc80b1067e52f41ff95870446007c03f8543138e0e44202433f867e0012202c0b11de242d428c95050fcd0ffe19f80b103b6001219fc05f08fa088c00f807f067e017c4e580e8856b017c2a681af2cd60ad21d4d22b0d862b0a15ac3a9056a017c00f8223125a298419fd6c3067d0ad60d781e700be0ffc02f81af08e611e411183a90162303464282b50f0a2ab21f5c14908ad0ea623e81ae867f150c20280b0856b29ac5978ad2835f0b140d741c7873a103a0d7c05f0e6a15341d083890eb6143c7a940e987123cda02fc05f01d20e4c1f580b10446007c1d081c7184a06ba0e3c22300be03a40e3854307260fac0d38ef11421071e1f58c20835f01fc2bc8a90830f138c35d849a81d3071c0c380e900be02c415a966b08f206bc5cb81db17490ad623e8186835f1494960814312be1fba0c3c187038e03a45c0805f003e1d8427f855b02e6078cb1c951b0742401474b81af2b060be20c3c1c701d2061c5c041af82e602c419e90ed033a257c508867d02aa06bc15a418789fe078c0b9805f067e0cf40ce8a11030e302a19fc0b100be58e406b83910dd60ea484687e70fd2146428a8817212a1ed419f84711466468464041c780be0e44111801f00fe03a40e38a90841b58ec8238e66838f02c40a48343095903a6058805f0446007c074847d088624b2074c05f044602c46778443141102fe27185df2466106202fc0b100be08341d08c25017e03a4508405f841a069c074805f071e56540e387c321be2a4405884e3029255e2106c0e9017e30dc5088183170103a605f80e9041a02c41d08c25034e070c2b6814f14090836074805f071e083400282d307561fa4841863d011d08361c786d308e22a1c07182c5136103a6074805f017e1b4c10693690b0a07b423e80b10d762dd400294af112e224c415883718ea554c0a2949f16d11616369820d26d227b2106c9c714c2060e0f384dc81d3017c05f86d31526284c5c189672df6050c07440bf817e017c0d38543071e3bc20b3c63d192e0e0a05fc05f02ce060c5c080fd041a401405f440582920d0c38640bfa6d22a444ae80be841b1cec1ce81b12826235c07e891a8307017c0b3820d0306101400285430bd9101623882d101621aec2a18b770b0a03743ee87931f59060e05886bb0305083610686d314c10836369820d0a8600142bd8a84841b1b4c07e8471122e19545428a87080a0832386d075097a44920b3cc370f56059c02f418389fe05cc0f18ed123563aca0b3c0b10a861aec0b38b8282d7459c3864167981a030c81d838d05a2565c98e83aa817f02c41a181490a86138c8cf83af097a059c0b587e90fd644943da85ef21be466435e81b70146060c20980be8f57017c61b86d31525017e111801f125a017c23e8a0880bf1eac0d3822300bd1eae3d58223003e2e6403f47ab8446308a0c3c145030d1e9e93f943c8447526411147858f0a2b023c1c06d00de29fa3bdc9a52d6d1d960ef8a38840b1b64102473d87423312388c32910b51b1e09186c68e1f1cec3e44085869e02122d2c4410b491b5e39e94528da738d405840a38a86028a35cc05d2c5d1a1e01c8b1c8cf72134058401f8e02007a269c123225d0fae392854901620e4c905889f21061d241f58293113512de2a28ff2863b0c747d843eb8a925b8a1d6c4d321e9023e47d808e87071524453422384463f02171d15306423fba111c22305c611f4508956d0706088c0f18b80869742cc3f3422384460e0c05886eb0a92152c25b91528447088c61b838303c60b8c23e822315760d2a1c1c3eb016219ec1a1868707062e040f380b10d0e1bac33d84f106860fac50882d107223f6c1d686b30fce1fa480f90950f6a302c0a28a6f0ec91a1e1f58223186d19ee1f58a90880b0b444e343eb85c60e841dc822307d6101463d80b0887b1ed4860440583ce02c411183eb0686152450982c5075e1fa420280c11d850fae21e8a9307d6298221ec1e7152602c467789c6880b57d4060843c870702c427881a710f60e4c35996bd0809088e1718223070518be0808d3a8447152c8a986e308e2019c36784f308ee)) (q (ReplayFast.packedGroup 6 0x3872134c5c304d22212125c24b05423ce431184130b3e50d442a878d2c9a406c70e447f82661212064c6811afa01a42b186a90d423dfc7c28619089e11fc07e81231c3a02844e6859b0882032230ccf7f1afa01a44e686190b7a166c0138441082658cc4c787f50ffa20c441a885910aa19a432185eb0bce1bac29d824d0d6a41324e6cf7b1fd626c24e1c563090926962d99278929f0a7c70e88b982263aca44ec12f1d650b7e1568f8480d32c34034847d05be379c034812b1d650b7e16f80b9113a153439a87590eb616c47e680b685bf01a4099806908f20b7a3f7c2b91f09127659b80e315c10b7e034889d0a9a1cd43ac966b0eb616c47e68f3905be3bfc144812d1bcd0b7e65f8d7d064a3fac1978ca51ed239347bf81812cc62932034c069117104063f78f3880d301a47a9894f01a2379c08089df016e4f2c149803d1f064f8c31185b50ca211dc95f949913ba26947bd410181a2379c4a780691ea604047598e1d0ade015416f847708e2270c896849c9387034404a803d27950b7e16f80c51679253e0348f531afa03446f38105016e4f2c1498f8327c611dc4ee8feb129d02fe05f8f38935327744d2c3d9141101a64d288b908ee01a23e5c7cb2ce101a64d489a501a2379c45c86a71f0626ec03482f0937709844d849a99afa03446f388b9134a11c435089a91f0926c614a8efe935312740d88e57136203fc7598e1d135a3ddc4d482b71e7126a697889a89363278433389ea9353347468f80ff1d6638742b7901b0e7e14ca4d2c8b9113a03442a687350eb2379c3ad85b11f9a3ce41448eff064a0cbc7508f691c9a35f40c089cb2cce0bda4b3c9d7148e01b457a406980d2026a4afc2b11c39255e4f782d51719253e351893c92930a9c78e4947ab9e2c9a4a2c2bf1f0924fe06e8b1a927b598c7bf49298a9a539a492c2d505a6276a02fcf7b00be379a47dc65911f5247e4e48a9500de29ca48dc91b14ca01bc52f491b80d62db2487c90f01b2038c50c490f93de03745c4449d921e127248cc9d7148e2be46d48af4921f03e470e890b81b2038c4f0449d95c6275407c849c92132b8456f83d915c9241e4d68e1c91f72d8432d8b4a91c32d0c1ec8b3491bf0a246f340bf85360a7c15080be919303145a148b99676278c06880c51bcd229e4688ae2914b2c8c35d8686913b193c4258f8291371514b0d487b85fa272243cd6b5177d21b65c3863b1721216e32c89ea9097211459e864116bd211631e863f16811fbe1508f848fdb0cac8fc47e3803e151c2a48c4e89f7007c62f8c0309f62e2a3eecc6f00f22e423ebd459170d06fe2a18c75105a209c3de8893037e1464a9347c989fe1f0e0b991bc8f7f007c4f780c3170d1ec61478e5e8f573abc53d8e5e8f53376c77a82951ecd053e7798dd7029e35c23c2c01f17551bce379888c8e1b16047dd46f59e063aca369c3951a0e4dca361c6c315a2190455946c38c7a18fc55b467ba38226522f6c3e518a50e961d283828bb3176431e863f189d176663586411895173e61f83d91895161600f80c1018e285a25bc641096d15b606c8a128ab30e542bc450f8a1e3da220ec41d26a914c605c87a88a1f53a47bb4509943e26e462144b387ca3152256d0d717d10e9e5408bf1184a28021d2d143109d0cfe14f8e1c85fb0bf44fc807114290bf6036806b17790b2e7b48299877e3aca13ec149137108ce00f8bea842f007c5f941bb803e435c5f341af803e2f9a0d2c66701ba528a0b7c01f17d90546634863b189903a600f8bf4816318ec54b406983de3aca017ca81003f00bc11980690a12007c034c67b108e1fc401780b1068601a200fc0e90ec200bc0588343003e0b141d787e90faa054461483a707120014b66827d035e30120a8c02f01620d0c16283af0fd2420c3da801f141a30120a7cff1052a3d72074c0b1003e00bc61583912d1a14640a78c04817f3e142e78e1c80e71acc35d9153125900be017867b108e1fc4ac580bf00e600bc33d884110ca20f43ea80e9000a0b4c5ba81af056e474205fc0bf072201ca05fc0e900e60e3443c80bf07120a6205fc02f0cf620f484187b501d22e045068b74811f211c3f8806880e700bc33d88470fe22112017c02f034a12b405f82fd0946023c1a98225003e0e3c0d380b1128a252460d854302a200141698bf70f8e0eaca4981bb02ca12ec25e816d02de1fac06f8145029a20dc8d889250eee2fe43c4807282a3007c1c482ed1d66301481282c5018e374a047c01f034e02c4aaf838f1766306c16584e3074a0cfc0719593000900be162801f016212b42ac81a7071e25144a48c290a9226c4b4b95970756037c07084af096612f40b687e70fd21fac3da85ef210620dc0dd861b005e085c3bb87a10fea054435d9527011e1c2424b87270b3617642d24509803e2dea256c01f01d22dea0d2c01f1a4603a60d284ad0cf6211c3f880e8895b069405f801f072202c43b081730362050c28481df2146174c20792c1095a54dc4a38022895b1bacaaf84ad1821142616283910162007c1d587e70fd242543da92310a32142c8328ef1145512b616286f4881f019c07688e511e10bf600f8a0a834b02fc207867b108e1fc40d2815d071a21120d2c67b107a0bf461781a514223c4450241a58cf6211c3f8883d0f6a05cc0d2410d818204340db42fd85fa) (q (ReplayFast.packedGroup 6 0x1d4b45824f259501d679c802700ea3d4c0809429067d040603a81011ea501d601394571e723e1475982b70572241c7bb405d80ba074ca874069846a351a01dc57d0afe348410f40279e3a009c7a9803b054a387423f8f528077009c01d8f52804f009c78e8f8300ea0b0c0348f7f051a3ce415386831f0a0f9c70e82bb0de90a9e1758004851b3c741618253855e1bd2034c02700ea0ba47c182631dfe034420f4027804e3d4c78e80690841009e7c1807504a6379c4dd82531bce3c741468f7f1f0601d415380270d02021ea0182f6804f35f4013859b006e08940608087081a3facb3142a79362094e7c180751e3a0a9c0218dff04a50a9e78e8eff0b8a0a2c79c90311f0a0afc1538e1c8b8b0bb4068447fa46e0292146c28d1ea63e0c02c828d1ea63c741528e1d131e108445c8fd6884300f47a9428d9f0601d41318eff051a107a118cf7704623aca146cf1d051a1a0412982a7822a0bda129c2531c390a3605c82c3006e0a3470e81150d521f2c116853d2dc10a3678e8253851a251211acda701fe380a116c9e5003e286a03ac075131e3d4c7c192cb052645546f340a5854e3e1203ac0a50842500c6f380370182031c4fd405180a201d2052cf1d04a608b411a8d7d014a227423f82350f9e35f2052cf1d045a08d46be96b3113a029211ac22b047208d477f8f7f1ed216bc759847f023e387415f8f8505362afa23fceb305970efc17c42539e3a08b41658253113a35f2129c22b04723bfc7bf847f1f0a3acc08f825285973c742e28d7d05f2171c3fa8f7f046e0b2a2e3c71305f1171668f8d1d045608e411a8eff1efe3da465185c70b8a3acc1df819703f508b601b801f0842379c11682ef103508b61168f1d0f1635f43fa8f7f046e02947b447f58b5e3a823c5c2390f1508b678e8eff2d6608ac1168d7d1efe1a7c7c282bf1c3a046c052ceb3077e02923e7cea128be16e438c47cb98c6007c5ab4421884240c478e8f8501a20454129478b8d523dfa210d68b008637fc2108f1c8e270a64b5946cd83021b0a363c5af1ffd1ae681894e4849b332c686424593f62f340368a768487090c77d8d57049a3bd2121c2450482090c6bd42459eca09146ba46b5a03652dc6694637843a086c2be80070425187e10d821d002250c230cc48b1955179e314927c8b7b13cc64845bba9fa358433f45a581b2246a2d0c4731085109649284248133004400480988983246456c44839962084c1a886d90e3111fe2d78ffc88531334295876c80eb009c03a4031806232ca212c9e505a22c82210cabf1c39107e14a8de687cf1a8426996e52d9e172c92d43e38d420bd214dc6291bf90a368188f3912be40c479c8eb3135a0abc7bb4269857e3874a1296ca84b7513c70e4253857e387205fc42b04d101a61538f85246e253a02cc2931bcd00f614d8f388077221479c403780b200dc01e86431dfe016401b803d07c6379c16180690ac61a9c099847f09061084327803b13ca277c1448f39284a3f342d883e714123e9c420886523a21954786403b807a01643538eff0c9e00dc034856308fe10947bd83e31bce0a240628f391f9a16c41f38f8718063acc24a8e4d0076064c4d593f3127500f601b80bf007a01642da8f53106a084c7c282531291092e09380d0814b06540fd403780b2029412585b50d4e193c326861f0192500c01b40c9a21e4a5a01bc0a500b21a9c12585b5000601a42b180c90c9e32fc01b8f852512131c8eb825b10b6279212dc059014a092c12d8de70b6a000c7c280c5167a19645a140378e82098c6528ca304263f9c20687010daa011c7bd8f87006e393212dc5b50006357c0218cd51e7237fc12784c11c39092e6be8eff0056029402c94051bce032420682890b423ce42d494251efe1b3470e964d0f961e2a064c0a500b21a9c034856328061212052cd7d1ea602fc0528de701923dfc02c85b5106a08ec7c28623049619447bd9499252d032602c8f530d464f8c30c40bfa79602967a98059198e02fa02cc9cf014a379c7c180690ac6032409987f51efe166c12d8eff04c200f4a118f7b006611044798af700b210342d287fd051a21547508f390b7221dc7c387571e3a2d042df863d0c6e179c35a883080b3026c04b80591e3a08dc469425b814a379c14a8f828193273ca0189e3014a379c6be89cf1f060324206825b1c3a03fc4ef84411ef6108c7bf841f044a3f9a20fc59b01fe009c4eb824f1e3a18fc043425b93c635f412d8f7f083e093411c8f690d723c7220fc9cf00d2158c3638f8504b63dfc2de8f830b36032420689e31afa02946f3866910a2214c3e787f70b4a3dec2dd804b0426093c0ff8f1c8193273c0528de71f0601a42b180c90909096e4f18d7d139e02946f38f8300d2347468f82630d52096c4e18f1d0846107c2148f7b0882277c57b806b046a3acc5278f69032e0644389935c93c702944d8cde713623e0a4e7c0a5139b379c7c182931ea5253e1528e1c84d31a7413440a5a80a3d4c4c78d5f00863ce44a780a50199263e7a98f8305223bfa469c8d31ed1221614d8f1c814b029419f48599f524efa41ac69925091fd6354842b08fd19a634194328b433bfc6be828900063ce47c28623284a3f342cc8e1d0d023dfc36685a10b7a59349c185ea8c33186479c46438b6a3a8230cc29b1e3a0a7c2e482551ff2) (ReplayFast.packedGroup 6 0x1e4c44f923d24160b1ca6648b9908a0e245f94845917223cc3a082e70d02007c42248f391721a0400f80fd07122d04469c84b01a2193ca9d48b99172007c46982af08e22d1a469c8b911a6007c6778b4b08e22d82469c3890fd5211607e88450c9e54f245cc389117103ee07d8cce9173007c3f588b90e4a2c5245cc01f17aa2c1a44ec2e72c1a46ca447c01f17c922262ef9530910b4a2c3c8905a88ff2b7423f8aee90b701fc5a8485196c6007c637484f9692007c62b484398d6007c5af48319722007c576481b8dee13f449583210e3d1c1625a9038886f1c9421b44bf87f21554278816901b636a46d088890e0a12fa2b9d06f0ae520564a38b209013007c5884805a4162fc21d7c541075d1ff6195945f0e391fe61c9911e8feb007c4478b0a8887110c52d47ef84622bb224bc01f162a447c585441f8e02152412984e30d76107c0c5884f0292225c4158497152e0f6423b8a94847708ec44b8893105620dc63a81450f920cf4a5693288fd7007c58945c98d7617223f3c8d116951f761b5878f2b322b82385c70b170d0b8e0b981e30a960b8a3e3c971003e23d23c7cb8b003e2b923c5c9ef003e27521b5cb85003e2b7a04aca15003e277202bcd590916026c04a928300ae0daa3a6d28710bd1d262a29355117a209c28a88930e911c4e5528aa3152e2a643a187128e5331cc62f8c4318ae2af46274713954a2a8c54b8a951536492454c470b970a2e3cacc8b8a8cf706f40db85430cf513be2f1880509dd01ce38080728b8331746208c550b82313237ac41507f22a6234dc57f273906260388188816302c4551440182d210022e4d479227109eea3e827184f609c421185c91fc11a5e0b481a70a860524820910a8cf72ed44964657989a2c8c78f8a1c8c6f007c56d4627803e2c12307c9e7167e19945a345fb8c7a0b7484387c70a1a54922acc01f11321fc42ac8ada8b8f202425b45c584622ba22e0c65b1121167e07196688aeb0bdc748455987260eaa287c6570e9912de31d889a893f127c5df444b88fa272406185490e4a112a14fc1e3053d112e22584b70b81126e24d8725031608ec0a4888d1e122b7224dcb250ab22e42231c0790fba2e145c58b870e4a118a162c2c51f85123e00f8a4888ff007c522888f15c9118e33d823a875f1514601418b89c61aec0b5c5410935052e00f8adb102a042e00f82db13b101760f9801f0216110c63d8aef02d2052c5aa82c5068613c41d7919f0fd6051441b901f0d660cac190870b1dd2175c3c7827b00b9052e00f8905058a0d0c88d814b0a821aec27883af031605ac3f487eb0dda1ba42f79083106e125c11d94c90e16167c20987291061110e1a1801f16ce110c576410b803e296c52e810b1489110e0b494b2884315d450c441f82022a921a5c9f91392127c50a41bf829206fa16fcb251722313c155d0b3034e3742152cb0317ce152422542a19ce2287a14fc4ff15860c7c948428d8d760e92134cf1117cd094e03f868684771504a934231a1661f9c53e41c1803e07041c9834b0755045600f89eb13d204544e241c199de2bb20c5c4f1068605a40c54115911e2822080c6bb0bf5029600f8b3516622ccc2218b2c810f1e0c5e9405d803e079c57e8b0115fe205456c403d8a821aec271948c804f009c0018086804f0174013803d21963e147a98003055608c201ec05d1ea6009c78e9425007901767a98e1d05be08ec53c4003804e029435380a50006009c02e81c11e72040420f8eff05ea045446f4101804e000c02e81c102023ce20e0c03b1f99040670e87ef00ba515c001405d814a0b0c001802700ba509479c81c11f0a0404759405d814a0ba4129805d004d094e0528003049e3bfc3fc8f39280a237a052c2691f0a094c7a980a5004d09a612981c10005094e7a980031c3a0b7c11dc23b0ff23ce211dce1d053e3d4a06ac16909d64872052c2a1284a3ce2001c0271e3a000c052869b04a5029678e8f53014a3c740018f530476009c15280d51c3908ee01386970149000e78e8027000608ec129c2691f0908ee1618027047650941298f388477387401382bb1eee0e6465e40039e3a3d4c0528f1d0006189c7a98027051a035691b8a5501aa08ea146c0270b52183c6bb4003800610840139425051a3ce2210c027091e3d4c0018f1d08424ee413c833d014a009c30e846300ce5b3c88b873b0ede0e3428744219ea6009c052861d08c649f2001ce1d1e3a000c4a2405d80ba193a001cf1d14f2108401380030b6a0d3413b44219c3a009c4a285a90005107e127863687cf16d4328433f8c4616d46fe42b99c2a0a24707428f851e34d2157cc69003e2d72156c55f06e10a9e9d08532851f35a41448d56846b188c11a425b80224c8212ac5a90c46081c2f990db0b2e42bc36b425199ca34041478cb2846b1cd40da40318062340206ad30119a901d66ca8ddf092a379202ecf2500ba148429780d480bb19343108f2480b347148eb4037955e369a013c0271f0601d44f188771ea600dc8188058806f3e0c4f18027046a01d443b8f5304a23e1401b83cb07860ab470e805d00b100de4f18027046a09547bf8f8300ea21dc3558f530d120a9c70e8037003e0b1c1498a1b1172379a11ac02728ae009c4f180751f0a08d412d42a79f0a08d643b82ad1ea50176089805c82030adc7814075804e)))) (q (q (ReplayFast.packedGroup 6 0x118428f84db0dce482444f90831096226a0edca4b0b8e295a0e0cb2514b61fbc5af9639225a11ac661854b2b220ea473b41ad834a2c1c0d68b670fce2d820d6c1a5160e2c4c0e081ad1642205458d8add096e579444641ad960e2c4c0d681c1804a2c1c01581a516260704240803d853e00f466641c194a226f452b41a593b22c0c2388b15034a08c41b38ae2835b1c941188bd515c50696012802b08ee017452441a1896a1b6c713418b8c9e1764a9d41878c5e34da04fc0c51cb900ae58a802b160e2c944ed88d30e4a15144ed80d1018a190465b8ca12c3611c44468781163501fe0be806b12cd00ae0128b0701a22764062802b01a2276416d80c51bae11dc03f84b50db61aa438c407f961603140d08b0480bb0d5cb1c87c9053e01541969281289900f6196842b234500961c2803d00ba007c0128a1d189a31c404f854d08f2310403f8c5d1f8211f423981e7055e31545c78fc7034e239c40c407f803e11e4620966b154201fc626409f80ba007c01e8025143a3134638809f18dd01fe0a4801f08e601fc62a409f803e11f42398479055e315486b8c4080ff33fc4a64073834e115a01ec389070a00f202bc14901463f14955403d80ae00f402e801f181a31cc0398c6108fa11e46369599188901ce02e801f1f82152c3f684b508f211f409881351ae604545e54057870a00f402e805700e601fc0f6847d1f8224b203fc07f1f82152c3f6847d08e6079c0958135015a027a08ad50304f502b63278528813f1c9400f8a97188e10045c340738e4a007c249818b029200bc0f6823b08f2118a02bc6eb007a017400f8c4f00ae317c7e0847908fa11cc0f381ed188631ac389884f022a20c202bc05d003e260c4c2803d0926015c0f6847908c606b414f4057803e11f463584931546052423984790e5100f61c2805d003e00942ad87e31442285c50f86eb007a2824279854b0fda12d404f822d0e8612dc31d8a1911262254235883710ca025427685df0e121a543598073058651f41a5805704e1027e39286eb142e11c423b8a19013e025201ec01f143e1c9445988b1090e124c0c59527007a1aec1508149111a225c19e838d139220ac0568dc70f1628540d3846b0f0228620a5c72918d504560b4851080bb0e1402e8b3f16ca00944f38b23022a171c23e82ae822b0e245b1405d870a061c0a58025022a3f042a581a508e611e423e805d163220545908b1b241a2c5a02ed66b00b906964ef89d513d6276c0f985451cd24fa208ac1870296009408a81a508fa309423c87dd15d106964ea89eb13b61fe45044115830e1d040a5847f022a01e402e8a4b164e126c343405d8e8204c409a805c830f052c0128187071227a46128830830f052c1c484431649045601283890229052e01281a51f8213cc2a582e30fda12d40f381e913be276c4e283431df20e240c390251bba19041448f6d02963cb20d2c385030e00940d2903b2c720a7c1c6811d1ce227aa0d2c187162a2c0c3fa848e822b04544ed418787122c4a0a5d5a525ed040671d88731da100ae327884b1be500961c28101004a21146268b23018600ac8bc8b8f07ca069c62a91a108e211ac3dc82af188220440a584a318b9052e31f8d4480572c8c62680fd18de00ac7e081e3171e0f9462a8471029500ae6388b23189a317401582ab171d052e32b82ae805731bc59185472c72035c015857b055d00ae23b8471188231541ec879d1116135a012c101004a00ac6288b27130e262c0a5917917260f940d38c59234211c423587b70f7231b462291b1104e20440c384a318c1061e2ef84ed0186151c1ec89b92312371c6a28445029a051c1fd83fd0d7a1adc31a95ea82972c9c6288c73029631847e081e317260f9462c84711e3e31b20a5cc730d762c9c62880c3164e31cc62881871726069c8328641192d04e60c9968480570e24080814b0a96124c01284ff0fda12d42ab815f287a3254a83817d01fa034458185851b82366469b8ddd1bb200ac09c82412ce61e7c3d087d90f9a0c0c2bb81fc830f58e40f1829f283e36d20a5c0250202061c07e858501a236d40f184fb034a052c0d391a10f7a226446e82de82972e4433a814a834b313c1468b86830f03f40688b19164a0314452814b8c8237dc6f980a5a9fa1d4a012c101003e02947e081e302962bbc0d28c0d092605f407e855702be0344a8480c5004a061a0d2c01f08ee11ac5b08b4b2b1e22720a5c101014a128c08080a501fa06947e081e3029506967e081e3046220c20c3cdd90f463662052c20d014a0e24606801f166a2d544708b67132a20a440887ae814b0e2408083af041a070400f912d207614d41c680a5034a11c40c381db169d061e0ed8186834b1bac00f8497034a2d22106c01f162a0e2400f820d19de2d4a106c101075e1bac29f8477041a061e00f84ff10861aec0c3803d27d2051419e87c315d1070616d81c0875f007c27f8b4118060ebc35d8187007a4fa40a2833d0f862b820d0c06d07b234dc9158dea82032114080838918de31340d08b22883f31345918aa1029226e423b8c40820321140808a97154a292c2a38389154615ec54f844b083d040645c8845020231440d08b26820303f4068884511721d040808641018a226c6f988970c9e204c33281a108e22c6a0d0c641115d040639280fd163204042c282530342) (ReplayFast.packedGroup 6 0x27c00f818b030601fc5c68a630712007c418886d0b91060e0c1802480af007c54f85cf00ad062e04f807f003e062c5c6878b0712007c5c38543034315ec418418b871201fc01280d10c9e594417b85ff0e1d02960d3801f189e44dc54b407f870a01fc04f81a1018e0094238801f071202940c5847d26d2034407c890f0376076c3208d8d03321a8c40d4199803e12cc50e418b813e007c467818b1541029603f809f003e00940be8199014a216c4bb818a814b05f4012807f034211c404f801f029202940dd81a71b261a5c95586b3067a1ecc8c58fe325fa3152052c183014906ee04f801f1226062c5c740a5ad2a107c50e405580aa1e3a03fc09f0342031c238801f00fe070c23e80d10381015600f805480ff06840dd8389014a009439d809f018e11c400f855b037e01fc531878f09fe11f42a581e7853a070607c890f1b2102960128701013e031c238801f092607040e181db0c821aec23e80d101f2243c6c680a51b1d076e238801f109e0f9423e8a1e838311c40df807f17124c4423b836a80ff4da40c188d7122e2a644e480d70caa01fa0dfc83126d22a8a0ddc17d0e02068404f801f004a0e240cc8253018e06fc10b41a1870a06bc04f41998a9638cc1dc418b804a11c403384fd0316206a09cc70b1719047606c82d51c31027e1c48b0702723f040cc84790342009404f881b0bae11cc7ec8523253a19540e08cd9071a418427e8f3b10960d9433c857f0c220d548c5832b065a4a8c08e81bb0d0d0476239811d1d4a049c0998c7683832d4c5998b4909c20fe495888012311027e1c2809f027206640d081c100f20abc583863b2b3d0706592962316c5068623e81998332212c3278385027210942ba419988e204e404f81c31216558209cc389004a066440d81390dee06840f891572c6a212c1c68655160606ee2eb800505a62f8c1d54199834207b40f881390c9e212c0cc854b0fda12d409a813108f2045430a81bb16422c8c11e8af2833306840f8819883771cf47b641a1870a04e4327884b084a54f209cc47d0271066604f8b07162606644048b2283332c0c1c782c5033104e6012873b0272206c34e929c8273027c0e1838503e613fc01284710e7611dc0338b07160615bc58981a1096a057c8a98139192a5424367819f001a1364a9941a1871e068408583aa83431fa440690830c1e0666a6486bb1615027e1c4809f1f822c1c01281a10dee3f6440d85230eda195434e81bb08f211cc0cc8ae515da2ba456f889115c506ee0d084fd004a027c40d86f71fb2148c3b6869d1e7619547e082010a6a2c1c0cc8aed15d2275431d81bb12123e2a0ddc63b0bae11ac215860b15c62b6421882e50d1e217c4308817101a4dfc22480ff1a95068604f8fc1160e00940d081bb08f213745728aed15d62ba4acc8ade8377068404f8fc1160e06645728aed15d62ba44ea959915be11ac45341a1813e3f04583847108ee06645728aed15d62b8c56f890909c6265498888231052205c30b879d206603fc23e89d483331374012409f813e079c56d409f8712027a07dc4f30dc203ea04fcb07004a1cec068819910365a5494e802915da027c4ea4199870a2c0c5898adb01a200940f196511c661c3c2a58309062a2c44ade8ddd1ede1aec59c418b900e417419083092135052e0d383ea823b295c5288a4d1982224203fc66511164dfa01ec07f12ce01bc5264025870a0092015cdc71f8a4682012c02521aa00ac00f803d17e901562f68a08807b00ac00f8025029600f402a811d08e611e45f3801f17e6007c5f284ad00090476012802b029600f402a87e3035e161408e8217034e06f43de88990419047600f8b9113de15ec5c6405588fa06bc02a801f14020f9402ec47117d101560d787e3003e2e4400f847d13de11dc0cc87d719e2225c39283de807b009481d9639053e333401e941f00aa0474196832900ba51348d1826f06ca193c63b414b8056007c54080250056052c0d0818b003e06ec23c8beb0db609c20ddc02b029606840d780c70461068623e81a080e7007c5b8807317c906861dc801f08ee08cc0e08a80829700ac00f81a1031611cc23c81e71f82052c3898a9e8297007c0dd814b18a630f462f90d718b5052e0dd801f0292052c002863b0e922f920ddc01f189630e462781bb188d062e015801f03b6272454b80d10315076e01587e3003e00940ed823b03fa0904138c4fd0a9612d488185ab0e31076e3f1801f0d661b6c0ed8240847700ac3f1801f004a07f411d82419806317c504857b18b508ee25a947d08461c620fec02b03fa1614118c149003e06dc3de889917e6083625b800483fb00ac0a4801f142e312c21b8c4e834300ac3f1801f004a11f40d0847703fa2a5454d89c9152e0f6427080c3046249b435992d7041908c654a8a9713922a6c27083d914e601bc858820d88e22a620fec1a108fa007c0e08bea83b71e5441687bd029216140db41c1803e05240d7888f137228020d6c01f0a1100ae01290d5162a00ac58141a58dce39ea015c02b08fa2c1c58985c70009036e06d960d0f220314aa7402b87122c1c0d2802b13d2276c4f585c7045900ae0d28b0700562d9c068864f013d00ae0d681a500562c1c0e0872503b607f45908add0de612da0fec5c505ce156425b41db804a13f42ad81db207658e40b9912d071a)) (q (ReplayFast.packedGroup 6 0x22c37b835328160cb494c8eb9026a527a102cb71061a2c0a0f6c0fb02e6023c28283570dee490c10081ed29160e74864922305f648dc3878313062a0c4420d871d283e00a463b41ed81f6023c28281730cfa1bdc9218357040a1c741968315253247cc1ce81ed0e1d081607d808f073a080428286f7040a490c36242018412081c38741fd86ae141438e832d0656106ca24875c83db081c98c885c81f70e1407d41db8a6e18f4afd8fa6831714ec48640fb81f6062c54041c18c7a031c930418b8376070459288310f5a20f43da818a838306ec0478b0309d64e9c41d8fe322ae0e349bc8b7083431bdc36d84f7063640e4670831f061206820dfcfa9286d06eeb4a808e835b196c45a41a1894a0f441f8800d0cb906660d391588317069c8328c4e83070b24346416fa35a0c7c973411598ca007c5ac408f822a023c3f541198a7203148794115811e042e1c28bf2811f023c08a8b10811f023c085902b0305042e08c808f022a0e14012818302e6077c53380d702de062c89d88470f361fc44ec810b1616057c27c96da831744ec41e90830d7653245834183823213a429d8115070a2c0c088c11115b5046608a80b1804a2c32047c08f023206c439d839d016104661c2802511b5023e1c2816f022a00940fb803515ce291489d8343011d02c6a098119016105be08a83851605059e89d883d101a14ec32080c5257601fa0a8cf111539053e16396e0829709a441e4139870a05ba058c0b109b904561c2801f17e20e1408a884d022720f478881ae81630e7446b9651045e044c07280b10e1d04561c2801f01f700945f640b18622053a029c1c300a501ce2a48072815b152489d843d1079029627a86ac813f18f403fd5fb227501ee0008eca80e73bdc41e87b5210639aa02bc5e300f500961c2802480ab007c5318b8d0f1e2e248f0836a80575a540f940258712015c03f809f004a029401581ed2cd611cc23c8fc10a46015440d8357253a462c2ea8fff065a527a02ac7e3003e31a4626885102a23154620892d08620fe41ec84e1112222f44018655028a178c3b68639178d00ae05284ff00ae01fc04f801f004a156c03981c3034e02b437b881b0e0a0d5c8c585d50d960cac19680b101f600ac504805512f225dc8d086730f6610a494e87371fc614bca68918e8057462c359802b0baa069c3f1801f0902045445888b3143e2854339863b1b8e4a7441387232695045600f80c323421edc3dc87bd104e204444c8dc7188618ec3a5402b834e007c116802b187d03ee1ab85d50bae1bdc0028fed0bee11ac37b81a7003e019c07d88b1143221bc0e640fb80ce069c00f83e52342213c4ba8bc10f7218ec39b82e510ca587a058c35723161b2c2ea86f7003e25cc3e380b1090219ccb1a40b1942e25cc1ab86f703863fb42fb8083177e21e485787370ce20be4a228c4701f2243c4428e1104563832056c1a7003e31a462680b11439029604f807f003e009405280ad01f604543828c5b1536300c3d2847318a5045604f805700fe007c6348c4d154211cc3d28c5481f7027c05680a500ae007c01280fb15021a5c8ca8d9281f7007c6268aa1029611e462040ad814a015c03f809f004a02b407d870503061e3a07dc01f171e2f0c49640ad814a015c03f809f003e009424980ad09fa1bdc79d80fb132e060c5c687d710da3e2a07dc479014902b6634885108f211cc2e040a580ae01fc04f801f004a01cc0e181a703e63f040528c03125a2a6c5048cd902d246841c68d48814b070c0f9801f015a029466c838d0af22a7c44389c8814b007c50e819908d60292056c01f152e31342bc838d19b1029600f8aa104fa3102039c057013e007c0128073143a5a544f7407380e60294056809f0fc615ea056c057004a20c4b4a8850814b015c04f801f004a2e1cb4a8c4c80e7015c03f809f003e009415796951719015e03f809f004a1c0409c81c300ae24b42a580730e5e128c2ce80fa80e701fc04f870100ae24b47e084b50a961fb42798139003e01cc0f6847908e604d40958131022a029405688431546310c4278bc909e205a41a284a8814b2a5c24f8c3880e701fc04f801f00e6085c0028f1f140101ce03f809f0e02015c4968fc10272070c0f9854b22a61acc00f8c4b00e6313a02bc09f0272069c380807f003e150c02b80a50a9a59ac2c2867b0f721e5c4088167031618fc6a284490862068423594df14290686a6f8a188317537c11641679896486450b40a580ae04e461280a5027201fc04f81670d76027c09c807f000a18ec3a288970f7631e20b3c1a7003e210c50f80b1818646843dc87972431029602b809f027201fc00f8c4b189e1aec612807382ce285a02bc4e3013e04e40d381c300fe007c0c580a50a9a16740d780c700ae18fc0398a9507b2177c6a2880f08e646c437a40738386052403940a5813e04e40d3807f003e029410b86bb1b262a7c0588745112e1eec832418b813e04e403f8389003e02940c586bb1b262a7c78f89c88317007c4218aa3143e144c0a4884f08d606b209cc70100fe027c00f8139125a152c3f684b503162e345c38547037659ac25181a10f1506ee5c6854b1f821c040f98a630b3a04c409a836b022a177c5b58615068a472a0c5c56b004904e6380807f013e007c01284930316060c0dd847903da48bc09c88308377) (q (ReplayFast.packedGroup 6 0xa8604d8002853f07941e241b78a7a06f40db8519028a0a7c82f429985323d4a14fc6b3045904e609c829d8236395a09cc56302710a36021848284fb541c01f427b82363e32138c54b0b7909be2cd866884d3108c7f540bb804a02ea12bc02529c1090608d9312847b00e43c7423b82364cf2118c11b067108be08d8334845b046c19d421b82360cca106c11b06610816012963e83fb046ca6241ed8236347a0acd17302b107663148cb483af15fc16b41a9823606a20d1c73f034500060009302838303745ca41a1848e176a0c5c3870a0d05fe2a490c082f31acc370818a821b1eb441f90df236220dc41e85ef107613ac2a985df21fa05fc0864139800a04e40bc81d9038206843d6883b212a046c375865923ca1d8c1c685190e46075a0e0c1c1023607b45209499007205243ff8c8683db1eb442088651c12526c2eb86312bc2284a0e0c7ad108221940e081db8cb23824a4d85d70c621a2a0bcc179152619641648f4b0c7e2a120bcc1d90272076c56b81791c12526c77b85d70c62523a0edc53d151e3824a4d8d770c62175c32c82c91ebe524417a860b150507660ec813883431eb4509883d101a1ed42b0811b03621cd40d0853d018206ac28b95391819075e2b081b106fe4bc46d58a75007107063d6884110ca211c3cd883d0bde046c32c8a0f05aa43ac1cb87350d22175c318914d0072028c1eb8c09018606e4b6a93dd01ae2ff40328e6083430e5c0d0837e837705244408bba83434bc46d58038833b046c9ca417985aa274a0a5d44f043605e49114139800a04e40a58a910f5a21044328a11186e1964af18c0a8297052c3d6816f907a420c0b7419b8d661b6c0c5c953007105be03982231425059e548814b80e6271a09cc11b072e4e540eb802682370e24000410d890e0524051882f08220612085c66710e90006085801f00022c4a085c10b0003009400083850029027e47e801f12f500565f6801f1619000600a809f0002025a04fc01500020e145fa407f95de007c5c9400199da00041c28e95160500066768001070a2dc2000c001002a025c1c28001002a2fd2000cced0002027c1c28139023601fc59189db02ce2c6203fc001070a009409c811b09f205cc392853b029644ec916807f107620f4423838d0c8242543da879b10ae48f40688a170b0a035c16382bd1bae04346e2825705e1052e1c2809f02a2313208dc15f09f205cc3b281df02ba5bec8518711281a066c1b280d30236044209cc09f070a1c9429d814b164601fc32081388297027c1c2814b0e4a14ec550807f0c822a5a04fc0010e4a0e1404f912107ae0a9204fc3851606027c0a5c7ad107a3c4409cc38517cd027e1c28a808003000404f83850272282462e8167180504e61c2872509be062c35d8bf0813f000429d8385013e05bc0ae822b071a425c402409f8e4a00941298c1d1f4e062c41e88a50d763c446264001813e00040a581390d0d052e1c28b03070a280429d8fa7107a211c3cd87b50e4a137c0c586b30a0a0d5c0b980c1036e051420d814b071a0d8c88083370dce1ff20a5c173018206dc0a2841b00ca41ca047cbe52be62eaa000c09f011e00941c281fb1606000409cc15118050006392853b09be3e9c0c5883d107e1acc3da908321be586c00083651f56059426c8e8f1502052499681b7030a0cf4060909910f5027e00a813902e60d5c28281df252205c41c28931013d04e61c28b03070a04e478c8a9a8273052c7d34115815a284a088cd711b0635aa07dc34f0791023e012808f01f60e1408a40fb811e005401280fb070a319c00f8b5a81f70e1404780fb004a2c7c4ce87ca81f7009404781388163530c7d3408f870a023c10b8385011e1fac592409fa146103c891408f811e027c5cf8004813f00540478097803e2c52047c385000a2c0c00a808f17ea1c9404b851b03b62faa04bc01517ea2a0404b87ac811f0e1404740979f7a088a047c53b002a00145fa8bf10e4a027a014cb6500e6290200ac029002a007c0584029811e1bdc00a801f074200940dd80290a0a0d5c07d92af012e502c84c832d118a2394475888281f706ec00a801f162618dc1c780050a760b4c96184af0bf500a60dd808f002a007c07d915703420e34589801f0a7600a41f98a52805314ec00f802881f700541d0801f037603ec5768a5b108605a427582dd071e21fa07dc015037614ec00f848f005313ac0884015870a00a407d8025011e141495783570dee502c84c832d002a025c46288e51262220a04bc00d001e220a00ac6f706ae4264957850502e6490c0ce819f1106077c00a800d012d00a60128bed17e6023c37b80fb041a157c1798029175614141ab871d065607f4116875c830718f40e0874520f6300a014c0fb03da083404786f716e20bcc1ab85d728a200a436d832b0a3a58d45798655030500a610685d701f607b404786f716e208143b98655005208bc5818183834e001431e81c118063e9c4208865030508be17985050e2208bc1b48c7701722c0c29d81a7037a1ee4432800523b62f9a102c38d06c608bc58183570a0a081419b87fd033e059496e87c11fc63c4441d8fa7180508be1ab850502be1c4419b422d899e542a115c4df288108160a28204841b023c0f68025041a07e417b915706ca4072106c0fb011e1bdc1a9820d0656502a106c08f01f6) (ReplayFast.packedGroup 6 0x2340ab8158811f08cc027814f08da03947d3883d0f6a06bc05281411ace05144208865005e013c2068173003e001432c8bf110c6023a0a0c0e51f4e210443288470f3620ec84a814f02821cd4017804f0a0606c4052801f02361b5466e800506ae05cc32c90eb036e175c911871d071a1b9c3b441418ec2029400f80f112ee3e9c41d883d212a17bc0a0414f8a7a085c072414189be1d84052802f0a7a007c07889830412080c08d81a9274a0d5c0aa40e5809e06c43b0802f02e6029400f80e5041216341038593116225dc0ef85d3235a449c4ba867f064e199c08d8357028225fc7cd8982809f013c15082c4821f007c05282aa809f00bc0bc8173014a007c11582df24460e3417181af17d6030c29e8569108e1e6c41e880d014a007c2f892ad07b205340a38fa5119a043c28a83cf086610d42d1814f009e4cd437886ef125e479a0d7c0a5035d0b8e00f80a517c90b7e16b817885b30d7c6cb42d781ae053a162c0a5003e1d84155c93101e1085e05e80a5003e2fa20bcc761005e029400f8179042d0a86251802e842f00bc052853d003e085c4ba896d1162159cb7d883b01ae37e210bc76101c905e62e988b101cb0294017801f054200bc0bc80a5003e019c072801f0a7a02945f886eb17ca0e6c5f440f1814a007c5fa80f1014a085a078c09d01e20aac052856301fa48b41c6885701ae44ec41d9095003e3c5c0dc8be68557029400f8bf082bb007c500409d803e029404e802f02ba28040d8817303be428ca0692c10286008a0aec0a501e2007c5fa82ab014a007c1198bf3014a00bc00f8ead02b908ce05282328557029400f802f0543174c500415d82ba108450e415d82ba05561c6880481cb039450041138a7a1d1a078c179005e05540ce8113014a03a2077c98d0a0a05cc06b80f101de008c0ad867d083658045e54113805e0d5c0b9811302be1b6c4a091208227029400f8bf3014a007c5f5853d017a1c943408701014a00bc2b1801f09be3e9c41d883f108e24bc4998be9212a46c43cd81b710ae0e34904876709721bbc378865f08da2f945f385f107b2044c35f85e9082906de49a81430a0a05cc06b80f101de008c0ad867d083658045d540bd81ba02f20cec179005e0d5c052801f005e00145f98bf51dee196441d8841212a21946d9924e82f3007c01780a5140205561ab8505081e457a0a8c0dd059a43ca0a5c14723b1044e166836081cb02348d6850302e6077c8518fc902b60554072811282730824101821a8227008c80a8ac8820f159c2f1956a81cb1584a27852d2a15029637d802f853a00ba04ec40f116500be04e80e5014a00bc08383cd0f5a20f43da883b003e05240d780c7255a06ac28c8bf52c862f942368be8813b06c407280a50236007c08986d50e6a027411d875719ba1914540801f126a2fac5f390db029247249568be4822702940178107803e2fcc08987ac81cb029408d8563004e3acc09881fa805f00bc052c11b02720294175834d265d029607280a50272046c2b18e57186e091c804815081cb039409c811b020e091c0d883970e6a03441be837f061e0c2c3ab8ff10dfe0efc9e5410781ca0d4419e80a502722a44619814b14222ee416c8106829714f49e2883f106e13ac0f282ef05be43bc358803881cb0e5c0d880a50272046c0db82c305de03940a5819d04761cd40bc949904f60dfc3ab83051fe20cfc00481630459067650880c1053e13940ce429f868a2ee20a5c4e9072e052c06889cb1bd237144e38a8505760462072c139036e0bbc1cb80a502360a7c07292b9293200e40a48a0f0ffe3022072c139014a0e5c0db82ef053e13ac161853d1866284406080e505422f4484c84d92446035c87942a1814a04e41778a110586041e035810718150a7e54892b9151d06de1cb9304833b377473f8d7882ef37bc6ee87071bed0586b588f6882a33a0400141079f464f7c9ee40e590ce4f7cb6a40a582360e5c09c93e105560e5c09c811b014a0bbc72b87ad020e03941558139014a041c1cb814b02361eb441d9095247a48b441e82ef05860af415b815113ee0a640db4151868a0b5a083c10702a23022083c2ab0ac6046c09c80a505de0d440cd87190c0e0a82052c2ab033a44ec171883d0bde44e401c883b102e0e5c08d8e57014a039641f90df1776041c50940a5872e052c08d93a50362079424c840f053e43bc9c881770992035c0728161269e0c3c05282c517b22f4c3ce8bd685c706741cb814b227620ec84a86eb1d45041e035918302ca041a16fc761072e046c9d281b103ca103c14f90ef272205dc19e84c901ca0584977934f0d660c2c86384a5273e01147f88dbc833b0aac27593a7033a211c3cd839724ca283c5db82cd00d64f7460442ab8236395c1558a9285af0a6478a42ab82720e5c15582eb02960b5c17782c30236271c89d922d107620f414c9095036e0adc91e42d78ac6046c1758a8f14e20d4400187cf2d650aae08d8e5705550abe06e814f8a7a03040a742ab95260aac27493510e4a44ec880883b212a1d8c157913b107642544e38f17058206e454242af8e4a126415742c5814a12947f59674855f2a1c3028a8485570e5c9328a8e82ff083c1164107908e1e6c41e87b5018205fc16c903f020d0a9600194491e3a3ddc15182988417066c93641b78faa1ed4060820b036d))))) (q (q (q (ReplayFast.packedGroup 6 0xf12042c02f170200e426f853d006615a441e87b5010a05247274085805e01cc535404d821a30d2019c0850066046c017804d29ca19bc07c89ed03a2281a026c039010a02840518a131f4e20f42f7883b1fc6069c26f853d115622b4502804d072a1f6c852961d25ba038406f872d0e56198c0b6814b019e479a051c0e5010a283a050c10f010b00cc072824705de046c01c80851f4e20fc41b80a129ae41ac19e834f0dce4e2c54793291521028601c80851f4e20fc41b883b1fc6069c12382ef0236137c05180e7069e07ac05083c1071a4b740b284bd224e03a45dd8c3718021aec2f2870881d33f8c84a82492c3a199c23a8c1681cf028c042824700723e9c41e85ef01622a4c89c8c3681633e9c41d90952a46489c54840a3807202147d3883b212a3f8c0d3824705de046c051834f03d60f041c68147049230ca051c085186a489c547408585de046c01c80850ec2535c1a78140810b091c177811b005e021404e834f03d60f041c68b83005e48b45c0409d810a00e4017813b0d76254c5304085805e2dfa019c033010a00e40518a132bd202c4002809d142102c60728033141d028e019810e810b001401980390162043a019c0e901ca00e426f81171f4e20ec7f180330142021400240a183d6069c0ab408582fa0d3c08d81eb014614f401c84df022e3e9c41e85ef01e2050c042883f236205341cc95e91a720f04161814f1772258c05081ad182e039c2378bff0c2a041c1608e04829f00e404ec6bb013905365dd85e1059e06b460c846f1802107460640a3822e046c0a39359014600120a3c3991869028e01c8fa7107a420c41d81a7090e14f42a9801f186a25644aa8bb707321cecaf4877518663a7cb09809d069239b430d87270d7e1f7c10a88328067001407280e9028e045c019814e813b069c0c1403380723e9c41e85ef107e028caf4814d227202744ae896100650536af48a91007247dc0a6921f0d7608947d3884110ca20fc41b883b1fc620f426f801f02b212f49268dc90e120d1c2ee87e10fee3c441f04159a43a4b7415482c1240a2a12051cfa7107e2a4c4b289690145053e07280e9029d051e002814f0072045c0ac95e900723e9c41e85ef028e05a489c829f2659051e1cc80391f4e2104432883f106e137c46388cb14e22a442f086bb23ee1c240a681470dce12f437686e90ee6487432a82cf01c2037c319868c82b306ec549414f822e00e47d3883d0f6a06645474117800a05640f5834f0236045c0ac834f023600e4017853d02f207ac5c18b69029e0e6432a83c119d21dca0bcc1eb005e53845d44159807205060178b8316fe2984af4814923ee2e02074c0e90281055e10c9359028a0e349628531039103a6074803882ab046c6e6414181ca00e4017853d028207ac26f800516fe1bac32c814f16d24d641c69362829f178416781ad020e2ddc2378b728283039401c802f09be14f42b4883b212a298441e81490f6a00145bf865922e248ea09dc02f170103a6058800481cb00e4074813b20da284c29e84df06a2043c7d3883d0bde03c441d8fe3034e0e5474a87db2c3a035c32a829701ca372c508413b81d2046c836803905de091c618926502270e3426f853d0ad220ec7f190950226069c8c38a9304922a42089c02f170600bc5c084df0a7a15a441f90df06a200bc53091010292082c0cd86e7097a06145b491cf00e22dca074c0e920da00e40878fa710760434509410f805e27b2086ce45000903a607480ef83d6013a074c0e9000a00e483680b11f4e20f43da8199152503a601c802f01de03a40d08b8081e3082410181a881df03bc0178a610f5a2104432906d000a2e040ed8b8281df00e4074c4df0a7a15a441e802f20da420c0028223170503968c389c68147027401940a1abae30ca019cfa7107e437c41e85ef0f6a20ec7f181a709be05244a98169244a06ac0518881006502762ef8953021a1c0c8cc40338d6e06143be80a12c9a00cc3c487d90eee0bfc09d404f82363aca026c3dd0d7a52aa017c02f009e013410081c6805f02942b1802f021e4ba453382d7014a00bc04e810e809f013c07280a5009a158c01792e914ce035c100811b0286266cb668307122e09cc0748673031a4ef2027c005014a01342b1802f25d2299c06b80e5009e24b426f853d0ad2211c3cd83da81d3007c4c981b912e50396026802f014a0276974815c811f056c0bf404d814a0134074404f809a0294017801f009e5a544c481d501e1013e02780fd005e14140b980a50ac2158c00f808f013a5a9c37b8a672192186406b865507ee119c0728c6b0226312a072c01f1dee20ec40b845918ae3c7c623409d811e00bc02680a5003e2624251819c811f013c07e80a50ac6023c53386f702362642047c04d014a007c630853d09be15a44208865108e1e6c41e809d009e0294026801f18da0b544c4819d0daa00bc1ab81430a0a05cc1578c59080603bc628808f27ba175c0328fcb2dda10b204ec04f0ac603f4242408f85aa03f42b195e10d2618c432a8cf924b9013e02680a5003e013cb538bf4809f5a5404e404d805e158429e81b1009e140c047804d058a1cd42a78dab085e03940d7404d811e00bc02780a5003e05040268a0082831d8404ec0a5003e24c404e40e5ac7a030c41e880d088a0f5c70384a0809b153c026848b03be) (ReplayFast.packedGroup 6 0x566472809c81e722a400f88b2813b05441e8800f0b2200742c180cb02b20a0404e914f084e1924242814d05ea182cb2f93eb02bd0276836815900ca23c4079800f0042160c0b181670426046c1a8816f013a38240e98263078505be2c1800f02ce0d4410980f30042058c01c906d02b201942c8801d0502032c033864b029a098c750816f03d211ac38c94830d663a9446c88d51396485a0b7c1670b06164400e8281001e032c0a68ea10426098c0ac83d12cbd05b61cb939e82cf05642c8801d0502160c326815f801e0074065815f02990566007801d0196019c1ea859107a60a040ac8157937e055c23441598b220074140800f0196160c1cb8159029a0bac109815f82960ef465641598d4e49920abc6990d4205320aac281029b046c14340f3acc203cc0a8814d06ba019c2c8858b0b060094051847120ce1944235814b0f9e329494a9426829b05340a8d215029f007c49a40f3801e008400e801701e6078c0f0809f005e529a079c0f303de05361e8800f0042007400b9121129600cca5340f381e607e20a5c591003a0a049e940f3acc2019c1ea859107a600742c58583002e0094079846908d611c42b7867729121bdc0c8942728ce19240a58ca505020a1a0a5c3d5091a4f4c1569256828f141481194268287027c0a0c02f242904fe0128d3e827758441bd845c822f0e443928786822b0d0c8db41139892007c59d410f9cca59bc1418e84821b40246f241079fce39ba07dce651d960a546da4087810e27fa078ce452b6d03a637c8f0681cf036406e8ae281cb15349a28480814b2b2c0528a6c81c3279c0178a34814b029452c40df93d600cc51b40cf81b20e5470f40bd830e040c0828d90816308b409f821a815b19648759175249d028e01283ca81431cec809837e812305240c4408f9c4a3e2415d8f22811327640198a0a8107284c1ca89ec81032f740178afc80cb26fc47840298066046c026815f069e00a421f806505d60864a6b808101ca069c0564065805201341a7803302be07f427c802f01421b8c03283991b3a1192032c033009a0d3c21f802901060d3c019815f034e14f41778064810710fc0af84f901421acc04181a7022a44ec41e90832bf9020e61a83a5141d020674a8c3480cb07ac8838fef01f605941c6943b25ba3f8c41d913b274e139c63f4029809a0d3c019815f09f210fc01480a3016202040418261045a1acc03240838ed6136483540818e760e642af834f087e057c0fe84f90236122c1e080830dc6023c0448081031e02449d79517116e0c6489e837d28f6404a047c0830e76157c08d848b0ed613640ba87731d720c641bc913d0c5206d2032c033069e10fc03240838e76057c73e822d011e0f447f5808301224ebc06f8278816300cc05086b300cb0014032913b107a420c9da40a387320d3c0f59659026603ea032c073141d00a6019804d069e10fc08d8029071a01940f58eb2805300cc1a7843f02360f140f58005005205bc89d40a1845a02841174029834e00a47808a0e80cb069c29e943b186a44ec41d8fe30ada0422026c11b0ac60194026834d01460e64152404d80ca013408d802f0ac6028ca6b932329c1019608d853d0ac602c419e80bd00ca000a058c04d0236069c017856321d203541c680b1019e0bbc17581f529c23a7c0749442819f069c08d92fb21d102c608d926505de5ab2026c11b034e00bc2b180b103ea033c19e834d06a20384874838d009a1cec3ba80e70531038629e800514e22a3c4e391a701b225aa026c53d1f4220ec05e802f28860134035935701c1033e2b1802f016207d406781670009033e08d81a70a7a43a47d0838d107a0f043da908305ea03c40328261019e051411686b30e8a06f414a8e5e81e3046c29e8fa1107a1ed46a3848903023a7a074c34501b2283a072ce95142502c6058833d023614f40728065017a193c3618f8281cb046c07240e7854639b2072c563000503868d38004817b13ac0b485648163069c05e838d073202c206fc15502364e94011901306fa0dfc183827f25d902f608d80bc819f13ac0b490e11f4102f62b183c5078604bc00140b1a1d2028e74a8a9281430c5c5f74033814200cc01c84df0a7a15a4423879b0182537a050c0a1010a00bcaf48b82814300e426f853d006615a441d8fe31c4214f401980bd02360214050802f014611b45bb40a396ea00e46a98f7b07b22dca050c0330142030429e81a70e410286002853d005e00cc04295e90072137c2b4884110ca2dd47938b82813b1b547048351045a0e2c13182f4810b0214019803909be00bc29e811b069e0274050839901464bfca7286550cde03040588779182d02c65b781511735028e01980390146137c29e8569108e1e6c00280c12431028e04e813a814300e426f8033013a00bc29e8b810ad220ec8598c36813b14f401c80330142137c04e40a18a7a00e426f8569107a00bc7888b74813b15a441e87b50705021604280391f4e137c019809d152200e426f80331f4e20fc41b883b013a0284051833d01620e6439d8a8f2bce4ca2058ca8f26a24ca2051c03909be00cc2b1802f01fa07d47d3883b013a028408d8a8f0162538454940a1a0da42cc549409d907e437c41e87b510763f8c0d3814902d24894b5f81aa810b027401c8563005e00cc07e81f5023641b41a880850226)) (q (ReplayFast.packedGroup 6 0x3f400f83a1036207cc01f8a4f01b6291201fc477052e007c01f8b2915c212fc59f403f88ee0a5c1d0803f06d6036e1c980da807f007ca898dfb007e242475e41b1803e06c41058b5116a6294c27883430379082e0cb8477052e007c012820b0542293c526829514b5082e23b8297003e0e840128851167e082c14ac54d1aa61cd41ec82948543154414b41bd8dd60a5c07e80250a9a1cd406882db0eb61d643598fdb071a0df418c86a72795065e00f8b08832b20a4150921280df13841ec84fd004a156c2a68d5320ce067423886b30d921b446e3828b1052161c37c8d3d0c2e01bc819841714a20fdc0ca8ca9032d01be03782a114a206f457c42a190522044411881707b214fc40f80ff0f390a7e6018b4525622cb209dc0e30cce04ea14cc3d916890a5e23e8282833b13f401280790eae4584398819c852b00943ad82db0d4e3d5a145c19d02fe1d6a144c6a713610976291825c850b007c5834283803e276213cc01f01ba09e45a38a51022a2d2a13fcc3b003e2caa13cc0dd109d00f607e8255003e00f2105c20b188109ce599801f1885095617e891e849333f468c828b19c9091606889b0846716d49e5415182a219044ef422b803e56f2114ce8b0f62369a0d7c357035d05464f489e713d6054450441c78b86071a111cbed005e2c0a10ccfe310761f1440e93bf095647ea10bc55f0c4a4a72087c10f1d0908562aa84b08417007c59841b98c8a06e2104c74d0a1d08062cd85bf047217aa0fec0271d423d4a0f5c11b016d076e5a7801f18b5037e80488c901bd07564b380c7048907461c380b92796062e0e885b9288e0e1c001838703a216e42ae81d903aa0c640c58db5076e0de20c5c3870316074419785b9288e4f5c6be8eb31ed239340f8920283b307442dc8213001207642a68ff11b7507661c381d10b72511c00141d5870e07442dc944703aa36ec2a6800283ab07441c385b9042600242ae8ff1016d07460ea8fe7266e16d410980471b0a002466a838700723fc40e841d59fce4cdc2da8213008e36141c38735007207546d283b727f9075619f933683a7072401c418b863a0c941c380090eae3fc41858325031507466d78e4300ea0a1471f84951e5d072672180750526392c7bc84951f01071e3148158801f003c9de41bd801e0b620ddc00f04a906e600791ae80b3003c02c41b7801e1cda0d7c00f107106b60078d968357003c86d41a9801e33420d0c00f03b1067600787f28337003c3624199801e0eb20c8c00f2d1d063e007875e831b003cb124189801e43da0c3c00f2535061600790128307003c3394181801e220a0bfc00f0e6505e600790ae82eb003c82a416f801e3f420b3c00f0d5d057e0078fd282b3003c2cb4023801e008a026cc0b009a055c602404d81de01340af815915c1057e077804d005e2dd2026c04d160d05660178b0682af07c40128eb2814707c405141518a8252020a7cd2f045234c2050c00f0141052e1b7821a82872e1c00f8ae082431fec0908285028337dc7158dea82433d0472084951e79043e4388eb48203040401c40f59bde3c141448f3e81db130c268871a81970e34087409f801e53fc32585930c3a1cda00bc3b1002d027646f8efe810b001431f863d181501e601290b680cf1a9c9e94065819a4f4a010c207056900762be93b0802f0edc01b400f91da005c00783d1226a0074010802f12210076010801d09d24b1406389388043005c0ac894a802f008400b80671309005e010801700ca01e40fc8935003a007c01a88e880f3005c0108142802f055c00b4067803e240a032c8e5002d008601085910b0619449f78065136e23f44cf8641018e37ca032c00f07a2009493d814a8043258c47693ef004100a608d8002804300bc2c885830ca2046c01496ab1239007604e895a801f003c033847100ca005e2c885830c96520c079400f80ca02740338085013e003c4c2898112f225cc35d85f112de11b40328085001e261404e898112f21aec4b985950b061b942c8864921ba25f2007c939001e007c033846d0282027c49b85f11285003e04f815109d2007c0078655002e23dc47f82d310b2481200bc01f0195003e00f806512060a5c04e808500ca160c2c8864902a2165437280670b16003c076846f0242183449180791f2a1aec490400f813a0194042809f029e05442c185910c92007c2ca86e5001e008400e8017132623e414b89bf09d215a441d909507a21aec7c78f9902be268407a8917134d057e14b80d70c761104b7088ba82a302744d18065138216442c186510c8203ca0a7c0650a6e14ec4d7414180ca02740078021003a005c48189010d7623e204fc085013d03ce08d8f82810b021447640cb80ca240a042c11b00ca021404e89b5060216542c186e51f0d019604e815911da007c03289b500662602032c8ed003e05640a0814f00ca027c48a898d109a20ec72290b312fa2394079406591da05640a0814f0066019412389b3013a019c2c8858b0b0611bc4cf864d27de18346a8863f018e37b2032c00f0b220074065815100c905660a7815711de0504032415788e2019a0a0c141003a16441c3873502ad05060a0917f013d053e47695e9029d0546140815082af0a041cb8d2882a3019c1ea83d302ad027600e81590b22160c32693ef02aa02748368150813b056404e812311e1) (q (ReplayFast.packedGroup 6 0x51f401b81ef27ea3fc2019c623006e032c0198387077a043c328403382da020c31185b50ca2076401b814b03ea128c9f0835905d6081c0d695e90196022486780df006627640628b3b03622b82019c033083102261b78ff1016a02bc0fa8dd7197632e41b88751045e064c05e808882db020c35380cb2795020e0a5864f2bd232fca12808302bf40bc792414b8c46052c32682470ca1052e0a58037070e16d406581352795052e065814b0c9d054e1dd93ca82970bbc087c5b50167046c9e54037823600dc31180b30ca216d406582290166444a077c3512d0102ce01b8623016619342d893e30236043c0a580ef05ea44120a5c0b3023600dc311864d0b6616c47f894990012006401c81631b49043e1a6814b078902ce01b8623050202cc1c3834d048e0d3c049810f037a000a087c0b3006e188c14080090c8e04f41c380cb045102ce1c380370c460a0405980b5048e032ca3a83cb078a076435281bd06de0dcc30f8d2b03da086ca4c8af10ea200cc20c8caf0a6500de08d80cb006e032c08d8153021e1a9c461415386160de41d980b6827b0d34109410f8236032c05b811b0c9e032c9ed818b05d2054c6da40cb821e032c66a811b01a20ba481283ca826f0c640af40cb998e04dc08d80d10252032c087ccc7021e0344177813d026f046c52a410f821e04f408d8ec6821f32fc068813707660efc1748cc7043e043a065c0cb078905460c28532827f33cc4cc89f2821b07b411a40e583164032063c2b91b1502762da8f20802f016c00b406d825a0bd200bc06d002e009404e87a9077e1eaa051c7730ee2131c2d6409d811e00949ed408f8002193c2a6951121a101b601293cb00b7055c0684017867a005c02d80a301a1016e00b80252795005e0ab82c300021c04012805b0c9e32fc00b81e9076e1b7c04785d72a5642e42cc846b0c4603e406881cb01a201b406080c7145227c404e80e31c2d01b6002806d01ca277c4ea89e112162092072c0e71c45023e02d80d1000200949ed9511067a00940b040838c9e18840474017867a016c06880010c9e00941e291a901ca020c262801708d210e4047cf0b0b62193200bd425002d020e32792850b620814553405b804a0912003cfb70ede194c26688be80030004012805b07960bbc068800701063aa435287aa8107001c000802500b60f2c04186a51d51020e000802500b60f2c00382ef01a211dc17587011d523dc42d78dfd10f9001e000802500b60f2c17780d105d611dc7e08701000e062c0ea806710f9001e000802500b60f2c17780d11f821c0400380671361016e23e805b02da00047e0818908ee009404183c7071a043409f808e821b0624886408f81a200e419e8701011e043451289f3145e368c1a789d0821b1aec229810c811f05444f440838d4e00940008fc108ee0d3404781890766016c0b68039038e0c8c185913d299e020c72441c78002034401287aa811f3f9c1f6955d07de15fc9a6808e80b700040ab805a82db00040e380fd00b7082c1d9805b004a05b42b9405b88e2016a105c0252711071e1a78471000211dc07e834d0136034419e80f9038e082c10b80e7018234b210bc0fd01f234ea105c0fd01a201ac2d289cb1b11071e07e80f9013613040608d2d0b4a36220caca250c82288a0c4c0011f820c943808025000e53f4033808f26161eaa047d3d31dc60bbc06840678e1a53aa003c02508fa03440038067016d001e8d484710a9a18b46dd8ff10e9e02cc6814001804a07c40688001000e023c19293ca811f1c040f781f101a20004003808f004a4f2c1d08025020e094c94b834d03160c8c0e481678c460f9a083c4f30a960d34083408f804a02da003c7010002001c01283c303e203440f7856f08ee11c405b80250ab618b47f8825b06e2122c9fa80d1196609344e54007804a07c406881ef07420a1c6de8471000e1aac314856f08ee0a047f580090032535c6dd927b02c616ec0e48252800f07bc1d081f101a200946de826924f6094c2d7828708e218b41e180210ab615bc003819529fa07249f993f5008e008c2488370800f16bc1408dfd016617d40c440018d520efc1db82eb03e207a40f78701074200940de81c7040e11c41058fe724f6094c00093f327ea0c5c02381850c560df2000cfe724f621dc07c92f1040e1c042ad8217042637f4003800b0b0e163ca7e817b0ade11dc2b88001011e102c1ba8d2702cd085e7f3927b10ee4bc4380855b0afe16042dc8281000202cc1bb808f1a4e15bc299408f9c8e1c1c047420b83e20344012828883ab16e413894fd1bf9071e1df83b705d607c40f7802502c211dc9fb81c6839702746e741c781360344121828f03aa379a0dec54d0d4e36ea07bc47101f1016e9b890ef00b603da0d8c395036106562c38194835b0d740d641b1a16620ec9e2850d0a160ffa0cac58f0515045e218838f01c608640e5957d0976585208ac01f07420a6413f410b8e72085a06dd2b91e6501be10381c680db23ec002403f88ee0a5c00f803f08e201b45298a4f11822934528806f07f2045c52d406d88e211dc14b806d003e2c1400f810b161101b61688296807f11c423b8297003e065c01f80db00da045459f406d803e01b40e08b3080db1d043b083a100da070442d82790745036e5298a4f149a29641ec84e1032a265201fc197052e) (ReplayFast.packedGroup 6 0x8b202ac73b004a001c329854b011d00ce09c80250e760e6412b802b0ade001a015c02507320f0ca72801b20d6135426c90cd0d42134c17a824f04c2083c03180a0803707c412b400d804a5a2a005d06d012600ac17b802b0036003404984fd004a00cc02a851f0a461494822929d0d961b640c180570dee157c6de8ee3015210ec1b78fd52d2a03347ce820d0b9a002c1ab946880af1bdc18c83250e3e179c1c040558066006c006802500ae0154b498ee30abe1b2c36c81831aba455a02ac4fd0dee019402a871e80cb006c38a800d0b721b2c01284fd005641b40198fd900ae0cbc0328d1102b101960cd85870e72042c0db81cf017e01bc143804303e606640cf40579a0a10a4019802b0a5641141ce912f00ae41b4049800505a6255c2ec811d1401015e012892880ab0c9400d403389fa1bdca0c801b01261b5404f402b8066055c01540338db6006a015d69508e613f404980af1e7600ac00d800d0dee0094019966b0a4a58d42c4801d06ae1c7c074806f026e3b8a019c73b0066024c02b814308f2015202bc01f22ae0e3400d86b300ca015c6018db9152d0196049800480af069c00f9157071a1bdc02b937902d21f14493881d2b8d015e0e68a988067455c1c680af012600cc0028a4b149e291452d859f14a100ce05784fd01261bdc23c899700663f64291929d017a195402b81691d7a0294032960b167a2ca411f8b3680cb53c408a405795c6050c56f8ae915da224411e403389fa024c0578f3b0056006c37b8025025636f414385b90d960c9438f806f2c6900ae27e809300563cec09a90668057009449480930dee13f4012812d026a11e42398fd90a464a742c4801d00561c7c074806f194a4f4a015c01b012611cc09a8fd90a464a747e0851f19b211e4099812d05861bdc27e80250abe0ecc19293d31faa173426d816506aa006c049832506ae1c5419e8655071a1acc0158005003e00cc5278af7165213bc59b4033803e015c0198a53168a13bc57d4057803e09cc57a863b104100ce1ec8dc7104620a441388171022224c9589269109d00ae049802b162e2c645928b210d0e224458d402b8126006c359802b0066312c0ed8bc5012230fa019c09300361acc015803318062efc61c8c470292132a019c09301965a5402a402b800a00cc5398a97152a015c54c401b801a024c27e8025040a24ac8c5801b1e7600ac0328523253a418423c85a081971b043d28c52817b2b7458c8a4b163605a421880e324a902d640e845a80cb019400d81351fb1019637b9635004a0034495918b003613f404982051e7600ac0328ee308f21b1a032c92b0126006c31485c308e619e2015c6f704ce09b42fc86030e76455c77181a1036d006e8c5892b001a0094015801b04ce17e430181b700ca18a430e8ee280cb0034495801b0c06066c8c582670056081404984fd004a061c84d836f00c9006e015801b1256024c012873b208a4a7411086c71b7a3b8c054836f1f3a08c2015d18b1256024c136802b0a460b2c7ec402ba02e411200dd18b1256003404986010c16066c80b86f7012624ac30085f7001a06340cd81b70342462c27e82051e760094771801b061609747ec401b925600348c5860103360ed41ab802a801b024c27e8025003602bc23c800c815f1b54102401b840e080c04984fd004a1d5400d80659e763b8a00dc755012613f401280af001b081c101800d00363cec03240af804a13f40498755040e080c79d812d27a5029600f849d1212038c08a4093a1aa11f4b49866d0cd6029434e84fd004a24ac04992a4814b19ac37b84fd28321942049c32502f2006c006820700c9022631486aa810702a40114081a00a287c16a8c6a80eb007c5a0403b8236347201bc6a327c500c608d8030806700e454d801f14a5005e01b8033007601d41de83b7010207c4041864f2a1a32fc00b85b502fe4fdc03c4017802e064486740838d4e01d2040c03700ea032c01983bd0007000c32193da80eb032c01981ea8077046c0658033016e1a9c08d8033006e032c01d83b7016d00ee01d92850066032c6e78df5056e37a201dc5b50066032c08885b5006600dc06583bd039500ce01b80cb0c4600cc0e181e903ca078403a80830112193c32885b50b52046c11983bf05d64c240bb80811fe200ec05280e100d6024c0a78d3281130e1c019839701120f0c065834d03b24f2a044c037070e020c78582e12bd200cc1cb81e103ca07a42b083bf284a077426780b5011202ba05ad425197e057a057c2eb03b23fc4047d3f50459020e01983970ac2188c2d886510ea25094731823480eb188c03a86510b6a00dc0658083077e054a041c62300ea19442d885a90b6a00dc01981e501965a048678161077a02ca03ac0370066079431180cb070e01d4867808327c619342d485b127960efc0b04083806e00cc0f28075219e0e1c1cb8083077e4f840e840898a9e08d2041c387072e07840f281e90ac20f0c97894250e6a1a9491184cf02c21d441534075872e036a019c623040e00dc01981f1011e01d486780830c9e4ddc65f864d02ea5a040d483bf03a1020e019808f006e07c403a90cf09fa188c1038083033a06f40ba81d106b634f2041c0ef0ca101d601980750a9a156c0658cb9046901d601980250c46032c32885b10b6651f401c80750066188c32885b10b66)))) (q (q (ReplayFast.packedGroup 6 0x53cc0904047809e00440f780131fce49ec000818b02ce0bd401c8fe700d205a402393f5042615fc0aa4069831616e4a7e821300120552008c001009e01a4001801100e3004c07282f50145004600880ee80d3004c66a8fd70082017e00982f50003005c0004011876e07aa000c04f002600442dc855d000205341db81528003004c00885b904260024000855d03160c640278fe71bfa18aca7e816503ea4b240a583b70145004600880411fae028a014cfe7076a0c8c0a58169094e00e2008c00101a2013c1db83bf0026000c13d822f01de15fc140801126da00a2000c001219e0344037401381a2004c0c28070802701c4175800504c6005c00980f301be1a0c09c401380e20bac131801307320edc7e08d25002e4a5c13096cf00be01a40b58a2280e3005c051401980e2375a009c15f002608441a69305058605b2009c0d1069a337c0f781e90032004c107821101f24c1423583f124f6058c00b856f225e36ec00b826104c60d34002809f01e602c436680da8033005c1a6803b19be07a40f7820f0422001c002855b040615c42b780bd25e2006408d845f205e194c31485cb002206d40bd8526823736ec08d8469080e10240b781508237046c09fc63d01e5046e09f836d1c45018600b80a3030a062a001c0030616046c030818584c200a2030c30b0632046c43b81750052517c06d816101be018404041838b6a403431182eb1bf9000e185811b000602f20bac31906161c64a2f802882374c141b781ea80bf046c02f408982360222063c11b018d05ce08d94868007046c001416d823607f20b5c11b127905a608d81c88043046c010416582364e4a0b0c11b02c101a608d80688193046c064415f82364f820aec11b1b01056608d94e682a7046c9fb414f82363cc20a5c11b2279052608d8d16828f046c7bd413d8236345209dc11b0eb504e608d8f84826f046c70d412982364f4a092c11b194d047608d8d7a822b046c69a41118236369a087c11b1c25043608d8e6c8217046c6b141078236351a07bc11b1ad903be08d837881db046c79a40e982363852070c11b1ae9037e08d8f7e81b7046c7b440cd82363872065c11b1eed02fe14880f2817b046c30940278236009a05dc11b1d91025601d85b5021a025205bc0bd016e02ec05e8017017e277c4f389e908ee0d4401186db0db219041f689a91f1502fe05d80bd01a2005c05f847706a2008c36d86d907da282408d801701e6065427080cb00be28ba065c11b002e001c07986b30c8228c40b581491d6607bc4e340bf823603445168a3f219e5aa205ec297140102ee1418001140102de2a680171b7502c608d8d7c8107046c7a9408182363c7203cc11b1dfd019e08d80d10042063a018c11b003e1cec2af803100f2020c00580d1016e07ac0588dbd04a2188c0da854b00ae019c6f280811ba502c608d801f0062034405b81eb02ce02c42c28de317e61904163801f142d02c608d801f00ae374a040c11b0016007c2c2808108e203dc0584081925a020435d877a816f034404180790236007c17b847101ee015c058c90f1b15020e03c811b03f23aca03cc11b016205cc1ce96cd244648dc7db40318062007c617805703f24142018c11b0e761534a7380d100621a64353802100b100c608d80790a9a539c17b80830062046c17b854d29ce157c11a80b68163046c05881c303e6007c02b80d11b4d02c608d801f1cae2dc2052c15d13b1020e08d832f2796046c1978ec680fb07b46d5406388f60342020c11b259500ce06880ae805b046c3ab402380461c62015c11b2d15008e0528609196208b402080b10272181c2f985fd209e008c27b903509aa06ac0b780d100561a7c6ff8125043a075c03180828057046c77180a92059008e08d8609014a32c40118ee3015240b411640238c120294658822d008202c409c85f30bfa1a7c01580a9004656c4282802d025201f2015c11b049203b41168139017600ac019816f19d502ee05895b1045902be08d89b0814b1aa4051c11b139901ee09a807a814300140508f931f221a147ad40a1acba3d7434186891ebd027e7298e550d063942044c089050d006600c92f10c5606cc29940958c46192a049c47907e1024636b8158811f0994a234087825201ea038c06f052603ca037c11b1bcd01b61ca813a80d7151c0618e012bb6051440587a680af161402b403d807a09544e38095003e01c44b3405b810e016c513806b15590196021927080b7021c3c18071138d015e4ed80c5163101561ab814680a3181c4a840338a423502016c55d01523e74116402b8a0a06ba012c009042500763e987e50fa21fdc209802d0c7e080200dc41310a621543fb878d005a03140284007800e0d3401583b3077e028c350806d000e00ac1df83b30146005c012801d003618a443e401d800e0d3401583bf07660f8c051401b800e006c1a6802b077e0ecc05182ef08e600746fe8017004a001c01583bf10f900ae003801b020e0c8c94b8325002e009402d81d28037005c012801b00b636f200dc017000e00941d983bf01460d3400d93d320d61bf43508fd508e60bd200dc007002e00941df86b90efd0036021813c800f005c00d80250e760e6400686b9000e44f418c89b0801b00941cc93a50056003200dc01b20d61334012855f00661cec1cc94e5017601549e9939f0dba) (ReplayFast.packedGroup 6 0xa604d806900f20044014803d19e9011616682588087035c08c402b8b5217cc0bc81ab0121009e56d801f0119009627484e31699008e00a812f009d006e00f802f004500560129405002a00ac00d8042802b009c0588045002a031c07f8079004a04d455a404580560094a12802700360054019811f1569009e00d8025004e03f40194027804a009c03c402b802a006c012807d0065009e09a81108037005403280ae802b009400d86a700de005400d8027004a16d40198123021e3f3441a80e9056604da013c0b1003616d400a802501fe01e40138135106a043415f82b101d9009e00d900d01ee025200dc01b004e006c012802b007211e4019402b8036011401280330056009409a80ca803700ac02280250d4203cc00a80b100ee05540a380df00de020409c801b04dd011605e8015004a16bc13180690536020409c82bf02a6033200ac025049e21dc034807b004a093c35380148087009c327951121a500d6353803280570114012802b00d2010c02480af044a093c12f8034809300940158032808b00ac0684035806a036a015c043004a01241768fe7009601148ee802a8097009402482ed1fce010c0574049804a04b40218049005a010c04280f28093010c07980050c7a18fc03a804900961b8406092b280fb04d407d4049808616dc00280270daa017c094804908f2024c34d934c809305742ef84790071010e06485b300ca193406280ab00fa010c00280a700920fa477680390d36017c2ef80f4814f019405380c125bd032606285b300ca543465f817f01910316032864e815716cc0328fcc80fb16cc1f68065018201f2053c06500fb00cc01240658d4e0092021c025134a1a9c06080d0804b00940818043008a16cc1fa8cd701a6029c05580650c9e32fc0bf807c80cb00940818043134a11ec0324043822a009c0218107022a00140818025025611e43279067197e00e402f952b0bbe331c0a740438ab604540838103004a080c02185b5025611e43279067197e1934069803901ee05fc34d80c51f3d0456083810302a211ec01c410781a20092081c025000e357c0204025804a028a03ac075023903de2a68026804b00940f540c5824a04f42098148804b00949f180b2804b009423d8039000e3fac0a840c188f2009a012c079004a03dc08a82db01820314050406580f2020c05880070206019406640cb9d8a041a03bc0df016208e40404035806a032c19e86a70d42037c058808101e604e42df806904ee055403b826e82ab10347f5816a8197032c0404153823e013a065c69f02720afc066804f135a0af406541518d4605aa05bc81701c656ac8fd928f08a100c65a5801f016d00060008030807b000401e414d800224fa0a1c001028501fe000807e80a70004029414b80021f8a090c001121d047600085d8823700041d3411380021672085c0012959041600081f8820300040fb40ef800207ca072c00117e903860008930819f000462840bf80022f9a05dc001163502de0008c58816b00045f440a980022a02052c001163d02860008b18813f0004590409d80022b72046c00116e10226000839e810f212413a801080f3000405240578c0e140436a8173047645840dc400d800200341ec85f10d6600b43188057088d01c65f0942080db0004593802f18cd01ae046803880d30004178406180da1464030405f9012017a033c1a70a7a4f040e284af09764cac2b4406181c601b49b986d30a2a1f1425c80b480bf00045f8405b80b604d49d5405b9d2e04b46da40558e6a04ea023c001009a0a742af8471008e13cc2a5847d00aa1efc39d81e680ab0004023847d016e013402e806b17cd011e0008471009a002c14e803908fa016c02a8c55188e314c023884f0d76169a02ac00106822fac00080b700aa2f9a02dc00108e2002c02d405d8002017202dcb8f170e1efc5c48b8b008e4c445c840558186576c1ec880b103d01460008222809b000458140398c4e00e2023c54d02b21a9c033403980022f9201ac2ed002100ce00082f6805300040fd402581060414037402380022fb200bc00117e5005600082f2802700046148b7b17da00d4613401180021e14578400d80022c6401781128013000400a400386ae509a000c0090002004400680610006005c05182ef076e0014226804c800700440098fe700120034001814b0046337c19183252b920402011c001026a004c00b8009002200340018d4f260a0c94014401384820002006c0110002004c8aa80a905d20a042bf800d0256230a009c001002e021c00b80408023005c0008007025a02ba004c1570001001e05d8083017e01e2000c0170066004c0c5804f00020d44008800900760edc0f687cf000e05d40c1814b004a008c2dc832f1bfa068c9d086a900a90096008800100260a3403840078026013c00483b7002221dc000835103d2001c3e782f50d5200946bf94430216038411b811c804b004c00482f5016e3f9c00083510f9e0144008804f03d21ad40f78007076e016c067891a8013004c01285af042600440048ff11962028a012c0110002004c01c8047067e0092023c0e506a21c642dc82130012011c0aa402586a2022438c81550b720092023c629014100e6008801322a9004600b800100260a3405e400181a200440098fe724f600e4000818b008e017c7f3814d013a)) (q (ReplayFast.packedGroup 6 0x7c002856302fa0404b4a8563001e005cb04883d2106002c3929558800b002400980048007000c002403f807e0012013c38f004d010e1158036807715c42b793ff04fa09ac2db8161007501060f1803d800250e4066403b8e32017a012c0250009000600080e6807311c4002403780020132014c681005100ae0158004806b03f4689403381fa0412017c06b00f100b60ef80788047008c03c4029800e193a00fc285017d007624780a88037065c05a4019819e007c5a1400b812e0392000c01f000200640058477008d002e005801b0002006423e807909fe007c00e81e32352005c0a580bf01ca0704075805f1032423c47180c3101a207c1ec8024803b0074013402588ee00e200ec01b0002006423e8079034e037400f80bf01ca151c2188667005208543ed4019803a000401280790046069c00d800b003e002429e801901ca000c02f884d107620f405b80be804b006c07181c3089e03f4082956080030004002401b8002001400d803908da00b200ec01f00a2009a00dc00100360074012800508e200c2012c01d081a000400f80470009007600e80088043022c03c401d8036009420680210002007c00280b5004e19bc00e807901b219841c68fb6803b007c00380488037007400d80270012103400f8007007900b600f80b4803b007c00e40298e4a003600380168017002c14e800d004b007c0724021803e0a74036400d8016007c028801f001a0076000805d000900360008005001600bc00f8009017e001c00b800d002711f403c400d8e4a10c402281c10022017c91f83550349002e000800d0026002c0028471004e007c07280b50033199c03040138202013a007c029000900360038001000a0034077801f001e11c407c81211c15003e00680ef00f2007c01380d901520354009400d80be00340298026801b1014000c007003e005c0008051001a11cc05a8019001e02fa00cc01f0002014423c800c801f007c01c829d21ae0392006c001002e007c03c800d00be003c00c8039053a177c072810b0159006600f846b00a1003e00b8079003e003a006c079003e005c006800f816a234405f400d80f2007c00b800100a2002c00680a901ca196416a80bf0186481443487992daa11ac01c400d8016039403c80e1199a078cb1c817102b6035c00782090169000600b801f004e00040068079151a0064072800b001100360108027003e11e4004800d08de02d2000c01700be00840008027034e007c00e80a9230e46ec00487c10bde44e4471854b022500760008027003e05f40128009003a046a012c021004e007c0068019016a11bc03c40218042002401c84e7002e007c45180be804300e40008027034e005c00f8021016a196c77293751112207425e805f1142406400580e4804311cc0008027003e01e400ec887017d0006013801f072a039400e8021000200e4005805f003e222423980b48043007c013801d004202fc5e7847900f1008600e801f004e0e54072800b00421a0408d82d5017e0474061886b2431008602f8027003e177c01c846b016a00840be811b158e02fa010c01f00be177c01c846b016a009c05487a5017d007600f8027072a03941c680091f6e195400c8079003e003405a801708de00e4273802105520072010c53d0ad220ec7f1801f002e3a540728109071a3edc32a82c9003b14f40df8568803301cc00b400d8cb6038c0334007801a006406881ed000d006600a81312b59001e00c8007007608d40f540198032001c39a86a7027500660118032801b0154003c007017200340578019002a04cc13080688033001c00680b90145003600380b90ea2005400686430b6a517c0f59447011e4f8c940816100bd003605986a7026600ca003c00701a2049c00a40078a9a007400381051b69001e003854d0035001e00c801d00f20b0c003854d0a9e14d42908687014202947d384df107a211c420880d0f362194010809f004a0034236814d0231009603c94df01390036003854d003a02942a786871f4e20f4406800d0071008605280a100f20b0c34095e32a72195421880bb0086532a00ec0570033006400e854d0a9e1d440f580b3006e4a5c9f185b51bde37ac014847b00be00e40bb8413011e34da00ece3900f1001e003807901a20b6c6eb8007006a001c06880af000e01a4068854f252e098412782631a6e01a411280d11bd637bc6f98dc5003a16fc0ff40078042016c0118007004a357c3a88040804b008c2a78007005a4a5c03180390256092c35180ca8043016c0118021004a01643a880a2804b153429a854f003e016c014805f004a01942b4883b102e1534014805f0046007c2a7853508f611d401c806f00962d5414f8667168901be00f8b4308aa2cda025d2ad0be20514359804a80b300b434c805880cb1534004405b800a0b7402d40578586016a025c54f01664a5c0a040498072005ca0b883b102e11d405a80e30f3a02fa001c6f703024abc00183570406089c008403d8072005c74a853b0e4a0e5403880bb09ce15a4078883b013e42cc015c47500f1005e589801f002d00a636a802b01a200ac01496c100d100a6015802d03d600840dd87192d820d5c02b8028805700b40118007007a07ac01686450c8e080c0d581bb0e2e14148e4802a807b5b0466a402bad82191c3228dfd1fe200ac04c861f010d) (q (ReplayFast.packedGroup 3 0x2062000c0011f820094008801300060054007803b0069004e1c8800305a251f435986db00be010c3758c12802300e4020800280030e4401c8003000a00fc00880012872022470f401183c6013a007c00305b6020a006c01f2c7a20f4005c80d2106002a002c29d0009002e00180072aee005a002c005000600cc0274005800600e401e4003809e00dc0058003005e0052001c00b000a505442387f10006017c016802722b600440108014801700142b1800d02020a74005400d8006017c1c88005245a0032001c013003a00142b18023000600b40078017008a00ac00d4045808a1744b0b8142808b01fc08b80188027) (ReplayFast.packedGroup 1 0x7002e0004014813e800300dc0068009000600e400280010062006401292a70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34702 : (runProg 6 (evenMask 217) (s34702,get4 s34702 0) p34702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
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
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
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
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h91 h93 h102 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4839 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z5679 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2668,(R Z7056 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4992 u27 27) u91 91),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u104 (R Z2098 u102 102) 104),(R Z5821 u102 102),(R u104 (R Z2098 u102 102) 104),(R u104 (R Z2098 u102 102) 104)⟩,⟨Z2840,(R Z7328 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z356,(R Z4180 u78 78),Z356,Z356⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5087 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2276 107),(R Z6458 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,Z7479,Z3052,Z3052⟩⟩,⟨⟨Z579,Z4580,Z579,Z579⟩,⟨(R u93 Z1517 93),(R (R Z5256 u27 27) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R Z7792 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z986 u91 91),Z4867,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1870 104),(R (R Z5696 u27 27) u91 91),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2713 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1152 23),Z5018,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2203,Z5962,Z2203,Z2203⟩,⟨(R u104 Z2876 104),(R Z7355 u16 16),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u104 Z388 104),Z4232,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u90 Z1346 90),(R Z5153 u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 Z2315 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3104 u128 128),Z7558,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z616,(R Z4636 u102 102),Z616,Z616⟩,⟨Z1625,Z5304,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R Z6920 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z4902,Z1003,Z1003⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨(R u22 Z2754 22),(R (R Z7226 u64 64) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4050 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u23 Z1168 23),Z5041,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2226 107),Z6130,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2968 u26 26),(R Z7389 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4491 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1431,(R (R Z5170 u78 78) u102 102),Z1431,Z1431⟩,⟨(R u45 Z2335 45),(R Z6765 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R (R Z7632 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4724,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1672,Z5375,Z1672,Z1672⟩,⟨(R u49 Z2586 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,(R (R Z4925 u27 27) u91 91),Z1027,Z1027⟩,⟨(R u104 Z2029 104),Z5778,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u23 Z2803 23),(R Z7302 u16 16),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u23 Z317 23),Z4104,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1218,(R (R Z5065 u78 78) u102 102),Z1218,Z1218⟩,⟨(R u43 Z2244 43),Z6306,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2991 90),Z7413,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4507 u27 27) u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1464 u91 91),(R Z5189 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6796,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3211,(R (R Z7687 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z809,(R Z4761 u78 78),Z809,Z809⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨Z2646,(R Z7004 u30 30),Z2646,Z2646⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4843 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R (R Z5684 u27 27) u91 91) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2672,(R Z7066 u16 16),Z2672,Z2672⟩⟩,⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R u22 Z1101 22),(R (R Z4996 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5837 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,(R Z7333 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4190,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u90 Z1334 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z2299 45),(R Z6498 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3073 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z589,Z4586,Z589,Z589⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5270,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2512 113),(R Z6885 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R Z7817 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R Z4876 u102 102),Z991,Z991⟩,⟨(R u104 Z1880 104),(R (R Z5700 u27 27) u91 91),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2720 113),(R Z7174 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3980 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1156 23),Z5024,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2210 43),Z6002,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u104 Z2885 104),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z393,Z4252,Z393,Z393⟩,⟨(R u90 Z1350 90),(R (R Z5157 u78 78) u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2321 109),Z6690,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3113 45),Z7574,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4650,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5311,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6924 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1007,Z1007⟩,⟨(R Z1967 u40 40),(R Z5763 u102 102),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2781 u102 102),(R Z7257 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z269,(R (R Z4074 u27 27) u91 91),Z269,Z269⟩,⟨(R u23 (R u22 Z1205 22) 23),Z5046,(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u107 Z2230 107),Z6174,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2973,(R Z7393 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z472,(R (R Z4495 u27 27) u91 91),Z472,Z472⟩,⟨(R (R Z1436 u26 26) u27 27),(R Z5176 u78 78),(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u45 Z2339 45),(R Z6774 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7653 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1676 u128 128),Z5380,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2605 113),Z6961,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3831,Z152,Z152⟩,⟨Z1031,Z4932,Z1031,Z1031⟩,⟨Z2048,Z5783,Z2048,Z2048⟩,⟨Z2808,(R Z7308 u16 16),Z2808,Z2808⟩⟩,⟨⟨Z331,(R Z4124 u78 78),Z331,Z331⟩,⟨Z1244,(R Z5069 u78 78),Z1244,Z1244⟩,⟨(R u43 Z2248 43),Z6322,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3002 43),Z7424,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4511 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1497 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6809 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z813,(R Z4766 u78 78),Z813,Z813⟩,⟨Z1772,(R (R Z5665 u27 27) u91 91),Z1772,Z1772⟩,⟨Z2650,(R (R Z7015 u64 64) u128 128),Z2650,Z2650⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z924 90),(R (R Z4847 u27 27) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1841,(R (R Z5688 u27 27) u91 91),Z1841,Z1841⟩,⟨Z2677,Z7083,Z2677,Z2677⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨(R u22 Z1108 22),(R (R Z5000 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7339 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4208 u27 27) u91 91),Z380,Z380⟩,⟨(R u90 Z1338 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2307 45),Z6554,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3078 u64 64),Z7507,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z597,(R Z4592 u102 102),Z597,Z597⟩,⟨(R u23 Z1581 23),Z5275,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2516 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,(R (R Z7845 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,(R Z4882 u102 102),Z995,Z995⟩,⟨(R u45 Z1892 45),(R (R Z5704 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R (R Z7179 u16 16) u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1160 23),(R Z5031 u102 102),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2216 43),(R Z6040 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,(R (R Z7368 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4474 u27 27) u91 91),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1354 90),(R Z5162 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2327 109),Z6717,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R Z7600 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4692,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1653,(R (R Z5357 u27 27) u91 91),Z1653,Z1653⟩,⟨(R u113 Z2553 113),(R Z6929 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,(R Z4914 u78 78),Z1017,Z1017⟩,⟨Z2008,(R Z5767 u102 102),Z2008,Z2008⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7286 u64 64) u128 128),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4084,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u23 Z1209 23),Z5052,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2236 107),Z6222,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4499 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1452 90),(R Z5180 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6779,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3201,(R Z7658 u30 30),Z3201,Z3201⟩⟩,⟨⟨Z756,Z4749,Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5388,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z6972,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,⟨Z1036,(R (R Z4940 u27 27) u91 91),Z1036,Z1036⟩,⟨(R u104 Z2083 104),Z5787,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2827,(R Z7318 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z344,(R Z4156 u78 78),Z344,Z344⟩,⟨(R (R Z1248 u86 86) u87 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u43 Z2252 43),Z6342,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),Z7430,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4558 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1506 93),(R (R Z5248 u27 27) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u104 Z2479 104),Z6824,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨(R Z3261 u128 128),(R Z7769 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z823,(R Z4776 u102 102),Z823,Z823⟩,⟨(R Z1780 u102 102),(R (R Z5669 u27 27) u91 91),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2654,Z7031,Z2654,Z2654⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,Z4861,Z972,Z972⟩,⟨Z1861,(R (R Z5692 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u49 Z2682 49),Z7114,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R (R u22 Z1119 22) u30 30),Z5014,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2177,Z5859,Z2177,Z2177⟩,⟨(R u104 Z2869 104),(R Z7348 u16 16),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨(R u90 Z1342 90),(R (R Z5149 u78 78) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2311 45),(R Z6586 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z612,Z4616,Z612,Z612⟩,⟨(R u93 Z1602 93),Z5292,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2522,(R (R Z6916 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3397,(R (R Z7851 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z4898,Z999,Z999⟩,⟨(R u109 Z1930 109),(R Z5753 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,(R Z7186 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨(R u23 Z1164 23),(R Z5035 u102 102),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2222 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2952,(R Z7379 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4484 u27 27) u91 91) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1358 90),(R (R Z5166 u78 78) u102 102),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2331 45),(R Z6732 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4708,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1662,(R (R Z5361 u27 27) u91 91),Z1662,Z1662⟩,⟨(R u113 Z2557 113),Z6934,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,(R Z4918 u78 78),Z1021,Z1021⟩,⟨(R Z2020 u40 40),Z5773,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u23 Z2796 23),(R Z7294 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4092 u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u22 Z1213 22),(R Z5057 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2240 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2987 90),Z7406,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4503 u27 27) u91 91),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1456,(R Z5185 u78 78),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3207 u128 128),Z7678,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4756 u27 27) u78 78) u91 91),Z774,Z774⟩,⟨Z1742,Z5402,Z1742,Z1742⟩,⟨Z2636,(R (R Z6991 u64 64) u128 128),Z2636,Z2636⟩,Z3553⟩⟩,⟨⟨⟨Z166,Z3855,Z166,Z166⟩,⟨Z1040,Z4946,Z1040,Z1040⟩,⟨(R u104 Z2093 104),Z5803,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2836 u87 87),(R Z7322 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4166 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1252 u87 87),(R Z5081 u78 78),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2272 107),Z6386,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4568,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1513 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2496 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,(R Z7778 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R Z827 u78 78),Z4789,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z5675 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R (R Z7052 u64 64) u128 128),Z2663,Z2663⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4840 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R (R (R Z5681 u27 27) u91 91) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2669,(R (R Z7059 u16 16) u30 30),Z2669,Z2669⟩⟩,⟨⟨Z176,Z3862,Z176,Z176⟩,⟨(R u22 Z1096 22),(R (R Z4993 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R Z2099 u102 102) 104),(R Z5829 u102 102),(R u104 (R Z2099 u102 102) 104),(R u104 (R Z2099 u102 102) 104)⟩,⟨Z2841,(R Z7330 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z359,(R Z4184 u78 78),Z359,Z359⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2277 107),(R Z6460 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3056,Z7480,Z3056,Z3056⟩⟩,⟨⟨(R Z586 u16 16),Z4582,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1518 93),(R (R Z5257 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4868 u102 102),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u104 Z1875 104),(R (R Z5697 u27 27) u91 91),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2714 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3885,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1153 23),Z5019,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨(R u104 Z2878 104),(R Z7357 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u104 Z389 104),Z4240,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u90 Z1347 90),(R Z5154 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2316 109),Z6638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R Z7566 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z617,(R Z4640 u102 102),Z617,Z617⟩,⟨Z1630,Z5306,Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z6921 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4903,Z1004,Z1004⟩,⟨(R Z1964 u40 40),Z5759,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2755,(R Z7229 u30 30),Z2755,Z2755⟩⟩,⟨⟨Z262,(R Z4052 u78 78),Z262,Z262⟩,⟨Z1201,Z5042,Z1201,Z1201⟩,⟨(R u107 Z2227 107),(R Z6134 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2970 u26 26),(R Z7390 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z455,(R (R Z4492 u27 27) u91 91),Z455,Z455⟩,⟨Z1432,(R (R Z5171 u78 78) u102 102),Z1432,Z1432⟩,⟨(R u45 Z2336 45),(R Z6766 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),Z7647,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R Z1673 u128 128),Z5377,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2602 113),(R Z6950 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3828,Z139,Z139⟩,⟨Z1028,Z4927,Z1028,Z1028⟩,⟨(R u104 Z2032 104),Z5779,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u23 Z2805 23),(R Z7303 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u23 Z320 23),Z4108,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1219,(R Z5066 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2245 43),Z6310,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2992 90),(R Z7414 u30 30),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4508 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5190 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6797 u30 30),Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z810,(R Z4763 u78 78),Z810,Z810⟩,⟨Z1755,Z5415,Z1755,Z1755⟩,⟨Z2647,(R Z7005 u30 30),Z2647,Z2647⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4844 u27 27) u91 91),Z883,Z883⟩,⟨Z1833,(R (R (R Z5685 u27 27) u91 91) u102 102),Z1833,Z1833⟩,⟨Z2674,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,⟨(R u22 Z1102 22),(R (R Z4997 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5839,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7334 u16 16) u30 30),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4205 u27 27) u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u90 Z1335 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3074 u64 64),Z7502,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4587,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1558 90),Z5271,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2513 113),(R Z6892 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R Z7829 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R Z4878 u102 102),Z992,Z992⟩,⟨(R u104 Z1882 104),(R (R Z5701 u27 27) u91 91),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2725 113),(R Z7175 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4001 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1157 23),Z5027,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2212 43),Z6010,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),(R (R Z7363 u16 16) u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u104 Z394 104),Z4280,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1351 90),(R Z5158 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R (R Z7577 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4676,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5353 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6925 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R Z4911 u78 78),Z1008,Z1008⟩,⟨Z1968,(R Z5764 u102 102),Z1968,Z1968⟩,⟨(R Z2782 u86 86),(R Z7261 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4075 u27 27) u91 91),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u23 Z1206 23),Z5048,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2232 107),(R Z6198 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z474,(R (R Z4496 u27 27) u91 91),Z474,Z474⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5177 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2356 109),(R Z6775 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3183 u30 30),(R Z7655 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4743 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1677 u128 128),Z5381,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2612 113),(R Z6962 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3832,Z158,Z158⟩,⟨Z1032,Z4933,Z1032,Z1032⟩,⟨(R u104 Z2080 104),Z5784,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2815,(R Z7310 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z333,(R (R (R Z4142 u27 27) u78 78) u91 91),Z333,Z333⟩,⟨Z1245,(R Z5070 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2249 43),Z6330,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),(R Z7425 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4512 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1500 93),Z5198,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6819,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3237,(R (R Z7753 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z820,(R Z4767 u78 78),Z820,Z820⟩,⟨Z1777,(R (R Z5666 u27 27) u91 91),Z1777,Z1777⟩,⟨Z2651,(R (R Z7021 u64 64) u128 128),Z2651,Z2651⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u86 86),(R (R Z4848 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1853,(R (R Z5689 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2678,(R Z7086 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z188,Z3876,Z188,Z188⟩,⟨(R u22 Z1111 22),(R (R Z5001 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7340 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z381,Z4214,Z381,Z381⟩,⟨(R u90 Z1339 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u45 Z2308 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3087,(R (R Z7511 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z602,Z4600,Z602,Z602⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨(R u113 Z2517 113),(R Z6901 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,(R (R Z7847 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,Z4887,Z996,Z996⟩,⟨(R u45 Z1898 45),(R (R Z5705 u27 27) u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2736,(R Z7181 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1161 23),(R Z5032 u102 102),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2218 43),(R Z6066 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4475 u27 27) u91 91),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u90 Z1355 90),(R Z5163 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2328 109),Z6721,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R Z7601 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4696,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1656,(R (R Z5358 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u113 Z2554 113),(R Z6930 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨Z2015,Z5768,Z2015,Z2015⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z7289 u64 64) u128 128),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4086,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u23 Z1210 23),Z5053,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2237 107),(R Z6236 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2984,Z7399,Z2984,Z2984⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4500 u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1453 90),(R Z5181 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6781,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3202,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z758,Z4750,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5389,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6973 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩⟩,⟨⟨⟨Z162,Z3848,Z162,Z162⟩,⟨Z1037,Z4942,Z1037,Z1037⟩,⟨(R u104 Z2084 104),Z5788,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2830,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4157 u78 78) u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5078 u78 78),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u107 Z2269 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3021 u27 27),(R (R Z7433 u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4560 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1507 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2484 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3262 u128 128),(R Z7773 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z824 u78 78),Z4782,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R Z5670 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2659,(R (R Z7033 u64 64) u128 128),Z2659,Z2659⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4864,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z1862 u40 40),(R (R Z5693 u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7142 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z192,Z3880,Z192,Z192⟩,⟨(R u23 Z1149 23),Z5015,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2178,Z5862,Z2178,Z2178⟩,⟨Z2870,(R Z7349 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z385,(R Z4222 u102 102),Z385,Z385⟩,⟨(R u90 Z1343 90),(R Z5150 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2312 45),(R Z6594 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u128 128),(R Z7536 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z613,Z4620,Z613,Z613⟩,⟨Z1608,Z5296,Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z6917 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R (R Z7852 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z4899,Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z5754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z249,Z4036,Z249,Z249⟩,⟨(R u23 Z1165 23),Z5036,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2223 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,(R Z7381 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z429,(R (R Z4488 u27 27) u91 91),Z429,Z429⟩,⟨(R u90 Z1359 90),(R (R Z5167 u78 78) u102 102),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2332 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4712,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1663,(R (R Z5362 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u113 Z2558 113),Z6936,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,(R Z4919 u78 78),Z1022,Z1022⟩,⟨(R Z2021 u40 40),Z5775,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u23 Z2797 23),(R Z7295 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z309,Z4094,Z309,Z309⟩,⟨(R u22 Z1215 22),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2241 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2988 90),Z7408,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4504 u27 27) u91 91),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1457,(R Z5186 u78 78),Z1457,Z1457⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6790,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3208 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z775,(R Z4758 u78 78),Z775,Z775⟩,⟨Z1746,Z5405,Z1746,Z1746⟩,⟨Z2638,(R Z6992 u30 30),Z2638,Z2638⟩,Z3560⟩⟩,⟨⟨⟨Z167,Z3858,Z167,Z167⟩,⟨Z1041,Z4947,Z1041,Z1041⟩,⟨(R u104 Z2094 104),Z5804,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R Z2837 u87 87),(R (R Z7323 u16 16) u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4168 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1253 u86 86),(R Z5082 u78 78),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2273 107),(R (R Z6398 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),(R Z7456 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z559 u91 91),Z4572,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1514 93),(R (R Z5253 u27 27) u91 91),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2505 49),(R Z6851 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z829 u78 78),(R Z4791 u102 102),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1792 43),(R (R Z5676 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2664,(R Z7053 u16 16),Z2664,Z2664⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4841 u27 27) u91 91) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R (R Z5682 u27 27) u91 91) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R Z7063 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R u22 Z1098 22),(R (R (R Z4994 u27 27) u91 91) u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 (R Z2101 u102 102) 104),(R Z5830 u102 102),(R u104 (R Z2101 u102 102) 104),(R u104 (R Z2101 u102 102) 104)⟩,⟨Z2844,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z365,(R Z4185 u78 78),Z365,Z365⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2278 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3061,(R (R Z7482 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z587 u16 16),Z4584,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5268,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2510 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z989,Z4874,Z989,Z989⟩,⟨(R u104 Z1876 104),(R (R Z5698 u27 27) u91 91),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2718 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1154 23),Z5020,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2205,Z5990,Z2205,Z2205⟩,⟨Z2879,(R Z7358 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z391,Z4246,Z391,Z391⟩,⟨(R u90 Z1348 90),(R Z5155 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3108 45),Z7568,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z618,(R Z4644 u102 102),Z618,Z618⟩,⟨(R (R Z1646 u16 16) u30 30),Z5308,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),(R Z6922 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R Z4904 u78 78),Z1005,Z1005⟩,⟨(R Z1965 u40 40),Z5760,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2762,(R (R Z7237 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u22 Z263 22),Z4054,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u23 (R u22 Z1203 22) 23),Z5043,(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u107 Z2228 107),Z6138,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2971 u26 26),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z459,(R (R Z4493 u27 27) u91 91),Z459,Z459⟩,⟨Z1433,(R Z5172 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2337 45),(R Z6767 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7651 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4733 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u128 128),Z5378,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2603 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1029,Z4928,Z1029,Z1029⟩,⟨Z2038,Z5781,Z2038,Z2038⟩,⟨(R u23 Z2806 23),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z328,Z4116,Z328,Z328⟩,⟨Z1220,(R Z5067 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2246 43),(R Z6314 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,Z7419,Z2993,Z2993⟩⟩,⟨⟨Z512,(R (R Z4509 u27 27) u91 91),Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z5191 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6801,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7736 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z811,(R Z4764 u78 78),Z811,Z811⟩,⟨Z1756,(R (R Z5663 u27 27) u91 91),Z1756,Z1756⟩,⟨Z2648,(R Z7007 u30 30),Z2648,Z2648⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u26 26),(R (R Z4845 u27 27) u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,(R (R (R Z5686 u27 27) u91 91) u102 102),Z1837,Z1837⟩,⟨Z2675,Z7070,Z2675,Z2675⟩⟩,⟨⟨Z185,Z3873,Z185,Z185⟩,⟨(R u22 Z1105 22),(R (R Z4998 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5841,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),(R Z7335 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4206 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u90 Z1336 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2301 45),(R Z6534 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3075 u64 64),(R Z7503 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4588,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,Z5273,Z1572,Z1572⟩,⟨(R u113 Z2514 113),Z6897,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,(R (R Z7831 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R Z4880 u102 102),Z993,Z993⟩,⟨Z1887,(R (R Z5702 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7176 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4003 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1158 23),Z5028,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2213 43),Z6014,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u104 Z395 104),Z4300,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u90 Z1352 90),(R Z5159 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2324 109),(R Z6715 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R (R Z7596 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4680,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5354 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6927 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3436⟩⟩,⟨⟨⟨Z87,Z3771,Z87,Z87⟩,⟨Z1009,(R Z4912 u78 78),Z1009,Z1009⟩,⟨(R Z1969 u40 40),(R Z5765 u102 102),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4076 u27 27) u91 91),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u23 Z1207 23),Z5050,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2233 107),Z6214,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2979 90),(R Z7395 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z477,(R (R Z4497 u27 27) u91 91),Z477,Z477⟩,⟨(R u90 Z1450 90),(R Z5178 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2358 109),(R Z6777 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7656 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z750,Z4747,Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5382 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),Z6967,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3493⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨Z1033,Z4934,Z1033,Z1033⟩,⟨(R u104 Z2081 104),Z5785,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2818,(R (R Z7311 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨Z335,(R (R (R Z4144 u27 27) u78 78) u91 91),Z335,Z335⟩,⟨Z1246,(R Z5071 u78 78),Z1246,Z1246⟩,⟨(R u43 Z2250 43),Z6334,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3007 43),Z7426,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4554,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1501 93),Z5199,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6820 u30 30),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z821,(R (R Z4772 u27 27) u91 91),Z821,Z821⟩,⟨(R Z1778 u102 102),(R (R Z5667 u27 27) u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2652,Z7027,Z2652,Z2652⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z943 23),Z4859,(R u23 Z943 23),(R u23 Z943 23)⟩,⟨(R Z1858 u40 40),(R (R Z5690 u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2679,(R Z7098 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z189,Z3877,Z189,Z189⟩,⟨(R u22 Z1114 22),Z5012,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7341 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z382,Z4216,Z382,Z382⟩,⟨(R u90 Z1340 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2309 45),(R Z6574 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,(R Z7522 u30 30),Z3093,Z3093⟩⟩,⟨⟨Z608,Z4604,Z608,Z608⟩,⟨(R u23 Z1592 23),Z5279,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2518 113),(R Z6908 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3394,(R (R Z7848 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,Z4895,Z997,Z997⟩,⟨(R u45 Z1899 45),(R (R Z5706 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2737,(R Z7183 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1162 23),(R Z5033 u102 102),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2219 43),(R Z6068 u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2947,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4476 u27 27) u91 91),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u90 Z1356 90),(R Z5164 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2329,(R Z6722 u30 30),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7602 u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4700,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1657,(R (R Z5359 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u113 Z2555 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z4916 u78 78),Z1019,Z1019⟩,⟨(R Z2017 u40 40),Z5771,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2787,(R (R Z7291 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4088,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u23 Z1211 23),Z5054,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2238 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2985 90),Z7401,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4501 u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1454 90),(R Z5182 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3205 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z772,(R Z4751 u78 78),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5393 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z6978,Z2626,Z2626⟩,Z3528⟩⟩,⟨⟨⟨Z164,Z3849,Z164,Z164⟩,⟨Z1038,Z4943,Z1038,Z1038⟩,⟨(R u104 Z2085 104),(R Z5792 u102 102),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2834,(R Z7320 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z348,(R (R Z4158 u78 78) u102 102),Z348,Z348⟩,⟨(R (R Z1250 u86 86) u87 87),(R Z5079 u78 78),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u107 Z2270 107),Z6362,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R Z7444 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4562,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1509 93),(R (R (R Z5250 u27 27) u91 91) u102 102),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2490 49),(R Z6839 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z7774 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z825 u78 78),Z4783,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1782 u102 102),(R (R Z5671 u27 27) u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2661,(R (R Z7035 u64 64) u128 128),Z2661,Z2661⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4865,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1863 u40 40),(R (R Z5694 u27 27) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2708 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,Z3881,Z193,Z193⟩,⟨(R u23 Z1150 23),Z5016,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2201,Z5867,Z2201,Z2201⟩,⟨(R u104 Z2872 104),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4224 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1344 90),(R Z5151 u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 Z2313 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3102,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z614,(R Z4628 u102 102),Z614,Z614⟩,⟨(R u93 Z1614 93),Z5299,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2524 49),(R Z6918 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z4900,Z1001,Z1001⟩,⟨(R Z1939 u102 102),Z5755,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2749 22),Z7203,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u22 Z255 22),Z4044,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u23 Z1166 23),Z5039,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2224 43),Z6102,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2960,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4489 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5168 u78 78) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R Z6748 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4716,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1665,Z5373,Z1665,Z1665⟩,⟨(R u49 Z2576 49),(R Z6937 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z4920 u78 78),Z1025,Z1025⟩,⟨Z2022,Z5776,Z2022,Z2022⟩,⟨Z2801,(R Z7297 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u23 Z310 23),Z4100,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u22 Z1216 22),(R Z5063 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2242,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2989,(R (R Z7410 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z500,(R (R Z4505 u27 27) u91 91),Z500,Z500⟩,⟨Z1458,(R Z5187 u78 78),Z1458,Z1458⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3209,(R (R Z7684 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z776,(R Z4759 u78 78),Z776,Z776⟩,⟨Z1748,Z5409,Z1748,Z1748⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩,Z3561⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,⟨Z1042,Z4950,Z1042,Z1042⟩,⟨(R u104 Z2095 104),Z5806,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R Z2838 u87 87),(R Z7325 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z353,(R Z4172 u78 78),Z353,Z353⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5085 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2274 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),(R Z7457 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R u93 Z1515 93),(R (R Z5254 u27 27) u91 91),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,(R Z7787 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4797,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R (R Z5677 u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2665,(R Z7054 u16 16),Z2665,Z2665⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4842 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R (R Z5683 u27 27) u91 91) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R Z7065 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z179,Z3864,Z179,Z179⟩,⟨(R u22 Z1099 22),(R (R Z4995 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5836 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7332 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z374 u16 16),(R Z4188 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2294,(R (R Z6492 u64 64) u128 128),Z2294,Z2294⟩,⟨Z3067,(R (R Z7485 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z588 u16 16),Z4585,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1549 93),(R Z5269 u102 102),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2511 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z4875,Z990,Z990⟩,⟨Z1879,(R (R Z5699 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z7173 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1155 23),Z5023,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2206,(R Z5994 u30 30),Z2206,Z2206⟩,⟨(R u104 Z2882 104),(R Z7360 u16 16),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u104 Z392 104),Z4248,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1349 90),(R Z5156 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2320 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3111 45),(R Z7569 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4648 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5310,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R Z4905 u78 78),Z1006,Z1006⟩,⟨(R Z1966 u40 40),(R Z5761 u102 102),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2771,(R (R Z7256 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4073 u27 27) u91 91),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u23 (R u22 Z1204 22) 23),Z5044,(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u107 Z2229 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2972 u26 26),(R Z7392 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z466,(R (R Z4494 u27 27) u91 91),Z466,Z466⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5175 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 Z2338 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7652 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4739 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u128 128),Z5379,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2604 113),Z6959,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨Z146,Z3830,Z146,Z146⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨(R u23 Z2807 23),(R Z7307 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,⟨Z1221,(R Z5068 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2247 43),(R Z6316 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R (R Z7422 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4510 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1495 93),(R Z5192 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6803,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3235 u64 64),(R Z7737 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z812,(R Z4765 u78 78),Z812,Z812⟩,⟨Z1771,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1771,Z1771⟩,⟨Z2649,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2649,Z2649⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z923 90),(R (R Z4846 u27 27) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1840,(R (R Z5687 u27 27) u91 91),Z1840,Z1840⟩,⟨Z2676,(R Z7073 u30 30),Z2676,Z2676⟩⟩,⟨⟨Z186,Z3874,Z186,Z186⟩,⟨(R u22 Z1107 22),(R (R Z4999 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5842,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2863 u40 40),(R Z7338 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4207 u27 27) u91 91),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u90 Z1337 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2306 45),Z6550,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),Z7504,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z596,(R Z4589 u102 102),Z596,Z596⟩,⟨(R u23 Z1580 23),Z5274,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2515 113),Z6899,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R Z7832 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z994,(R Z4881 u102 102),Z994,Z994⟩,⟨Z1890,(R (R Z5703 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2731,(R Z7178 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4004 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1159 23),(R Z5030 u102 102),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2214 43),(R Z6038 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z396,(R (R Z4473 u27 27) u91 91),Z396,Z396⟩,⟨(R u90 Z1353 90),(R Z5161 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2325 109),Z6716,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),(R Z7598 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4688,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5355 u27 27) u91 91) u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6928 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4913 u78 78) u102 102),Z1016,Z1016⟩,⟨Z1996,(R Z5766 u102 102),Z1996,Z1996⟩,⟨(R (R Z2784 u86 86) u102 102),Z7276,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4082,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u23 Z1208 23),Z5051,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2234 107),Z6218,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4498 u27 27) u91 91),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1451 90),(R Z5179 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2361 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3189,(R Z7657 u30 30),Z3189,Z3189⟩⟩,⟨⟨Z753,Z4748,Z753,Z753⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5383,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩⟩,⟨⟨⟨Z160,Z3843,Z160,Z160⟩,⟨Z1034,Z4935,Z1034,Z1034⟩,⟨(R u104 Z2082 104),Z5786,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2821,(R Z7315 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z341,(R Z4152 u78 78),Z341,Z341⟩,⟨Z1247,(R Z5072 u78 78),Z1247,Z1247⟩,⟨(R u43 Z2251 43),Z6338,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),Z7429,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4556,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1503 93),Z5206,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u104 Z2476 104),Z6821,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3260 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z822,Z4774,Z822,Z822⟩,⟨(R Z1779 u102 102),(R (R Z5668 u27 27) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2653,(R (R Z7030 u64 64) u128 128),Z2653,Z2653⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u27 27),(R Z4860 u102 102),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1859 u40 40),(R (R Z5691 u27 27) u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2680,(R (R Z7106 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z190,Z3878,Z190,Z190⟩,⟨(R (R u22 Z1116 22) u30 30),(R Z5013 u102 102),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2176,Z5858,Z2176,Z2176⟩,⟨Z2867,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u104 Z383 104),Z4218,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1341 90),(R Z5148 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2310 45),(R Z6582 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3099 u128 128),Z7526,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z610,Z4608,Z610,Z610⟩,⟨(R u93 Z1601 93),Z5283,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2521 113),Z6910,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R (R Z7850 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,Z4897,Z998,Z998⟩,⟨(R u45 Z1905 45),(R (R Z5707 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u22 Z2743 22),(R Z7184 u16 16),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z244,(R Z4020 u102 102),Z244,Z244⟩,⟨(R u23 Z1163 23),(R Z5034 u102 102),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2221 43),(R (R Z6097 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2949,(R Z7378 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z400,(R (R Z4480 u27 27) u91 91),Z400,Z400⟩,⟨(R u90 Z1357 90),(R (R Z5165 u78 78) u102 102),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2330 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z7603 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4704,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1659,(R (R Z5360 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z6933,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,(R Z4917 u78 78),Z1020,Z1020⟩,⟨(R Z2018 u40 40),Z5772,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2795,(R Z7293 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z300,(R Z4090 u102 102),Z300,Z300⟩,⟨(R u22 Z1212 22),Z5055,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2239 107),(R Z6280 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,(R Z7402 u30 30),Z2986,Z2986⟩⟩,⟨⟨Z489,(R (R Z4502 u27 27) u91 91),Z489,Z489⟩,⟨(R u90 Z1455 90),(R Z5183 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6784 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3206 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z773,(R Z4752 u78 78),Z773,Z773⟩,⟨Z1731,(R Z5396 u102 102),Z1731,Z1731⟩,⟨Z2628,(R (R Z6981 u64 64) u128 128),Z2628,Z2628⟩,Z3531⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1039,(R Z4944 u102 102),Z1039,Z1039⟩,⟨(R u104 Z2092 104),Z5802,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2835 u87 87),(R Z7321 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4160 u78 78) u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1251 u86 86) u87 87),(R (R Z5080 u78 78) u102 102),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u107 Z2271 107),(R Z6366 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),Z7448,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4566,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1510 93),(R (R Z5251 u27 27) u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4787 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(R (R Z5674 u27 27) u91 91),Z1784,Z1784⟩,⟨Z2662,(R (R Z7036 u64 64) u128 128),Z2662,Z2662⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z985 u87 87),Z4866,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u104 Z1869 104),(R (R Z5695 u27 27) u91 91),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2712 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u23 Z1151 23),Z5017,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2202,Z5868,Z2202,Z2202⟩,⟨Z2873,(R (R Z7353 u16 16) u30 30),Z2873,Z2873⟩⟩,⟨⟨Z387,Z4230,Z387,Z387⟩,⟨(R u90 Z1345 90),(R Z5152 u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 Z2314 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3103 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z615,(R Z4632 u102 102),Z615,Z615⟩,⟨(R (R Z1623 u87 87) u91 91),Z5302,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2525 49),(R Z6919 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z4901,Z1002,Z1002⟩,⟨Z1953,Z5757,Z1953,Z1953⟩,⟨(R u22 Z2750 22),(R Z7218 u30 30),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z258,Z4048,Z258,Z258⟩,⟨(R u23 Z1167 23),Z5040,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2225 43),Z6110,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R Z7388 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4490 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R (R Z5169 u78 78) u102 102),Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R Z6764 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4720,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1668,(R Z5374 u102 102),Z1668,Z1668⟩,⟨(R u49 Z2579 49),Z6942,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,Z4921,Z1026,Z1026⟩,⟨(R u104 Z2028 104),Z5777,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u23 Z2802 23),(R (R Z7298 u16 16) u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u23 Z314 23),Z4102,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u22 Z1217 22),(R Z5064 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2243 43),Z6294,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2990 90),Z7411,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4506 u27 27) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1459,(R Z5188 u78 78),Z1459,Z1459⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6794,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3210 u128 128),(R (R Z7686 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z808,(R (R Z4760 u78 78) u102 102),Z808,Z808⟩,⟨Z1749,Z5412,Z1749,Z1749⟩,⟨Z2645,(R Z7002 u30 30),Z2645,Z2645⟩,Z3581⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,⟨(R u93 Z1088 93),Z4951,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R Z2097 u102 102) 104),Z5815,(R u104 (R Z2097 u102 102) 104),(R u104 (R Z2097 u102 102) 104)⟩,⟨(R Z2839 u87 87),(R Z7327 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z354,(R Z4176 u78 78),Z354,Z354⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5086 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2275 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3047 u91 91),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z573,Z4578,Z573,Z573⟩,⟨(R u93 Z1516 93),(R (R Z5255 u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2507 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4798,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),(R (R Z5678 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2667,(R Z7055 u16 16),Z2667,Z2667⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34702 ok34702)
