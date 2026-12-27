import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 1044949473900167206) (lf 90117)) (node (lf 1466531) (lf 7600770206279531741200) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 954868686199095348) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 1098994318964588586) (lf 16175145191) (lf 16175145191))) (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 1080956277062172700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595529) (lf 954875284074168396) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 855771899257929736) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 7600869293167915466782) (lf 3825639445) (lf 3825639445)) (node (lf 1108007568218308758) (lf 1071972718918615048) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249001705) (lf 140746884055052) (lf 17249001705) (lf 17249001705))) (node (node (lf 1499287) (lf 1008913531129298998) (lf 1499287) (lf 1499287)) (node (lf 12953575607) (lf 954868685393788968) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 140751649538068) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 93469226172458) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3293509) (lf 134154378182704) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1144008873016803344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99740291179273090748661770) (lf 8855392017465150701620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 134155384815664) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 105565330522140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 1144037463540351072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153054011731804368) (lf 8560036922513145774088) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 927847086958428190) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 122604942196748) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 8560054940210190172174) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 113262785462350) (lf 2080612379) (lf 2080612379)) (node (lf 140750441922720) (lf 1080962878159061044) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 130856044986478) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 13959954488) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 900825488254631952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980293) (lf 8855337975369133785142) (lf 13758980293) (lf 13758980293)) (node (lf 16174915757) (lf 122609506697278) (lf 16174915757) (lf 16174915757))) (node (node (lf 42333143965709) (lf 107213927612432) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635782310) (lf 954873077803057180) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632900) (lf 9372026966613175435342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 936856483759947784) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 12886310947) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 9298086841542593069086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 950349690858405902) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985975) (lf 1098966279941685268) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 123158188621920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1044951123033391140) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 936839992964333604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 94568603435036) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 9298113876334496874550) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438324303) (lf 720652915320127496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918828891648401540) (lf 1135014318145765392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 8264898036627138740254) (lf 100617462112403) (lf 100617462112403)) (node (lf 680007) (lf 1004384089891045384) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 105565196288035) (lf 14295408787) (lf 14295408787)) (node (lf 137451705614490) (lf 918828893258481704) (lf 137451705614490) (lf 137451705614490)) (node (lf 1827023) (lf 122606285127700) (lf 1827023) (lf 1827023)) (node (lf 141304358904001) (lf 140751448211476) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15100813471) (lf 1144052852273938467) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 1144030865128407124) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1044957720237375526) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 1098968476816965668) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3244349) (lf 140748897321002) (lf 155655)) (node (lf 10773348927599102173218) (lf 9297870661063897497616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455598217) (lf 1144019870549000244) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 116010422517808) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 100067101294620) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 1144026468424073292) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662138928) (lf 1071944681372106760) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13892706439) (lf 878294296917508126) (lf 13892706439) (lf 13892706439)) (node (lf 7852171301) (lf 9297969747952281223198) (lf 7852171301) (lf 7852171301)) (node (lf 761931) (lf 140752454746120) (lf 761931) (lf 761931)) (node (lf 16510779624) (lf 1071971069919608844) (lf 16510779624) (lf 16510779624))) (node (node (lf 12282224791) (lf 1080971125167358006) (lf 12282224791) (lf 12282224791)) (node (lf 1564855) (lf 1144019869743693864) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 116009618112550) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 140748898172970) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3424585) (lf 140749434191922) (lf 1597579)) (node (lf 1368103) (lf 7822230214356251344912) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 9298239976024551850036) (lf 15772278987) (lf 15772278987)) (node (lf 1925291) (lf 1004410480989077554) (lf 1925291) (lf 1925291))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 95119165653132) (lf 1008906378532012060) (lf 95119165653132) (lf 95119165653132)) (node (lf 8855446076609772716176) (lf 9371873840927309676616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846332147) (lf 8560054936911655288840) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 1135012669817847838) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 1044951121422778380) (lf 1826971) (lf 1826971)) (node (lf 8389615733) (lf 140747018272782) (lf 8389615733) (lf 8389615733))) (node (node (lf 10671579275) (lf 123158390112352) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 900819992575541302) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 17181696160) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 17181179960) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1008911879311720464) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432133) (lf 7822338321638029361206) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 140751649931332) (lf 16980222125) (lf 16980222125))) (node (node (lf 9887797112474035109892) (lf 878300893047848976) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62125695639569) (lf 1008922871206674460) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206597) (lf 9298239993616737894484) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662517) (lf 1071971069651173384) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 109964250415176) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423445291048) (lf 9298113863140357341214) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389369885) (lf 950352989393338382) (lf 8389369885) (lf 8389369885)) (node (lf 141304358887615) (lf 936838892378947604) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615247) (lf 954876383787122766) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907571875973) (lf 918844286689706056) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876165) (lf 140751649669156) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 90163711967268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 954849988058529820) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 9371954895824997842998) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 720654014831771656) (lf 16175194347) (lf 16175194347))) (node (node (lf 43432789811215) (lf 13087637532) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602810945683) (lf 819749700785061918) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 950352988990685192) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295670933) (lf 927848737702264884) (lf 14295670933) (lf 14295670933)) (node (lf 8389042205) (lf 1144008874627416104) (lf 8389042205) (lf 8389042205)) (node (lf 1585320401457348696) (lf 1004396185324437524) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249050817) (lf 801730904363253796) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329809) (lf 756683904920027152) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 1144046258291196016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 116009885630506) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 1044949473765949476) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 107756703383600) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 819749699845537808) (lf 99517413531813) (lf 99517413531813)) (node (lf 936859236700815496) (lf 7600977391653600460852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145161) (lf 116011630624816) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004101) (lf 3195253) (lf 13490004101) (lf 13490004101)) (node (lf 1342130965958639626) (lf 113261241024540) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353741) (lf 1135020368680943694) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 738665108900970504) (lf 16175194321) (lf 16175194321))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 7527091324072197799966) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 122606285062156) (lf 1007699) (lf 1007699)) (node (lf 8523849851) (lf 87970460073998) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805764233) (lf 1144014369366392867) (lf 10805764233) (lf 10805764233)) (node (lf 2089151) (lf 9371954888128416448552) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 14161281072) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 107762877497392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375437) (lf 127557308317752) (lf 872488965)) (node (lf 12282306727) (lf 864791193677381648) (lf 12282306727) (lf 12282306727)) (node (lf 42336231399437) (lf 918839889314283574) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517099) (lf 14161674296) (lf 16980517099) (lf 16980517099))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 109964048269340) (lf 12819193999) (lf 12819193999)) (node (lf 679955) (lf 9298113888429124780108) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 1044909887320358920) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 1080971123556745246) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104703966975552176150) (lf 9298059819944828796958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1098994316951322636) (lf 2056395) (lf 2056395)) (node (lf 1153060609606975708) (lf 140751448162318) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378261) (lf 138551351337084) (lf 1946378261) (lf 1946378261)) (node (lf 1663171) (lf 1008906383632629814) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 122606552743972) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 127557308776552) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 8265096187314162008080) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738501) (lf 9371864823832450269238) (lf 14832738501) (lf 14832738501)) (node (lf 1135039063197843628) (lf 130856850686062) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 112711552835723) (lf 105564056190992) (lf 112711552835723) (lf 112711552835723)) (node (lf 167133284016144) (lf 1135030259721961500) (lf 167133284016144) (lf 167133284016144)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549813) (lf 1153052355618258952) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 123158389948512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 9371954882630858309662) (lf 12819259563) (lf 12819259563)) (node (lf 14832804045) (lf 116008006647822) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 140747420860436) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 1008918478260535372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 801730897383931940) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 89464347790445215167578120) (lf 1144001175226662940) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8781650092566125297806) (lf 918844288031883336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 720657313366704136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593089371192508422) (lf 12886237212) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308920467) (lf 927836091842150430) (lf 16308920467) (lf 16308920467)) (node (lf 2023635) (lf 950357387037261832) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 1098966279404814348) (lf 2023655) (lf 2023655))) (node (node (lf 2080563219) (lf 1144013269854748707) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 9297969753449839362088) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 116008409301012) (lf 141302345474257) (lf 141302345474257)) (node (lf 17248952545) (lf 1098968479770247204) (lf 17248952545) (lf 17248952545))) (node (node (lf 1008911880453079184) (lf 954842291477118992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259970569) (lf 7822239241346715402292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 950367284923760682) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 91263223595046) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 114361960480816) (lf 1335429)) (node (lf 125906229469349) (lf 954857688666898448) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 7822347327737772490804) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 127558314950704) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 11611234443) (lf 138550008840220) (lf 11611234443) (lf 11611234443)) (node (lf 123709085524113) (lf 1135023667215827028) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952553) (lf 1153011673687425032) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 819741998096760862) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 8855256897381701435422) (lf 134152566751380) (lf 134152566751380)) (node (lf 1007643) (lf 950352989259120652) (lf 1007643) (lf 1007643)) (node (lf 16980599019) (lf 1071944681774759950) (lf 16980599019) (lf 16980599019))) (node (node (lf 10067542152) (lf 109964250579016) (lf 10067542152) (lf 10067542152)) (node (lf 17114325151) (lf 900818893063913524) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 14966587448) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 134151156957232) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 140751448604740) (lf 2483134469)) (node (lf 127005875314855) (lf 8264961079325340647440) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495245658989871116) (lf 1080969475899916342) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 15772262573) (lf 130856044576824) (lf 15772262573) (lf 15772262573))) (node (node (lf 1155085) (lf 139651063988259) (lf 1155085) (lf 1155085)) (node (lf 16040583335) (lf 123158187999260) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 9372081008709192351820) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 114358336552968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 105564391890984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968418983) (lf 9298077834343338311710) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 950340894765252622) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 801728704534691860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 139651064529022) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 109964049088584) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 950363985986175012) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 140753058922600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 9371954874934276915216) (lf 31339370061861) (lf 31339370061861)) (node (lf 8117504253868195217548) (lf 9298086854736732602422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 1099005866588143720) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 774698310208405636) (lf 954852740864573456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920813158069854242) (lf 1144052852273938460) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 729171) (lf 1004379691844468744) (lf 729171) (lf 729171)) (node (lf 139104664461525) (lf 8559928838321111941132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 139651064365182) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013887643) (lf 810742502201393192) (lf 12013887643) (lf 12013887643)) (node (lf 778319) (lf 1071979316391034894) (lf 778319) (lf 778319)) (node (lf 141304359002337) (lf 114359141859348) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140627843072142) (lf 1135030264486920288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 1135020367338766414) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 950367284655325222) (lf 7986864231) (lf 7986864231)) (node (lf 3506473) (lf 1153019372147982372) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 105564390883356) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573325) (lf 1080973874617516104) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 765699906710355976) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671497359) (lf 112163272884252) (lf 10671497359) (lf 10671497359)) (node (lf 3557187621) (lf 1135001674701570078) (lf 3557187621) (lf 3557187621)) (node (lf 1826967) (lf 116012436488200) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 9002776796880513089548) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691175943) (lf 107215270101046) (lf 3691175943) (lf 3691175943)) (node (lf 12953575607) (lf 9297978760649094119464) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1044951121959649300) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482770506746634698944) (lf 114360350670886) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 417827) (lf 774706006990241808) (lf 417827) (lf 417827)) (node (lf 12101532535098123534344) (lf 9371765743541136310324) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282160193960349040712) (lf 1044951123436044330) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506487) (lf 114360349818918) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 93462246850602) (lf 155653)) (node (lf 1351717) (lf 7822131135164449013776) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1008911881727639604) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 1099000916034355242) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110510650499207) (lf 3408241) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 1134999473395925020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858284177) (lf 1008918479602712652) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 882793497022201864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706443) (lf 131954482479132) (lf 13892706443) (lf 13892706443)) (node (lf 7852204085) (lf 7822230222052832739358) (lf 7852204085) (lf 7852204085)) (node (lf 6510288981) (lf 1071979315988381704) (lf 6510288981) (lf 6510288981)) (node (lf 17248985321) (lf 936856484028383244) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671546515) (lf 1080963973643681827) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 1008911880922333224) (lf 140200686117047) (lf 140200686117047)) (node (lf 876645) (lf 140752454844436) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 93469226237994) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3342661) (lf 17181573168) (lf 1597575)) (node (lf 8412490009117514285188) (lf 6715425569931664982032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 9298113875234985246772) (lf 13893214411) (lf 13893214411)) (node (lf 1958123) (lf 17181597744) (lf 1958123) (lf 1958123))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 11611234469) (lf 900819985864507420) (lf 11611234469) (lf 11611234469)) (node (lf 8855378520966094717072) (lf 1135039060378615920) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1990771) (lf 1153012773199069192) (lf 1990771) (lf 1990771))) (node (node (lf 88520417992845) (lf 918841536971112478) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796951) (lf 954868684722700318) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056413) (lf 950367282910494732) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 114358739140622) (lf 2056435) (lf 2056435))) (node (node (lf 1946378259) (lf 116561118781524) (lf 1946378259) (lf 1946378259)) (node (lf 140750441922720) (lf 1135006073687605300) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990891) (lf 130856850292846) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 127554087092280) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 918839886764146704) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9298059833138968330294) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980418765) (lf 140751649882174) (lf 16980418765) (lf 16980418765))) (node (node (lf 9887580933094851559428) (lf 810727101253836816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130853293572238) (lf 954875276826345500) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 9372081009808703979598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101521842143284) (lf 8560172030501967134728) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3422740499) (lf 12886311075) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220062870) (lf 9371873817837565493278) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 1004392886386851854) (lf 6241820701) (lf 6241820701)) (node (lf 141304358985967) (lf 140748226986004) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10551960982613777367054) (lf 1080976073842098252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 131954281644144) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1044957720103157796) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8560036937906308562980) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 819741997224149020) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 9371900852629469298742) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826438291535) (lf 936825697433911304) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1171471) (lf 1144021517400522768) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 9297915704756752678942) (lf 133602945179827) (lf 133602945179827)) (node (lf 974931) (lf 116009215262728) (lf 974931) (lf 974931)) (node (lf 8523800691) (lf 87970325856268) (lf 8523800691) (lf 8523800691))) (node (node (lf 117110136283283) (lf 105565197197364) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451705548954) (lf 954857690277511208) (lf 137451705548954) (lf 137451705548954)) (node (lf 2089183) (lf 950349691261059092) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 1153052356423565332) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 106113677910161) (lf 1144052852273938499) (lf 106113677910161) (lf 106113677910161)) (node (lf 13490512007) (lf 1135030262943416416) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1071979318001647654) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 140748494667812) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548871) (lf 3277117) (lf 8560172049193664806954) (lf 548871)) (node (lf 10773348921001831055364) (lf 9371657637358869921808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 7822320306140008218676) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 5570494512) (lf 16175145189) (lf 16175145189))) (node (node (lf 92918464454789) (lf 3506545) (lf 92918464454789) (lf 92918464454789)) (node (lf 163830118498314) (lf 12886310940) (lf 163830118498314) (lf 163830118498314)) (node (lf 123709085556937) (lf 954876383585796174) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317723664432) (lf 1098966279136378888) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 13892837519) (lf 107213927727134) (lf 13892837519) (lf 13892837519)) (node (lf 7852171285) (lf 9371756724247253647390) (lf 7852171285) (lf 7852171285)) (node (lf 1007709) (lf 1004380791624548364) (lf 1007709) (lf 1007709)) (node (lf 17181884648) (lf 140751448145932) (lf 17181884648) (lf 17181884648))) (node (node (lf 12282159239) (lf 1135007169977434147) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 9298113868637915480104) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 122606687879206) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 97867272699952) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3490121) (lf 9002866889763781591090) (lf 1597587)) (node (lf 10846928731713944436742) (lf 8855247882485865283600) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 9372026952319524274228) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 116012436832306) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 1080963973643681820) (lf 12819194023) (lf 12819194023)) (node (lf 1728595) (lf 9298113886230101524552) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1153014972222357512) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817679) (lf 1008913529518686238) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638307680279) (lf 1144019869072605214) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728715) (lf 1044957718492545036) (lf 1728715) (lf 1728715)) (node (lf 8389566557) (lf 936856484162600974) (lf 8389566557) (lf 8389566557))) (node (node (lf 1302683) (lf 131954281570416) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 918834391085056054) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 950350791846445092) (lf 1990819) (lf 1990819)) (node (lf 3391763) (lf 114361961283646) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1080969473349779472) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 8265060179407863906358) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063198040268) (lf 140752455237700) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 9887797112474236461060) (lf 819734300642795536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 167129056083984) (lf 1080980466318344220) (lf 167129056083984) (lf 167129056083984)) (node (lf 134705007206549) (lf 9372026969911710318676) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 1098992667415445512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 112163273670732) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423445291048) (lf 9371900839435329765406) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305045) (lf 1004396184921784334) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 9002749779680795328532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014166282395) (lf 1008919579315667022) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 1135017068803883080) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876133) (lf 140752454975524) (lf 1876133) (lf 1876133)) (node (lf 3260709) (lf 114360215535652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 1008893184392282140) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 9298239977124063477814) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 936826796945555464) (lf 16175194343) (lf 16175194343))) (node (node (lf 43432789794827) (lf 100066497314844) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282388627) (lf 105564660285470) (lf 12282388627) (lf 12282388627)) (node (lf 974871) (lf 1004396184519131144) (lf 974871) (lf 974871)) (node (lf 7986798647) (lf 114359947853836) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 21206827036) (lf 864790095776350248) (lf 21206827036) (lf 21206827036)) (node (lf 1585320401457348696) (lf 116008409235476) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224686305) (lf 90170691354660) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15100813457) (lf 94567663894544) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1144052855360962684) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 122606955397162) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 1098992669294493732) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 13959102512) (lf 1106053)) (node (lf 95119098552453) (lf 105564660170768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044945627757707400) (lf 7822338320538517733428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145129) (lf 122608700391472) (lf 16175145129) (lf 16175145129))) (node (node (lf 11342585993) (lf 3228021) (lf 11342585993) (lf 11342585993)) (node (lf 1417387) (lf 116559775957020) (lf 1417387) (lf 1417387)) (node (lf 123709085556881) (lf 1144027567935701070) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363561) (lf 738665109437841416) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 26939175854093) (lf 878300893987373086) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7600878300367170224158) (lf 134702322458773) (lf 134702322458773)) (node (lf 679963) (lf 1004392886252634124) (lf 679963) (lf 679963)) (node (lf 8523833459) (lf 801728704132038670) (lf 8523833459) (lf 8523833459))) (node (node (lf 10805747849) (lf 1144014369366499382) (lf 10805747849) (lf 10805747849)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 14966587440) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 13959954480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 17181573176) (lf 2483101701)) (node (lf 11342766215) (lf 7527091316375616405520) (lf 11342766215) (lf 11342766215)) (node (lf 1495245658989871172) (lf 927847088569040950) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16175161517) (lf 14966980664) (lf 16175161517) (lf 16175161517))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 16040583339) (lf 112163071557660) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 9371900864724097204300) (lf 1745107) (lf 1745107)) (node (lf 68727329415253) (lf 140746615554056) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114909770817673) (lf 1134996726899245086) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730988573316399126) (lf 9371846796239801221150) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 1099000914021089292) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 1153052356020912142) (lf 2089087) (lf 2089087))) (node (node (lf 1946378253) (lf 138551351017539) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 1080963977670688822) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 90165523972132) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 130855843659886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 9298113855443775946768) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 7822347328837284118582) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135035764260307116) (lf 17181597904) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 95117487743109) (lf 107215269789712) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155862660448272) (lf 1144037459110920220) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1098999269653364884) (lf 9372081028500401651824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 1153055654153191432) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 131954482970736) (lf 1220629) (lf 1220629)) (node (lf 12819259547) (lf 9298239963929923944478) (lf 12819259547) (lf 12819259547)) (node (lf 16980353237) (lf 950363984509779982) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 801722101290909716) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191075032088930599054) (lf 1144030864524427348) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412634141899923931268) (lf 1135019267827138636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 950357389050527782) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7010564478907416199204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678582280) (lf 94569274605596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125265038) (lf 927851487286640712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 936830095480487944) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365067) (lf 12885450780) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 954857689606422558) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728663) (lf 116007603994632) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 140748226920460) (lf 2023607) (lf 2023607))) (node (node (lf 3691175955) (lf 1144013269854871604) (lf 3691175955) (lf 3691175955)) (node (lf 69823216672799) (lf 864791195287994408) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 950363984912433172) (lf 123709890896033) (lf 123709890896033)) (node (lf 17248952513) (lf 140748495519780) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 1008885487810871312) (lf 303139) (lf 303139)) (node (lf 12101532535098123534404) (lf 8264961099116549947444) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243913) (lf 1004410480452206634) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227955) (lf 114360349753382) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 114362363183152) (lf 1597573)) (node (lf 99517413499013) (lf 1008900884195442704) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 9298086853637220974644) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 130856044576816) (lf 1925227) (lf 1925227))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 139649520484380) (lf 15772000427) (lf 15772000427)) (node (lf 132505178546321) (lf 1144030866470584404) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175145169) (lf 747672308155727880) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225005488064806924) (lf 878301993499017246) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 134152566636692) (lf 9297978755151535980574) (lf 134152566636692) (lf 134152566636692)) (node (lf 104576584825608356753915930) (lf 116007872364556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 140748226936846) (lf 2072827) (lf 2072827))) (node (node (lf 10738647176) (lf 112163072270412) (lf 10738647176) (lf 10738647176)) (node (lf 141300197744801) (lf 918833291573428276) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925351) (lf 116011631378500) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 17181179952) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 140753059315816) (lf 4630618117)) (node (lf 12282290311) (lf 8855256889685120040976) (lf 12282290311) (lf 12282290311)) (node (lf 1495245658989821964) (lf 1135012671428460598) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16175112365) (lf 134154579509304) (lf 16175112365) (lf 16175112365))) (node (node (lf 15944059559947) (lf 107212047613968) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040386703) (lf 131954281152540) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 1044909887320424456) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 936836693155233932) (lf 107215269986344) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 855784546461073558) (lf 9371864810638310735902) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 1004384090293698574) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 87970862792724) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696838159) (lf 954873085252239432) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734143692805) (lf 112163072344140) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 950367284521107492) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 140753461575790) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 9372026932528314974224) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9371873831031705026614) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1099005867393450088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918813498284261508) (lf 954870333050617872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 774711505487986718) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 950337595827666952) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 1152999579327774732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182836931262867980292) (lf 819754091852234787) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845791403) (lf 819749701456150568) (lf 16845791403) (lf 16845791403)) (node (lf 1040479) (lf 140751649488910) (lf 1040479) (lf 1040479)) (node (lf 17249067249) (lf 1098959680723943444) (lf 17249067249) (lf 17249067249))) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 1144027566593523790) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 116012436733990) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 855774093315080228) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 927833887449874460) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595533) (lf 1135017070146060360) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 87970057420808) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 113262784528412) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187605) (lf 1144008873956327454) (lf 3557187605) (lf 3557187605)) (node (lf 2023623) (lf 122609506254856) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 114358604922892) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237139) (lf 918841538581725238) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 900825489865244712) (lf 1581247) (lf 1581247)) (node (lf 1013431976714698912) (lf 1044957719029415956) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 1044926383753330726) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 6641539514444890226704) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123517960) (lf 900825490670551092) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040680) (lf 1044957720505810986) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178809) (lf 1044926379994841126) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 1044928579018031146) (lf 286725)) (node (lf 29139809902597) (lf 8264852992934283558928) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 1080969475765698612) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 140751649718314) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342520455) (lf 3441009) (lf 11342520455) (lf 11342520455)) (node (lf 127554691580040) (lf 1144006672784883740) (lf 127554691580040) (lf 127554691580040)) (node (lf 132506252353743) (lf 1080976073640771660) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713640) (lf 114359947821064) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10671480967) (lf 138551552344092) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 1099000913752653832) (lf 5973385289) (lf 5973385289)) (node (lf 140753999134952) (lf 8560172032700990390284) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 1080969474960392232) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 116009483894820) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 114360619106346) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3375433) (lf 140753058463792) (lf 1204363)) (node (lf 8412526037914533249156) (lf 864790094165737488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 9371900851529957670964) (lf 15772262603) (lf 15772262603)) (node (lf 2056427) (lf 17181696048) (lf 2056427) (lf 2056427))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 927841584031383580) (lf 11611234445) (lf 11611234445)) (node (lf 8855446076609906966672) (lf 1144046259633373296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852679219) (lf 765686707202113544) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 927848736225869854) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 1008911880251244574) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 1004410478438940684) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 140747018207246) (lf 2056427) (lf 2056427))) (node (node (lf 2080595987) (lf 116561320345684) (lf 2080595987) (lf 2080595987)) (node (lf 17181450400) (lf 1144013272942362676) (lf 17181450400) (lf 17181450400)) (node (lf 1925315) (lf 134154579869812) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 130852622024760) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 927847086018904080) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 9371846809433940754486) (lf 13758980237) (lf 13758980237)) (node (lf 16980418733) (lf 140752455188542) (lf 16980418733) (lf 16980418733))) (node (node (lf 9887797105876965343236) (lf 810737552788455440) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635782286) (lf 954876376337989660) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632852) (lf 9298167936022699835476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 1153029265873731592) (lf 16980549875) (lf 16980549875))) (node (node (lf 82814444134824463330082835) (lf 12886310979) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 8265096195010743402526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 950350790370050062) (lf 8389369933) (lf 8389369933)) (node (lf 141304358985919) (lf 6567779561946705330196) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 86441664369572064459407374) (lf 1135019269370642508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 138551351410812) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1071972720797663268) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 1153012775078117412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 105563719712796) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644899552838074382) (lf 8855446061760190873654) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 8559919828922833928200) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 17043571204107) (lf 107212987154460) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 9371702681051725103134) (lf 12148170899) (lf 12148170899)) (node (lf 679959) (lf 1004392885984198664) (lf 679959) (lf 679959)) (node (lf 7986896951) (lf 87970325921804) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925125) (lf 105565196410932) (lf 12147925125) (lf 12147925125)) (node (lf 137450900242586) (lf 1008900885806055464) (lf 137450900242586) (lf 137450900242586)) (node (lf 1826975) (lf 950350790772703252) (lf 1826975) (lf 1826975)) (node (lf 17249050865) (lf 747687708834709540) (lf 17249050865) (lf 17249050865))) (node (node (lf 123705863954577) (lf 1144052856904466556) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 1144037462198173792) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1098994318696153126) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 9002866882067200196644) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3309885) (lf 140751448391722) (lf 155659)) (node (lf 88255274414891845003001860) (lf 864783497095872528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 9298059832039456702516) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 14965735472) (lf 15638241481) (lf 15638241481))) (node (node (lf 110510650499205) (lf 3424627) (lf 110510650499205) (lf 110510650499205)) (node (lf 163834346430498) (lf 109962706092060) (lf 163834346430498) (lf 163834346430498)) (node (lf 132505178579145) (lf 1008919579114340430) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 140748226887688) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600770206283894702214) (lf 810734797835231262) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 864791194616905758) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 950340894631034892) (lf 761883) (lf 761883)) (node (lf 17181868264) (lf 1153055654421626892) (lf 17181868264) (lf 17181868264))) (node (node (lf 10805764245) (lf 1135007169977540662) (lf 10805764245) (lf 10805764245)) (node (lf 17114325175) (lf 9371900844932887904296) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 116009886548010) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 10737877040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 140750239547448) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 9297969740255699828752) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772246155) (lf 9372080995515052818484) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 116011227922488) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 1135007169977434140) (lf 11476983951) (lf 11476983951)) (node (lf 696403) (lf 9372081006510169096264) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 74770549178376) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 1080950779503992862) (lf 88520417976457) (lf 88520417976457)) (node (lf 65425170161715) (lf 7600959365160463040542) (lf 65425170161715) (lf 65425170161715)) (node (lf 2056403) (lf 1071972719187050508) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756252) (lf 1153029266276384782) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1269907) (lf 131954483134576) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 927841590339813430) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1004393987374891044) (lf 1597603) (lf 1597603)) (node (lf 3227925) (lf 114362363936836) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 1135012668878323728) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832771277) (lf 8855355989767643299894) (lf 14832771277) (lf 14832771277)) (node (lf 1135039063198040236) (lf 127557510496360) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 95117487743115) (lf 819734301515366416) (lf 95117487743115) (lf 95117487743115)) (node (lf 167133284016168) (lf 1135023662652096540) (lf 167133284016168) (lf 167133284016168)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 140751448113160) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 113262785298510) (lf 12013723795) (lf 12013723795)) (node (lf 171527639580712) (lf 8855446048566051340318) (lf 171527639580712) (lf 171527639580712)) (node (lf 15101305037) (lf 122605076348942) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 1153011674492731412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357582479) (lf 1135020368882270286) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 1144024268058640456) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 950352991003951142) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1044925280483147812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 1080950779503951900) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8781650092566125297862) (lf 9372026953419035902006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 8559928836122088685576) (lf 17114734831) (lf 17114734831))) (node (node (lf 43432789794823) (lf 107214597963804) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308953267) (lf 900814494077878302) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038938879508502) (lf 116007603929096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 1044923083876270092) (lf 2023667) (lf 2023667))) (node (node (lf 954862087049461892) (lf 1080962877555081268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21207416884) (lf 7527082322370501181480) (lf 21207416884) (lf 21207416884)) (node (lf 193520556818524) (lf 122605479002132) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304224686273) (lf 114360216453156) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15101075617) (lf 819734300642738192) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 864791196093300788) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 950357389318963242) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 140751448342564) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 127550328602672) (lf 1138821)) (node (lf 125905692598437) (lf 900814493138354192) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 9298077846437966217268) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 14161674288) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 11611234443) (lf 123156845821980) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579089) (lf 1008922877649223764) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 936838891573641224) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854089) (lf 819741997224189982) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517749035156) (lf 7822239229252087496734) (lf 99517749035156) (lf 99517749035156)) (node (lf 1007691) (lf 950350790235832332) (lf 1007691) (lf 1007691)) (node (lf 17114833147) (lf 87970460139534) (lf 17114833147) (lf 17114833147))) (node (node (lf 87970997764232) (lf 1144021519950659638) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819292319) (lf 819754099771097140) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 10738098232) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 127554087092272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 140753461166136) (lf 4630585349)) (node (lf 15503532199) (lf 7600878292670588829712) (lf 15503532199) (lf 15503532199)) (node (lf 12249052438445024641036) (lf 954868686333313078) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980467917) (lf 127557509644344) (lf 16980467917) (lf 16980467917))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 113262583201820) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 64329148440629) (lf 936846588155150344) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 720655664502898824) (lf 1135014319085289502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015642841239) (lf 7600977379558972555294) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056347) (lf 140751649472524) (lf 2056347) (lf 2056347)) (node (lf 69826975227967) (lf 738678309751390228) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1946329101) (lf 138551552901244) (lf 1946329101) (lf 1946329101)) (node (lf 46734412161093) (lf 1135007173199233078) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 116009483042852) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 134154378543220) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 9371900831738748370960) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931085) (lf 8265069186607118663734) (lf 13758931085) (lf 13758931085)) (node (lf 1135039062795190444) (lf 17181696208) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 112711552868493) (lf 900827137522073616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1135039055815114780) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 116007604314120) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547829) (lf 720654015100207116) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 138550009159804) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845889715) (lf 9372026940224896368670) (lf 16845889715) (lf 16845889715)) (node (lf 16980353229) (lf 122609506304014) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 936846588960456724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104918) (lf 1144030866671910996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 1144026467081896012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 116009617260582) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 936846590034198564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 810740295393411100) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 954873085050912840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 738678308946083848) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 13087801372) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 1008900885134966814) (lf 1482805) (lf 1482805)) (node (lf 1827015) (lf 122604673761288) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 1153011673955860492) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080563207) (lf 1144021519816441908) (lf 2080563207) (lf 2080563207)) (node (lf 174826577117214) (lf 7822239234749645635624) (lf 174826577117214) (lf 174826577117214)) (node (lf 141302345474209) (lf 1004410478975811604) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248821441) (lf 91270202916902) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1134986279256293392) (lf 319523) (lf 319523)) (node (lf 12101460469257547055112) (lf 8855256909476329340980) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454227529) (lf 116012436766762) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359031) (lf 1044926379994775590) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 140750642249776) (lf 1138823)) (node (lf 125906229502117) (lf 1080958478233501712) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181295691) (lf 9371873829932193398836) (lf 7181295691) (lf 7181295691)) (node (lf 7449960523) (lf 130856849883184) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1400971) (lf 105565196288028) (lf 1400971) (lf 1400971)) (node (lf 132506252353681) (lf 1080987068757049440) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952529) (lf 747672308692598792) (lf 17248952529) (lf 17248952529))) (node (node (lf 1225005488064806920) (lf 105564056305694) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1499191) (lf 900825489194156062) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 122604942131212) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 936838891976294414) (lf 17114816755) (lf 17114816755))) (node (node (lf 10738630792) (lf 112163273834572) (lf 10738630792) (lf 10738630792)) (node (lf 12953567392) (lf 927840490828185652) (lf 12953567392) (lf 12953567392)) (node (lf 1990887) (lf 14966980768) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 97867272749106) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 140753461969006) (lf 2483200005)) (node (lf 15503646887) (lf 9297978747454954586128) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 1144019870683217974) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517069) (lf 17181597752) (lf 16980517069) (lf 16980517069))) (node (node (lf 15944059559941) (lf 734173610343907344) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040583311) (lf 138551351017500) (lf 16040583311) (lf 16040583311)) (node (lf 64327403610181) (lf 9371900865823608832078) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 140746615619592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936836693155233928) (lf 1144021519011135528) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220161190) (lf 7822347315643144585246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 87970460360718) (lf 8389402717) (lf 8389402717)) (node (lf 14093884494345342271550) (lf 114359947919380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 113262583971918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 116012436717604) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 747687701318516772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 9372080975723843518480) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879339946054) (lf 8265096208204882935862) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856897103) (lf 140753461993582) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918828891648401546) (lf 1008913528579162128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920812058490978322) (lf 6641584558137745408030) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 1004380791356112904) (lf 974937) (lf 974937)) (node (lf 134705544077493) (lf 1153002877862707212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645553156100) (lf 819754092724666420) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 104465551409306) (lf 105564660367400) (lf 104465551409306) (lf 104465551409306)) (node (lf 778271) (lf 140752454795278) (lf 778271) (lf 778271)) (node (lf 17249067233) (lf 140747420925972) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829777) (lf 1135039060579942512) (lf 10805829777) (lf 10805829777)) (node (lf 6912811079) (lf 1008922876307046484) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 122609506500646) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 114360215601188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 954855485616750620) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858316945) (lf 1144024269400817736) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 801728703729385480) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892722831) (lf 116559171977244) (lf 13892722831) (lf 13892722831)) (node (lf 7852171315) (lf 6715425577628246376478) (lf 7852171315) (lf 7852171315)) (node (lf 1630359) (lf 1044951121154342920) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 140746883989516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302679) (lf 927848737836482614) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 918839888374759464) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 1071972719723921428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 1071947981517602854) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 6715326490739862650896) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 918839889180065844) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1071972721200316458) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211577) (lf 140748628885542) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90119) (lf 3195197) (lf 114360618254378) (lf 90119)) (node (lf 10773132748219717271556) (lf 8855148803294062952464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035269) (lf 1135012671294242868) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 140752455024682) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 3457393) (lf 13490004103) (lf 13490004103)) (node (lf 127554691563656) (lf 98967589650460) (lf 127554691563656) (lf 127554691563656)) (node (lf 123709085573265) (lf 1135019269169315916) (lf 123709085573265) (lf 123709085573265)) (node (lf 202317723713584) (lf 1044923083607834632) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 113810124955783) (lf 139651063988252) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557072917) (lf 8855247890182446678046) (lf 3557072917) (lf 3557072917)) (node (lf 6510288969) (lf 140751649439752) (lf 6510288969) (lf 6510288969)) (node (lf 17181884660) (lf 1153029266142167052) (lf 17181884660) (lf 17181884660))) (node (node (lf 10671546503) (lf 1080963973643788342) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 1135012670488936488) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 122606553661476) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 1044928582776586282) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3408201) (lf 1098976173398360114) (lf 1335435)) (node (lf 8412526040113556504708) (lf 7600869285471334072336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 9371954894725486215220) (lf 13758980235) (lf 13758980235)) (node (lf 1925323) (lf 116010422566962) (lf 1925323) (lf 1925323))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 11611185293) (lf 954863182198259740) (lf 11611185293) (lf 11611185293)) (node (lf 8855446076609906933904) (lf 1144052856703139964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395719213236274) (lf 936842190108573704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88520417992841) (lf 954852741804097566) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638441930775) (lf 1080969474289303582) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056415) (lf 122609506287628) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 114358739206158) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 123158188548192) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 105565331488822) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 17181597856) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 134151156957240) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 954868683783176208) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 7600977392753112088630) (lf 121510062301381) (lf 121510062301381)) (node (lf 15369609389) (lf 1099000917779185732) (lf 15369609389) (lf 15369609389))) (node (node (lf 9887797112474236461066) (lf 810727102260609040) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 130854635749518) (lf 1135020364117164060) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726246480931749908) (lf 9371954912317672259668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 1044949471886901256) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 13087801516) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 8855392005370522796062) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 1004393985898496014) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953199) (lf 738671706507608084) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521357615255) (lf 1144026468625399884) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111478853765) (lf 139650863038590) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007269) (lf 1098994318561935396) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 1153014974101405732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 927828389891653660) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967751) (lf 9298167919530025418806) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 1152998479547695112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17043571204103) (lf 11544059932) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 810742501530304542) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 950350789967396872) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 855771899526365196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 107215270084660) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372394033306) (lf 1135001675372658728) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843297) (lf 950352989795991572) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 90170691289124) (lf 17249050849) (lf 17249050849))) (node (node (lf 123708011454623) (lf 711647907975233552) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165191) (lf 1135039059036438640) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 140751649685542) (lf 16040911047) (lf 16040911047)) (node (lf 3178801) (lf 1153025969217847332) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3326269) (lf 104457765847088) (lf 548883)) (node (lf 10773348927598900822020) (lf 810742500590780432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249747652) (lf 9371846808334429126708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 122608297689136) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3178869) (lf 11342520453) (lf 11342520453)) (node (lf 1342130965958639626) (lf 112161729380380) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724066449) (lf 1080977173152399438) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248952559) (lf 6125057697579801018376) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 7379517371482252951582) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 1004384090159480844) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 747685508603494414) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 1135014320695902262) (lf 10134659209) (lf 10134659209)) (node (lf 1564831) (lf 9298167911833444024360) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 122606956314666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 104464342564912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3342667) (lf 140750642249784) (lf 1089541)) (node (lf 10847144904496058220550) (lf 9371756716550672252944) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 900825490804768822) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 116011630624824) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 1144014369366392860) (lf 16040419495) (lf 16040419495)) (node (lf 942163) (lf 9371873843126332932172) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 114358336487432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 1080950779504255006) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 8855337962174994251806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1071979316256817164) (lf 1728667) (lf 1728667)) (node (lf 17249050869) (lf 1071971070053826574) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269899) (lf 138551351017507) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 954863188104085558) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 950352990869733412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 140750643003460) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1144019868133081104) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 9298077847537477845046) (lf 14027432077) (lf 14027432077)) (node (lf 1080992568731861164) (lf 130856045379694) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 112709673787531) (lf 878301992559493136) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369155862660448272) (lf 1144030862041055260) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1098999269653364932) (lf 9372026976508780085344) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 1153049057083326472) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 123156846370912) (lf 12013756563) (lf 12013756563)) (node (lf 171527639564328) (lf 9298167906335885885470) (lf 171527639564328) (lf 171527639564328)) (node (lf 16980386013) (lf 950357387439915022) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099733975230) (lf 114359141793812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282383) (lf 1144027568137027662) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172896167502018) (lf 954875282731991116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1004396186532397094) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 140748494602276) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582308) (lf 1134993975837704220) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8191291231262545068174) (lf 9372080996614564446262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 1152999579059339272) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961376916589078724614) (lf 12885188636) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133602945163411) (lf 918828892587393054) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728711) (lf 122604673695752) (lf 1728711) (lf 1728711)) (node (lf 2089207) (lf 1071944681640542220) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 1080971125033140276) (lf 1237015) (lf 1237015)) (node (lf 173731159113756) (lf 7822230227550390878248) (lf 173731159113756) (lf 173731159113756)) (node (lf 193520556818520) (lf 950357387842568212) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304224555201) (lf 1044925284241702948) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123708011454609) (lf 105562780172304) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 7600878312461798129716) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 116009885696042) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1153052357497307172) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 17180327984) (lf 1204357)) (node (lf 99517145063557) (lf 927836090902626320) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249731208) (lf 9371864822732938641460) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638012073) (lf 127557509644336) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261177481) (lf 3342709) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 131952938975260) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353737) (lf 1080980471687282772) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 8560027915313891016712) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26939175837705) (lf 819744752982736926) (lf 26939175837705) (lf 26939175837705)) (node (lf 134152566751396) (lf 8264961087021922041886) (lf 134152566751396) (lf 134152566751396)) (node (lf 614427) (lf 1004393985764278284) (lf 614427) (lf 614427)) (node (lf 16980599027) (lf 114359947870222) (lf 16980599027) (lf 16980599027))) (node (node (lf 10738647188) (lf 109964049014856) (lf 10738647188) (lf 10738647188)) (node (lf 17114325175) (lf 105565197271092) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 14161281080) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 130852622024752) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 140753863868472) (lf 1409392645)) (node (lf 100616656707719) (lf 7822239221555506102288) (lf 100616656707719) (lf 100616656707719)) (node (lf 1495237412451287052) (lf 1008911881861857334) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16980467885) (lf 127558314950712) (lf 16980467885) (lf 16980467885))) (node (node (lf 7453250302387237781643) (lf 13087801379) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 116561118134300) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 9372026965513663807564) (lf 1990867) (lf 1990867)) (node (lf 68727329300565) (lf 1153019370268934152) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7674566190327676371080) (lf 1144021518340046878) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 7822338308443889827870) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 140752454778892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 87970862727188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164980977407000588) (lf 139650862964862) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 1144014372453990454) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 122606552809508) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 17181573280) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 9298167898639304491024) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 8855364996966898057270) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1071984269629177960) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 918841536031588368) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289650596080848748562) (lf 1144046255204073500) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9003002017000365523092) (lf 950336496316022792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 936826797213990924) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190509573) (lf 138551552737404) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819194011) (lf 9372080983420424912926) (lf 12819194011) (lf 12819194011)) (node (lf 794719) (lf 1044957718626762766) (lf 794719) (lf 794719)) (node (lf 17249067261) (lf 1153019371074240532) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140627843104910) (lf 1080987068958376032) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 1008919577772163150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 122606687027238) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 9002812838871671652388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 819747494782369820) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858317001) (lf 1008916280579457096) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 747685508200841224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731956871) (lf 109964249595932) (lf 9731956871) (lf 9731956871)) (node (lf 3825639475) (lf 1080958479173025822) (lf 3825639475) (lf 3825639475)) (node (lf 2023647) (lf 950363984107126792) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 8560054939110678544396) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691241495) (lf 105565331415094) (lf 3691241495) (lf 3691241495)) (node (lf 174830805049398) (lf 8264961092519480180776) (lf 174830805049398) (lf 174830805049398)) (node (lf 141302345375905) (lf 116012436586516) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303419248833) (lf 91270202982438) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 352291) (lf 1143993478645252112) (lf 352291) (lf 352291)) (node (lf 12101532526851584983048) (lf 9297978767246163886132) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129453998121) (lf 122609506533418) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 140748628820006) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 127557308317744) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1135001673762045968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302214667) (lf 8265096207105371308084) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 134154579509296) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 1925291) (lf 954862082686615580) (lf 1925291) (lf 1925291)) (node (lf 8855446076609906966728) (lf 1135030264285593696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314385) (lf 936839991085285384) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225005488064790536) (lf 107215269904414) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 34638441930803) (lf 918839887703670814) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810643) (lf 116007872430092) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 9002749776382260445198) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 113262583898190) (lf 1269787) (lf 1269787)) (node (lf 17181450430) (lf 1008905284121002036) (lf 17181450430) (lf 17181450430)) (node (lf 1892547) (lf 127558315409512) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 1098976176351641650) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 9371765723749927010320) (lf 15503515783) (lf 15503515783)) (node (lf 14027432139) (lf 8265042165009354391606) (lf 14027432139) (lf 14027432139)) (node (lf 16980517037) (lf 17181696056) (lf 16980517037) (lf 16980517037))) (node (node (lf 42332338626565) (lf 878288798419763216) (lf 42332338626565) (lf 42332338626565)) (node (lf 104465014505614) (lf 139650862661660) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327135043605) (lf 9371954909019137376334) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 936853185225015304) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936836693155217544) (lf 107214598930486) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107989974220161174) (lf 8855364983772758523934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 122606285078542) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 1044923084413141012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 116561118855252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 122609506484260) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 747687701855387684) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 756691601501437980) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322848423038629232654) (lf 8855392018564662329398) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826572574799) (lf 140753462091886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891447050372) (lf 1080971122617221136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 864783498035396638) (lf 12282405043) (lf 12282405043)) (node (lf 729111) (lf 950340894362599432) (lf 729111) (lf 729111)) (node (lf 9298262528114529304756) (lf 747685508469276684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147925139) (lf 878301994975412276) (lf 12147925139) (lf 12147925139)) (node (lf 137451705614506) (lf 900814494748966952) (lf 137451705614506) (lf 137451705614506)) (node (lf 1843423) (lf 116009215361044) (lf 1843423) (lf 1843423)) (node (lf 17249067201) (lf 1153025968144105492) (lf 17249067201) (lf 17249067201))) (node (node (lf 12953329823) (lf 1144046259834699888) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 1135023665873649748) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1044951123167608870) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 1044925280483213348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3342703) (lf 9731907719) (lf 9731907719)) (node (lf 127554691580068) (lf 1008898681950502940) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709085573321) (lf 927853686309896268) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 87970057486344) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480971) (lf 116561319460892) (lf 10671480971) (lf 10671480971)) (node (lf 3825639461) (lf 864790095105261598) (lf 3825639461) (lf 3825639461)) (node (lf 2023575) (lf 1044957718224109576) (lf 2023575) (lf 2023575)) (node (lf 17249001717) (lf 1044912086343680012) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237127) (lf 954870335600754742) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 927847087629516840) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 1098994317488193556) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 140748629737510) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 864777999537651728) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 927847088434823220) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1071979318270083114) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227961) (lf 1153029267886997542) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p35010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c02690e905623afc870835b0fa21a043be8629100a43ae3268727069a0db2874ce63069a3abc73581390226283a1adc141219e09dc74f8eb904860d6c75750cf854605041a68eaf1d8e0a141578ec90d062e5c5d087730d4122461cd8ecc8fdf16a4391802d0d8706b41b0436f83ea0c8416c435b859a433c87042d3a1c2017c75f82d3045d0d663e8889d0fce0b2a1abc5cb0c990ca60fa822d045e0ca402f8ebf056239aa169c5dd06dd001667c80a90c5243a476085b903f60134113814104860d3467d80050efa1f443f782d31d6a0c341ad835905ca0d447398ebf21ba438474f823306ae00b443a83b10efe14dc44884570d861c9c32950e183ea0c94116822b0bba017c76482b51cd50d5e0a082431d5e09dc1578ec71d920d262ea86830bf50b4e0fc86a521c20b62002ceaf19f202a431490e91d8207ec0268227000a0504121834d19f61f9c3fd881b01b2037c087842f08ae111416983c10d0239cc326830d0e363ad429b83571d7e0c7c1a440058282090c1a68003000a00fc7398313061a3b2c75a85b90d4a0b743f7877d10e6223c35e90a18e4e193476686810d1e1a6476490a11d8d43a6026845501bd438618f83211d7e437e1558e9ea1bb12ec25f8ec121770eb453ac45507ad0f061d485b9097e0f0240ec451088214da2c3c89d0fdd0dbe1598ec882833ae40a08ecb069a07ec67c8cfb21c6398c1b785830b0a161c2d985b91d8e3b0485490db05463a9c050828f0fbe1e0c3f9879d1ce60c3475a82d91d9a0c7419090bb1d3d1e76731834d21790dbe0a08ecb069a3abc67c8ecd0f3a01540288ec11ce612fc86e8ec70d3233e4757834d02823b2c3ce80511ce6015476084bf21ba3b1c8718e63036a0ea4017836f0e4e172c53a824d1d3e179430c83eb077e20743c1880906d529d6028805521be086c53a50df96c619442a884d6a1bb014402a826721be086c86e50df89aa2dba3cec1411d963b342e590e31cc63abc1a681fb19f233ec86f822505463a9c0fb879d061a3ad435290c70fb61f7c3be87830fce1fcc16c831d063e0c8475f8e9f21763b1c13382cb02260adc73550bb8bca090403780710e0214023ced0e31cc6437c1518ea703ee0d3486c478780da14021b7c5cb21c6398c0a08ecb069a07ec85d90e121be0894151830d1d4e39cc0fb80a1036a00dc1b788051012202c3be87830f0e1f6c449879d051e03242c6842f0d8212ec25f8ec121cf0eb41eb50e1a1c6398c0a08ecb069a01540288ec11ce606d425f90e0a177172c0a081fb1d6a42ec86f822100a20c6285dc1f9069a0a8c85d8ea6a1cb01c428050e186de4384404489590fa2252871c04d054e437a85dd0c721760db2870c78311261b0a86fc1fb0b96088a86ec4d516c5050686e829302811e663cc815b913e1fa20a0c5cf069a07ec110822306260c3c017804d1ce63ad473181b502820dac40487830f5a056a86ec5cf069a07ec75381f721ba08841118313009a39cc85e8e62a1bb0a9c7318ea703ee0d3486e831321b143761538e631d4e07dc2e7834d03f6089402890d9a17a39ca852c2bd1cd50d36852834ca19722743e850a583ee3a9c1498eb905ea07ec8658e7300a2089c2e790a4869b0bd41a681fb0b96436286dc1fb00aa174411250d9844a01448658e72869b0d3475a82f71d71435e3478ecc8fab1e0c3ea50d18fca21c62c7878d10e10d3617a81fb219639cc028834d044e173c868434d9d72432c73982f503f60d3482186ab21490d361498ea704860c7486387db0efa1fec1a650d58c96434e31286270a6d434676583031d71433e3e8889d0fcd43360fd85cf0d56089c00b82f2a1970c0475c50c990e617ea863d0c3218b0a9c73150c381420a2a860c7d3217f227c3ee50bd836a02841b5828b217742c440250b9a1621e5a85bc3ad00aa17441e950b5875a01542e883d4a16707d411650b1913a1f6a857c6290c9d0b6e00482da8f3f216c3cf50ad91322072855c1b5019142a60fd80550ba2088a853c8990f9142961818ecaa1471e0c436858ea14317542fd46558a9615ea328c6510b26195284fc1f700be08ba84ec7a5213722ac3dc509989da1ef444d884ea12f01742eb822e816b02d429b5095816214da849c55f093215ea848c55f211f12cc280508d8abe1dc42be508b8abe11e4211846ea0cb1584832508987fa1402709ce131c221402315c62b0cfd421e1b290858e4a1c8c2d75055a0aa076c841c1a9005918b61d684cd0b9a0f5a315c62d0c5614da420c8410ef1420642f907f914a211a83ec1a9016d1ede2a184c3036e212444d87b6a0f714fc0db856920f31ed4452885ea0ef106c21a5075885611d2420c5010a6e1bc437687190b5d0a0e0fd81fd05051d062b185010e8214da3c7c78f108141ce0f68a64a0e305a40cc506f8ac20f7c211847708dd41b614982c4a0d71c6c834c29306c5419e2af847f20cb0f7c239506387be157c23f846ea0c31c843a8505f8abe122c2a685789cfb39fc73b83211cf9417615a8362a0b73a6c75682551d61416639c835f8f82219c459435d86be14d41ae50578baa187c33250558306069c0ed50538c6a190c2d750518182046a827c6370c8a16ba826c1ab03a9412e2ab85030a7215aa824c177037d411e05380ab0a6d41160fb828ca087052c179504183e6082a81fc04b01b5) (ReplayFast.packedGroup 6 0x1f741048583051d2046407820710223b2a852c0690a01202e43e880aa1431c54398428f81460a3a84fc54b09a53b0630b8708845b07cc123822c9ce742c43e2482190b62082448c8910519398e22284570a6d33e6229853694eb17842d74a1d87c600b21dfc3a9097e0efa44bc1f301460a2c3ef88990f92083a447c0a30ef921de30f90449023171c0028e95005e010401e80391d8239cc73183ad099a29d2407c1f30b760c2410448079d92177430f888e900b027c08980c28fe30a4c326478d8fb61f44146828b0b12001c117477d83e60a2a316ceaf04b23ae21a6c5c10c31050603882408163014c31640059d5e050412180051d4e07dc05882771d8e0d3486387db0efa1f9c16682cb0d063b241538e63022616ce15d8e6a869b001475385b30b96187c764861b0b1a160c1a690d70c9a3b34393872f06da3b2c40786bd0f1a225a3cec89910ed16ce0a085b304323abc05882771d8e001475381f704860d3414687db0efa1f9c40282cd06da1a0434187271d92188c326477f835e06b401645b3800a0d345cb85b30e970dec1ae45b39d5e050405882771d8e001475381f704860d3414682310fb643343be8ecb0fce201443985b3059a0db43418ec90b96188c85042db83ee42f2058c0051d3e3a9c0fb814104860d3475c82db01623ad4190822d0fa61dfc3ee87f106de163414640b18282090c75c8e9f01623afc192834d000a3a9c0fb82db045a20443e840b1900e0d343a5830f01611d2e1bd8b96816333ec0fd8141050a171405885df0c461a34403864d0e96193c2aa879d0ed21cc23a5c5310e2e1d2c2d7867f075e0af4237479d900e050414280b10b8a188c1a685df03f62e5c4a3877b85ce16ba058c80705b6050405880051d3e3a9c0fb8243069a3abc764861f111e1df43f382cb021e1dec5cb8217061a39cc06c879c911f07dc3e887db045e001c147480785b6001474f8ea703ee05041218807111e08bc02c80051d4e05041088213016207dc1a681fb054e3b347318e850736259c016814b21b1223e0028ea71d92187c0fb87d30efe1f7414780a12189201e0028ea703ee431c0a082db000a3a7c75382430fba1dfc3e9909f21490b6e75c8e9f0b121774764888f064a3afc40387db0efa1f9c16d4807800a3a9c0fb880685b73ae474f888f064a3afc0a082db0bba3b241218eaf05960af473581132189223e0a082db1d3e001475381f70486223c0038a1d0455223e0028ea703ee05041218589051e1f6c3be87fb1d720d341a542db9d3e1774764858902823ae40028ea703ee090c1a682db009a085c73190e901420af41478ebf0fb60c9440842db8b12001475381f7051a3ae416d814104860d343ed88118efa1fec1a542db800a3ae42c48e9f0bba3b241928ebf1d4e07dc16d877d0fb6201e14780a321491e0e2aa873085b73abc0fd8141050a17141138e9f100e39cc05882430fce201416590cf021e06d406c8e6281631e0c2c582db1d6a02c400a8e9f0282090c75781fb050a1714113830d061e39cc76588110fb61df43f3880510e6223c16587830b0217747648cf91cd6044c731814104860d3431190dd21421b02867c34d06d533e61a680a51cc621b60da836a8f070b6c75a801503f602c40a082850b8a089c0028243061a39cc3c18e9f1d4e07dc84f8e6b014a1e72408c09d000a3a9c3f7c1f705151e0e16d8eb50162027400a80051d4e07dc0a08243069a07ec3e887d30efa1dfc439888f0fba0a3c2c1858d0c36172c113830d061e39cc76590a10f3a437436042db813a001475381f705b61f4c3bf87dd05150b6e04e82db000a1fba16dc0051d3e3a9c0fb814104860d342c4858b051e1f743ef877f0f063ae43e987f305b502c60028e9f1d4e07dc0a08243069a02c475a88110fba1f7c3bf87830fa61fcc436858b1d720b6e19082db045521b600280b11d6a20443ee877f0fa61fbe74f8ea703ee050412187ef045920460028ea703ee431a058c8110282084410a809d0052009400a80051d3e3a9c0fb824303f633e467d90cf045a08bc84f831d001639ac17980b1015a1c8c1b185a30d461aac29b828b057a3b2c3ef8ec90f06187c436858f0b6616e47638ec1103a42dc1eb86150aa6192a867c0051d4e07dc50ec7d30efe1f748634811813a001474f8ea703ee05041218eaf0b12174c2ee828f1d921f6c3ee877d0efe3ae43f38811059a0b2c34082a70c46398c0898e6b02060af433f8ebf0e660c941bb48918c3e3b22403c30d1d6a1fbe1908eb88ef7224474242d38ef60042002c0051d7e437c0fa80051d7e3ae40a082431d5e0ac473582d30fa21df486740059d72050412190ef0efa1f44002835ba1c23a7a002c7ef000a0a8c0a0835b028209dc76388071d5d0d6e1188bb2800b05043f7835b04320a8c75c831f1d6a0c3c76582ad000a2872878c769073d2876731814104ee3b1c1518eaf1cd604e40898a1d100f0abc3418ec88fdf0a74877877d0fa218a4340837102820d6c10c821705463ae4121834d1d5e07ec87082cd1d3e1fa43f58277046608c411a877f0f063b1c40388770fde0c7c75a830f1d960db42d990a08fdf24fc01685af05ca1fba877c14104863abc867c7e7219e43b634082cca1d7044c16550cf900a05041ad8219054618a4875435b85463ae40a0824303f6433c13b85c51d3e)) (q (ReplayFast.packedGroup 6 0xcc4274846308be197c20d9176a2f314fc2ad856d10d220643d4886510ce222c071917122f2046c0608bbb0c7a2f0c32f8688a2f30b241278bc3023203048ba5177978645d631e8bbaa2e7057c8b0517181c6095c128811ca2df12cc26947dd8ab61f728b6c16b02c600b28b5c565031206ac0ed516989fa13ec19f50f5818206da82cc4230a6d135618d90a909a90cf62ab853d0e2243d219dc33b09fe0cf23eed059037d056e3ee815b0595459e0ac84c486970e341a55165871a437a8b1c09503354586044807f0059457e45587f4a2bb19cc8ab515b87b64566455884d09d9455e37a86f90b5d455628c90d8a2a7157c24b8578a2a30be47b5514f916220fe444883ea29b154c398514b81ba45260608ef2a28715741b99142a28b108c23650f58e7243d42b5505da0ba444a3b7c76f224d41362b283932099449e2a7857c89a705a42695117a10a435a86ec4b70a6d435e1c4836106c60bb486b4b69a08e00b25b3c48908e52d96379870696bb1c4486c4b5b8a9a12442bc4b598c1618c42d74adb8a5a0d8a539c371073d131e5ae8a73222e2da42ad84c70eea1da45b28b670a7e1c4486e839b03be2b6c2b6885d115622a486c8b5b0de606045ac833ea1bb445c5b48b5d098e1da45b3871114e6156c86e8adb034245145ad8373224d45160c0913316b30b7c1b48b58a28315948a051438e22449e8939048898f29cc8a18adb0342131c38386f316b6445c5b4837316ba156c82487b9115621748a281ed16ca14fc2b651478a0e15a28a2c3a516b9450e263870716ba077c27b84ff22830df4826513f8aa6134a89ec0fd20dd44ee08581daa273195c16251378b8a0594111509f8966427a3e1c8190f8544d616f91338de60e2419f50cd8aca4332898c54d092615ea897c85d0ad944b629a8730a2570cbc3fbc89b0fed44a637886ed0b5d449e1af90d8a24b153c891c71b0e61224e44c8892a24315941c7904ca23f159488ec38f0bd9438687087b8a2371c7c38e85aea23312dc38e86aea22f1fc45ae511589661352889c5630e420e4c3aa510f8966443a888c3d90a01443e2a884d2a21b12cc269510b8786133a884c4b3099d441e4338864a20b158c1cc866d0ea5440e2a787308ccf182c33351018cae1a2287fc67d0ea9131e2638b5ca1fb1b1c36990fb8ce619e42d750f98d921b542d744c7898e1fc45b450f785be0d72874c2df06c1433e2ad90cea1c322ac42e48078ab6201a867c56b10ba22ac403c7b91152201a764c55f1d913a560d480f303a5131e5ae84c714e52d8e308870a96c30dec1d04b5f8e2243da263d0e115b6433c5b184ad0ab61ac42a181a121d23a545b2855f0f1a1dd45af8b670afa1c442a68b6107420dc41bc8b5b20921ee43dd88ab114a1ecc4228857036e131c218851a9d2b43a48708adb219e2d8c74a815302b22d64368819716ce06043888b5b21ef412c86c90f590ba43ce45588a89d2b433c74a8b62a1d3438456d90cf16c61ac487990e916cd43ce0f68b650a06150c25687112096217442f88ab114a22a442390d9098a2d6c0ac83790de62d64877c18121bd43a68678b6321d207b45b250e98da22d640ac8e958a8612b43588e94a1c343740ef8b5ca1bf0b7c19f50dda1ba15942f650dd86fa2d7286cc55b0dd20dcc39c50d7853e16ba867c6cf16ce1b5c5ac836914e543361c5818920993b262a58ec8a18f157c3c650c587be105285ec8a511453b263ba857c96bf1dd42a184ad02a607b42be8197033a15fc2a684ff00ea2d8438585f1081a2d7c28283b509823afe1fd8eb9908e209e45288269d4f226c4244e9f895a3a5628184c5112342048254807837e13ac39c47fd87221d3a3f8c7210dde158c3af837f0e9d1f6e42388a50f751f4e0ef87d182fa065a333c6ef0ac618042d7871f0cce1d323e4c181032d1b3636286cd0b5d1f0643387c08f6b22943da478d8a9e1d9c2be465583021bec19f462d8f7222ac3d945ed82fa4132216c1af085a14da2f5c55f0ca9082e020820a8b6715441e184d0885710ac831435b8bda17ac280434b8e421bec3a7414183fa17b40a04329852e16ba146ceb9051a3afc7578ecb01c23ad40028e95063e09643e987c7113e1ff41a5428d851a00143168e94851b038475a80051d2a07cc1948e9f05560ae415b8ea71d9239ac14787df11321f24146432981c23ad40028e9505f20ca475380051d2a1f4c2c087c51cd6227415e88068653038475a82b31d92177419487d1113a1f140708eb5000a3a54146c2f90fa50a2e165815b0f8d03860028e951d5e0a2c75388910f8a22743e88eb901c23afc12c835b05163a9c15780051d2a3abc1458ea711221f1c44f87e91d720964166868105fe1f2444c880906da1c9c76486830c523b1c2df87f0845b0c942ee822c85173ae475780051d2a09640f9828d11221f1444e87db0f1a0a2c74f80a30b650a360028e9503e63b2430f828d0fbe22643e488919d72001474a8eaf04b20bfc3e940e19d72001474a8eaf04b207cc1a88ea705fe1f4c3e2889d0fb6224475c80051d2a3abc12c82ff1d4e1f4c3e2889d03e60ae43c68e9e81bb037400a80e0902b205443e87e09d973ae400282ff1d2920463778708851f187c14747d3800a3a540f988108b03017c0f987d3045e16042c482091ce60a3a3e9c1f30fa21f4c44e889f0f8a) (ReplayFast.packedGroup 6 0x20a442e88ab115246b435886b9172e46c48b891b795d606848dad00f16be46ce1b88ba721df1bcc87751718aae2ee44a184c70aca05f40ee81ab142601dc8a285f10e121b8437986f10e720dc40ed80e322e2041408e824104ba3efc74e80470135451628283f907f60f6427383db076a1cdc5de8bbb0cae11ec8a251b18e22155c6cc91af174e2d7c3748aeb0e7217b61b885eca35f060489a51ad843e2f143888bc10a0a15242ab856b10be2294451872ca35715940be81ab01c60e3c0ed51a9830206628d3c6ef0ccf1c1c38586c90ccd46962b187fd8e421ff28c5c6b10e0d45fe75c83f2a09b05f482651678aae15aa8a6c711100e22ac450872ca26f1b3c8a6512f8e321c5c2d7512d913620a2893c7650d1a1c3287ac54f2315435e292912ca19f22ac2ad88a90e71424e2af91268fe722643f950898de641463688706a0930b2428380770bee0fe408e868907b20f6c07186570a022ef42958474a0232f0c50982c90ace2ee4253850700ee17dc1fc811d0d120f64071865708e9403e86784df09ba1f727f5c6f30e153f6e0a9815922e62efa78fc6d10e1938ce37d85630cae0e5c3aa4e31817210e26d9c8391049365625684c2899f133c88583c50c9d1fd628085e30c311e9e414889b0f4d1e361ed83f8843f087c2a787f50e36131c3b39191172e1e348bf8bc68f1b157c3c681eb1426153c3b385791b662f0c1648d95177201dc759819322e63d440ac8bbe9b2b157482f847f17762ef432f80e9083641446ca84609c5b20943d283f9023a047c1ec83db01c603045de908b177536ce2ae9153090a12445dc8bbd177601dc07483db0836030408c845f1b2b20e43d248858a8e43d23ecc89b11091e260f590928e6b07ec18b45698e16178c280434b8eae08863778706843f1fd45e089430342157438d873511561ee42728ba7226e1c6c3fa81a11782157439a88ab0f7213945d381810de6250c263834b0442140c2838bbf177212cc367855322e6059c38484cf043e101c844840b1b7e097c67d42218e361fd40d08bc10aba1cd445587b909ca2e9c379853f172e15ac42f88a5108e1e24384886910321ea42b48bc30696060445489430372131c3ec8371068608f46ca860d044236cc716819b03e20bfc1818feb02563c7a716c075012a284c164811c9b671c6c3fa81a11782157439a88ab0f7213945d38943128e038c71847d98e361fd40d084e5174e1bcc3838757178e1c245e181811286251c2ae81bf038213ac071873d0cae197c5de83890ac20cfc1a182ed047a365430683df0b5e10a423a47358a7e44ba272c55d233641245e3837122f10d2e5e086f303021cd42728bc70ac61d5c1a547358a06141c5df8bb909661b3c2a984cf0e1242242038e3289cb1fd45cb86f3030213941b88343047608f439a81bb0de62f0429f8b970fea15742b5885f114a211c3c487090be22194433888b0e3615a45e181811286251c0dc84c70fb207c46ca80950c1a088486b852f0a521404200868b1fba096c7654d958b7e1862426c5550aa62eec1da8bbe8fb30604379819b1b32365c7d08f150a02103423483e88e6b1bcc5e0853f0fea15742b5885f114a211c3c487090be20604272837110ca219c445856917861f6439a86848fb32f043fa81a10de615a429f855d0ad6217445587b9037a038c42f88a5108e1e24430889b1052219443387d9109a06040dc8d951b6607c2705d06f177936ce3fa855d0de606046ca87090be20d0c11e82291286251c2638e31177218642e18db3202209cc70583ef09d936ce30c85c5177217c42638e2d09da0fe412d8db29c631bcc3848181068608f419f82ed0c1a16bc14f8623058938b61ec84c707d60f6c30c8bbd0b8a15842808e311b6a04cc12d8cf29b2b36546cc8d97222213b23c4c6cf22ce12b45df44e58fea2f0429f855d0ad6218444d882910be2294423885d115622a43dc81a10de615a45e184c7037e139427484eb22ce1cf4384865f0be22ef41c48561068638b4280823d07be2ee430c85c507f23f6c12d900e8ad31d942b487068db7004442d87888cab0e3432a44d38db6134a8d1c5bf0b5d46861228f8ca27f12cc89f519f835e109c29b519d86123f728cdc55d06e641228ccc5af05ce1aba8cbc4ad02a613128cac181174d1fd63fa918d15d5464e40c87a8907322ac41c51918e361b44398518f8bbe19fa8c6c55f03c21e328c5c76b22a544762af81e1223946268798880a2e712cc8b9510b8966442a2d9c4b30b65461e34488879112221a8c2c4ff0e0d460e37886010e0915a629f85570d9e2efc256850322ce42042b451678d621b3c8b38bbe8feb46043fa465585be19528c0c71b22ff0e448bc517d8e360e4c8bc517b878a133a8bcc5630eae1bbc3a747f58fea2f1a89bc6f305be1b4418c8317226e1c228bbc4b30d9e154c88551738d9e44fa269c4b30aa6134a079c17d0aca07740e9819b032e03cc8b947f595d61fd41c7871b03560d8c2b2817d03b645e43799176a2f31c6c0d583630aca05f40ed80af06c2250c4a384c7174e0d1c5cb86d105ca041401681650332011c18d505b9fea09ac82d47f583561c6c1c783630fea1bcc8b5818922ef0ab41a147f597822e9c374871b03560d8416a84c70aca14fc2ad817d0bda076c0ee80e31426042c5de856d10ba22ac3fa883922f2))) (q (q (ReplayFast.packedGroup 6 0x158c3a840e181c23ad2179c20105e5410e1009042a2d706040cd41d98aca07620e9c56503a507562b281d483af15940eb474f8ac61d3a3a9c5630ea50e2e1c5916aa2f31c548bc51198dea44628d6c17b0329469e081802ca33300540864b598e0e1c348c186ed16b145ee308870883b715940ed50ff837a145c22f5011883610ca74ac4b30db245ea716c56107be1402432c6b10e1113560d884b310ca2e5c36b816909a9382e38485f107f60fcc03a83db03322ef40be8aeb16ba43fc5e348a9832e067427f80750e1217c41fd4865843e0da45e247fd8ac61bbc3fe4849832e066c0b09160908f159474a4819880a1402403c38b03120cfa3eccba70f73450c5e347a9897e387a1ebd171178906c610f8bc522e21f640d8821f07ae1ee43d4905f178a0784575875d178e06848a191af174d1ee610f87d903620f5c2b5865087af251c3b8861116b6125c386870b09f6103c20a85cd00920f5a3d4c21f0ca115ae2af854d091615ea261c55f0ee2125c2bf41b1843e2f145df87d91782140c2ab85491286251c263856b10ba22ac3dc84c31092054c0ac8b970362158c37788070f521ac425f87090c0e183488d881915d607c40d08095033205bc27981bf06e21d54339919890332f0c263817d03ba0664509840b081a0b2480d47a98fb22f042ab821f178a2efc28185490ad6217445587b90986131c4248153100e2f0c43488190f522194433888b10be229442384ad128613041d988a915d607c40d08095033205bc27e817f030206fc0de841306e2038c2f88607048246d416348a982a606d48db4807843e065c0ce816f02fa02545758a13034206f407480e31c1619420d8c84902b22e5c0a98bc31782140c5e285490aae15ac43488190f5221744558bc71146054c0da81b1100e46dc57548a3832e1f240be8ba716be2baa424cbc31782140c5e285490aae15ac43288671116217c452884710ba22ac45487b9095a131435886b9172e44ec37786550e122e9c2f885ed15d641340ee91131426195c16486888bdb1c842b185572375130e5e0821f178a2efc3ec85030a92155c2b5885f114a228c4a189470c2217b4261815302b22e5c424875b178e1c448d686b10e1213fc27884f70dc2066419e80950122021c1b881f120aa06ac07f802d05ca0542424c4c302b22e5c0a986110a0615242ab856b10d220643d48943128e3fac38591a7174e13fc27b86e1178e2d7c0cc833d15d601d404a8091010e0dc45099055036a038c08c44c38c22140c2a485570ad621a440c87a910be2294423885d115622a42568943128e131426186b107661c34384875b09fe13dc27d86e10de62f1c209840f067a2e9c5ae8075012a0244043848d06e22bac5099055177620d607180c1023117b63ec8611043e2f145df85ed02a6065c3e484ff02fa2e9c3858aeb16be20d22f6c7d90c22087c5e28bbf0a0615242ab856b10be2294423885d115622a425684c50d621ae45cb85ed0e1a20d63ad8bc68feb0e2c86f47d9977e40445dc8505043e2f142638835178617dc3ec81e103d62bac50981a1059201dc71688ab22e2131c5dc81eb142601dc5e182c903c22bac2af8807178e1bbc3ae870b0e0e388c75985c103221fd2403c711228646cc40347d9977e131c5dc821f178a404441a8bc30bee157c28288490eba2f1c3ec842f0ca120a60d091428fb32eec2a691310af6284c23c82c900ee2ef41ed865f07f21a243ec8828a2e30da45cb48498abe15f42a68650906b15243b8917103d6284c03b8b5b177603741da80c11092226c41a90771e1612145de48498a0a12b4414884907f613042f891bd8d621c325adc55f16b545c63b8855f0a0a42342bf854d093a12145dd8a13177a0ed403b80c120930f6c83b83f5104f209c4195011843e2f145dc8bc122e22f0c2a4850522ce21a440c87a910c2226c414886510ce222c42e88ab11521ee426385f70aae404435c8b972276158c37787210caa2e9c8df9049237946fe3908563209a46f657591bb834205dc0df83710eaa46d632b8684a2772f145e08bc30aae2f1c3bc8711231613fc27b86e10de61ce439b8ba706e20dcc32f8aeb177a06ac89d5011843e2f145dc8bc122e22f0c2a4850522ce217c452886910321ea4430889b1052211c42e88ab0f72131c2fb8557095a13140a98159172e404437787210caa2e9c8dd91b4a09305f40ee9049142546ee377856302a62f0c4a18947098e06d40d891b715d605dc0df83710eaa19cc33c90f906361c248dcc5c50c3146d63908563033a065c826807502de2bac1fc81a1037e0f6c1b890ff177940465e28549177214145e08bc322ce217c4528847095a13140ac8b9702a621a440c87a910c2226c414886510ce222c42e88ab10aa155c5e387790e2206d40d8851b083240448db91b515d546de0be81dd0332284c03a82c9023d40460ce8da91f6e3bcc0979010a2e345c45e391b18dde1d6c8d251719782131c10f8bb90a0a2f142a485570ad621a440c87a910c2226c414885f114a228c42e88ab11521c448b891b10d621ae45cb85ed236e155c2b2817d035607745098077228a17c41338709023a1b84071873906e2076a2f6c7110aae46bc5d38b5f0dd22bac39c85650bd946c638891ad8a921cb28b8c21f178a1c445e08bb90a0a15242ab856b10d220643d488611136) (ReplayFast.packedGroup 6 0x1e2c008487f97822f0c5e2907b17722efc281853922ce217487988391286251c1ed8e0b178e1c4492b865f01c621fa705c6ef0726444c437865701c6118a427c199109e05f408781f0909f2a2c0d88bc5177e2f042818a1303ba2bac0d08369172e2f0c121907b177214e48b38863110e2184896885d21e620e484d84ad0aae25144a18941128e482c0cc816f09f206040df8ba706e22d7c5e387210eaa195c33c867d0ce62ef487c83db08ba48f47059159083a17c41dc86e50dd6213c34487e90595489630785ae9c670f6c074887b1c6613ac912510181c604548808474a4d71744873526989fa05f420a849b03e1482e37986ef24162e9c1b98bc6a4cf13fc0cd5265907e218a931c17d03354986274845ea4bf0ecc209507b97822efc54581b1013214e4281861722ce217c83f920302a613146ca86b1076641ea719d25d178e118c43d8e3302ee2e9a92ec65f08c61184274925b8a2e06f292cc6b12479495e87988390e22197c39b84e708c5480e9018198a4ab19e433986cca4a71ed40db525189f611d2927c0c1244149361d98434a49720fc458873c9d7f0ed42a08ebf1b29492632b8736a48f013c1e952458d5a410a921c66f08d9490622e914f0e6d48fe89683f4a47b1c3438486ef0ef1480e27e84ff0826480c384478590161e1291dc6cf221148e636b83d6a46f054c26852358da60f1488452338c2e183c1e952318d9e1124884522f81d221ea1ebc3d7151548b6390874ea45720fc3df520f8aca483c38d8536a41f13cc90752258e1e1c549128bc6a32f1ac48cb52298e221cda913c5f107f1489632f8736a447060c28052218a8e1ed441981b70a2e10d290fc5150e6d487614e8362a4370f1c2085219a13643cc8aad1552335485e0d581da8feb1bcc0c487f49d733ae426052158f7a20f443d51ff86e647fc86c521381c6483a908c3df08dd483e1c781daa307460c8978730a4171b84377920aa41b1c34384875b0dc2482e19e8bc6a4071ac49015209884e1162903c3db08bd17ee2fd884f10e9481602483d0a4070ecc2604425884a14da900c7710afd47ee2a791fa830b062c0c251ff91661f040e151fd8ee215e28fdc7670af147e607e8470a103420426051f78a7e459c0d091f590ba426c0de462d8c5a06f23f6c7ed059547ce1da8d95086647c641b884aa3df038c23051ed8cbe45f45e351eb9b2a41fc8f4c85f22cd45fe2a083b522fe36523c7c45d0d0a1e3c445482787e6209c21951e7830600b28f2c7110e71478e2998474a3c306848f080b910d5478643d80e30269477e37091dd8be21c228edc5cd07a504de0d0886b037a02e40718136a3b3195c8ebc42308d9475620d845ea3a7145c22f50418b6e41028e8d167210213128e7c18302a1473685b831aa3971b6c2c751bb86e246ea8e4c5c307a5471e118834281bf02a406f51c584620a123f6c8710fd9470e38a874ca383106c22e51bb846246d616f833a89cb13948cd8715178d43fe02983d296cf2d9c06250c3844e0a1a84bc6e10e1141ee30b841309f61c2221fc43f0a6d41ce8da9112a0ab197c22e4f6f8b860f3a5b3c7810f3522ae3798708914b011402484d0913f062c44ec0670a01226e1e591089133226444d8f6f04b23e8a44dc25d04ce3daa44ccf951ece09847c6488d8dae45c2444c54b0af121fe4a189470e761cdc1b886e910de06245d3487d8d621cb20c2c18500592106219845d107220c23a0c7411081199e3ad866690f7156487f44cf8966133a437c56520a91ede25687b690d7155c83d48678a723a7a42dc56116cd082e2de820a90b3095c84b485783ee430a428c1e120e507062ae81c0845707d4115456f8aae15ba16cc1f905b10b760fc82dc85af07e416b422f83ea08ba148c1f705210ef61d483bc841307cc104420f83e6083a22fc55908bd131625684c4898312b4260456d8aae15b239cc55b0e7107162ae81c4837b15740de41c38aba070a39dc55b0e751cde2ad87368e7f156c39f44658ab21192231c55908c511762ac845c88c31564230420d83e60832103c1f3040d1eae43387aa9057219c415478191321e023d6c8990f591e4e44c87928fff22643ff484f913e21423e3c89f0f8d20de44488368d4f226c353482d913620b23ebc89b0fad20be452882e828b22940a24833914a20ca40bc8ab109d1e2e40b878a90ab205c43f4853902e21ea411c8171045108642d84208f47216c3d1479590b61e52400c87d10011ebe43e87ae85a7227416947a1913a1e82353c88d0d4d163e437858e90a321ac2c7451b90b2146a427c8550a3520be42b851a89db2144276482d909e13b23d5c85309d9108641684208f1720bc21041458f560512008c78b00211e163c280108f031e0400851478aae451a8dbc177037f15740df510b8aa2442a8d9c17d03a91cf62ad873c9d2b154c74a51318abe44c23b7c55f0edd0f0601f83c0851f07dc14750618ac6418283ac56120e9089e0fd8226844b07ec11243cf875a0f3a1eac3ad07a91abe25b86ae82a312e40a8422383f6088a120c1fd048115f62af857c8af7157c2bd45798abe15e226bc4b309ad134625984d087a30eb41e84eb5814e40fa1e9c3ad07a511be2b0846e8aff157c2bf43e9875e0fa2238c56108e111b62b0846c88e7158423944758ac211d23aac5630ea91d362b1874c8ea3)) (q (ReplayFast.packedGroup 6 0x2f045e2853d09aa2ee42838a8b22ce217484d90f3106a25040cb5079a0f2459a26ac4d5178a185409b8099151625040ce4b5981d23c5a30ac1370c2a251c4a18635128b1b3c5ac494182d245c241ac16f09fe05f441a8aeb178e06840df83710cda223639087548c2b2f145e0853d0c2a2ee4283916710ba43cc41c84d50c6a04dc2598943128e184c4a08bc7151620d44468709241a13dc378920b06e22bac0d581db01c6042c5de83db08be251420d8bbb0aa2442429b83cb210920d60c0817d106a2e9a30ac4d5013218d430a8137151649a48389170a1870f7c2364635826e49bc91781670aa61b3c88490c30c6a1d062e483d28c6b2f0409b926f151614fc8618bb9228e21848968507245e154c36791090766087c0b381610966250c4a383cb0c6a2bac93891110e8149c638386ed0de2414a31acbc1026e2a2c29f90c31772451c42e909b245e1b3c31a821e8e8315940be819b00ea02141fa802d07b206a42138740a22304dc9378167245e134c2a986cf22120f2c1138bc1151614fc8618bb9228e2184896885d2136141c1d9821f0966064c0c6863515d6159414385f10e0244441f950c3826e48bc9378a8b043e059c2698e950c2e0264861526f826e45cc917c137178a4964917526d8a2a10e2917c1370ca22a2c9178bc4a4b305a491ed171151548be446910ea42702140bf8198a41f106c40b51ed8dda1aba8bac04f07a122a627f81968bdb184c38541378bda2f0409b88a922ea2f128e8c5390a060ed48f5517582a62efc29c850322ea1ac48e851758eca2a2c0d891458c261c32454c153177e14e428188a923a141ee2e483d491532efc3588a8b0362184c825870910be13fc83f88a896b31d945ac48a9977e14e40a98503098a1ac44a189470d722a2c5cb81b102be05943098709241a482c1b88aeb0356199e0ed83ed81fe04140164137977e41ec5dc813717760ed45e085390a06459c42f907f09821ac4430912d07da22a209bc1370c7a17b209bc3ed0bda41ec5dc8bc1177e14e42818bc5026e2eec1da916710ba217c879907f0cce130209bc3ed0bda41ec5e08bbf0a0614e48b3885d178a2ee43e48137174e284c89d85030a72459c42e883921362d7c0bb8bc70eb63edc23d8bbd109b0f6c91746679286251c35c8b970f92065c5d3866702fa2f1c41acb5d15d50fb62f6907b17722f045df85390a06412c42f886120fe44b44268a13106a0fb24a2c17d083214cc909845e906b20d44a283b522e93f6e0cc84ff0e1525163b283fb128a01dc30984c6906b1d942f88f1f172e46f441a84c4928b3c7c5cb8d95106b3f6c54543ed978a2f0483d8bb90bda21345098bbf209621a48c98861225a217c83f885d21e614e42818943128e13541218613151607c40be819900ea02140478941178e0fb48f6838f177620d443749418eb61bbc38543ed8aca412c430912d10ba43cc34085570e22451438883b9077605f4825886923262174879885f0a72140c2568557128a250c4a0894707da0e3c43780e3023202ec90786b10e121b8437991590e6e2e9c0bc81730baa432616990c8a41f41fc0da84c48ccf1bbc33351ed89820fd435883d909ce0f6c3848bbd0dde11ec211846d178e195c914484d977e412c42e909b03ba2a2c57581b123da21345e2485b8cde216a8f6c09306d22e5c2818943128e0664905866703022f1c5af8ba69c1709ec18d44d589aa2a2a451d0e122cd1956049819c8bdb19542f68bc120f62ee45df85390a06250c4a3914710ba217c84d907f1146054c6ca84c5076a1ac45dd8a8b036218d4575817d033602140228e0b0216074c0d481490059478632b865f178e46fe3ab871523171bbc3a648a3977e14e48a3885d2136228c89dc7d115d5228e3e48ba709ca0684545484d83620684049887e8cab2f045df853920f62ee48a3885f20fe217487985ed0a061954575817d032e054c262904d227519565e0907b17722f0c2f68bc5177e14e48a3885d10be41fc2818861225a21341da8bbb026e284c43188872136155c9058a8b06d22e5c4518153098a49648c585f10ef219548df8ba691470684281920b0f92065c4518ba702de2f1c8db91f70e420dc407487550cfa2ef209bc13715162bac0d8817d109f024c0cd484d9b2a13040a986b1115104de84d8bbf0a062a2c0d88093033606740b78153109a04dc23e8bbc909b024c41c909b07b647822f6cbbf20f62ee45e085030a72459c42f907f109e054c6ca83b5177613143588193151606c4431888710ba20e484d85ed109a18d457581dd23da108c08581ab241d47b65098bb91786129c5de828d07b647b41f88463022a1a2231ac943128e06842728ba70de61c6c38486350c8618242d7907385da1aba2f6cbbf178214e45e1850322ce217c83f884f02a613145458863110e2174879909b178a496435c85f1172e44ec32a86ef174e17b48398aeaa2270304781484f951606c491e809303e202140478191109e250c4a391131c172f0483d8bb917862efc281853922ce217441c8943128e2ef41ed91ed08c6038c705523d909e2a2c5e08bbf247a043c0f8817d033148f6281853922ce217484d8a1303ba2bac0d0887ea32b13f40cc487f833213948ca484f951606c44a18947109e0644049808f010a07c443f8bbd2227042c705c38f10dd1e2e37491e48023) (q (ReplayFast.packedGroup 6 0x1dba954c1592551228e08988a303794b8604c84a6a5bf095c7de52dd804a05b296dd10902d94b66025816ca5af152c2be52d588c24b4e2849166820f14ec8b34101820e040401652d1809e4b32967c1151e354b3605280da89af014426b52cb80a20154268514da29a459a964d0b120894b1e93d885ea58b181433586a0a58714f48b3455d8f7e20fc3de855d01d20f6c416850f08bd494e3dd80c10a8e494a960c51508b94afe291852506c53a561b98e9503614af611a85eea57711cc23884fd0a66076a95cc0c11df54916025804f09a1420e1b1924506b9075e11982be830f07540ec81d7030e420a940d1570ea5457607a80f700591d4602692808e9f1d3c8ae8750a56f408c08b8f0aa53317f442987ce83c7078c94c52b582ee06841b98ef59dea06fa8f4c83323d14ace0d581d6a56313f420952af9dea46da947d2af05f64a3a957cf39060e3da2956c6e9067907560d3818303a94aae35c8866a39f069c8e7432f85fa0cba954c5030a8603048b3886b10be145c93d48798f2a21e2953c46b09494a9602180daa547106c23052a185260d7294fc1ad05e54a7635682f2a3cf061c8f3505588360f6c82a529b86d2333294cc38501f2076294bc3691691456e2ac915aa52b125c2bf52938b46193a948c3870ea51ee62a083b50f714a3e17c8f34a51b1c7c3aa528b80a2173c113528980a6439a200c4010a014a1e2f185e10a014a1633f82c2a5074a0c23744c58a721312941c2bd08d949ee4198438a4f349e493d50cfa19e459a93cc2fd24f14a062e582a7044d49ee93d8f9ea4ff0ed46ca527d81461fba93dc2f91ee149e61848f68a4ef0dec834527585260aa2939c29306c942fe1f88fae9dab42fc3f44e699daa39a408b8f10a4df02648b55269a2862f82786c6f31e19433e867885ca4c30304435525b821641ba92cd26508c548f6308840ea4730bb416f86dea3e714148f947db837e1f6c2625231815e00b2917c5bf0e19489e0858474a41b0da45cf520b86f2482a1abc62906ad482e37982df0e120cec18c831700a2171413b8222a3c3121433786a0a37748ac23151998a4215e28b8d04b229b486442e513b8092439a830c29d00591d863b0837f0cda418289ac077023944463b98676a1271dcc5e34f0d8ee62d8a77ad0e120953a561af873c9c6704dc705c775178f0dec1cf4bc58ed219da110c74f0ea60884385871f0e3a2f0e2ef85c10b5d1fe63fc87f70f822f064579154977f08c413f4bbd846609f25ddc5c71773188c2d742218ebe08825d3c67d17b12e5e074925b08c12bae30b870a951703a408c4a1381d206f233bc381073d19c612d901687af19dc33885ae860b0ed40ac87b6836306848cd4137860a04dc86381b1178a49641eb4943834206fa1ebc137060a431c4a183d6928f0fa42804943826e06c441ac54b0dae44320d8c137060a06c42be854d212615fc41a849d0ca120d609b83050afa15345dd8a8b2296284a0d8c305026e431c0d88137106a1dc45e148358d0219423ecc0e9240d1ee626091f1087513962a0907723e213020d8c305026e431c1828bc509ca1ee4575817d0fb248f44a1894702be0594545802d036202140cd47d982fa0c140d480ff03a51ee65e28137151606c40d08369172e1ee43ae8bc68f7304dc182854d0af611e45de9131142603a42b58bb907b612445e191430cbe2e9c23191bb10861f0c0e044e5978a2efc182913b060a04dc2b58bb90a9a15ec23c8bbd07b6156428284ad060a04dc3e4875d174e2f1c26ac17716ba1ba441688ae860b20d409b81eb14262a2c3ec8bbb018203743dc84d509ca134c5cb854f1e021b3c8848f0d216e0c1477a4835826e07ac5098a8b0fb22eec060854701ba13943dc888909aa134c5cb854f03c22bac0d08e9508fe2ef4074841b106a054c0db87b31283426c41c887fa4c206f241ac4d11dba0f1c11383071de91f6627281370f72222426a854f246118d61f381092115139609b84d50a9e2a2c0f08aeb03d6284c5df84e521ea1dac5dc8b5b0af22eec06e848501820ed45de8f0701d20f4476d8013233113963ec8153026e2a2c5df854303c22bac0d081eb14262f0c3dc8835177603040db87b32136037426a821f09ca2e9c3798feb0e0e185c31a4835826e13542a785791516150c4a1894720be11e45dc8bbd0a0a20d442284c50d6249c23ecc7b917862efc09b8a8b03d6284c3ec8bbb01ba030476e8137151613545df8159172e20f62a791908fb304dc26a854f0af22a2c0f08aeb034207ac509905f08f22ee45de850501d21f6241ac4d5026e078457581eb1426426c41c90f31c651f661ed91e108c620f4421912d0f86139443f8ba700ea489c7f547b9826e1d9c26ac7b9247213523dcc13709aa152c5e28a8b1282443231acbbb177e2ee41da8f070c2b17341e744d595162f140d884d50c2a2f1c09b8a8b0362078457581a1178a450c5d38369172e46ec26a86b10a92453230ac1371516250c4a3875d0dde1c2c304860f22361d341b48b970ce643e226ac4d5031a2f1409b8a8b03c22bac0d08369172e18545e39143226a2e9a30ac75d044113565e28a8b036213540cc8369172e382c09b8a8b03c22bac0d0870d0e121d7437987d889ab04dc54581e115d6068427f81810e0e2e9c3ae87b8826f18d409b8943128e251430a8635026e) (ReplayFast.packedGroup 6 0xfac24f40038b02000c05c927499d71824447c23504fd21662b1855f0e5e1de22c2c5290a4e49ca2c0c5290a4e160418792728b03084453c85810b091f3e388900e8b0b157c5c1851d221a2e04281853f0aca2b7c2b18b8906320b7c8a68b728b0314a4293830d24e5017602e9338863f0c7c16c405f864a42ca001d3331c320bd468e80030b0200cc10387c50f8e432c85887e90b0a1f3c697933b00be34aa3e7ce1926663474001858105ea00cc10387c5219642c43e387e9054a16160f982a90f9e223c675933b19f6161408a8d5710b2351a2c2c623267615842b1855f059e1a0433f85d30b0a21646ee844f1b1604c42524cfb99fe0b3c3408cfb024604946ce4cff821e43b467dc5650ac2029408680590c46158c2af867f0ba608bc6ee844f254d33ae6f1805d045e1624822488f8ac2159444780a500d6043408782ca911f33ac4478d5899d715842b186230bd219fc3408691059e04546aa47cf9bfe4cec6fd88591b9e0aec6a58115059516060018d1d2666386417a8293055233ac6ff8d030f9e33846ac85811bc6010c67d8e570b6e082468287c499f7019413c809b081a3942670c5610aca3382675c5610aca4cec6758dfb19fe33ec6708d5699f74cec2c08de119f61f9c682d0b1111d33ae2db82090f8a1f1c85887e91a0a33ac687888f19b9343e2af82cd0d020a342278125254d34162db82090f8e1fa42b0856519f6343c6828ce1814a3382687c5610abe113c348812f094934166fb8d550b02377267dc6230ac2158c2f490ed0cfd017e02f82af1a2d017e2eb822f00be0ad468547cf825a368a2c2cde1267a355a001c2930005160e6ae82b11c89000e17a93331a3a343c69980030f8a1f3485887950b06161402087cf19f635a42278d049ad321dc6fb4d278c3e0a42682c5610abe127c6938681021e0b3a67dc0750ac213d42af83eb0822104c227869b094a043c098812500fa016c69f47cf9a6633ec1f588530f9d33ee6b48d05089e035467d4d69859e043c67d8d278ac2157c22784a099f715842b28df719f6187c14782911aaa027498d4d058ac2157c2b28681093e37dc67d861f051e0a446aa809d19c3048498d47cf90ee33ac6fd840d1bed160e00182f5009e11542e483d307d61f3c429858280070bd410380030411160e2e4804f08aa0f4c682861f0f8a42c42c147cf85ea0fac4298d050c3e00cc3e78e73040d214e2db86830baa4a6410447cf87d60bd401982070f9a1f3c3ca885319c216dc2fec6830baa17f2670cce11a0b37ec2038df699c30fac0278291013a001c03e85b1821e036a2c2c8771be5160e027845507a64114675840b1bf5000e2dd85b70b7a16142c185b105ea00bc0008003006600f469382910fbe1fcc6708d751c8e0c4416e8e2899c311541e98ce10162396c97a8d0499c333842058d7a9a6707cc3f587e7214e42c410582070412000401e85b10b0616ec15282911a4f37cc6b48e0308aa13349444d0f9a3a4ccc17a8d0f0d020b343f590a719b3081c66c82089a1f0bd468782090f9a1f1c41087e90ac2157c165810f1a4e129c252844907d610bc69280410779343e2db85bb1a5634cc3818d3699b316ec69985b71a5616f46928033007a336499f8d0e9a3b388499982f51a3a383c9a08deb1c261f1486590b12686387415c82bd1ba216046a653438c3e0a3c1488d4d000e0adc99c8dd0a6830a9468e400f85ba003c4384e218a52149c1b890689c2707cc27a84f709f2082c103880f1c2600f47108455016235b299fc4cd26114cf602f822ea5934b243e2533b8bbe15842b186230d1a19fa99cc5dd045d4cde30f8e36a6674c9499953358c7216ba999ce191a26157c2b28d8703e204c46df533180be4ca62eb822e9c330a4c294852726423862991c1a10a7e06da70cce1926524c8c9988d0f05ea07a46938d2126661a7469b53338ac2157c25284a7085e11241f5840d1a4a34ac01f85b5077a207c400c801069d4cc62af856503e204cc693532b8a52149c995532f861e0d92996c70b0e0e180487c52f78dae4bda995c2df06c94ca670c9323025a157c2b2932503e14c9e85887eea64b14a42939276a64714a429384f903324c861868364a63701840864e37a6360b2a70cc2a71a21370e01c82068ff3370c71b8e0d04ba36da199c17706e61fe41994dc39b8638641308db09b8709641338dc2a63f09741318eaca63b01c4035846ea6373b54148531981420a427a9d3191ea60c1c7e8531985f60be47a353178ed2414298ac1eb22614c4e0f68196a62307a41ce530f8d560bca966c04302424b3219ac14d066a0bca986c6230c9548ee2a9923aa6170f6432b8474a613102c2e1804907a94bde0b4910f25ee44523dcc5050f714c1e0a480ad00594c1628392c2a607141c2b753018cbe4bfc39b84dd09ce459c932845ca5ff22c4459883f220e117426d9166a5fb197c82a86e924954bee28390cea5f3183c38452f78de60604384819925eb01242e1840b07a54bce31485cb0546193a978c12d02661162977d2ef1fbe3f0c1298e96a5df4bbc123825f1d414bbe75d82491ff54bb64438862a5bf154c2aa90e69d37006401380d89d1f3a6c12e825104d23a3a74dd2df04c6092c74d52dfa5be3a42975c01701b54ba60fe82410046413a973d19310d14b96060811ea5c711e42bc476f83da))))) (q (q (q (ReplayFast.packedGroup 6 0x439a8e3c0610086026a8bfc4ad0a8220ba476c8fd11fe00b2475c8ed11d600b275cceb907e50ede1db8432909f06044275165872e1bec0c091c6a0eb040c83a4917922e246c0165161926624d40165155871e4aca8a0c0fd09064842876c47f0af543a6243857aa177150493f4ebf8b4207f40ff85a70cfe0b02429c25d10a53a7e29f914c9d1f05dc8ff4e738a0a3afa6bac50522fd1a9e0fe8d748963098498f414589620512257c4af0d4d10861d584209b97158c6e5420b8a9a4b8a0f9c1f30415397e281853923d538fe0be8e3e9cb70c4c9454e5785ce4462725c65f25821cea723d1471c83218c443868a846f0b7c10c8217046d38fe0ef91409c530f6c22e4e258df64592420c41b0a8a2102688c43b1a22412a70ec1ab0aca1c6c2aa85369c331ba439c4e078356074a423c1dd02fa066c42391609be7106c9034dcb896a0ebc37785009adb0e1c8bc4d5d8ee60e926aac54b221135361d883af090e03f42374953929a256432f89529a8f1dd42a6857c9a17123c6854d3b831e140269bce8f25dd34ce1d683af0825348627581be8fb7150c3ed4d1d8ac612d41d78cef8df633ba689c53b08364b1c8254d11906e218a685c3ad075e02542084d09875a0ebc91e4cff896a0ebc3798cef830214023edc15903421f6a670c211050d33764ce83b5134908de19d823704721dfc842836099b3152c2684bd781822bba50cc23107120d0a50bc293043a0aa23b6c6092449160e00185830a52149c27b84f906c20c3c18681991b621c222c1cdf70b060e7400185650eda298450b8bd71a66131c17a85290a4e0d8c67f8a1919ba344c690880119b13376089811119de06d40c98d6c943335346858117036a33740c98d3a8edb37dc2c1839f073a285c0018d33098e14a42938563143206843b6853f0ada217484d883919c203a40de81771a3a2edc92e8363176633fc34e8d5499c328643b6853f0b06000c2b6885d213615842b18bdb0362345c5d6476d99c228640d08df70b060e7c50b810f000634cc263855f0eda34745d8476d8abe158c5f2856106e6450c7208be30eda129a670c0031a662efc2634a19800634cc2638a19151a2efe04c8617050d286600185830abe2a542b18a9b2606217484d90f322aa345c5444583942e2f5c0018d33098e37dc2c1839b1a22364c6ce81131c5234fc34f82b704fd160e5eb8df70006149c2b1855f0aca14742c18afb15ea298429f8bbf15e6140c70e8af90e621ac450c8e9e977f2f5c0b48d83143306d469b45839432285c5eb80031a660bd42b0856315362a4407483711b9634dc2c18d5d1b86381c15e87c51cbe42c43309318943337dc1d28a1717ae389469b8117036a34240c98d82942f000c69984c71bee157c50b8a1b03d237ca50bc0031a66131c6fb84f70ac613e42b28a17033609f483881e9143228844fc823114222d7c98b8a1e942f000c69984c70ac2158c2b280750132024c50a8a21142e27e41ed850713d614fc0d0916710ba218484d912d23360fe450885f1177d2f5e0018d33098e37dc2b1855f09f2159470c83711c7e395c6f98197033605a46708bd71442392c50d4bd786e215842b1856517ae351c5ed8af117b2391c5484d4797ae158c2b28d4715f62be457985031c392f5e2b0855f0aca2bd46a38bd69caf38646fb8003073607a406e844f1ca9392e4f589f9143e391e29f81a10f9d39162b690e1038138fe0018d33098e37dc70c8e3f073639147148d9c9c7f000c6fb8d3305ea0e946e58e3f03d207cc06e84551c96082c400c8010f9539163b6863d074a07a406e4e298ac2157c27c8df325c2066a70ec371067a1ba41c08ae89c3337dc1ce81e90006387402585290a4e386270ecdf7073e0e740018d33098e0c6c70e812d1c431c0c1434e1d800614a429384f90332010c70cc0d901520d8a68ec2311a39384e3b9839e9c1f171c18d4d339a6633946fb87f91a5e0e0468b4e0d8e060c6a701c04f0b9242ea6ffc66b0cd216ba6fdc075023d37de00181369be713e44274deb840207fc1b243338dd20cca6f1c5032299378609681f09bbb09742634dd78f261f7a6e8c0470331373e2b1855f0c261de26d8c5c51b6136de18987089b6309ec02382229b5b1c240cc8d2f84f234ba6d1c1b5097e2a4a6c7c5290a4e41a26c5c2bf0bd219fa6bdc295005935a62f482408007149c294927700053586189870699eb106c388930099cb33d46728db104be33ba672c26504b2339267ace0d1b6e096c67a4d4b881a026a001c5290a4e13dc14983651a960c3c38485270a520a4c1b28d4b061a4cac001824305ea35ec6b48d8f1ac20b6c6884d698abe13e42b281f10332049c6b44d7b9a96149c294829306ca0c342af84f90aca35ec0f8812d033135ee293852905260d946a5830d09f2065a6bac59f047e00b26b4d33b1aae0b0c6acc5e50481355e03280610585352e293852905260d9417382012656000c12184f70ac6157c27c87f91a6616fc2f292e90482008c03285af033218cc18887790e0d351e0748d3e9a6734cc7068db1048e3742699cd331b5a09646eb4d33849a09146db4d2f8bca34ae03282409a3b13dc27c83429a2f14a429390e89a1f011404d4cff815e33fa1afc35f0e7d000e99280029a0b0c3c3844d038b7e1c2267fc5610aca0ab413e8127263533ee34182cc8b03) (ReplayFast.packedGroup 6 0x3d1e7ad83091e8d51a62a986cf2245519e24e920081e703cc0d38846a8cb14fc8b34f198cbe3c62a31c1810de651728c5c7150eae19f48c5532b82de13f4995546182125082a2fc977242306043799210a8bb41bca0382bb057a0d0a901c191031a480a9ffc1c30382137c9ff540d9072426ca0652d58f7e4b5441f84db08c54ef62b6856f0a124ef2a0bc53d0ad94d568e9885d26a9226e369889aa1d3079487444c58a0613128e3c1ad282d130628184c0a0e71bdc83950bb8a0a42ea090c121238d08de0fd8236801f07e400744d58ab61352182c5050609516e3038704a5a7141c07492d2a8b30c3ca2bc6ab0dbd515616494478bee04741fc80e324930f64273924908e91f760bb87dca6ab03a4a23856f0a1a142426d81c124564d529dec4df2779514e286856ca77b03a49de8460a8a31bbca1e544f8dde513633e943c972f03a4a23856d06e221743aa909b1072195c5cb544ba43250d2969c3db25a551263058708a88f15b48e9885ca88b0e2450c83430476026aa21c3e1081d51060748507228e0f6c42e92d3107221eaa1fc657287b0e44446543b8b9e1b7aa1cd35d055150de1f29074a86b21742b650e1a1c215b2a19c76d050d50c611a8284a85f181c385542d8b8e1b7aa15c2eb067d50a639187250eda42143788708a84f0c0c3964ed79dae045c7915425897212dc1794e4b8e7a139c72551c58c264712a11c29d016d50862119344a83f09f45b5541d8ed246423eec6e90fb9506e37093a78c1a1c222c7c6b30d6e163a8e9c839213603a40e181c109d2474a1a2c6fb072e0d149d352b181324ac40cc5419884e02daa0bc2eb2511227e44f809aa637080498d541581fa11f440fc42308e11ebe3d7881e898314e42604dfb9bf6066291ec2332479504e03a8198a0b3158482c43cd879a1342a08c0e924b9503e227844508d94cfe081933ea81b03a45cbcb9709d2118aa05d0a31025502603b83f8a80f108c23b90c2a80b0e443a7540386f642ba969c7bf213620fc42e92d308bd500629d916710ba426c41c93fca1bb16bc84290dca7ff14348b353fd883621fe074887ea5ab1efc84d883f10ba4b5242dc3df10b54fee0a99078a47f48fc8a350798a7e41e49914b6989e605fc5b453f987ca1402925c65f249647029fbc5f10d0948763bf921ca7eb46dc5b953f38cbe2ad29f8c1b5086d4fbe2e490e6a7db3dcc1228f7ea7d7052c9f4c05102d9476e26891db22194f9e1ed930327cb217441c91c0a7c70e24836528b82be4a2a9f0c2130efd4f7e14982be80af059c02b4345840207f41a253dda5da1a229d4c2df27514f6e0ab91caa7b31b2c83953d784360aa29eac24f00b94f4e10081ff06b9216e07e885aa7a301d40a9819ca79f06d477950a5a14a458a9e6cabf27970da460453c986d230029e3c3db07e94f1616293c380d609029e0c5c90b8e44229dfc36917f54ef642187c30379493620d924ca77705dc0e250a589fa47fa036c06d21494ee6030802c8f6f03041da87b6a51706b494553b7a0f611629dac08f02ca06729d9c4930bd5487690e802ca13b42740e053b180fe4a6409d539f8e424e7a9d7c5b7041d12462a684910af54eb61c892a0a75716f410743f387b60fca9d4c38925414df692280da878f10cc9be872c80af0f1c45292452596015a9d3d0fb27014e9603a8194a74711e42bd53a1893217aa687c19b032e0d0c11d8d0ea47f48fc430539f8cda4e029cec67d27014e6e7cd8e8d04b63dca92fc3d924bd4e6614992be9e4b11fc63c4efd9dfa3acc0888f24a5c703a420d92e2a72f12dc37b8500a72b22940cc53938df60e34446539187be120c8ff538f813206629c6c8b1107e1f629c5c15306354e2623f85789c6338c415452e3a5c6070a3ecc41b0fb14e1e1ef847f082128761d78a1ca15f1c6c1b1906b215d4e1679785771e314e0e1ed9240a7031bec1cb8754a6830f7c9a0537f846209f284ed09d02354df61d986b11aa94dee24385eaa6f3038c15f5377883645fa832c48320c9138620d8839102e13848e05375860e3f829b9c35b04814d662c893588b4307f42d0537188ea1a5c237536f8a2a10d29b6c181068549ae02a926a8a3720b428d43cf8b920f3a9b5c05104494da610b831aa6cf084418d53658dfa1bdc8275363821201ca949c595252510ee0fd81ff055110de21b850908754d8607b823305854d7e10882a88ec70bec814437f8ec60dfa8e4c40723912e365c682c914a94d762e58224a6b718a432553598b36192a967ce8d259e3e6a9abc23305014d56074845ea6a708ec1a1535187be11d23a9c6fb0ea54d3e11882bea69b16542d1864aa6971ac4433534985320d8a9a3c5cf04492f063de8bc0a68b0f9c23a534385260b029a0d07508e64cfe084802ca67718cc2d7437f86fe0e82999c38107394cae0de80e308e94c961da9038a1030ed48409166a63f11c423a83df09514a36986928d0c954c6e0fd8314a633086418d52ef914a0652862c47f21894ba620d80e9037a4b8e915845ea4db142c93652e1a02615dc80b5285871246d25edcafb17b603a451045a18b4207fc2d39284a583084413e52a7875e12d42805299819a034c01651ad82c246b2945c2e5251305ec0a8527f89e6065a939c6a7048148f60bf8072a44b1a643a88286a42308040fe8340a3ff105420891eb8b86)) (q (ReplayFast.packedGroup 6 0xdc439f865720da2eca9a8cbb329164b0e14992bf249f1b5c8b744d9a1922aac29f8983070e31b42ad84df09b2137428385031882317c9278c6b0e2220bc2b6841910ba38fc84d90f31632284c39b8c570cae4d42927caab22ee48ec8b98c4d0766054c92750c990be2aac4c3c53f0ad9260e55581a11c7e2c621fac35d2a020d8a0e0cc39038228ec071838718da2aac71f837b16320fd48788c6b219202e405e80c101762ecc626829305520d7495f936b0c8e18e44c18c5f221245bc86d49838e222aac0d0853f0ab626144c38989130612b42818369209647dc5fa885d10be13ac0b8817505ce43cc40b90bd0db616bc39b872d0ba618742c750c9955618b40a990c9258647dc434816f2326066403a8118a1e30dec8785501835a4c3a1fac37b07ea43c463543f59c7e2c640e08a3b01c62aac1fa81530c5a02e45d9829326be522a1facaab21924b0c8fb83f510c205bc896819900ea02648138c40a1932aac29f84df23e90fd61c38c6d0e22090c555898713064b0c8fb885d10c221a40b784e909d605c40ba90f3225a464c0cc873700ea02642ea8c4107ea046401d85b501764322a7fcaab01822ecc3248c4c8383038ca7f8aab0a7e15b455581a110ba426c0e08371262153fe07c8b18a9fb4a1c30c54f1852653a21c3c38729e253a21c3c387187153ee9fe87b2870f0e1c63294f583da0dfa1c3cb190dde30e41c38aab0a7e4c44390888d29ea28ea92ac387044146fe92a91bea9f30ed480d54f781f24552a7acb970cfa315aa79d407057a41baa78c293176553be0bd8196a6d7173c9b5835d257e0c3c35590db28f153b62e7936aa9d708040fe833aa9d306ac390839306c552962ee861f2949539e2df864aa9cb0e6408587550a6214d423a84fd03b5538e3798feb0e0e1704a2b54e1a84a410c3568536a9bf05ec0af8196a9bb0aa409b54db87da0ac40ea54d99b9626e2739c8a924ce054c03a8e72a8d31da4a3454d78ed20e92892c7672249535605380daa99f08040ff83669a1f060468753a382fa074a0e2c55d03894dd677181111cf533be2b18cee913b05fc44e508d8806019c1f44b6983fa07fc161489f82f62da2261d16b0302065c02286f30abe519c3b8908d0bda130c28f889e835306a40e94f479e8e0c2c9ba4fd186123f4294ac2fd1fad47b60438091209b00b43bf9348a05b07748264a558b5e421436482e723d9291e0be81e11c0d28de41c90f3238228a6273873694071bcc19f49f183020cfa46dc54d2745236652388db11b227c45148a0306f20b7c8da835d275208f414f90f92415280e5018a3694a71554a0e49f193e229545294fe78f9245ac022816c9ebf1bcc1bc8181067e2d947f585c12471295650194cf146d294681682ff06023f9c9b58f5e9407291c71f8a0313e24a54528853f0fe2512c52a54d38b221794a68c6df0e114a5652381ed252a28a44f890c714a70da452954b78dda410a94aca470eea2d8446c88db148e52dc52987f114aa27c43ba81e7140606848a18677146d1dde3bb9294a96f1dd42a786d1296e52faa67cbc5148d53361c081df0739521ea4381d884431d7c11054c78356531a82ec1ab0e421bbc82e54cb84221db413f51a58dde1d748d254c9884a16baa63c38f20d5437e37990dea98b51f442e54c38a0e5306345888b220e15baa5fc7310e1a1c1c2f0912ea97b05fc043819aa97713cc0cc523f8a0e0f6c91f54b9914a476aa5bc6d5245d52d606880d7005952cea598f3b06063d02a59c30106163e9aa58c59b0c3152be2f294ad828209040378500a9570dec95054a9803a005404d54a79f363c6c0898ef28f47028c14780f10f461f8a106c2470419529611780070521528e96892cd0821528629a81da838705dc0e1549f83d615f2a4eca1d005a021c208524186e64bf20d3c1a703a5138e20d85490cbe1c442ad83db20aa490441d84e3106620bc0d98438a93707b42be53fd9072426c0d093fca1d3121c8744fd98492096c7fb4f4da9363d3417d8fd8a9370c1c17c8f56a9330c448214429885211d2057c015015d525e1bd839ca92b2174a49c65f28f947d60d091f50ad902be05794388c5b41e426f862ca9230684957548f83f607f413e462d834218b4991548d8a7e4c8c3da885f0ad94b1e2a292c6a9172aac1b48bf49c8b068472252c788364b1c2b652e7a8de4b9c08d54898fde430485954878336065c0308045260d521602394838b8a0892a40c4b9096605b281dd0230d0640ea977c16725dd078e0be81e2a6d70c4c9b5502789be13a41fc4fe183561c8482e423786f208da02fc24d00bd3f5e7f08fd705fe409a7f0c2f705f23f82a3fc6f3143151f641c90f327fd40ce811903304b23fb2a3dc6290c4a0d8aa3cc4d10dbd51de01b81b5018551d604f80c4a8e73f247ef82511f7d251e1ad8946a8e31c542a787590e6121fe41c909b10fd51be29d856ca8db22044458839220e15b42b7850909b61172a35c4b3096e1b7a862c61701324312a29c6fb0ea94ffe231846109ce487a874c0fb21d20794290852508de13f40e953bd8cde505284cd0990e7222bc459882d0f82144c0e250998a32144484c81c48e7f503442e9453277911960e181c109d213ac28b851908ca453c39f527ba3a64b547adc85d27fd1eee20d80e90a8e03040d081bd24f61eea3a6c7210e99) (q (ReplayFast.packedGroup 6 0x412c42e909b107210a45da826f17b204dc2628beb28221d4c5f347778dee0bb419f47538ee63d7a262c429176a0f143ae8be303c6287c825885d04de2f648e9873f0cae04dc1b8875f0ea509be2148bb5026e0de41e2875d17c6078c50f904b10ba426c54c92fd10c21f5c42f907f09761ddc5d18159098a0c0c18486b11ebe1bcc3b9947f0e120d0c5f384c70be208a4164826e8eef0de48da82df06ba45a415782ad08ea14c4864442997662a621e2c1e3143e1d745f1925515f248245e9946f10ba0f145ec93fd15310f163ae8be324aa2be49048bd328de21745ef914b179612cc1e28beb24322ed40c094fa878b495457c83c503422a621e2c1e3143e495457c875d17c648245e9946f10ba426c5ef914b17960f7c2598cef176a19f40bb853b0eee38b442f87b512ae25540de80e308ea10a454c852122ae22141e29236a413495457c8bdf22962f2c54c81a10eba2f8c29f85b302c2059c0a985510786078c50f895712aa15b4a46885d0172426c41c9209091a11dc5f38bd90e7e03a4509925d0cae05dc5f5939317694826904949ca2971d745f1930322964a4e57c92559c7e04da925c1692229452e3ae8be303c6287c54c8861225a217484d8507096606e497e914b03e2492c379947f098e01dc92a85f10bee3fac3b98be6a4ab0fe43c683d925262f62925c85d2136255c4aa8bb5036249545f5514b90ba426c8a5924aa5fb1d745f181e3143e14fc0b781810eee250c5da837317d5492e3ae8be303c6287c29f87c9032e2ed43bb81b117d5452e3ae8be303c614fc28383eb02ce04dc3f88beb229a2ed40c0916b0de651128a4c379262144860c08fe705d6280a0f1c13703c62ed47259332a0ab4c4409b41e39532078c57c8bb38eba2f8c29f81371766217490c87f117d5078e0f181369c9707a409b4bb38eba15b45f14ba782d2315a421c17d03ba44823e1c7710bd91d7609b81ed0eba2a645d98e4a8ebb2a64248946717ce44c45e983eb22921d745f58ba70f862f6424385eb17be0ed47d6948b22ea3cf40da8eea8f870f6c82a92fd2496210c5da84eb0f86250c8668af8a29344c45e9849107d64b5c5ef83b529323eba725ca1f0afa15348a58bd2979343cc41c865f1c952e9e5d38bb38eea04da5d3cba7176607b409b4bb3943e15f42a68bd301ba452454c4ba786e22e9c09b877507452e9e0f781368eef13fc0be8af90e4250f45cb8ba6892312442b581370ede1ddc3284a15906210e2232c65f116a03a42324491a18e04dc5d9854d0ca21dc4a338491142a2f248a58a8ca9f71bcc7164c3998722ecc2a684a2838b141407481c4a3770f6c32f80e92376284a89dc1a129f622125b1d153092e18445b1854b0e1a13ec89d5499a91648140ce52d383fa07ec13f513b881e10542e6913a928f43944a34eb98a0a0ed41ed8eb89ff31aaca4c4f5b81d24b4c8e98f5a8c031bc4300870a9f833f048098ff9048a3f727e0d5091f9609347e05509848e09647f952938ac214021b3c29f06cd1e0e38b8783252545468a88f9caa0f029481f43a186f20e82a82c1e913d5540e7fd825d1fe153fe0de885d09be459a92ac6ef24a941261da9048a98b096c7b2548b80a60f429ffc1eb28cd460e91d86cf0aa617248c1479183d615fa03cc79100f10efe454870a807f00fc1df43c1878200fc25f87aea7c313ec38253518dda0bca3d7c7af02b9487e0279386a42f0fb443751e3a152445250cc181143143268b491e306c122d63e188b50f7e20fc074865f27fd403e23f91992185135e02a84d69ce707c40be92169c0f479c280434d8de63fac1a68706838b05dc37483730389118e1ed846298db53148254c6ba43e38a2632c6ef2459317e1089274951703049fe87a51515315e36b910e989b007406d4c418a9a11e422c4c3983ce1dd42bf4bf58a8e030483b4bb38eea15f258cd16d22192aae0f590c69477059404881989313054c0cc498582fa0774703498382fa0e3c90b484d8e1a1c1c2f88e7289b330e40e08e0b18c90e1e3ba83a48383070461c84d903d22aac29f8983070e31b471f8b19074a0e743b483710f9e31aa26ccbb3130628ec555853f17ea31048a3885d1c7e2c641bd84d9189a21ac0a9884d21e6159c4c2898905260b1415f86570bd2503462b867518be31ac83586490a6612a4237931d02821dfc6d6c08f0331317e1c38c6d130a2624388948b0e6e43e43708dac989b2aac29f8a3b17ea31048a3885d176638fc6268b1918ae474ca0683710cae41b2626caab018231345d9898513120a4c1bd82c506ba53fc32386390cf631ac2d782e729152136555853f14762fd4620914710ba20e484d8985131205bc27c817d02fe2c64426894318ae0dc462f80b901822ecc626829308460aa416282bf257e191c31c867b04824f8486e4c5f82fa2c640b78aab0a7e28ec5fa8c41228e217484d89831072213462b84fd09b243244198567130a2624435815318be108c23a86750cf643c4635948b1766191c52a4c5f98823134254846f0a42106421a83b3076a134462f4bf597ea43c46354bf5955614fc86487b513060e1c636855b130a26243888e3f1632403c1b8935118be12b41b4882f17ea1064a818c5720de0f7c6268475110a19d433d8153176643e418c831b05ce08742d7550393060e1c6368711155614fc71f8b19201e) (ReplayFast.packedGroup 6 0x49dc460432b96ba22cc3e08327836222ea191c3a31c7e234a102c8fb0746159c1d3801b0052165c011832b021a0c8c257832701d214e40f885091172241c0d0905d0ade4d542b691f506f621740b7817702e205d443f899506ee107c67f90df28fe204c4ba893d044a1e041028d428adf17d43b989bf14e63d6a284c3a30646159c195832703e212bc84985670a7223ec07483af0e7e197c481935523ea0dcc0b784d90de633fc293852924ee254a193c56707460cac19184af11f6006c2d2802b0052167c0118937064e24c433f865f28da14e42b6885d107243cc2848921094e1a247288cff122d1426699890909db0b2434344af8fe207c2193c567212607c2191c32b11f60e8c00d802b0052008c19180e9064e245c27689210a1212bc49845098a0e15bc42e883921e61a2428489368d131ba428e44ed91f60c8c074832b00460e8c19385a50b3e17d46998931121209041648509126e19fc32f946d1efa1a2412a8fa4895f357448f43278036165c3798cff030245aca3f83891a1e36646ce840d1212437c6cf822504c2361a191c023074600a4195810d11f634fc67f8323095e0c9c4ca8d3f19fe3c6c39f865f12f21dcc26c44af8ace1bbc3908539172d0c9e1918023074600a4195810d1a7e33fc47d8f170ace167c19384a71a6609047879355064a3c52193cf1b0ee64d541b989b88647008c1d180290656043469f8cff003616a40158917116e372c49b873909da3c9c0cb8f15064e0c8c2578f130e1a0c4417948b780460e8c014832b021a34fc67f802b0036245c0b784ed0a131fc448f44ed80460e8c014810d1a7a23ec2ac89370dd21ce42fa892107b6141c2769159107e21749038509228d1ce649b88fb0b4a167c498867f1e3112be2fa8765124224d428392ac86570e8c47d911f076212d470e8e3f136a38fc0be94d91c7e159c29c856d10ba43cc2b2817d254e1b8473583ad0e221ce439b83710cbe39cc4d680e30bea0cac47a89a50be605a41b48966865725e428184ad0e22159c29c856d10ba43cc39b86630cc21ce441c88610ab20e9c45b899907b6481c8ac841f065605cc0bc84af1cbe48fc0a99412895f0ee41dd86db2396163c25747fd8cbe1ba439b45f5891a342228ec65f18d50e8e1d18cff0a3a060437983ad00360ec42cb83891432437c11293110bea4bc4672893a8beb006c2cb822519fe14741d6802b1b523f9c8848703113224ea287c5f70f190e8e2878567003600ac01480230a720e8c2fa890711d60dcc37487fd0e22433c28388f68ffb159c29c8de311d917d61d1850f11f616942cf87fd1376257c4c7863d0cfe17d24ddc9e50c9225622fac95f0bea25e24afc1a106e63a7c95785071a1626ea2fac3ad003600ac26c898f0cbe48ec3b48555283a25fc0b685f512bd1ff61d181a10ace14e428788fb0b4a167c3fe867f2102450c26c897906f615b442e925701c60b14149893ea10306844ca856d02ee21748fa909b01c646dc1b88f63858a0a4c4ac47fd8c82256432081a1228624fa1d1c5670a72143c42188fb003600ac0148023126e245c374891f0ffa1c447b189310ee6272c4908507219e0dc41d14f638cbe48a44599107228e342c49047fd926e239447d83ad00361694015859f126a26f491d87690aaa18f4a0e867f1262244c0b6865f0beb05647b1450f8ac633fc28745f38aa21342287c5670a721fc447d87fd0eb615b442e88390dde50f432b946d021e15646e58d0b02de25e445b89ad13320f6c2838e290a1e456437286850bea17ca1d1c1e9074523de68588f6a0bb14fc0d080e925aa5034a7f497592de197c4ba4fd78a0642023f6c8fb0b4a167c340865f0cfe129481e45f391f60e9c32b8e290d0a1a1c20e85f70be61fb27e8c6ef0ebe4a427afcfd71fa20c0c7eb4f278036008c30986110136066a699c0990c2e34ca78ec773074b07a41d249bd875a006c0158029004624a491d91608a7314e448085490a8624124ddc3ad137648ec4de45398a7a14e268bc26504a63fda5adc1e929ad14e629f853911d927460be8dca939f125c68449cd8ee22d6a4e5c49b1a11272685f8fb8920b0eb44ec923b13a123b61d6801b005600a401188ed247624124d0c6ef0eb644124b4c6f312d125f637992a6924b1b5c92548fb934224944be8bc511f525a62af92a6929b09eca4248fb91f625a2492c8fb129a006c2d4802b0b2e24944e5877502da1dbc98986df2309249649287f1139d24964a689c90a72140c8a68e3f124923ee47d89cd12fa0de468b8cfe939b38fc49287f1139e25344e492b51c16272a4a6c3ad139a1b5c88485230a4a49dc4a64e6b8de639aa4e6c3ad247625a64b489cc9cd715940c492a692d325a41b488fa9b67068492989428a4f14b429385009983296c5aa80e9198131b63c0881297d7154c8844be79e4e3c7412f8e6a97c704c406e4bdf8c764cea40ac377102a0a425ecc54f0af121061ed83b510812f4e2e794589797195c98f4bb58226398241bc3db076a106c9e38db308bd10d641b8434976705a40cb4ba3a3060eb491d41f583ea17744384af984b23fda54cc65f146d287e32f8c6c92af175ca44495581821ee21e2c3c503c51d763b39088898b091c80a4429830251fa1e2c76f026d078e0f1929284df0e4c0be81ab20ba076a0f1c75d17c60f1425d81e3143e)))) (q (q (ReplayFast.packedGroup 6 0x237e29d8d1091bb15048f948d78dee4f6246ac737229e118a460c6f10bca1c2a45dc6f10c121c2a45ccfa91f36099445b8d2f1d1922de7cd8fa9049a3dfa424d04f26ca131611e8342879b1c8c839415b8c3e056c82242618aa20f3212bc25704c2416c13382651d41098612b8e9d1fe209a47fd425784c2095c12782511d75095e1308ead04ae4052130c24d04aa094c758424b84c2092ca39824d04aa3f32130c4c52a0609641308ff4898b3efc7de82671f85092e122824b09890fa61f583e88ff3086c01647ed8a7e39123c6c67d29c91d3604f80ed16cd12be0b6802d02fe212205ec543017a055c0db435fa2721cda113d10906261342102c2b529d107be0f79093040a07bc3ba82270a9a526a113c5a50b2e1dbc32541ef895e247c1af81ef044e26e20f7c35f040a23ec3f8890703421e343b7874d139a273c4e389bf07b64ba447181ef28cd1e360b7817712d226523a6c2050eea526c2d285970a9a192a1afc2051c1608141af854b134a23d40d088fb0ab2153c4da87110a9a267420d917f115a20ec3a689ad0ee24ffc3c6474d8cbe4704273922886bf1ccc10284af11f61694014859f00460d7c3a68771135a19fc32f87ed021a234c07493848fdb157c67f8789262a25e44cc924113391d36102949f06be1d343c6c8fb11a603a401184af0052043410283ad0f1a27344e7899919ba3cb23a6c2050e9a23d23c6c73311f616942cf89ad0cfe197c799474d875a355436b8967247615be1b489b486bf08143ba949a844f4694102c205044e276c3f889a8844f08144d488fb06be197c113435f840a12bc49589010ade1c441af898106d225ac9d4895086bf0dcc374835f036115be10289a9095e24ac47d801b005624144ec84bb12021d344b5816d02b215bc67f898102ee0dcc4a886490f1a27023a6c769283a1b4484493170aaa46144c089c102ee0dcc3a681530f1b36cc5ad88dc8e9b22a40cc81e900ea2a2c46e456f8ed2360a257d11d095d13760f38d5c895f081471f89a8844f424c4eb4205844e210c102432ba8fa50d2193c53b09ba139c9f29166840b089c10288fb0b4a167c19384af0656270c2b7867f138e197c3a6885d243251f44bd80e327c6252a3a6c56d0a7e23e22b7c7f113390cae1028227064e1d342b786ef11f60eb41d787f1287a195c9f3946d065626623a6c56f0fe226b22b7c56f135a1ce60f494968adf16942cf867f11f612bc2b787390a7615b442e88392546038c4dc921912f24f8c09b473991f6197c4dc45f5812a06622b7c5a50b2e2d6c32544af91f6248c498891f0fe224dc1918b5b12690cae34285f1012a104a193c3272126247a193c8fb040a089c4e583270ab2424c39c832b133226744dc897907b6141c0bb83730dd2041c42e909b22b2144c8db43a784ce0984748432b9396006c2cb8999133a141c67f8181020e51fc4308389127644b486f822519ca1fe403a85f10f190c9e1938f1d13390c9e47d8f1d0cae4f9c4e58998844f081447d80290046089c193810d06560e9c2b784af0cae23ec2fa86ef0eb648b41b8927b124624d49519265282d17d632b88fb0e7e248c49a89370a531c4429444af895e24d43f68e13136912be25785f5126e1ce6377875b0e9917d639c9355282e17d442e47ed86e24d5239cd1b1138d17d61b893fd11ea1d847b144af8ade1c442579355282e3a3c1b8885d107217d483687d9129224fc78681368beb424c4ce456f81d2248c49a91b1126e1c442948657095f12bc48545298a76106c97f8a370e6e217426e9166895f0a4c00d802b0052008c9f182c5122e0dc43c588b3220e505a1d3c32b004600a408682270ace23ec1d683af074e1284308841300ea12bc0748727137a248c47280c11a2512be39384af124626f429d850311ca459c060850990d2464c08c44af895e18fc4a544af951618fc47443a79a120e9c0748f170eca159c5e381f0874f1c9c1d6801b0052248c4de8921076a036c88988e4865723ec113832b074e0df41958567094a008c014810d11f6089c2d2859f0a123cc43ab867f1e5e197c25789368a13159c49884af83e22d621d3c0e9123d0cae195837d8b2e1694325432b8ed2159c25280230052043447d82270fe23cc407489310fda24da193c20511f60c9c0d589d10656424c1d381ab06fa165c85743a793ca27144ee841b0a764c04387927703c50cae10289d1064e23ec1138567075a006c1d78029133a26d429d923b134a036c47a85030182459c42f88691066464c5fa8cdd13320cac308841300ea0464071838f074739cc8aa432b937223ec2d2859f094a19fc4d6865f1e110c9e39385970b4a192c84988fb134214f41d683af0b3e008c2b6885d10be20e487988331cd625e44ce89b90f16106c3888a3706e204dc32b8293058a0b0407182411be6184c4cc841304ea38c2113c8d31c7e235c29d90e111ae089c46f88d311f61fc447188bf0656195c1d18327119d0e8e78693e711a90cae1bd80230052043416282931181089e2d285970d02089c32543238a7633d2113c5672302238c3f6876911a508161d1820511a60e8c1d6832311c248ec46c855511f6006c2d2859f0b2e1fc431e8769283a448c47188df0cfe192446486b10cbe089c43383071fdd0c8e1d188d307460c8c45f87f111c60cac467818119fe14a41d786f30a4e) (ReplayFast.packedGroup 6 0x36ac6dc81b5064a29da107c7c50f96432c405814300be21b46b9414390da3592062c4b7096a2f0a004c2f50012050c062869705b63602062c0c504020024278836f041e0c3c1068708841f002414480b906360aa46c086230b8e1cbc326415da75e083c2dd8e58807300e401b8d6282870dbc6bb40c585ba0bd416d8d6e80130a24297852d06ca12f418f80a105120bd4259830f0736084410d80091ae238e46ea8e3b006e06d469387df0fc61f543cf93d5019233cc217815d24d638ba004c2f500120b6c6be4009863e12f418780a1051212cc69387e321621e7c3f3800f028635946f28ddf006e06d400480c50191050e25e80a11a4e42c43f3800f0fbe1f541cd821b04220c3c14482f5049a4f5499b9339021e016416d8d7f1af2050c6a58d7687370c7c05082f505b635f46b88d651b02349c2ee87df026e1f546af805f073635ca25ec2f5097a0b6c6b144bd863e0bd401c84ab0f8a01ec10382451ba912ae0509326863f028418f85e506de35f46bc8d2721621f9c0078d7086df0bd416d431f85ea0b6c0508d7d1a4e42c43f382890a5e14b41b1837b05ba35bc16f82890a5e14b41b180b9026e537410882411ae20adc0328d3919be099487542dd851225aa0fac4b7096a2eea062c94b1bb101ee01c8259040d003e1338cfa801303142dc83a903f613cc1068009131209dc1218203014226ec30f8d270fca003c66f8ce7061a07d43528cf0801f028408b9336801307ec1068203018a16e401d83a901420bd42e281f7096e12d42c5800f19e635c471c811700a20c3430f8d270446389c3ef86a50fe61e4c85182dd0ba600245ef861907d601ea007c0c5040607ec106858b0142003c0a18117137e0c3499b8d7c8287080c05082f51a02337c30f8d27061a38dc3ef8cf102261fcc3528cdb063e0dbc67b82b719cd003e0fd820d0b7200ec05082f50b8a12dc25a84ab04ca093466a8d0119be339c30f8d2700a20c342f287df0fca1f841118cf117be1fcc856889310161a9430c86bd06d60b7400786bf07d61cac39481b30286176c2ec84bd077a10c428d458b89e62622165cd27217251da062c2f503f6011c13d820d018a057625f803b040602840da82cb104600fc1f5858b28ee1e6c3d6815c8b17043c6ab809a85971ec40ae40c583f6083413d85b90752080c05081f7018a10bc2c58e1b1ad6385430f830d081a382416586a50ba64344148458b937a080c0508d270fc2202c13d804705ea07ec2c5830d1aee103434d82cb26b21c9c1b6458b8406028405c852f0a5612d425c84f109e6162c0328d2f005a0cfc15b80b68b17349c3ef87d50fca187c0fb89c30b161a947138dd31c5609342068e37045e043c02c809a9387428c0fa85d31bb6270620682ca937b07ec10689bb8a5e14b49908d7c818b07ec106827b008e16e410189bd007602846be8d6b0c3e0a443ef87e3215a1e7c1de80c507d6043c089809b00c234e24a5c42f24d5080e4dd82031b5e0a9c297852d1b1a252c1b149bf8a5a14bc1b249bb9386080c6d789c11bd226ec0fd84b7096a37bc4e2821d139626fc1268dcd0bca2f7c30c840d1be926fe4e084b313964c246f889c31a3226ec1018daf0a5e14b44df8d67036a29f425f932f1c01272e4dd82031b5e14bc296932f135927166f482031b5e36c426382671bf1270e4e08d191376080c6d784f1042209d413d89c31ace06d46828dcd1bde13c42798ded06820c8454449c3840636bc2788db6938326ec1018daf0a5e14b499094ba937f080c6d789bb137b14b429793209377080c6d784b309724fa425c84b70a5a14bc1b282f306c60de44dd8d191bde359c18081b5153926ee10187511b5d257e25984b927d120862e787088f2b01249f742cb8b7e1a6c30c420d8bbe257a101cdef041a37346f4825904061e543e387e910420b2a4afc4b7096a16fc5dc494b826e0e6c70248219bd2252c4108d489297043c08981151a3233a46fa804300ca09e46a54821856e254a3cacde904b20bfc4af82068407257c6c6879519d2080c4de84091be9080e1068dcd0f2a33a40328de904b20bfc6fc85b704121f343cf81fd040612d425c8df1104234641548ddd1c0a023c0c992b1005a359c4df809d215520861068dcd03fa252c09681931ace20841f58df5089e26ec70248219bd2096417f85b704121f34410820d1b9a07f425b84b510a600fc6fe8e010bd22eea3cacdf91bd2096410184b300ea0a1c263879505520fc47018df08f2b00cc17f8259040e1f343ca820d1b9a214c03e8dfd0576352203ec05b022a01f24dfc42f1bea04cc2bb869d095126f602484b320f526ee29584ef0aee12849b884a8935b13c4384420d85fe091c400820c92eb12cc25c8045062205b24b5c52f0a5a0b541b249698a5612cc28f93b707a108361068247096616f46f88e031b863462106c20d12bf00cc01e8ce91ace064c6c649538a5e2b6a4a5c043096a12e405293b8929342dca769108927b31ec1da8c9892774a547af492b9e8e0c0417f83031e95242623c81f0920f187c050805d21820a42482c6f714e9240e390940492030e4c7f040af814a02ba47dc53f23e923e63b28ba291ef150475c48ed8ee22d8a475c0852479239629d8fd686af0a8c1ab483d8ece20f201fc5b9007d235e39188d691c335340f7489b8aa2226a270c55909c1)) (q (ReplayFast.packedGroup 6 0x318498888d9282e217484d88392822314c5d7829325420b9c51b8ac394ea2a4e33d86751503191c2d74a75a8c2469c1624a3781ae4f5a4e7d0f11c7e276484990f1139e277629f86e9229a20a474a85071992195c32f8cab280e32ea4eccb4906d22c0a4ebd3c9193127463778754939f31841b48bf093970da461249c39902273c65889cb15860da44e149cf978a272e5e78c491902272c60989cf05260dec95f835d0e361da4398950120d5272e149837b29564e6416a837b139632cca0e8cb10e2238fc59b8e8f0666038c11482be939f32c41b48ac293971fc464049c5a8563f9a4e1cc1327522f3a4a4d1d51292136c8f44949a3aa497c83b4227844e25224dfc2a927824d6a113d0b7044d22be38886e902ee0dcc86c88ad115e42f43fb872d284e0cba1e3c65f0e22151420d8a37106222841e34949a59625249a3910c832b07840be8194937b153482c474b83fe08043a5404d809a520a4ddc13d008604ea4c4c38f0cde4aea4b5c52506c9252e6b482be91bb0bdc1808f5691271c6c1b2486d8a42149405b482384ee17949e1480d8fe60b02338c80d0ce234bc4119017048a3ff2411c24715f120367f18fcf04ca093474c8d2f1f89202e3388fe31f9e099474c46718ce23af412c8eb28ce3097c3384805875e0ec423681ee8d870b943614489875e0ec40f784892485180e33586030d411c5e2a987170d961cc23f9c66f03de37fa3f4c55926ed1f869f68f9a8fa3520469d47cd803e004c0b6418787da061a2e9c3b5086d0e161c285d28f630d6c943824a8f5b005496e4799a56e3b323c9c41b11b91be608a8ed68cf319e437c943c8e5715342bd471f82ee23ea38ec02525d51b7638e82f70dba0bfc1818f6929da3e7a38ecf9d22a20bec17e8f3b29da3e9a36ecf9d06023ce235fc35d253a0d8a35ec6bd1ed60c1c79d46bd85fe0c0479a46978d2e0c241818f6a8d2f3e9c17f8f708c9b4624343462f83d202240ce433b85be08ec19d460585ce1aba2edc551221117662ec825f04ca3f322ecd01504b63f7a2e9c1df02fa521c8d945098a12412a2ddc199033a05f40f8458b897e1cb228dd22923121a1225ecd5521fe427a25ac48524010e6e0f087d086df0c3c9a343599f263a1408b8eea86af1b14357435185d21aba190c7111d1d0c7e36e910c85bb121c8fc42cf8e3a1c7c87d9280856707f40ff82c083eb53b40fa428984720d0a12ed3c10c9508de11686d30e0908b62e185c12211083e0f0857c83eb436c2e7947883b70144a41415d8552078a0a1c2150552191c06d405f9a42479201cc38f0ccd00de181830110cd002601b80c50012080c02f82350526131a01bc039006e13bc27885ef00bf050c00482030c5207fc25a84b71c1e16ba01cc1431c1a00dc17a80c5028600e402f80090406081c3e6879f0f8a432c6c08e5d036a20146ad82ad0562379c721822d1c79017e0a18dc9028600dc6e2805f1b821a0c6b180c502ba06d4540869d1b7905760a180371b8a017c6e086831ac600e40628009040606d40ae8d41055a09fa0aec11303e9017e0a18d63018a0024101862900be06d414985bf0966131c0ed8a930c0a3724326872f1b8e36f425f84491b75050e1078143006e002410184ef09e20572107c0c50012080c15184c683eb20143cc82ce82bb4af40ae41438012080c1518629018a07fc25b84b50eda131a062c0370012080c27784f1018a050c126824f03ea057415185ef1b6233ca0fac143048a09346da41db8b7e193c34c8dc88287050c0628d65048600dc0048203096613bc27882a302ba42a42f78dd91bce1a641ab872f1b4637920a1c0c51b5609646ea405f83fe12dc25a805e818b050c06285e503b637041338db483b7096412e8e34818b050c29780c5048600dc00482030a5a13c427982ad05561d540ed81f5048201941078293036a088e5448a9b06e62982107cdb904b633da0fac14305be0c520a1c0090406050c0aec1ff096e12d431485cb0b5d050e2f2814304ca09a471a41438bca050c67e826719e5050e2c882430012080c0ff84b50972011c0328d7b044503160048203018a050c66f82651ae1050e0ff84b50972011c0329060818b07fc25b84b51ac609746bc85e500bf18a48d140378012080c02f80371ac603141228142818b017c01c80371ac6031469c82f5040e1f1c3f490ea82870abc6b240c580120ad410140378012080c15a8009040606d401b820f018a017c01c8009040620143cd90a703fe08340a181f50bd236ac12e8dde82870bd40ae8142841f00dc02f80390012080c17a80c5100a1e6c8538dc302870abc6d540c5855e351201bc03700be00e4004820303fe031412282f5040e1f1c3f490eb1aa103166a088050f361f541068dc100f70944998405f806e017c6b88009040606d415182b5026e35441ce81132a09017e00482b3040500de0048203055e01ec00482030c5e07fc25b84b5006e16bc10c821d0b8a031426340378012080c17a805f1aca050c0da8037101a1e7c40282b51a89017e2ef80c50ba601ec004820305ea12d410782b5098e0a240da836b026e202411b87d51512017c99e83211aa60d446a742899a72044c1ac933c841f00241498202818b09341338dde80f70024101862f03fe0c6c06281f50ba617a413f824b062a002410182f505be0d44107807b1ac6) (q (ReplayFast.packedGroup 6 0x1fcc1d8922703dd23b64e688ec81e703cc4c240fb8de627c2079c0fb01e52c563748e948c57179c3154af3a35e1362567c395067e0d0c170823b242d2b2e0b28aca959b05fc03f819a86af1c6c37682e706ad2b2e10d831a8f4f141403b85f7076a4b943d383fa9593465c18a4ac588f2475a560d1dd0d152a9e0d5838f20d128e60858982940b28e44148a04953f0e244e2c1810de6437c4e24239847209fa53ec6f30302538c19f4a6987b620e48ea49d98bee0fea3dbc5050f6d2756323933492534f149a1492787b635d2480c1651b5907661cc81d903aa07bc0c341d987321e3408584ff03b123fe8e1863722ad23f602194a901b51fe620089468edf01dc75e47618cfa07bc87d42058e420e6410287548747054c0da8dfa840b08141d1475f8dde24020e9c52503a518be0ac92aa878b1c9c31f83c4870f1c841c8906b035a48721c2c3930745070614981368237046c47f88fd03820e1453441c18ebe270c08d81c10ede2b2429d8d6d159e2f14a258aa68383070408d8acd070e2a9c3b08acf16ba22cc883862f1ab91d863b081c0870f1d4c0e0c11b159a2b2c3f88acf038223641c38aa716ba22cc88394970c5f046c3af89c303da51bc56443878ebe270c08d87f1159e1c442a281810de64ccc0f68ac90ada51fc42f886314fa42f444382c90e5a1a2c35891dc8383046c56687f1159e1c44565875f138615140f4838715920c8c5629333154e0dcc45786e9153e4bec31781c11581046e849811a84e71bdc19f411ba1e2046a0e0c0952721046e1398e3f0ebe270ca37885d2136046c4ec87f10ff207041b48bf1243230923fcc1810ebe270c139873911b251bc0608e3f02362764a46815310d2464ca3f819900ea047c3fc836919920b245c547f998420b245b7411b8ebe270c139873911b251bc42f90bd10661ed442e90f3018238fc2a3928b14061fc408d892712522d2458a8b4b258e1e2c38886e9167a10e457983710e5a48a428b86b10cae0a4c44282c502a6040c08487f90635046e139873914061fc40d0875f138651bc42e909b03822cdc1bd8a53052652ac173811a838333340d88c608237270c46c80c1291a054c98d946f10ba4ff443188870ace151c08d8177243223ec66589d5197a038c98f82bf0cae17a433a86870b5e43e498c8b8c8237270c46c946f10c6221c434919310be42f42b381c118c6314c388872d0d620c6c1088b750592046c34380e31795280e0c0837921bd0e960bb81b106e61ba46d987bd05f60c048954273a1e209ca1c3c775074909ce3f882731746280c1c38cc494071fc41398ba3070e38fc5018b44974738fc5d1427383020de486f912103da09ca5d7c17f03352e8e0f68b45140633121b3d08506ce16ba317c1650c5d2d9e0098c4c96c703042a3841b27fa28525acc0c125cd2d1e98f84a496074e2c9304af98da249c2529c5310a6649da3afce0b0ebd280e62e8829198d275e2ef870a8ebf10bc0628ac90ebe09cc3248bdc84e709cc60f475f94a610bc0628ac91c7e2d1466287f1198e20a462e93a917b919c632f88d487070e04501427386d2331207dc0fb03dd09c6291853108b1088608b8f8c818b031455b80c5138638fc534838311b209c45538389030223f447f947f0de644441108a7d15962f1456782c9159a1c44a0b885d10c221a484d883921e644b48c99411158a108ca2e827315810e0e1389149154d09c61388a691c7e2ada138cab70fe22b3c1b9873911b24d5490c8ac510ba4c0c560906f01c63a3c285856c843f19c4125411d87061d7c63240c584e2275c0628b23023a0e2c1c481810ace51fc37990df100e0d0c15d9393043e1de4a71421fa98e087a08ecb230fea270c600863d15f1033e0678427035e03d4a1140c584e2275c2b380c51646447c421838f1ce6038c085853f19160474a788136823b325c64d94950ad903164e191b10c7a159c4d189a51646326464d8565035605f488f8843071e39cc46c80e3020a042c645941710ba21a4a3e91930cae2be4600928b007205940cc8075011e047408c8b81018a4dcc9a1813693af09c44e18b0313ad20862e28820960706041c490df18022be4324813693af09c44e18c35134a268c0d08b47160619e4377943d0ce6275c87c87090b7e29525a3cb472302326a5a3c53f0dd2453474a85070cae31d431e9407192e197c6454b37975e49a40f14b03986a326c8a18c9895f30da464c427184e2270a4eec36903c5274e32b934292ff11d40f7427192fe0de40c08e3f21be280c1758fe704e22c0c5e2929684e306041bc90df0fe209c46128bc5253509c64e981e911b206041bc86f3068608a486f853f14322f144ee856d10ba2184434909b107243cc8969193282209c4388836916de3064164842328ba302c139c50700ee511a138c53f0ada21843eb8c2319762e2ca2e82c9195601dc2fb827305fe09c24eeccc906d230824e9c63d0ea5273e33c93ad0ef7191c31c877a9397108c33e9251287925fe71f87f121e225fc63189d51696274c66681770342272ca0b885d213646dc0de837101c64c4446c8a1317c232f414992a1058a0b9c54949cb8fe2272a4bfd0f11c7e424c4e7928b12fe2c545a4892712522d1c374871106f6505c42e90f30ffa48a459e865715e60a4c51b8a7492ff4a2c84990f113ba0dec3a5897f0382) (ReplayFast.packedGroup 6 0x2c8e08d8b229adb1da478f4a7588aa35b23a7c5ad0e9d252629d8948884b13c4212474d81d21d32159c2b314e92126a7588489993009c664497f875e25fa610c55f18412be63b48af88f4f0b243d347d1808a1f42484c131121115a6378856899d31bc46744bcb8a762f2a6ecc6050eda1c221f6c10b03de0fb26ebc21b0636012c1544dd589a6325a10fc21f1a56202a6e9c5e90d4137364218a4e989b1bbc62486c91899372e25f8f909b931b5c4554dc7846a0a02534c267049a3dea51dc1811475212e5348830886b212c28b84348c2b18547b7870c99db03042e94cd799ae00246764d9d8a0a3672663ccc71ccd1f661ed87d925c620fc27588b123c937160c994b89b871bcc0c08340979b1bcc0c0842907120d341a14ba9979a2ea441481e29ac7358c55d4dc180ce422a6c5cd8b058936ee37486709b7319ec95e4db780c6019c8484db582be4a225bac10b16e92ee60bb8a12852b2ee414a802c9a1345746844cdf8a96493a438c6e919bd200e4388803069d36c645a81b09b5f14bc0364dad8e2222bc28687dc9b573e3c77381171d01088673f82211dc9368e59483731875061e0ea81869b3f19e41c882b3287a1bd44ea438ba7260e2c32b91ee9b3b1504824415185d20542329c5cb054e194a06ed04f01b9366622784a89b1b1e8c1d485b90d4a19763ef865d21452eee98d90f88d5f1bbc38241a7a25e1abc82741838306069a4b4c3af07622eea205c40b009218644b48d87831e4a1a3c1c6c50f05037674d905301b9360e2e3922e91ff191447f4d7d807651d26bdc7cd242535e609692a49aef0fac2544d75808e4d1a67cc0a500c2048496681cf29e604322fec0470bfa1034253809b0d2a5082221c44319f135ce211931c9ae3064428040cb8aca381a063c0c70002032a3c3c10d1aa21e1a0e9c1e103a535be44e809a9aa301a40864d4ba162529243cc3eb09450f4e1f583d280fb0fc403e40c981423544064469580c235c22fec40d0bf909e603282791a9517f634a8d6e80fb00d42da807d10f217f26a5c043025e352a6b8c129013535be2ef827b237135b62e492469acf12ac3cb4d6580fa375c93e44a187d612826b1d3f3157d074e0be81d29aa7016c3d14d51a172349a514c5470a92321a41dc1eb012a1264852445d8836197c2ad882f107622b4514845c9a9f093c7e2434d91820d32262c6fd098935360a592d89a932ff41da8bfa94af31e41da8c8492970e249ef823d1a710a5614a894b0589274e58a89d3066528165028a569a8b1dfc016908526911f761b987dc999712cc665422d8a9612f411687089a87056485d4d418cbe4a8a69fc8b50cbe284ca0884eb107e22c49144329a10a0ca2403c47923b11bde37b82ed100d34f62f3934293a708a44e94d3b81822df2144c6fd051134e61c492a105da413a170c15f05c2473a01cc1ab007134860b293689a33084413f4d1383260a1a688c5430a8e270a5ecc76b090a2f62685d03922ea3c2a0cad20529160652684d3b10279203611a880c9a0b038c52341d383a6083a680c533218533f69268cd899f74ea426c432986520d8a67bc5df268533d60d092e899e71b5497c4989821626223a7c3af0e9d18163918604956f046c55b4cf1a7a647b2674c59d29a5339e9e9921c99bf156c84c4cdda91e50ca44fc4f9113d336e402934099ab07fca6d4bb59cd24dd408a8bb4943b287420a4ccd81d24272665d04726f933260d7842721b9331e0898e6e859f0e641674cc585ca473a65ec161238d25fe4de83e70efd1fce2b086fd27f11d3e2cb85a90fe50d9e1d783b112fd0b3e167874e86770e24a7583cd07124a1419d823d0efe0d9a5f8c77f17e132ee3b391fb0d9e45cc91d870d02ce32ce22491c8996318d43bf89bc995707ac9bd4c818de645cc0b09211030248ec02983ad0e360e241a1823b243931ae2a986cf0de61c24116921124760eb48b988d70c9243fc303904e86cf0b7c942838903fa0d9a5fac6d702d22e9c492819d11522fd24bec1ef0ac225f2632c6d32891318e0b3819892530a4c4944bf386d22fca5a4c0950c2246545a44c138dae304a19fcd1d24220cfa130c16704c1309e1ae929f06c52fce5f98829184d0cfe0c086ef071a4e4c19f834305da1bbc2b184b30cfa43f43b093a7128d31861cb938129d61d8262ec6c70da63122629c6d722de249437787090b8614942918391299e3132609d1851825313672b8c498ec250f2612d0f922891cd610087348f1b1bbc3c64c23928e4d0a610d05f09160f0c88586c70e06510c5f84b198dae2c6260fc4ff1d81199e0be86d702d22494945916f03320eb4291804903560e3c3334c19871e455407f810527322c62609c6d702d224945d3819925ea1c32605d1190ec12fd697a87088ccf533c3334bf18966226c2a8908529912f860b0816707d910963789129210a10925e5cbcb25452f7625993c121a92f3e3038708979749942b64bc38eae1c5489b4bbb88de07ba5dcc1fd03fe0afa5d1c5550eae42825c6d10b0c312e2e060830496eb074c2bd48378a0a20da5b7c1ef22b915662ac920e95932b2418b4b4b830244ca5a4c095093610525a2c1f11a1d2cf607b915d2532086c93a46318e361d9436890511e3e464430591270a4a18c434d8deb100a44a259bc153001127c6894932c930b1bc43768bde8fe7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c85e885d21e64a2c0e088bf052e24c426c86e90e6e195c0bc894515ed05e608d85030a7e0c8c8b3885d21e61c4437487370cae0704497892d06f62cfc331866102f2038c162829315ed0a5e191811b0a0614fc8b3885d21e6217c85e907f108622fc388837b10d2464c430912d10664a2c08781c10ace0814676851d0dd21ff439b86570dc60e7c1bd928b021e230c57784a91246294c9a1847108da4c7408184fd07ca0a5c01648c386f64a2c211946110fa230c1499343058a28dc08182b324e60ebca078c5e918751841bd928b1216131c10b90610565085e10b8d21011e3882371c37b15e2129c59a8a5305264e6451b82c505824edc03580d1021914761bd916710ba246448a891b15d22c4414994ab146e0b9c28e8ac316251476879883917924c0428e841d883a0dd437386e3281522fe388837b2516070429f8b0f165e248437487fd0e6e2bb45968657128921f603b94548e9f0b2489a46f790fa0c6a1b3c4eb23ed0c8e19187690e9e1ce41b3811b0a7e22fc0ac8867006e1ac417e86f70e0e3d74a5b9028917f1da43f88503145e453433b8a2286471d3c3f887390236140c29f8323117e0da452e914d0ea628f245fc3230e9e1fc439c83670236140c29f8a2f229a1d4c511432382361d3c3f8873906ce140c29f832302b20da483c886714ba02e4358914d13ba28f414983790de64afc1ae815d030210a438482eb129a37a40cc432382361d3c825885d21e6426c0d087f10e720d9c281853f145e28b446288c711862324515914d0646017c5118a0f144e0dc4379829306ba060421484c5117a1c242df91170c3214bc71648bd8b8e48e23a7c11b06ce070439c89fb02b222f445f836914121da41bd88670d62435c383947b1b0644a237bc7690e9d0cbe181832e86470c8c37b46bb82121aea1b3d0930e721fc408d85030a7e251c0d0904b06ce238c46589a1147e2974957876914e5268674f89491479238e26c914d14b5232e08d85030e72251c3f8853f20960d9c4658a3f02ee47dc07181a1255e0dc4471885f20fe210c51094ab05260b9c15f82c50bd2233c33a90f90b5e285c10e80b927f60c6a467c6230cfd233617382bf058a17a44ea48cb928e14fc281904b06ce4a2c42f907f108642f442e81a1095a159c2ab8e9f0e22233c40b8a11083252ac14982e7119628cc191872d146a1ac46eb88cd0cae4cfc98f48cd90c6221c42e90f32452477c34248cb8a063a7c8258a1110ba43cc0d0909b00be0dc446788cd119610bc51b86f7158628d237bc1a10a7e412c42e8557095a1c4440b885f217a081483f90f30a06107c32f8a1f083a48a407686f686cf217c83f884306cd251e0e08947141225263688d6d0ed2507486b85bf0aaa500a4a3c7f10382282c45e88bf140e140c29f87112516280c4fe86e906f6459c42e885f21e642f43fe92291402195c4fc894585260b140848103005a23ae43e8dd686cf0dec8da93a921ee08f4157920b055a0a7c1b390f8908708040fd8ac88e9f4d2c5b2429782ca086c0cc831b008643e414b82a88def1b9c37190a31bea1e6c83c8d7d1b291ade9768684840b1adc39641c18e9e38fc10286f7134226e44db81c10c6225146048c9b255218f464446f7840a043c71f85670dee1d7c1c246f79c7e1d3c4db85511bf1143e03b850e840b1d3c71f820522fa3732102ce3f0ace1bdc377902d04091fae0ac91d08e9f38fc6ef87330def07041c793d28d770f9c47546b580ee27622fdc3711c311596410831a8aa338fc6ef41c1838238fc6ff8843038237e471f853f0e9e260c51c80e30bf62f8435a8c91065615b432b885d10d220e48c985510c2216cc35d8c868aa338fc51c8c910966260c071838f03561d3c0be856518f637cc2a88c868d6b17ec1b4874f13062f840718a391c7e14fc5ff856d0656217443486571072464c35a86110b662ff435dc0c1023201d44a446b59c7e28e45ff84b31306038c1c781ab0e9e05f42b28bfb1be62ff42a8c551113604dc2128c228bf7260c08280e314720e3c3408e3f02fa159429f86f7180e32644d789b319220564433832b0d621aec35a86570cc6198485187df0fd604dc82282932686080c4a393730486184c2fd82cd2009251e379917b128d1bde71f93c90e22260c08280e314720e3c0d58e3f02fa1594825862f10ba25944b08bff28fa195c33186610dee2fb4374817917f604dc1499343154e420c296938f26e505e6825885f217a1ed442e88390a0612b429f920722b6145c20f817902e602f436d858f0e591bde4c18a39071e06ac0be85650de61bdc1a182ad15b650b48bd4adb95b6251a421c1c11c7e210c5128dfb86d229320e0cdf91c7e05f4945874f007205940cc804700860704a6e450982a6504c2844df99c7e37e46fd8dffa796329a6fdce3f1bf630146fec369194537ee4c180e3147238fc4c3885d29262ffc1b48c909bf338fc2b3877902fa1594421928b0356260c1c78a3907da51ec0f781650332024402384a70636394c2b48bba9beb05549ed4df182d21b5c4928ba72399206638088189bdf451c2fb93dc9bdb00ac1d6923b02d937a6a7690db00a24b6a4eec9dd141d379e9e78f429bcb3a347cd81171de5378e14c86be9bbf531c09b427385c609ca67cc12d19f13776278870a844f152c113407d84d201f26edc1e124c5) (ReplayFast.packedGroup 6 0x140c191914d22ce217484d883909b2504462c898f21e61d2c1bd928b058e2de410b86bb19ce00b43878725053a040c27682c4858f008c501853f0236140c191914d22ce217484d883909b2504462c898f131626340d0885f0f6a02f443491930e960b241d18c4303c652ac17382c7189e2d6493080e701ca0d7e1b681550f090ace1bd802303822d5c1cf81c10046046c1918b5314062c6c1598b410a0614fc8b3885d21e61ba449a837b25160e7457182170d76339c8b0870f053a040c1af439d8382008c08d832316a6280c58d82b31682140c29f916710d2464c42e90f30dd20b241d18b3107be0e7428c87370cae501c59c8b5903c6038c529847487470b241bd853f1bde1d3c0f1865701c641b21cec11b0a0614fc191916710c6221c434919310be41fc0e0802316a624d43a583df03c6525c52994ab05ce0b1c59c8b5924c24b941d191010be2480a159c5030a7e459c431888710ba43cc41c81c10cbe1a2459886870592078c5718211177d008e84987f1004505e6164851c804705e40d08323021e046c28181c10a7e459c42f907f1086280c159837b004613644ef8be902ee0a4ca5591f705ce038c66082bf058a17a433a8a8121f216bc65b821d1605008e0bc82b306f614fc0e0811b0a060c8c087916710be41fc501884303421ed405e885d2136008c1ba839d02ee47dc50980e3083a0f7c8378bd5138e294c14994ab08ea0afc173867b0cea16bc50b821d16ce2efc120441d81c60dec0f785ff17b50e765db89931322265462894ab083e0b9c1638c5a86eb140c29f916710be20cc1ba42c79526501a011c17905660dec2b3853f0236140c191810f22ce217c83f8a03108620cc42e909b03424a2c2c1817723ee284c0718661004612a44b482c714a60a4c98f846f057e19ec33a84fb028243e46ec42c7975233b45ea402382f20c8c08d85030a7e459c42f907f1086159c0878a0305660684945858302ee47dc42e909b14261984071837b058e0a4ca5582bf05ce0b142f486751502008c4b4858b04810b1e191811b0a0614fc8b3885f20fe210c0d0817723ee217484d8a130cc2038c5d4895906f60b1c32b867b0cea107487c84c7178e0e746ec870122524c6410c8d12858f108ca30847507ca0dec945839f058a0b1c14e8241042e00b2330c0e306f6046c281853f0646459c42f8833021e07040f78ca917b633b42ffc29329562334657458386460dec08d81a10a0614fc8b3885f0f6a02f4419885d021e159c5db8993132226546228293295633b41738c51146e107c62d8a930bfd107e84d91d310fe284c20f837702ea05c46364375818249b41ba451d80ee17dc6f7930b07f110761648dee856714fc08d85030646459c501817910ba20e484d81a1229a1c4426c941106ea0acc08d85030a7e0c8c8b3885d21e6426c0d0805f06e21c448a6885f20fe210c85e810f038210741b38bab12f652ac17384610cae19ec33a873721f2506c2d7446185260f7c16290750cc510762c1884303de311c5d6949729560b9c28e841c856705e408d832303421c442b3853f0a06043c8b3885f20fe280c8a684d906ea2174879909b00be0dc42c184ad0aae20bc20c884310d2464c430912d217a4a2c23082b3292e0a4ca5588eb05ce17fc32b867b0cea1cdc37084eb23ee038c15f866121f2340c2d7466180464a9c120818d04221bda2ffc29326860b1408181090d4e00b412088050b17366462f42b3a5162ea449f8bab10fa131c5e386bb042e00b43bf829d28f60acc276c6570cf61cdc87c86e11bb1118608d832303421c4429f8503229a13641ba916710be12b42ab882f0832217484d8839282243cc02f8371217a043c2b384a7188e2eb41499399146e4edc05c907902a60a9c37b4367a80e41bc32b80e306ce1cda1bac5030a7e459c42f90bd0182237c2c5926082f30c8c08d8503038214fc8b3885f10c2218c419907f217a44b4443884314060dec0bc8b55126e2beca4b8a5329560b9c1ba84610bfe195c33d86750b5e08745df84ed15c917fe1ef81c115f60a4c29f9407058a41d459d8663018249b2230c2e703822bec1498583126e14fc281916710be41fc42190bd10ba20e40878b43083a195c2ff8b3b0a3a275428a85e926f211822ffc0c1258d147631c89d50c8e1cb489485df10c91076149928b0a390dd60e08afb27320a4c49b928b0a06159c5998ced167628dc5618293146e2ccc49b8b552516043c5a184a70a1e4edc57280d1042200b431c808519b905e650187110236140c29f916710be42f483f885d21e607040bc837509b21ba439b865712620dec421928b15ee160ca4b829326860b14475806b083a198a1bac71106f614fc08d85030646459c42f907f1086218c44390bd10ba43cc08781c1040a0dd437487fd0e6e195c2ff83df280e41d43308a5308ea198e149928b268601ac475802d1a6649ca330c5030a7e459c42f90bd106607045778bd711be10e43968517097e49822ffc37b0b064a2c0f78af1292e0a4c28ed343058a01ac0868015083b02946738c5f0a5a3564901937286eb0fac388837b21e64a2c48c891515d20a4c14b8b1307be0dd432b9343058a41d403588eb122d0dd6388873b0e6e0dd437388130f3a1a1c34282c90bfd0a5e879865f17924c0420e873682f31c441bd853f0236140c8b3885f20fe)) (q (ReplayFast.packedGroup 6 0x42f43fe922914ce195c9a18929058a160c11f8103251623ac93943338fe213b41bd829306ba0b541ce8aad15b22b4456a837306660b249aa822920322b1c15f846b05810e761bd829306ba0b543f884ed073a2aa456983330e2208a49bc8e8e873b0dec149835d05aa294c3a587f10a7a0e74388851d0452160c199820509b20e7c08d85032096217442f886110d2218c84d883921e642f48969193110e5044552887d15461424230451d8e220afc16080e30cae3a3c39f84d9073e2a9423594171fe6404c4318255230d0e7629e8293155e2b5c1ce8177282e217442f8863213642f4443851d0a120a4c49482c50de217940718709037a1ac428c872c8b070a4c1ae8d8f03760d9c67493c28a3b2b5c16085098cae1a1a276d49703be279c4fa89ed13e627dc5af837b0236134610281ba895329641648cce88eb2064a7e44678e421dfc1b1442184aa3dd220fc42b2549107627e819a875718dc827912928b50e8e01380190876190406d439f93da0b2426c439d93ee0b2456b43838a661494153845886bf03f40f78b3c86630d7c1988fd91a9d0dd6149892926864d6451b86a686cf509416282bf0bd235a4a56801f26a10d7e1988e99048a3a8a198ceb31fb23f3a191c1af004a378a163c36917e62c12159cb9115c22ddc53f8829171d05e6014801d002a00940bc41bb9b1e0a4c95f835d03763fe4355930f03ea13440d682a908aa2f720ddd2bf2212443486d8053210606ec15440bda29206049e98d8f0526131495f835d05da02f49b582a90b8e491467f89d529aa445a05ec2932292442488683ad21b6014c15480bd29aa2f7214bc2351a7905d60b486d71be205d460f938e82eb0c6c0ba8318840b0dec96141bb88aa53520bcd3d3209905d618691e282bb1a149769416828b20cc0a9911507664fc205dc1810705008e8788011a126046c008815905ea0c8c281853f22ce18bc433885f0d6241fc6ca81e30766008c0d0907924c202ea05ec37b079a060426289d4817702e4149815d0b960dec95f835d14a610ec8b38863110e1fc405d80bd19a6279465c8c6f0c7205dc89488a3158102f605c843b22ce2184896885d1072426c8a684d9131e313ca08863908b2316489484770e12310c2f88e471146045c81340bb8852060417582251bd23742011c11b0a7e00440ac85030646459c31781e310c6221c42e90f310ce1ac417a81c116a61fc45ab837b14a60a4c6c7835d257e008c58d86e90176067c28c94e10d7e1cdc495801f02f6195c0cc934304ea33a412040bb8526070449989350a7e459c431888710be1ed493081b7167202e431c815d0c8e44a438485f10d0a195c9a188230589008e21486f3052e2b8a008d0930fe2008c0088c2d004600440e08b090a7e046c2818323229a2fdc0c08c2922ce217484d88392822306c4349193153e10a43798b7105920e8c606945d07be38b460a85270a5e3854060927717c6346a008c7f10236140c29f8323004602ec1bd810f038200445d0896f12da30ac1498d8f229a0d7426c82ed030210a437984c5117a1c242df89d5222e1864986852f035e4f8c71687868023046c19181a106ea140c29f916710be1ed405e837b10c244b442e915f004605d42b08205002225c45d28973182e2fe45298293292e05dc1ae91f705aa509407180e701ca41bc16282bf181e08a40bc805f05a61b6c3fd87e3069e1fbc198900720061b8423381151ae23a9202fc1550289004622d811b06460684281853f22ce217c1bd8863110e218485e885d21e6426c2568557229a1c4402f8b9512ba256c529801101c606ec83692490cae20b4370872d0d624fdc38440118a0647dc0b78010840b05d42b0811b064606841ba85030a7e459c1bd8863110e008c0c0842929d633fc1c184c505662e945cd871108460812159c2ed0de622f438485f113aa1a2c1648b6c840b14fc8b3886923262184896885d21e62e6c263836710fa2e620bac1a10236140c29f832322ce217484d802302ea081460e8bb917f108168b3885d1072426c8a6941117dd05d608d832303420dd4281853f22ce217c3da80bd06f62174011831d030253ac1c184c502ea21fc69f83ab12e2107a0bac2ed03de2e744ea8c108177008c0e08b0701761fc458540bb8046070429f83230236140c8b3885d12222434388885f217a08140ba8b0115ce0dec149835d05aa4afc6c78a53121e244c431888721e6043c1638afd0dd248a432b9343058a08a467480e302064f0c05d819f28f61afc86e8017028502ee281853f22ce217487986e92452196432d8711095a155c1ba8817056602ec0da84210b1e219a159c2430a7e140c8b3885f217a081442e915f056605bc39683310d66200a163c4290de62b7445e829785922b020bad0f30ffa0a5a008c5030a7e459c42e81a10aae12b4388881706ea217c3da80bd21e647dc275817502e248a430e82b301760042159c5030a1221aa011c7f121260acc0d08a0300464a2c191811b0a0614fc8b3885d21360b1c66989e518de05dc8fb8a1301c6039c0728cc306be2e4c35d839d042e2f1a1cec5610e960dec673877f005a148c2988725053a02dc16280b90cf641e487c90dd02a64c621afc323004627844f1811b0a0614fc8b3885f0f6a02f44349193074632b48378cb906be4982163c37b073e008c501853f0236) (q (ReplayFast.packedGroup 6 0xeb41d88c408053006c01480db03de036451c85a90ac233fc015821905e6088c950839103da37b40ce81e7032d07b600d802901b216a40f7856119fe00ac10c82f325420e4451c81ec8447000c0f783b1075e242494192a0843307bc51c801b0052036406d85ad0b2e313432481ed803600a406c800303de158467f88f5123e25e44dc8829136907a635c88e483cf05f40f7819111b614e42b08cff000626a44dc891f289625e206fc2a501bd078e62681df8daa15920bac38921ed04de10c8e0e804719ec56240119c6600440118b9f03da2f944a7833d07660eb40f3813709222ec471f8af5034205d40f492192286286c41881e315f22f44060843682eb38cc00881ed17ca008c5cf837f026d008e719801103da2f9409b82f5044651a40ef401182ea079c09b802328d2078c3f8801082eb079c09b817500450cf609b87f11c66079c09b833d00462f941c0822303bf2f1471981e7026e008c5d88b9f0ed22d841a281e702b204dc3b48e330046253c4a881df03d22bd450d817706e636cc5e8863d0aaa190c3c1912320a622ec1bd8a50870338cc0f38137067a008c5f283a103be2bd41c08491940604da1d0c33d03ce04dc0118e3317ca0dfe71f8e3303ce04dc57a837f07032ec441481e30c6225221bfd333026d0cf60ba81e72476078c1118137002300441b481c115ce2e944148b948447078c719920d03cd07b63f8813683cf07b41b8905503cd07b609b87f1026e0dfc54681ed03c61da41c041ed83da2a5429e833d068a2a6c09b80111512088c0f388e911ce13445fa8a61115e2a1a19ec37f151a04dc0f68a9500222a2454d86e90a060e043b4833d03c50e06111813703ce0254933819d22c607b454a801115d608148c284c71cb6087a1bfc13703da2a540088a8915361ba40f38507067a2d6c0f141ed844607b409b90c71a8e1942111ce4b03cd07b609b81e703d2357409b41e783ce2a6c7198a9503da298409b80111512486442e838083cf513c0f341ed9472079e09b84ed03da079c24883eb09ba30e20f6c4ed152227ac0f6837f09220f6c53080e91536124453087751d920e841a28a89044614140bb887083db07b4276ca9113d62a5409b801124aa298439f93550cae3f441114381a096505c981946f068a078c5469177151d0de632b9392868b046c09b43438302347438a855311ae4f041a2426d83020e242624229a07640f208ec16722e500465e280110006078a008d149002100de25482c480231c9c08e8011000627ac0c0811d0236412c43087d70e4e0044001837914062a1c9558153006e0c1c3a986f328fe2a5c1a18199098e0b24114807504d905167c682691cfd047688894cd140604741c084ed140606841bc86f303020d0c11d8777098a25f42148cbd29d6000c1b485830e1214745cd941710be1ce43da8145110a283a2c1c6d30b5e421414f92bf19ce14260b3939489db000c1b48ae68703000c1c086b1282e217c85e84ec87030e040c086f3068608c438480030be24524284451d91362e32284c9eb152e131c1648e41282d13b629e8a9b0e221cb2268c7d302c2211a001c739000512a607e8b6e88c306849dd439f8a7a1f3a1cec60928610bde7a982ff06020bdc7a243758de2275a001d0f100050cce81181151e6106ee28587dc817b03a46a040bb9dfa331c08a81171db5000e00180bd037602ea194c59d0c121bc4a6842c791ba1d8c7ae42b386460a5e842877f005a0d841788328842f02145d741bb8de608c41c0936c800702ec1bd92a105ce2f1c3a594970006085c14b921326ce1bfc38186d519c234640c8823503750a5e5e39497042e0dec95082e70e9608440018193031a4b046708bbd046a183c38081bba54e1dfc19440bda1261fc405d949706f61d2c05e41438636052c18b40bda5420a4ca12832302861afc17985350b3a16a40dd8ce7017a0aa406b934c8377168c2ce86bb046619fc9a141438056363c9508293002e06b40bd814b05e2050ca3d8199065244a414b8d70817b4f4c10a82131a8902ee05d81bb05662de454180bd17260b1c7058b8e858f14fc0e0944b15c502f6a7a81bb05662a0c05e8b8e8567525c0f69497058e077c0dd87f1017a0aca163c1bb292e27a453b8a7f03be14f452f9417289605dc42e8a8521360a4c33c837b0e420d8c494819f0cfa284c53d423f820604248b641bb9c1638fc0dd42058de250ba0ddc1bb017719dc3b980ba837708fc05e87f106f61d2c9508e1305aa134408d81bb19a22d3c4e98c6683770ccc163928b06ea24a432b81bb169a2c5c5a882c90dd2193491441bb9252195c95082e70a8606841028829130213640dd82c91a7e312c62a86870f4e19d44408c3f21f216bc879860d212e48a2102c4a904090dd614986f106ea4dac38485e519ed0dd614982a926b2034406b83750d4e177c125420598d205dc66789db03424a8417389290cae06ec65a80c10f761a1c65f88830cea1ed441990bd0b5e2214936821d02a61bda0ddc77b254102f6011837b040a384c05e81ba8667281452c423f847e0e04709823f01770e040c086f3068608ec05d84c5292e077ca7593a905da363c05e88bd19fe1c242df89d5222e1864986852f035e38b408693e2847f382c849949703be1fc41998a6b14c629c45378a6d0dd214f4388941710ba217c1bd829321e6) (ReplayFast.packedGroup 6 0x18c45e7433b8de61b44102c2df0675006e3b3801a802308140084297852e0042159c2b300210e0e1c1801087470e8c00846e78dce0042371c6e300210c8e191801082f305e400848039bae004236ec6dd00210a5614a8010834f069c00846b98d720042359c6b300211fc649480108fdf4f7c00847e998be00423ebd35f0021198e33180108cc3198400846518ca200423e9cacb00211f06553801086bf0d7c00846438c8600421c3c38700211eae51b80108c7b18f400847a9a6ce00423c2d2c1002117fe2ff80108b5f16bc00847839c6200422d4c5a90021165e2cb8010815f02bc008477fa68600423bdd43900211dd693a80108ee74f8c0084753a73200422b2c565002116162c280108e9f363c0084741a0d6004238cd06d002118e631c80108c6f18dc00842a7854e0042109c2130021086e10d801085430a8400842a5854a004206bc0d700210a8e151801085370a6c00840d181a20042108c211002118ce31980108c83190400846478c8e0042322c6450021085610a80108c7718ec008421d843a0042154c2a900210336066801081a7034c008429985320042267c0031576133c651874f0e2f3294651871115761d4c0d087dd15e51b660f6835c899f07bc07980030ec61b646518abb190a153c64b80110e3647ec3b387310d62133ca638b26886f1d9c21b46d98ea6000c6528abb03421d3c008914319f5133e0608b630f723c9464744378da200a2102cb65040a1b1421b401b9112152c8b986cf24761c5c36c910300a61c6422487410036133a36dc43700211b662e486d91aa9156611e84d088c326fc00840f3800603cc525433b862e0c644108051067503ce3b18003155607ac98a8ca31356329455d8c850e2228a43a78cdf29be03cc64b8acd164e12b40d0846109b245ac3e48089012a054c63c90bb108a156464784870db60042230c1a1194a1c4498a8c8503d60dcc5ae88ad11661fa43e08c8f08c2004424380e30aca04ea06ac0d500211cf63d588b30e791db61c4858f0ed30e249a94649800619243b38ca30e9e2aea324c00301b219243ab8ca306d22aea324c003193a1de40088abb00061d4c29f8ca50c92325c635944b09b1192629f80d90432140c82581591d3e217c43384d920fe1ac46ca88ab079a192452b8607086d1d4e39d87530e9607043b1c00319391d4e88e874a8e9f0da406c474b80062c9a39dc00315750fb60be8901032e085c0af83ed035306a401647398aaa1c5631887088757432c6a5401b80360eaa14bc01b052d0ace00d82b28dff006c99f423f803608fa373c01b29691b8e00d8a808203006c08046df80362b3a36ec01b1b3d061e00d81868db7006c684429580360a520d3c01b034d037600d80dc8d9b006c5dd46bf803627c235ec01b18491ae600d894a8d67006c69c433b80360cea167c01b059d1a9e00d8bf08d13006c6644687803632c233bc01b242d198e00d89848cc3006c4ea465180363062327c01b1841193600d8b18884b006c2124643803623fa1c3c01b070d18fe00d932c8c7b006c4e74631803644a201cc01b0071187600d8904895f006c25745ff803621222d7c01b17bd16b600d91e68b57006c66a45a9803633c22d2c01b113d167e00d89028b2f006ca65458f8036339a2c5c01b14a9160e00d94288adf006c86e456580364a620c2c01b0309155600d876c8aa7006c983453980361dfa276c01b237d0f5e00d83d689bb006c89744d1803643e2263c01b0d9912d600d91568923006c88d448980364212233c01b10dd10ee00d9086886f006c82743b1803616ba016c01b00590ebe36e86971ff21af21d6c01b08cd0d061f5861880d3006c27c84f300d21dfc84a802c839b0d6c1a040cb8036140406581cd20f90e862e39456868f29e41a38aa0870313c427b8e6286ff38443d48d6a86fb0ab409a437b9b7a36fc29b4219800608641bd89b0868b18fc0084219800648444bb8963043207ec10088f1038224740bb837d1346140c1bf89b722f20dc41a287da86ff23c428181c11d3e24721bec00312c607ec10086cf12750dee4b1836911e10d16358893a85274eb400842198006258c0ff820111e2086448e8369136206ac44942198006258c0fd82011276000c1a2945f02ee23c44b1833d0b56166435882930432268c36f81eb02b21f6c3b388d10a0a36cc4cb905f13350a4e00188f112c61b3c149434583fe08041b8835c867b000c4d3429386d226c2111c43b002108662d58599218e1b7a0f7c649002103660018c048057006c0ff92308053006c6c1854f297d006e001802903de036423e85ad003600ac14940d98432088c06c4293895225a210cc21906f9088e47080288433122401441e78e36309a014c0030052079c2b788f48053079c01481ef0ac233fc1d6897911ea259c4da8925134a08644d481c1123e2d7c4dc85ad0b2e313210cc1ef0b4a165c46d84b50c95079e01490c701b30eb491d81ef0ac233fc4d481e7123e25e44d280d9231607ba0f3ca3903dd00a60f78a390052000e0018010805300a40f840d9a2e226e2014c02901b207bc2d2859703ce121423f85770c96193c14983ad247600a41548219042223d411181a1123d088e4698967133a26945c589988433006c2cf85972872186478f41ed852600420f3c0d903de16942cb880523f619bc32540d983de)))) (q (q (ReplayFast.packedGroup 6 0x15dc423481b953a32ac0808aff0342152c87690c7180e4694604914317da0604379916b25de5112080c2190a9607840be90ed11b64bbc8ed81610202291a3f2c21903b11ebe8468d708ccb0bdc18a80ae8ca331fc0748b1e8c9f19bc08584728bfb368c65345cf83fe0a7c328444d833213fc384437f83e20b5e16b8b82859b000c4f74009801212cc93581ef06fe12cc2978bd305990dfe4d684b3001249ac0fd84b70c0e1982004c5cf00120c341bf40098b9e0024187837f8a5e0b3629682a306c900fe13382cc80130a9c2e7844d07d607ec277837f082610443328cd70bfa00246868d23007e083434d92f3103634b410190b110ed00262fe82f5001200c46b58e11007e06d43d745fd9a62002470f437f8b9e193c3f2837f0bfa002469847e589662ada327c5cf000614bc29684b30c9e17f410882a317020d9416f87e51a3606d46b547e58012347c133824d1a5234bc68a45fd86fe00242fe46658b9e1f942fe86650b9d1f96698866580120dfa2fecd0d097e348a2e7c5fd129a13c433285cf28d61cbc38546658bfa25344d6464f9afe06d469845fd92be52ea279c5770e151136279895f03de12cc25b84f3285a1994327848b085e12cc6cd8da5089a357a279c6650c9e122c246848f09e6065c27884f30626066c2fe87088ccb193c2478003091607c429687c08c9f14ac28f82a708b118b6022802c828712040a1814b127602ba267c27505850e9e13583a689030c6c49580ae82130f9c084846e80e713cc27784b900e5046e08d8c0087bb010c025819c815f000c057411983c22bfa057c0af0c822ff2083c1ed184d02be08380af0ee2300a083c107099e2bfa083ca9d020e0464071866f28de217484d81a10ee62fb40d891b718120dc40f6864e823306e445e946f10d2464c2b3810f153a07c4060862d27a20462083c8bd28de21745ff93fd153902be45e8a9d117e300c0e08aff03420f745ff80e9015e2ff4a00810709be284a057ca9d117e300c0e088bd021e07c40578bfb091a3eda057ca9d117e300c0e08aff117a0f745ff905d0cae043c29f944102ee02bc5f643dd917a043c45f8a9d180607040f883dd09023eda1eecbfb117e300c54e81c1117a14fc8a38861225a141c337845b021e07c434081ed1f123eec7cd88770c3e1f9485888550fce199482b82cd07ba502245fca9d117a27345fe80c1117e12143378889201e30046a48d0a917f2ffc45f89cd17fa22f454e91530a462d8c3e08afe917f2ffc4e68bfd153a2fec45f911d15fd22fe1ed88bd151644ec67a807502a605bc0cc48bd800622fc45e8c02917f22fca3388b2917f22cc00188bf180612740f28a9d15fe46c48fd91fd1812301c4148bed118707b41c492be917f000c45ec8bd068a301a45ec0032362302454e81c115fe068429f821910521f3c5f68371030213143bb85ae9167000c51240af87121dcc3bf8231047602bc08648a3a17647c42e944ed843213b244fc0e30e311da61c4934e87270e4c95945838e6a160a289c1770a25130639a84c08e2b1cd438a40298ece00a211cc6090471062e0c58768834703dc0eb405f8346017a421c8430431224e0919506912301049d5482f83fa20ba39ac7350431223698d821886c30e249e9848906c251ec17683b09097080435583b08d67086435944af843212ba10fc243043d069e32281a68bfb09ec2fe483ba62a20ea27bc4ef12fd109627b8424906f0ed4418843282270ed40898117022a212c83b4113906e044c6ce4513911a144c28887dc911b156c374882d1781203640685ae9107148c4b5487f83da0b0a406c59d0b22203243ec29d005901ce039802c90e30da45c3486f8bca374a435c36915fd00ae030802a90cb3e4c78b81151d0921269e68ca682230444002484780ee0a322c6c4fd232a1424324458782220a32238cdfb13dd091673b8e7b048a39d216cd19908e10b5e0e08a78801b42c42c382d705b200342c68290905f0294035802c904314e41b24819986e070455045c3949207044f7440b8b86102a402c0611b811efe33e84d8820f426c42e87bf107e041c26d91d48fef53b46ba81988feb4c3c7fc94ee8cab195442790428fb71bbc62e47bd91b229041da8a428f1712443aa452984b23ac2061c117018509a655f8abd15662ae42948ab484c7176413482631f91113600184bf018b031464a443f889a10fa38bc0971a5509a613485d88df33e4c77581131e2d194625a943c8c9f19b4162464982c200b22d6c4ed06951366377888c8653164419444cf83822a72019c033040d044637c8ed702223bea260c4b70e710cbe318908e845b070464f4205912213020b1c6ed0de21b6a065c0030196301455d8dfd0196301455d8ca50e36058c26c86e9040a070459381a102ee466c1b987bd0fee192489b8c970a060cbc3ed4205935608120b1c0cb180a2aec11686b10d9e325c0ac8162845b032c3248b6482c7325c43384ce81972aec65289ab01962c9c38b8163040b1d8c00d84ce82c7068419d84d906e64abc6ea40f38de60812065cdf7157632944d581c10ec603cc267883509661b5c6aa805302c6193c3e081ed0ca200e429884fd09fe16b406580d10459193e55d89ab0036328c0d586d71aaa0ecc41a81530a96193c91a8c8501821e2c91088ac8f171fd426c81ab0f160dc43e0947b0912) (ReplayFast.packedGroup 6 0x2df4462887524022e142518b7f21d221c2251c0030e22152420d8a99078e20c45c084a30871231600185bb0bda1264243849d16f62dfc2718b8490eb000c439c1e510e32b7c00185ed0b762e1c3e3c82906d2235c8d78b6a8b77000c8d28b888a671dc416344af83da45041c485310a660d8a1d7c54b25ae1a742bd43359f32372c79b422d800608b455e41438006231206fc641058e1dc4057821903da0aa434c863b0d1e18cc19a8d57259a010c29c877305860b141c78349095e037c0a18585046a0eba2c2c84b087512be10c871d075e1a5c987888f08750d260018de0866b08640f68663058e1a3c31d8699055219043b280af244a0d243b982c3058a05041d7870928d612bc17b81990d560cd2257c18d1ff216142804349858e1dc4052834907ba06740cd80db02f612ba1a4c0030246224c2dd40df8d3a1a3c4dd813d0276037c6ab8564858f0d2405782c7068a1f0a163c2c70f8e1a6c81947c78432198c38547c3800621c42f6c00314f10d2610c86630bd900062db834910e621d485887c71a4e000482042c78432198c319863b11ba02bc3e186010e161c1c42581db058d237600182190cc617b49ae8051008e237408785ba91bb086433182a7054617b49ae805111ba1a6c38548dd9e16403405088570fc61e7ca3b8f6088c30a641544121854a048416141e38dde078a113c5eb044e1274097846091b753b4154402387ca008a46bc00316e5234e0c0817b05e523360018ab30382320a465c17f21c923260bd815f0331137626e8730918f164ca5848c598ee070455848bf8382323245ec1ab071e0d8a30ec61d143121a622782a890ab0f946dc481b94f22e2458a8b72900b2a745128aff17fe068466647e5860e0c047ee47bf953a070460147bda612315c97a4011800646940084751829a051c18c45c18b82212a2cfc7210eb2440c2e3859e89630e449e9859e84c707f4969824b1271030e13184b08063028401880c28e3f20749f746a7a4ca4c0a2edc5db02d91a1e03b8eca8ce3134417183168c93188c605867e8b3316642d3864a80531d9c01445c385e60a6410d802c8b672afc550837314c9147618693ea8a1b06845dc44b19d7612c474941bba89614340dd451382ce192223bd0db0c2e42d206cc0af01b10de63b18a4b191e1cfc59342fb9a76283217cc2f91eaa0c1c7ea42f985f60be47a4435f993e2af40e08b2906be3244074851306be32446518abd193e0704594905d0cbe0de4653435f821e0d7c28e84771875147664f8abd0a7e0d7c63d914710ba426c0e08b29034206c48db8ca706e21efa23bcabd193e07040f884770df60e5c8b28d0e88ef1de45e6435f993e328c55e81c11652068408781f10a7e513c65387792896261c7db8c3b10be21a423b818124de1ed48c98c87170e2214060835f02a64e9408f45138e3e30ea251c4ad0366117205ac31505ee0362059c0b3016910d606085470f6e42ec1da8434805322ec01484718d8a1b6a17ec4711fca0bf47e9447186120be4815435f8592006a105c39127a61c8436186790ac646bc0f686d906c60b9c29794510ec20874105835f0eea0afc2b282330dde52b2105c7210f82000c8d281f080d311c400d8a31234a45e45248371178623644f784a3292227fa00dc01b11b2082c03492f71449082e25189ff002229244f7853f149e512c518406993de006c46c8c811bf5006e0088a492096217484d84bb149e27bc25181f113fe06c454f8a30802301a4468801111b223e400d401193de128c4ff8a4f11a21d9c1058a450a26290487a8a4b0cbe2c540088a308a27082c52284a30ece27fc527850507b6144c5188b651fd61ac42f888f703de290a105cbd9003623642a7855f11a21d9c9c4820b14820f3c3de8a431c9214745188b651fd6060436292870db5147625189ff13de293c90c8845107a42ec0ac8a2487971bfc9a2802c80d327bc5268369144a0f2c5278a4d13de01a4251d11d0b850f2e8d78a3082034a2c10b93b50b1d01a641489fe8037234400d40578a9602bc06c8a9d00d22ffc080878900ae28941e584a317fa046457f81e1218e301c1e387e51811128e2b5848b0b660f0c88581930e06105a1e5c06917fe152c0808789144a2a74107905f15fe2ff408cc547018244ec9fe8153106233f2080c0af0432006c0348bff17f602bc06c8a9d180e04040f593b317fa138c1e54101980e2fec0348bff153a152c08c810117da128c57f88290795128e60380af01b2469460487110dd2291c0718670823328945ff80af17fa128c2bd8b63023104061308a25180e01a45ff80af01b22a7408081e115fe068469f83cba34a3022080d16b0de636dc214809a80d30864057801b103608640808aff0966157c42a82610796064c0c88805213e01a45f687f30d8e1a9a1e5c85504c2040457f83cb00d246a45f64069980e2a742a584b30432157c4148c090e421bbc27b89bd211614040d68068879732ac512881b10aa22f413084790abe05840c687510796133428e84b30432160c343451d815e03645fd84b316d617dc03b8ec7250e14723a8c42308f2152c10c84590ea21b9c6b98fc1283d22f62d983c303264e1a42ac54b015e157c42a847f09664f0486a930d1a01215654e8cab144a040457f8c071036152c6e28bfb034202bc8d28c0922862fb42148bcd16d6)) (q (ReplayFast.packedGroup 6 0xc6a4438580060e124acc00328bd25460018df690b3000c42c494f8006373a4a5c00312c92526001896083e3000c0f84947800626ca4a2c003135d24fe001899e91e3000c47848d18006234248ec003123924ee0018c3c9273000c61d49378006322249ac00318fd24ce0018bfc9263000c58f492f800630c2496c003190524a60018a30924b000c524492380062ad2490c0031915247e0018bfe9237000c64749198006324a48bc00316fd24560018b209227000c619491180063232487c003193524360018c349217000c64a49098006268a482c0031921240e0018ca291ff000c64f48fd8006326247cc003190d23de0018b6a91eb000c55c48f380062a82477c003156523ae0018abc91d3000c55f48e7800623ca471c00311dd23860018c0691bf000c60148dd80062fb23bcc0030ef1235e00189b691ab000c53248c580062c32449c003165521ce0018afe90e3000c604481b80063282242c003186d0b6616c887110e6206c34684850a42465423648758d320b1a16cc87110361a64163881b139a121434c868d05b215fc449852108da13ec0f68d61055121ce40d8613090a206c34c868d05b22734966857f024e148423683e7201e026c023877490e3121440d86990af1206e3b891e08f8f07f40fd87c39a6e0a0402e42e785ce208200dc00300350026259800921690c2e94783a10f863dc41858f348f870c241838f408f7350f43ba867306751d9601685390aca508a3adc003157e070465046c3812a047235cc4d1115519e612982651fe515ae20b811c8133026408e44e98ad604720dec1a10a7e4b540de84df09d249648b34615855a0aa2046c08d243517b62bb8ece8b7719e42d74437a18604720d1c24b00b9053e0f6872107221b640d18363029e0eb42b28436894703049fe83b5106241da21bc21305510d36154833b8b96192a17dc2110fae0e7418d829b0d9907968b2805c83630e3c36c41438732274208ec00302860474558899723f646948638c7d078a31e40d881e5090e04ac58e82fb0cbe2c5435c8c2e8363000c08e8143078a469463e8767156229040d88bfb0aa207bc58e8c71179a0e9461741b1800604744cb84370287000c0a18b1d223a04720a1c00318f62ac41b48bfb000604748d28c7d1562000c2f6411d8006265c08e81b1185d047608e8143235e0b1a0a1cbcd023b000c2dd86f302860d343bc871b07122d2c19d842903020bac251876d023a02240cc8d4d0a3a1dd21a6c0030de60d345588143163a068429f89970eca1d6c63d8c7d0f9e0dc421491af09462fec11b862f18e9046621481188bdb20a48d78c2e8b77000c4cb8ab10b5a0e5c63d836921de2fea251c003168906c600185bb2136050c5588b1d0362128c63e45bb800621741a689871561128e00186ef02862ac458e817712860dc4a26917905f631ec2868a4103a64efa1d7c61306ff0844143434d800631da17dc00318e50b5e2fb9408832b1314359405d800629e402e82d715be06845c18195130e217484d82fb22f20dc41cb93f485f7000c0ca86ef00ba2e0c53c853f05ae2b7c17d8a0d0e4251345cb8b7e85f7000c5c3893914f206541b48b6b03a71c841c881e304161b0c0b28acd0b1d0656001805d170629e449c81d3032a06048d78389098a2dac11b8b810c5e1acc5c3423796960bac0c08389098a1bcc08e820f0eda0224631420f8006148c2448c650ef208da08ec1810e3604743b6419580062e2402e82d715be06545c141d38006017416b8adf17062e2449c837f023206560dd8b72823306043e486f307122a7c262816102ce343c3b68523246a122202ec00300ba2e1408c83c5170d046600185ed0b7604643e38ade8233000c2f681e102322dec438805d170a273417d8b7d075e2e040ca83b50ee20e6c0e995071e0d046600185ed00ba2e1487a8b87092e16ec90087710c2207847f58adf10522dca02ec00300ba04641a6856b0946083c5c344a3894647ea1a6c00316fa128c08c834d16fe185456f81e102fa2dd230ac0030bda0684438811916fa0d345bf82fb094616ec49c861516e61a5690c87dd106249b230ad28b147605d494282af19b50d3600185bb0e660d32251c003023216ec399847f09162dfc5be834d8cbe0d3456f91af10350d3600185ed0b76128c8c68b868233000c2f68871141a2dac3e1834d08fe122c5bf8b7d0d2a046430a4695800617b45bf8b6b10e228345c08159227618562a88ade869b000c5b591fb0f85017602e80030bda21c48fd8b8706d22dac107857b0a9a0bec1a6420f800616ec2f681e115be20a48d788d680bb000c2f68871141a16ec340820f16fa0bec1a681e10aee2b7c02e8b6b074a2f3446b405d800621c42f682fb16fa2dec50685bb0e660bd466f8b810c2a0ed421a8f07205e054c5b388fd069e46a47ed8ec50ff6206c6ac90cb00ba3ffa1a6c00316fa2dec8638b8706d22dac66f8b8129320ed43dc88a31dd21ac40a990e30635083e00185ed0b761ccc1078767170e0da45b587110aee11e45bf865f16f621c42af834d16e6206c3748adf1a0a23521a6c003141a45ac3e486f31a1e05941b88d6f0d2a119429793a315bd083e00185bb08f22dfc32f854d0e661a044388a0d041e2b7c40d84650de60d341b8936c90e32aac00188710a9a124c439857a90e3000c2f68b870b76) (q (ReplayFast.packedGroup 6 0xde01b80030066188c2d382a90aca355c1d340378c6600bc01980370006188c2d185a70b36164c15486190cc215940698d5707c647fc84f8703111100be31985a30b4e166c36d80030c460aa409282c3025e04c401985a70aca08cc02e803d093200ba01ec05d0ef24e6a019c0030b46169c2cd82a9003e005c25c86db0c6614e401990d30abe1de472a81311b5100ce312801f002e169c41082e50552166c2d186db0c6600dc00183390c4e188c30d806f026204bc09282c30482090c06e803d0a9615c41d08f89208a1f7c01990a71d32203c76940338fbe429c7b9830b006500f615484570ef2127c1f58f1b1f363dcc7c48e8d1e8600f46b240dd821e116c16e87791e363eec7c48d531d1901be2d3801f002e189441082e50b36168c36d86330006043c19c862300de0b0c120824301ba1e442ba865481bb1de4806902302b640f2037c2a90c4a007c00b85a71042053400185290246066a01bc6250b4e0aa40258037003e052c41040378b4e188c154804b000601bc1c8803680df168c2d3859b0db6188c154804b0b4e000c25482c30672189c2cd85930c661d946ab807100de08cc02e80dd0abe0e9c10f87010c32423c41d40dd8c460aa402585a7000612a416186270c661d94119805d0672166c3bc821e805f231c06140038c4a22f4154863916ce1c742cd83390c46000c16082c5048214a4a83882f005e090c30d87e105ea1ea41d3870301ba1f7c8228fc71d564024400803281bb429c3ff8207069e3f8a001c2a90c721c742ec85a70b46166c06e833900060b54179811503260bdc07042d58c72188c00182a9067214a41618d2f254a17642af86330c4a0b541c880cb062215dc2b98ddd208d0c462af82290aea411c7268e150d06393a16ac6390c46000c154859b16ce0ce429482c3048234bc2ec82d50552189412192a50abe188c1a9831124fe0ccc1df4353855218942af86230e1a26b4199d0470ae200067c98fb31f623e140008f6c8007000c15483390bb218e408a859b00220ccc10f805d04fa0adc967433385f20aa431285d90c721c742d3801110060c6c240819b0b4a15c443242f98e060e9a16ac2a90672176431c811516ce18942d3882100960c5208ac71d0b4e168c2cd80dd0c4a0bcc070855f0e3a4a3c93c92d90996332a070c96d11c2237443981a122860e444384003874e0aa431285d90c7203847018b670e3a166c2af80110672189c311861b00064b640258481207e3ad417a82c30482090c16a904709de080c82287df214e0dec2bb8d5b1a0e045471142d58bb2186c2b98575201a41143ef90a7051a00cc7f640e18abe152c66540038b4e0aa42d1863916ce1c742ec855f00220ce43128003002a029441082d505e652ec18d90470e0615cc79880e1022a408a001c5a70552168c2cd80dd0c660e441b886390bb2157c19c85932976000c2bb857321aa0d4c7a6831512da238446e8871105221ca001c5d90c460ce415486390332465406d8cd90b461c740088627017210442368d51051a000c17988030e060cca001c01105f20c540018385022a3caa2ecc639055218cc2d385a30b36037431286230bb21de41c889d08bb318cc31286270c4617645a38fb7117a07c22ecc2a906721764312861b25a20adc3f082f5117a07c47d78f731f124b2444847e18c4a168c61345d985521c7419c86230b460b0c16085d901c6541c1b882f31e9a25b43df88730fda237a2ecc2a90c460b0c29483310f0a01721bdc01123fe0474146837b00ee00ca200c59b0b26186437984008673188c15483390a520e2416245298c724b3219cd37f0a520ce2240c04b0b46169c2cd80a50952198481f4339a6fe017467283a70c4a188c2d3859b0b260aa41b08389117a14bc05381ad05820d74162882f04760cdc19c804b0902186471685650f0d14a61d3805d0e06202a1d3c28700ba030e06183a70bb214a474b475f812e1f8402e41a384fe068a37ec5551b8d073637e81cc87e3406c1f8901e8df319f4a3884a48827104c08e448d891a047220ac0d9059223da1c2c95b02350df609d86f900210ac634e877884570ac41544135826a08aa1bbc37d055a08ae5da8010830b0614a57418382fa060a0d4c49b0239060e0c181a8800f0ddc40987d5216608ac2c4800710290c7e4a681db033101a620a811c80370f7c08e4011802201a400d42cd9c5a0472080cc4d0ea60c7a034c38503e225842b188d1124a0b340d086ef0ebe24a403488b317ea236495783710e4204040f181ed02ca0eb41b1817f297a14bc6b7819a8ebf1bbc1c281f10f9245ac022838d01f64db40a580650e42163a1c2c75f0709257e39d895e92f70ad4154473b8e76032c8bc839101951cee39d896703a6032a4bcc6d70dde340c946473b81b2240c1b4873a92ef4694065497384de032a018cd67006125c681882472001107e1ef94a3083d20160f0857a8007000c40248bf800622fa131c00304c51efe00187be86bf000c1af45fd800617f21bcc00306f1031600180c48b67000c2d9465180061942034c00300d1015e001805692df000c4d84819800620624b6c003153925ae0018ca684d3000c134486b800621aa424c003109125a60018b2492cf000c4d5434780060d1a4b2c0031ac5258e0018b28927b000c49e4961800627fa4afc003149525760018a2892b7) (ReplayFast.packedGroup 6 0x2541c887210ac61a0429f891f172e06f400880e3019e24cc96380b90f71033e9e984b3019e443c28988cb0fdd0bde1c893d317861a04626889b12f10b7617b82dd18a621ca17bc2f70ace1a0415a8779182621ca182d07507950bde2b3923b22e60ecc0a981ef0472058ca37885f24420b9e05c877485bb2f0c15a420f9902159c0f683890db20bac0c5c6f307124afc9e981810a1213143b6818b075a083a16bc09506d246bc43942d587ae4e4a15ac36901290a7e35882978f520172130c617023908e64668930846f047424c8010845b00a43ae82188367106c2a3871108ba2a640d98a14844f125c08e421f90322312049c0930021081e48888bf1226141c74f891482e71c441a2809480af32ec66f809506d2015a02fc17300bd07ae245811c83a71b1410c86da834f074c7cb4163a4d61b3c0f5805502c648cc86d4163a4d601542e892df221a07ac85b81fb061a058c30381a683d749ac0fd81ea8223044409cc139002107ae36781630e11074e74481171ddd072e3f281cb05fe3d220e5c7e51eb107264b88fe8838f1e5497a86450c6e1b3c38a417580aa14e438f415b8a72434c01b414f882e04741f88eae8233071c0e481cb08cd0456438837311b903ee2fb805c81b724541b98918812b036c116896311fe03ec4b58115012a23e406d80fb023200444b780dd169608dca7186410ef10256475896f01b603ec0a789050232004420d809502b6047204ac8eb01b623fc29f856d10be20cc4b780fb0232004404a8b4b046e06040cc851d03da1e0a0a7c8eb0232004406d80fb12d608b44b180fd029e04748328657162a12bc49c414f91d6036c116896312de03ec4b588ff023200440a788f90a0e3a7c49c815b91fe08dc8d788fd0fd623820a7c119002223ac06d80fb12d608b44b193bd282a44f43bc8657162a2f3449c411981b603ec4b588ff045a258c4b7810f03e2046408ac1bb1271036e07d814f120604540ad81ed01b5056e0ad814f02ea11fc0e981eb20c614843c440db82b6053c0ba847f03a607ac2158675069a107c90f80da83d719d41ef80fd056a528c1a641d382b611fc1ef88eb02ea23e40a7890320ce03f400894a3218a017416492b882eb056c0ba896324b6053c48180fb022905d607d814f120605d408ac115120905d60ad80fb12d623aca038657162a518c49c415b82b624140ba90e901f632ac0f581d306e227142fe41d382b624140ba848703d615ec290811d195623f428284ad21d2258c07d896b0ab603f48fc8a9f08de195c49c83d90dd205dc39e417591d644744b181a102b6241408e80fb12d6156c4b7817503a624e4374817717822c543ee86570a221c3c56283d909ee20b4130850511f9074e0ad890502ea008c4b7838903021ddc330417591d644744b1814f023a004407d896b12ba23e4060817503a6152c66f8dc511c20e9449c8bcd085215dc343805c83a7068408e88fd127a0c1447091af127248643ee883126dd05d600888eb11f225740d0814f120603ec4b58947128a25bc08c893924322c541d287dd1062196c32c836d0a2a1c4c40483b72145056e0a7890301f604520a7c8eb05b227343b8890512ba23e4476811d029e0044163815b11fa24f41e781132039053e4e688f9023a1274444814f11fa06d43c9415b939a152c36b9153278212f20a7c8f9111224f468540fb872223ac8d288ff02b608b44b180fb0e42158c4b791b113a20d7c32b867d002224140de80e30db207b40a7836681f71c848d288ff273e4e049ce89030cae2414a3680fb023a079432b85f70d0903ee8d288eb11fe14fc0ad939f0ada217c3da835f00220e5c11689630342060407d85f502a606dc05c833f27d61dd20add1b1234a25bc1af81d300210456475896b02b6004408a89391b6244744b14115a35e04541c488eb0db20bac0f688c302b600444b5865f0abe116c4b78181223a258c0d088b501d25044509883f09d622c439b870f02f20d8c2d4852f0de651fc8b585010f0e01740cc818b0b1a37a4a71857717cd0456475815b002225ac32f811d07b644744b181a1281a46ec41284df05ae04520adc1eb02b5037694280dd02e9056e1038939109e056a103c96b0cbe23aca7b8b1512c5056e8988a9f22d64e842a58226825f08c410880f30b2e08e4338412588fe0472090c1eb00210456214805c81e70a6c00140e18c264b4c108863b0c66223c2c540dd81e60a7c2ac407d8e1222aca5b403d87ce4d8a01bc3b109120b9a017c02f0c760b1c1d180030d7d00be01782c70c7600dc001807d0c22180c2c581fd27a61f1c01e875e80fb00bc163863b006e000c03e858b27a600f47db407d855221bc962866b00ba0484198403d8552048c096803d16d101be9e98296807b1a3415c87c2806f0aa4097802f093629d434d811d026200ca017c0030552035406694e7005e35e41d3402f80060aa406a864b0b92539c7db812f005e120c08e803393923a32017c2a901aa000ca73864b0b924d640178fb7025e049433f8f1b1f363eec7468fb900fa3eba017c2a901aa000c32585c729ce1aba001c623005e000c1c882c48007164c2cd85a7005e0aa400180d3019a03dc1c88296805f000c31185a7055200cc01793610ac900be0018633005e00cc31185a30b4e166c154805d006e1b6c2b287791aae0a34811825b1fd9))))) (q (q (q (ReplayFast.packedGroup 6 0xc121818503b607d6871813483b7003400185c50bca07f4121806b055a0adc9e1835d257e0d8417682df0d6614e40ed90db03ea135ca59833502350616001800d00cb34bc8d7894c8007000c121800d1ece3e3412f8e7b1f2617944e04003801a17940f685bf03fa090c0c28267028a000c1d882a900860194697825b0b820bbc1718697005a10540664267801a07b42df82a9048617940fe82b727860d7400183370b820ec434b827305de1054069882e830b00340f685bf0552090c2f281fd04f21a6c065834105920d7c06680d327361c046728251030a1fe2128cce304ca365a0a2c865027902de1a280ca801b090c44c8251028a3e547c6826b1cf6011c19d806521c64d7477182f505463e04050800d1ad23e5c30f82910fc61e7ca3b80b71e6d00367c080a1008e0c74455836f29da3e2c79b800d0f2e51da0a2c2431132051413382651d0e011c9ae82f521c63bb41518f8704a20b6c79f80b7861a02da0a2c2431132438c12881fb1f463b940a2804706760194151935d06a60b443418fa50bd235a431186b886a73e0c25587e684a30d4c5348fa304a23dda1a9cf9508423e3219dc899048607b419d82c90196011c319835306de02de1ae82b7016d0cee44c8047048601940f681fb06760d741b7853928f60d4e2e587148677090c0238065013636447c08d931f2a07ec15b82b91e223e5c2ea828f1f261f7c1bc83530f3a42b47c885b5054e4d74771803b077a10bc2fc86811f36537c016907510da07c43b383c9067502de0fe82a7026a0194023877b104214e429880b7093b4a2c016425b86ba0e2415b8d2f026a1274132825b21c63daa24ece7f04b2438c73a449b8d3616fc1a0449980360d7c1c244978d8e198224ac3270195124e1858406891f46f439641c3a38a032a05ec0e9017a48ac0e1448b823a071c034448783d615e2236c1eb0af50f5e1eb846c890703f423344818eb219f4321447f939a032a23ec0770bda0a32239c0870ced0cfe44e850101360cfa237d26b1c1e439a233c01b06be11ca22ec1a90ad50a5610d8211052910b609083eb0e5510ae32080ca883f032c1ef9200882f17341d1441185ba1402207d1b101951036049819a8813024c0ce4407847e0472087c3e301fa04e206cc06923d60e12065c97312be032c37789770ec60364481853d01961d2c390944d172e246a04dc10f0135101608788788807043c25043ff821e35da1dbc10f076d07c608784a4821b043c086413f821e07c2008c13f002104ee09d8010827b04f4008436d86da00421afc35f002106a60d48010812f025c0084083810600421fec6c30021035606a801087e3125400843eb892600421f1c47d00210f862438010825704ac008413182620042091c12300210f7e24e8010825304a4008413382660042045c08b002103f607e801081f303e400840818102004207bc0f700210336066801081a7034c008412d825a004203fc07f002107760ee80108113022400840f581ea0042093c127002100be1a2802e83c722340f141ff83fe170a1eac4f50c550f462a28836879f151c25143cb8e6a1ce20c4c6f303110f26392842c878714ec80841138a82044a1d6d3d3075902360e0808c84c707ec13140b58cca02d21dfc67b286d026e1f5809a876f0fac25343a387d60f521d0c3eb07a10476207811c870b104408e437b880e04721bcc40902390dce1e1811c86db123c08e435f890604721a9c40302390cfe1ff811c86670ff408e43278c22047204bc09702390c461e4811c8617181c08e42f7880a0472173c60d02390b96206811c8107020c08e4087810e0472048c09102390b761f1811c847f0f8408e420f84320ec20c4c1890dbd036606c87570195036606c81ef12ce1cec06594710c8607c437c8fb681b3032c10786d101b1083e17a84ec83f307b41b241ad84ca06b20bcceb71d8a39bc7698eab1da207e41d486a50b7205e493e41ad9e0240a481b8f29201240bc81a885703f236320bcc65d0f45033e1728882811b14fc10780cf05ba025417381a10616032c11f83330cae19bc3358311067e0bdc20d8bcb27ce0c9c97f856d01c60474914885d0936235c84d883909c20ce48e0870f03da0dc41ec836302f21fbc04681ad0e2e184450e433f819e0c2c32080ca8667033c16e82e70616068404a820f0a7e0ccc10782dd012a0b9c067830b067e0c44065853f0c820bdca1a81a10836227c4a0433f847e033c16e82e70616032c0d08095041e14fc42d80fd023a141ca32885d21360ce41b8871886731f3c8db893a847f033c16e82e70616068404a820f0a7e08fc199c3710f9e24ec87091b6847f004406782dd05ce0c2c0658095041e14fc11f831101d215b447d885d02ee4ff4320892e847f004411f865727a6032c0f686d90efe4afc162810300d61584259864d01be4b2c37f814d05e20d6c2d7423fa7a6032c04a873f062219bc1b480d903da1b5c3a982c5047e4432188c9191052244a185c567072246c439d84d90cae19f41bc42e7819e1d2c16e80950ace21ac0b48bf51be22d240f842dd819e2f0c1a280ca819f0b74067923b22e6054c0f7816305ce5232067c2dd019e1a042b387791826025416e80cf0342083c1b481bc85ef24dc414892e837b23748a18870819f1c841c88bc30dde4f4c4e880950fb6195c17b8369289a) (ReplayFast.packedGroup 6 0x320424281f512d2068440d92190fba20c42858515247607bc1d98433125907d60fa81f789a61de460941f3811a242c0f989690cce07d646f8551056907ce046890b068a46c404a881b06d220a446f92f70909031607a802c811b07040468b23018a243c0f98095037624340c091af032b0e240ca41f3811a031448781c116460684484872710520e7c4868371030246bc5a58a7d098a0bb42d78778818b0234062842f23620e448c086ef09b20254a26867312424b1c05c81ed0699069e0ac87eb110a0ff40c3c5030a7e05643f588671b2a098435883b30e1213ec20940e1868a02541b480e1015d060e1c78186822b15444b440ff84c20e9a07cc37103da1c643b4867d0229036e07c9154808b24fc022891f01b64694299891906d2447448289150e36153c8fd876703de1cc431b8935080a131c1d2830b1fd6244a06dc0ff01b6246207fc8bf122a244409f808d153e24848b8891281b7011448f893f0b5a0da44824045808a24540d080ff122204fc5fa89212096217442f886321361ed4443818301b6054c4428867126a1ac40d38811236217c413080cb0d160b2448b40db922a065c3e4816f1226250c0f180da8307011407f813f03e61f2410381e3123103fe0228915234a20f448c81051209011649f88bf03c2376c07f839b008a060c04381f383e6447445f41f382d224840a98915086a24d40d391a523620edc0edc13f00c9069e48c810503de2412082c829235e244a07fc1e1020a03fc6ed839b29be18b204ec2c7044e0c9c35086230cd6134438293e1013a18c208bd19500d100fe2f383e88017013c2c74007800e07dc03240078016032c6f282a303e6069c0ed8003000e07d408b803f1dc23b7c38183ab04423bc43fd8303069d07fe036810c83eb000c0fa41f78d3a37920facf811eea241c77141f383b6002c001805d00ca04d410982a31bca07d40fb82bd0d22188c235874f03e6463c33f85e7082507de34885cb0892058c98641f5826a1a44151821308d60edc2af82bd0d22188c23581f3231e0a120f9c7430e8e0eb46d7836283b7000c02e800b0b960844109813500d6088c15b823504620aca050c44907a500fe08b86831dd9002e09a82a9055a000c13e805c800f000c02e800704fa04d4001805d0c2a001e73d8e61026a084410982a31cf202840038e8703b639dc15d81a704421a0c6938ed5007d001e73082a31cf202840fb8213042201940018277044239dc00381a70bba187c69387df0faa08bc859800b063a39f46598e8303e61a8c35590a30b723a2a0f9d0431ce20c0416d40078d3604d423582bd0c46463c6d58733064a001a0edce871cf639840328003054639e474680a10bae04d4111869d01961a0c0d3846b057a215ca4487df063a1f54191932900b200b40ea810c830b177c1a0414787fa45aa04ec5c9023901967db8001800600047c940418af61de2000c001001e07b41548f6d028e3eb40f987c52162432c2de80411f0a019404e81ef01ae076c7d981f50e920614822889700b2162478b82bb045e3de20fac72b0ef1076e0078f6d028e3eb40f681f30f8a42c443b8f84813b076c0078f6d028e3eb40f987c52162003c0f682a9013a0f742d8409d801e07b47b68f85013a1df20edc00f1eda051c7d6828b03e5000600781ed0006076c7db868f0001076e34c8fb6828f003c0f68147031f11541544147828e07b400782a90056013c919414783da003c7b68fb10b6e000c7c982a90056380c2e48455009e0f4c0a3885304123edc7d987cb0d1e4c3444a81c705063edc25d800f1eda3ec42db87270c6e1cbc2458fb5047e1b0435183b0830b07b41d64147801e3db418483071f6a02c479e404d88161ef2007c02b000607b47c2800f054e3bac1be804d01420af415d827b1f563de47d88fa1064a255a007cfb3054e3e4c01581ed1f0a3bac02680a104f6349c7d88fa121621f9c007406585fe3e82026c359002100ae02e80038056000c026824f04ca3dda026c02b00063dd41298f8c8057090c01590e300ca000c0c28f76805700342df8147009a00ac12182a9129a011c4a881db1b22063c0fa83410136018c94341f583ea00320c7c1db001a16fc0a3818f03eb0b947c9418f80563e0477180a11b22051c0268243001a0d042ef818f1f2e0b2c79b41db801a051c2df804d0196090c16481db0bbe0d041fe41db8006013406582c903b63e841268f7883b7051c015800302520b0a0c7c00d00560aa44a689511b0d051e0018e7b1cee093473f404d809a1a64006402b8056000c1518245028e09241278f66828f000ca628f74805700ac0a3818580ca46847b540a9815216c20a3c02b00ca000c7bb4065800601947ba82591ec9019612682471ecd00ae001802b1b1236441268d96809b000c45b402b801a2534001802b0f920c346e1402b801a090c4a685c512a20134a6f802b068216742f09287113a063c0ff83190e0622e2015c00d0542011c4a694df00560df434f88b8809b00344a689510542011c2e282e506fa00ac032814700990196006894d008e0a84172837d005601940a683190e063eda032c00d129a25442e2804d801a0b94121832708ea3eda001c00d00060194121800303ea061400680030b8a17940fe8243055a0adc9e1835d21ee1d3c128833705da01341d885af019610041648010830b)) (q (ReplayFast.packedGroup 6 0x17c8db832d22b503ee049808903da1dea01cc08d00e2025428283690026412c42f8833003a00e406580e101f204040e0887310c244b442e88392136397c0a9815702aa040c08a8075012603ec1fd4115926625244a5810f2352247c46e83db0e9a05dc43d4103811a004c10286b11cbe054c03880950a0a0da4825885f1066007401c80cb01c203e4080893310c244b425d81ed0552040c109808900ba043c2fb83f3123d040e15485cb04321dec1d192130b0634947818d230a7210fa080c013011a412c42f8833076a4fc48e840f9817203542e9893281c3004c01c801d011a412c42f907f0a0a01c42a184bb108603f407080d501a604c41d0820b0ef24c9408a40e18fd2004c00e803901960234282904b10be41fc2a1884310c6221c02e85f701c2232400f81ed0552172c342865701f206648ca817f005a03d483a81390b0206bca0c40f98026007401c808d0a0a412c42f907f0a86210c07e80710626082c3bc870d0e0e1bc41a040e18026007404685052096217c83f8543108603f44a88861225a01d40c8807f0112049c1fc83fb007a0f641da85010de61bbc37886ed0cc2069a01cc01d002602342828071012a0da4057904b10be41fc2a1884301fa0384093808903820d2403f81910072254401e91af251607b429c9373005a21b486982c30cc61a3c31f40e1803a02342828071012a0da4057803900ba004c825885f20fe150c42191b1119201cc00f802d02fe03dc0cc815323a246bc0d380d507e204e2039d1b101ea033431d8139056218cc35f403981260eba00ec013038204fc001805d01c2023428280132096217c83f8543038204fc001805d1086085c03283b707fe00e4a6f8211003a1b9c23040398072004c0e0813f00ca0ffc1db801303820234038809506d221cc0d0800300ba412c42e909b0a8612ec54f89cb01f20ce201cc013038204fc03283ff076e108c2b08071012a0234282904b10be41fc2a1800300ba210c10b885d21360da4071810308d211ac00e8873034223ec99581770336065c46e86f30fa10076a6f81668027040400e81930322004c0ca8071012a0da446f8951067a00e410d821d0136049c096803d00e6079c945815b10da00b20f3c299053600b426883b105d20c62039c6f106b614042f3887e807b12e4295852f284600b201cc193032201744a8831b062a03cc36a884b0f6212e401c802d01360a6406682a8807314b404487c1027d00760ca805d00e202541b488df003a007e0b2821b10160be418d401d80e202541b488df1192004c080833d005a079c0ee89690342082c8d7881b22861212009c101003a05fc00f8013067a00e403f401d82fe007c009810100e202541b488df067a007411d8485007207744b488290416206a00ec08d00e202541b488df02fe06640a9801f0026065402e810112a20cf401e8257122217c4493892d003a00e601c813e803b007400980f701aa01cc09c9287093506560808071012a0da446f81f3032a0214119878483e70594480808f02fa04fc06982fa832b0404038809506d2237c0ca81e7053203343eb41e7804a0cf409f819f82fa00e20cac071012a0da446f833d09390406038809506d2237c19e94df0202000c02e93b5042e00b20b3c071005a1b9c0b28de7115251343bc410180560404038809506d2237c19e83ed12d20cf40388095053204bc3eb848501a220a44968b631036513c488410180e202541b488df067a03f608080fd02ce061e049802a82cf03d40668134820305fc03f819a81fb537c016816501120672038d18101fa01c408081ef022b46bc0d3410180e21b443e9808d01fa140c825885f20fe150c4218833038204540b7817f02f61c6c080858f03420dc477a4115811a03f4281904b10be41fc2a1807110860d1406586d1106625441ab86370c8a1b6c38a830b0be24a1c8e885d3166e391a080c357235e4a2c36887d3112602342a186370c8a1b6c08087150616178c2ef841908360c1410340fd80e2206c07e8485022a1b4419e808d0a8606843ee92190a2a20c40f78357125a040631b86450db610cc38a83b5061503f68d78071811a150c03881590f7e237c43988710a0645340ca88dc80e30d14065808d0202059c038881b0aa225a409f81ef032a24b42429219162a211432b865f1a86120c488407182ce04041a280cb011a07048258e5f027e217442f83b320fe07bc0ca81a70fd60ff40c380fd06e212640cf80e300e20c2c11f841280e312640f688cf058609040388013070a04c43bd419f83821fb44499493122903f60f6874f0db2079c1b3859d0b4603f433f87f0832b06040ca4167811a150c3df88df10e621c42818867229a1ac446e818107120f342ff4101811a150c25d81010f7e237c43988710a06453454f88dc82030d14065808d0976040404684bb0382412c42e90f3153e07bc0d38167033e14640d08741112617ec10f41a7811a140c2a18239126e45344974167811a412c42f907f0f6a069c01541019036154454f8969090a2f0458a8ea70cae197c48881ef125a0e9407e8d4308cd0236046833d121607cc0fa81010e4208241a1864502ce1b2c3b083910b9e309a0b3c6450ac612cc89f8ba317d6059c1e98637096a0e1c110c17f0821082608081f7856a237a080c16903ea0cf41c8810083eb07dc46f8369012a) (q (ReplayFast.packedGroup 6 0x162c759801f079246bc68b85b1278602ea013c08500ba000c0098081011a02440c980270036015c23780c50239009e042805d000602340c980750196004416480271e9e06d477d811f259a1e9479190f30ca200440138013234a20f40228a8b01a503160658011010a01741648e150006023400980810abe0bdc6b88701204502360658011010a0174164801301020a34809867904be3f2c10d805701b246bc0a040858102084404c80fe810302040b4808d01030044013801301022c8c282808505b2273448a893101820ed42728d9d086a1ac403b8153052d0216013808116462474062805d042203cc042860f0c12162a042c91d019e05940af8153042203cc143888f010a13440168715053216543eb86e30172228c49840cf842203cc3d486c90d9a155444740c58026038406585f70022009c0408b230a0a004c8d28893018a220444590f31056143ca0486b5008a0f6427383b52452201c49840c58196004416485f70d15020600980e10102256400980c5042204bc079890d019e1dc430086bc819f004c8d28959025e24ec10880f30e4e00440d080cb1a7e011435d928b0fd21b9c497864b0f6e054c09b40c581d2020402e80f90022031406740f9802201dc0098a8b008a0b6406587a7235e2432067c081019d031602e80770342004c4e6854d019634fc02284790c6a0312074c081002646948d7893a8103004c8d280110202020406580f9126e235c487854d0a0a03a40228479004618d4081805d00ee0316146809b01ae0312081c21101e6191c2c540e98026469407c88d7002205dc1ed850d01d2157490a86e1225a143c02e821119e603cc675858a8103068400989cd0102270c0e28936820303e400991a50022068448783cf0f6e01140a982d9019625543d3829e81f3004c41480e08103004c16c8080813b1dc404e40e1907a0252069c09511260b5c38887fd11890316211864708b201241d14011802604840084081939a24d2008c013018a004c00883eb07c208dc040893500e224dc01389310026034c4e186d7106a35540b588292392372449740d3926e0f6c0138931095a141426a80cfa35e24ba040c01300220f8401391a50102245408289188103004c00883df019608dc1f08081019e0ed4282854908360f6c3c9882702a617dc204805c819f032c0098921234a138c4874081802600441f583df0056004c2a58727042203cc12e401181c2004c07c801101020334069813d01ee07b4900857b0b32033c01640fd87220eb207dc2d901950206009857b03da004406680430a4614940678deb005a02040154011830e004207cd0c7002503863958012818b431c04a408d906a004a038d1a50025017e2a8809480b31e9c02e4039810e00b2013d11d002500762c885950b5d006601380190b62088a009c01300be256402c81c11032007446f818902ca00e202cc013011a12ec02c807103022a7c5a5813f05d60ff40cc81ed25b21474154407180be01c404a80c50119016600980fd00be256406e8485043e068402c81e3011a150c03880952096217484d833906e224ec388885f217a140c945819902de05fc8fb86f701c60a52062c8dd0c5e121202fc0fb01f2017c070888d0026023494580c51126206c0d081770a064abc8fb837102020ff40488087027e03a429c802d11520114a3d81df077e162a080c0f9018a206c07d889302ee023428191f701c603840d092af06e2017c18e8013033207b40bf82c5057e35a4130837e818b038494580fb00be22340388095011a150c38886e9020206640ce81ed105205fc09f89690a06412c956885d10be0dc487990bd24521bdc32b821b018a0b12080c0fb002603f61fe8099027e00aa07dc05f01c22234009817d03320244662819e81f3038402f81e281c303e407087be81f30c740098071012a023407088df10e6140c0d08177292206f48fb83710ac61bbc39080e301db1b640f683f506ce03ae130870881c301c404a808d0c5e038202fc01300e2025402f833d01c205940af819f12d220a440d8c4d0daa0b9c40840e180e207da02fc153063a004c0388095011a150c25685570382412c433862f1cbe217442f83b30f6a1ca402c88730342524499181bd03da205c1b880b90dde1c84a26841908624afc48f8933172e0db422c4059811a054c72f83b300e2219c35881c10026017c1fe8059064e117202cc08d0a06054c03880130382219c3588e5f0766059402f83fd03da1cd407e820b0932032c3bc87070e1a13ec37885f105ce09842c583850912017430d80f3026204ac18694c11042192402c81ad02f1017e09f805f013200aa02fc735083a066c9338413230a181419382e718921de201cc17d23520b841ca809108e5007603882b480270384046850500e202541b481011266004c0e08873034225244a5801d2096217c419885d1072426c25680f900720eec1dc80fb021e247c08191a900be23740de907902ee46dc3908155097e47dc8ad837103da1b7407680eb0dca1bac1fa865723963be43108e2882070234038809506d2004c825885f1066007407080f9043212ec0a987cd10ce1ac40f682a90b96014428e82250b06208202fc08d0a0a01c404a836901c20074009904b10be20cc07c8101126600e407d810f123e0eec0e088730342217441c909b095a46a408a88dd02e2) (ReplayFast.packedGroup 6 0x44403687210aa614da012c63101d5003e2e88055000a01dc86d800903f60a9c00783a308ee35eca1d809900d21aa408884f5232a154c38f400f80fa110422886390c82008c2e88055000a01dc86d800903f613343639213041e22ec3bc88590e4214dc1ce80930052003a011c07d00aa001403b90db0012157c0118373013213a40f5826100d2011408b84fb02da007c0a4943b0d522072011c00521b601f42af85d100aa00240fd83a301061cac011910f03260634153863902221c5431883cb065e1824036872309ee0fa2011c07d0ba2015404183a3000a01dc86d8009099a484c2a686c7100a27348d280cb085a157c0fd82a30c721984012802d0166008c05840b3830207341448355233d02c60438039020211944244025804a05ec197835b0bce0f9408682c28107112403ec00521b60154919807d000a436c2e8805507a6026405980b10e1a1c2404184fb0aee01a2059c099033a066427f84f3008901f600290db0ba201541e9809924d601dc00481fb04c201f408180b10d8e13240cc92131fb6234c27c817b005a1de439080b31041040e38688110ef101f600290db0ba201541e982610206026408a8199016201f438484fb00d206a40d8813e822b05f4022813f0351040e00290db0ba201541e980838132098493387090162067203bc1ef02c5003e00285d100aa436c04c83d30892003a002c00524d61b5c9278cdf17ea05a42e8805507a607ec03b813f07fa0664464844d02fe0c2c01681e7019a03d44364077800a199c935401f803e1c22033c3f709b60fea026d1a500ad00a608c813e800b00244a8810300ee08440148641009a017406582c92516019c0fd8055005a2544004844b08a6110c0d5813f0af200140c980190f7a020a002c9510012001411082dd0e0201a2026c641042201740fd8055251600244a8810300ee00b42e880290c72112402681110c6201b2026c0cb0592254400c804d010717dc80f4077835e2072033c5d100aa07ec016817f033600645d983a280c718c444e400580ba01dc2248004805300a4081821112a201542e8800903f6018c1b68447087a019c1d185370a7205fc838406381aa018c09c402980aa07ec014811a80cf04cc01540638106254402a85d103f6046c29c806300ce045208dc9510012040c40e411583f618e419740838206254402a85d1001207ec1d1808302e9040e320811b0ba207ec2448103047e14d429189510012045427484250616011428041158ba204542e881fb0912040c18541158e361c8408a411b8206174438d872106f612340f581158ef214d429181fb084a1c2a082c6d70e11040e2e88055174e0e8a018c227019500460088030820300442d940ff802225b207cc01104d103a6008834681c300441e040d380222592064c0110191031e0088850818b004447840c180220daa046c011018d021e0088922810b004447a4081802223ca038c01111dd01660088ab680af0044474404b8022239a021c01111c500e600888d4804f161c09c4013855e068a008c0270096004c008872700e200e2009c013004e27340658011043210b4038911d00ae0254424836910d606848a18d3f11ba247c176804280af07bc013404b83de0252021c0230cc100e61b4884903621b64435838910522372014c0f70a71009e01380570025009e00880390196009c014811b126612b403888710366247c00888710236004c88e886b0342010c8a188dd08522a7c02e87a70241010e009801103da157c00d882911ba06041c486f30a4e1404297836280530da4013c095004e010c00889330026153c02c891f009621cc40280290249012e01c80cb012a004401389330086016448f804b0026030408d8081010a01743d3812523f50216013801111ba08b400940818342004434a887080b300442a8887322762a2c3dd815300ea05dc8d488dc8053009c02180111266046c01c80cb00b2004400982190051012e00882190902004a013c027036a02e401c80cb008607b438d80130a9e004410c87670e621b1436d88bb00ba0b2446d8f50804f1c6c00980270ece440a013c013004e270c8d286c50aa2243c5918043074a24341c481810bfd010e00987670101009e009804b004e47ec09890c6804f012c153872f0c8a18dc0ac871b0026153c01c80cb002208642af80271b023d347a8904710961aac16485b100ba010c37e404b8026012c3b380130103153c090857c8097056400980390196344400882190096167c2a88937126206840db87b30ece1b14863909b1072486469a8edd0db65044497818d0fe624d2025c0130ece1ac400882190c6e19144aa84c70c620c2c38540398022004c0578369078a0252013c0110f5a012c2d84019812200e2008c081002600642a6848700221c0c380830b0e6a1814330401f86661402008c0110102004c00c854d08da07ac2af8263004e01748d781ed0f56011400f84ef023a00240c7404589fa0644034401fa516009c00f824b04ae087404385390dce00b42128427067e116200fd3730282021c03440198026020400f801100320272013c09906fd007e065808500ba000c01380130aee15cc008805d05920204970801f047e0c2c37888c106ea17ba00fc01100ba0b2400f90251fd609ac12a8eb31a563fda00fc013002201741648e23010200642af82e705ca)))) (q (q (ReplayFast.packedGroup 6 0x1c1728641076d005e31c822300a6003433e80070006017413d822b0c1202ba00ac01700a60034008805b0c82032c00a87791f363ee4341808500723eec39f846b010d0056029800d00b6001c00b80610c72088c25a8015289a043414c80fc802b18e411184b500a6003400380610006017400a8047021a08ac4bd8855015d005e3208053001a0044001805d294e001c02880170069016e111805300220034031805b10d2190403683b7012207642d5806680db1e3408580678ef2529a031c0530446000c02e82130305014e320800d002204fc029806303de0254033898301c602143ad80d3010e14f41954067801a28e409f4063859e0e649e940538022003409f826f00a307bc3bc4011801a27340f584790022014c2bb81ef012a032c05d80e30962021c02b80d308c61c4492b883f110222c434280510be23faa029c011000e0032028c08700ae1ff40404011939a11e40f5854d0abe18e402980510afa064c0c8888d234a18c43858011041a034c72e405180a618e423c854d0abe088c02886310afa22ec3d7405380a6018c214855f139a07bc31c80530042018c111808f08f215dc318806700da00b48d280cb03d6153402a81ed10d209ec13a87090fea01d42f984970fa2179c16180e3015a07e43878087010236ec02b407583de0ca4344406d82f653bc0b0850106524232033c22329be21f43eb40638abe273431c8021019611e40f5854d001a01742fb82c90d16222c41580870a1e141404d88a500b10086010806280a718e40f781eb139a00340338047054601b43eb805280db032c02e809b0bee0b246ab81851c2d019e297852d03f213bc278855f0aee49fc3e882f5096e18e403a89cd019607ac006820112ea198438483cb03da177c2f8805d04060b24345888b1056019c6d088770fbe429c4488d84802f011c00b4051896e15546ee4033821a07fc0108630802f07b44344011a50e0d02006c1ef001a00440288017006603540368129011600d60f6803480db04d402d80f704260a8c07e405b80fa1f0a019c01707e20fac3bc80d50022014406583e306da10bc7cd8fb91de61a0c0468fbb00aa18e43cd80330cfe1f5409482351e3601ec7bf400d80ba0044028800c80a751ac260401180b6014c00b836d07e2032c00885f700ba0854098822307d601440f786390c6201b202dc053002e0db41f880cb002217dc02e812b04260a8c01ac0fd0722075a008c1ed085e005c1b683f107d60144065801129860212008c131025604cc01a8e6d1db20044790403582620154099803520163c140088ec2806b04c409980cb013e3bdc73283ef00b600d404b807904ca3bfa04bc0a321621e8404b409f875204ac099808d00761e5c858809f24fa3aa204fc7a1013e032c02d80ef008602141699303034a05c442e88632136221c0df868506e244e204bc28f01e20a44310878e80a7005c0288133074d01460f7809500a2195c2f8801707e2032c1f5836d0d0a222c8839305010901462f8801707e2032c1f583e306da5144042930501a61ada00bc1ef0c82005c02886dd001210b43bc405181aa005c02880130551014606a82a3000a0e0c029808304e2088c32386390c6207bc320801706c60d9415e83910272011c028806d8ef21c2a028c55f0a9a26f41ea889d0a020534016404f87fa0e1200bc0d50eea03542df8641000a0e0c138806d009e005c0288047043646a404b8341232a0e1204bc59d05e607e2027c0d5054600141c1805300da013a029c0f52831013e06a82230b7e18e431882a30ef625440028083009e09c41c1802d00a60c3c6da40838a3e14ac22c405381aa1dec4a8804f00a501b606a82230b7e18e431881ef042609ec13086090aaa044408784b701ee03d401683e902f614044a78e5480a7088c3bd802d06a219843a89286809f22740368138801f17dc0e4400b800a003c005824b001e014c02785c9000a03cc0fe863103da020c0c7864b020a037a029c00f00160014061404f83de071a00fc6a10195003e0028097001e1724005800501e64bd487383d309660c2c02781fd0c620ec43638243000a339400f8181295d013e02a800b000a3f02007c00b00aa00140248053009e0cc4381807680131a84004400b8016001402e827d000a1dd4002800f012f07b40c7400f809217241e992cd012e02a4161400b80aa1724002804f014a0aac0c783d30016026402e400b800a015402780a50016017415b8055000a013c15580f3046a08cc02a85c9000a020c15481fd001e029c06680ab0162157c2a5856e816304fc0a2400f8b9207f41d8802d05e2003a027c04f0092009e15482ad004d029600280b101660a94041818f058a029441785b1024646b2059c455054a4b3416240b1800a1dd2005c00b00ba0e3c11a85c9000a03cc0fe83b10f82001435686a905fa0c5c07f400b801608d402e400b86e207f42e4800501e60ec402e823303da0d7424482f100160aa2057c4b50f1502861d780ae8107380c1544055800a01541bd8379074d01f61bb82a880ef24ac18d80fe80ab01540f68005009e0aa202ac5c9014100a62fb847c804b1b5c20b402380ae01c41e38086801f14e421d40098452032a002c07d0892003c011807d000a174402a807721b600240fd82a70c8218e42288441004a0e8c887863102061c1c4a6894f0ef2) (ReplayFast.packedGroup 6 0x172005c0070016004c04380fb003602940ed40138016001c0628013013a076a009d11d081e005c00f86570025007e002845b0aa203e200bc005010a51bc0384013800a01c4042853b0836002c42f8833002e260c1c781ed0efe038c3c188230025005e002885f106601c4042853b02fa106c00580c5130646bc0f6801901c61e0c18f80128017001c00581db011a021c00280710016021400381db23560052005c005000e103c02b80c500e203ec043801f00da002c04a802100b2152c2f58cd9100a031c0c681930fb2211c0f683710202005c02e4021822653e200fc00501f6021c03880071112408c08980588017016c005401983da0e240c080178eee027a007c13b01720062003c007001e036c01c400f802e003c207801d8372002200cd30310be20cc29d841b0871005e003841e802b1a9c6f9400f800e107c0428005018a01c48b5809300fe0ff404487c902a646bc8e880590a26033414e877a801b239402c4007801a0bd4003800f0ace02dc050801503f6086c039928b005a03dc0bf819929da005c04b8706802f001c002806700ea194c0884015800e003417a80a100ba07b401780150185004e42f883310ba20e48ea83d9023a0ecc1e1400f82420212006c219000e0034064812103ba02a400481c303021fdc455400d80a6029c37a943c8013015c01c808503760202003c127000e003c004823d00760b0c15180a88013003c09681270266001c004800d00b6004c15482c3008e08c43bd4013854618a445585c71096064c05a400f826604b4004805b025a049c099800700120034007823d05860a8c0d1400f825a049c1118133000e002400680750d71003603187728013088c004801700ea028c05540098156007c386805100761342003c12d0446049c00380ab003a07b43eb8075001200ec2c54007824e016c0968007025a049c0f680098446025c15482c31aae011c9ae8141007a25446b840078eea09d415182c2800b001c01b800900821534395800d008a00d40fd800505460e0c22c856b080e109c02381930132198400c81510ef5003602080070e5610ac0048037001a004c007802900ba009c140400f80260104003872b032601dc0e580ff001e0124012400f80260104003872b032601dc0e580ff062a1aac44681910abe00240418661019e0d6c007805c80270104003872b0a9a157c01f8009001a07ec00282a3070609c404184590c72416432384270c6200cc08880470042004c267809a804301042af8020801f10ac01b8007001d0106069803f801200d41518007000a09c445e403580121dd2009c03f1ae1002622a8013234a018402e82a70082034406b80370c8e0a944a980091b8e4d5c03740098c8e002431180130082157c06880d7004200d433d806e806b004c23f82a50c8e01042af800901a2003403c8035012218c437385e7244600ca030c0090c46004c003847f0abe035c01b800d04860b240a786471c2a008404d811d0926006c065404180120ae401b82a70345004e21581ef000e0034020801103b653a41508009006e004a020c0072046034c01b8009001a0b2402e82a704fe0aec4c14009800e00dc1538009103e068c15b80070012475c1f283e70c8e034406b806e801300dc003842b03de002402094510021010615280d101ae003402082c1058a20bc035810d03c20752020c03700c201041318639054e0a943238631006e09fc38482350b0901060f78007006e002422b842b00c2037c3a280410a5a035422284550c720a9c323800d00ba0b240a7819119f21ec403e856e80c3001c01b845508560a9406b800d00c20174164814f1aae098c29c406180c207f40708061806e0a9c15280d1001a0a04161806103a20432070c0d7046614e206fc1ef000e00dc215800901aa0034731838109de12dc70a82c900ba031495e866081ab157c2b1801081a7001c0ed800c806f10ac0f68007006e037c0e580d3031e16fc31c80d505ea07bc04a80d7001a0b2402e80e106ba06c414983890072015c6d6808081c308640a5861d261e176a06fc2a701a50356003901320460c0c3819020806f034c07f81ef012a035c2f8800703da16fc2228639235e0314040863d00ae1ba428d8657011e503c08483e5006d034e069877501fe001c006842f054600141c1821b042209c41b2805d06de0c341648f4f2036038481040d3800e003417a8775054600141c1894d010609c41b181110f320d640e7813f0abe15344de8701233e07fa065c681119d032643a80ca8143028406540bb82e6032a059c68107fd02c63408580813b027406540af8a66032a056c68103e1007600e80ca80831a04020407380e6032a017c02f019502ae16380ca8153037c06540a78b76032a052c64f0195028e35f80ca813f203406540978cc6032a048c6811b15023e34080d2811b2624065408b8986032a03ec6810b4101ee340934c80f31a0475f40758c66032a036c76b0195019e34e80ca80c71a4c065405b8d1e032a029c66d0195014633480ca807719ac06540358d0219fa00bc60b0195005634c80ca80231a043bc4007889e191c0f78053002200341118639002a001c09a94a705ca1a7c3188051289a0eda003c053002201542178017000e11ec23580511f5e3bcc7dd803b019207b47c44007800e005200bc015002e001e0298011001a)) (q (ReplayFast.packedGroup 5 0x841c8820b020d00260008057001a0d2a003c0050002015c3778065289a00ca002c013000a0254042946f10be20cc00080570dde001c0328009289a00c2004c0130002015c1fe835f010e0f0c1d9943d0826195c2f88028800f004c042946f0002015c37787210ac604fc003812b0722082c076400780260ff4431888710be20cc042853b009e01a41d985f108660f0c00e8419010e195c01140058002460402b4001800202540038733223e431c0048c81153d00060098007223e1c9c2a287110072004400c80010ae200141f0800b0e5a1ac40128055221100960098007223e00e40088019000200140928059153e02048a192190a2e0f42002c013000e004400c8001223e00e43998027010e001402c8a9f10820204080802f046d00660098011000e447c01c87110a8a15fc96b8059153e020486c88ad217a1cb4358870d230a2134172819a80231c9c003911f0e6600440328da700120604379802b006a0b3401840078032048406280250e36153c41e91fb0ece03fc02a87310d8a1b6c45d805d000e09b407440258032031c09080c50096010c04a800b006e00940404037802602542a287110e5a1ac40c080dd08522d9445580ff0aee0c7ca13919c804b004c2a288af0642450c90c80c101ca039c28b81a51062202421c80bf0f01002e00980950e2222844539219004a221c040808703020e24379842900ba007c0f6800b12a6005c166401980260214a37885d0076006451c803680771ccc00491af03da2d2c17583890302131435980110316538a006c0130d621b3c0064037804a021a015c40d0055008e1af8436800f20f410c87670a9e00dc3b78023000e0b9c18584dc8047008c2094037907a08643b390c70abe06448928e3d0ad211c2011d3e1047e1b440e94003a986000a002c0050046000a01ac0050166000a019c003000a02c2018c003000a02b2017c0bd000500b600280d8805305740014027811e000a012ca9900050086002807b0005007e1648002803b1a1400140178bee000a009c00500e10046008800280171a2c00140078d8a0c2c36d4003800a001c207807100ae002c00980870006020400b80bb0062007401c938d21b1007688e8017800a103c02b80710026021c001801d00720064042853b002e195c20d800b0aa20e3c04a946f10be20cc85e81ed0efe1e0c162882300ce123a00cc71100bd005e05b8005081e015c00180810dd201c400980870836002c04a80f90e224e0c0184003800e000c00b813f235e02ba00bc0050026005c003800b080612540338fea802f0784001d0cd0116000a009c0fb1472000e20780c5000e04fc00180090032) (q (ReplayFast.packedGroup 4 0x48668038800306e400380850006000402b80050df65134043801308b600240a380150066038c00740098062076a001c013001600140008057018a06040018121010a51bc4318887001202547129393071a1ddc07f865703d200749f380590be2021c45586d305a9000e0008057000a00340058007010a000c00b81e4801b007c0f2400b8002015c8d28013000a000402b80c5010a51bc42e885f107220cc006813f07fa0604005808707860ecc1cb801107b2470432b872128a5004637d8563272e149c20982e718c1002e0c086fb0ac6006c847800a801b000402b878d002600140008057010e106c1c5400b83020ff42b1801b06be12646779397005a0c4429583d6800b000402b91a5000a000402b8563010a003400586ef00320044825805902fa423a00cc0130016000402b86ef010e0214a1f93e68023004c043808510be20cc1e183b310c6221c0008057002204742098031025204cc1c940118002015c06285f106160b9c00e84910cae050a006c01307b213ec27e8085000a000402b946f10ba20e400580870836117c8e080e30cae0e64a508754801728e4002c007000a13ec000805700165134043400b810a0f6427d80130002015ca37885d107250fc8e0400780020132002c00100ae469400080570e42021400280070012) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35010 : (runProg 6 (evenMask 217) (s35010,get4 s35010 0) p35010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h40 h64 h76 h78 h87 h88 h92 h93 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R Z7552 u40 40),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4777,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R Z5611 u32 32),Z1869,Z1869⟩,⟨(R u124 Z2659 124),Z6442,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z173,Z3826,Z173,Z173⟩,⟨(R Z1038 u88 88),(R Z5084 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2081,(R Z5762 u32 32),Z2081,Z2081⟩,⟨Z2840,(R Z6771 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z341,(R Z4172 u78 78),Z341,Z341⟩,⟨(R u30 Z1319 30),Z5240,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R (R u107 Z2241 107) u108 108),Z6018,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7000 u64 64) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4496,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u87 Z1603 87),(R Z5376 u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2490 49),(R Z6230 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R (R Z7320 u16 16) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7676 u40 40) u88 88),(R u65 Z26 65)⟩,⟨Z931,(R Z4812 u22 22),Z931,Z931⟩,⟨Z1913,Z5639,Z1913,Z1913⟩,⟨(R u49 Z2700 49),(R Z6488 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R (R Z5128 u32 32) u78 78),Z1127,Z1127⟩,⟨Z2097,(R Z5782 u32 32),Z2097,Z2097⟩,⟨(R Z2891 u88 88),Z6801,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨Z1362,(R Z5270 u32 32),Z1362,Z1362⟩,⟨(R u109 Z2315 109),(R Z6064 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7102,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4564 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z5439 u22 22),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2514 113),(R Z6282 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z4859 u32 32),Z986,Z986⟩,⟨(R u118 Z1975 118),Z5676,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2776 118),(R Z6608 u40 40),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z262,(R Z3992 u22 22),Z262,Z262⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5159 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2176,Z5849,Z2176,Z2176⟩,⟨Z2971,(R Z6863 u40 40),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4329 u22 22) u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),Z5296,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2334 45),Z6110,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3238,(R Z7186 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z748 u16 16),Z4632,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z5468 u22 22) u32 32),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6330,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,(R Z7405 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z5058 u22 22) u78 78),Z1004,Z1004⟩,⟨(R Z2020 u40 40),Z5696,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2801,(R Z6715 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z299 u78 78),Z4044,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1283,Z5203,Z1283,Z1283⟩,⟨(R u43 Z2216 43),Z5964,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z489 76),(R Z4429 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5319 u22 22),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3299,(R (R Z7282 u40 40) u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u76 Z810 76),Z4729,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1818 107),(R Z5498 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6384,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3522,(R Z7451 u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R (R Z7596 u64 64) u92 92),(R u1 Z9 1)⟩,⟨(R Z905 u22 22),Z4782,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1876,(R Z5616 u32 32),Z1876,Z1876⟩,⟨(R u124 Z2663 124),(R Z6450 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u76 Z178 76),Z3830,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1042,(R (R Z5090 u22 22) u78 78),Z1042,Z1042⟩,⟨Z2085,(R Z5767 u32 32),Z2085,Z2085⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6776 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4192,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1325 30),Z5245,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2299 45),(R Z6028 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7024 u40 40),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4500,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5381 u32 32),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u49 Z2495 49),(R Z6238 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R (R Z7331 u16 16) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R (R Z7696 u64 64) u92 92),(R u65 Z30 65)⟩,⟨Z936,Z4832,Z936,Z936⟩,⟨(R u109 Z1930 109),Z5648,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6508,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5133 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2101,Z5801,Z2101,Z2101⟩,⟨(R u113 Z2924 113),Z6813,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨Z1371,(R Z5275 u32 32),Z1371,Z1371⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u30 Z3165 30),(R (R Z7136 u64 64) u92 92),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4572 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z4863 u32 32),Z992,Z992⟩,⟨(R u118 Z1981 118),Z5681,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u118 Z2780 118),(R Z6650 u64 64),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z272 u22 22),Z4000,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1220,(R Z5178 u78 78),Z1220,Z1220⟩,⟨Z2198,Z5858,Z2198,Z2198⟩,⟨(R u124 Z2976 124),(R Z6871 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4336 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1434 u12 12) u32 32),Z5301,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u45 Z2339 45),Z6118,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3246,(R Z7196 u40 40),Z3246,Z3246⟩⟩,⟨⟨Z752,Z4652,Z752,Z752⟩,⟨Z1773,(R Z5473 u22 22),Z1773,Z1773⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6346 u64 64),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3491,(R (R Z7424 u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z5067 u78 78),Z1008,Z1008⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R u87 Z2817 87),(R Z6732 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z309,(R (R Z4132 u22 22) u78 78),Z309,Z309⟩,⟨Z1290,(R Z5210 u22 22),Z1290,Z1290⟩,⟨(R u43 Z2223 43),Z5978,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),(R Z6925 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z501 76),Z4444,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u30 Z1538 30),(R Z5326 u22 22),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6184,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3303 124),(R Z7296 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u76 Z820 76),(R Z4752 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1833,(R Z5505 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z6402 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3546,(R Z7474 u40 40),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,(R (R Z7645 u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z920,(R Z4801 u22 22),Z920,Z920⟩,⟨(R Z1885 u108 108),Z5625,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2671 124),(R Z6466 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u76 Z182 76),Z3843,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5095 u22 22) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2089,(R Z5772 u32 32),Z2089,Z2089⟩,⟨(R u118 Z2869 118),(R Z6781 u88 88),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z354,Z4203,Z354,Z354⟩,⟨Z1343,Z5250,Z1343,Z1343⟩,⟨(R u45 Z2307 45),(R Z6040 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3108 45),(R (R Z7056 u16 16) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z596 76),Z4509,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5411,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2506 113),(R (R Z6246 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R (R Z7336 u16 16) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7754 u40 40) u92 92),(R u1 Z36 1)⟩,⟨(R u87 Z967 87),(R Z4839 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1950,(R Z5664 u32 32),Z1950,Z1950⟩,⟨(R u118 Z2762 118),(R (R Z6546 u40 40) u92 92),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),(R (R Z5148 u32 32) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5826,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,(R Z6824 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z394,Z4240,Z394,Z394⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z6094,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u94 94),(R (R Z7162 u40 40) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4582 u32 32),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5449 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6304 u88 88),Z2522,Z2522⟩,⟨Z3420,(R (R Z7383 u16 16) u40 40),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,Z4889,Z996,Z996⟩,⟨(R u118 Z1986 118),Z5686,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u118 Z2784 118),(R Z6664 u40 40),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z283,(R Z4010 u32 32),Z283,Z283⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R Z5185 u78 78),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R Z2203 u108 108),Z5868,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2985 124),(R Z6882 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z455,(R Z4352 u22 22),Z455,Z455⟩,⟨(R u93 Z1503 93),Z5306,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2360 109),(R Z6130 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,(R (R Z7237 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨Z1779,(R Z5483 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z6356 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7434 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1012,(R Z5072 u78 78),Z1012,Z1012⟩,⟨Z2046,(R Z5753 u32 32),Z2046,Z2046⟩,⟨Z2827,(R Z6748 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4150 u32 32) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u93 Z1299 93),(R Z5215 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2233 107),Z5986,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6930 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4465,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5350,Z1572,Z1572⟩,⟨Z2475,(R Z6194 u92 92),Z2475,Z2475⟩,⟨(R u124 Z3307 124),(R Z7305 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4762 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1853,Z5592,Z1853,Z1853⟩,⟨Z2628,Z6422,Z2628,Z2628⟩,⟨Z3555,(R (R Z7502 u88 88) u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7661 u40 40) u88 88),(R u65 Z22 65)⟩,⟨Z924,(R Z4807 u22 22),Z924,Z924⟩,⟨Z1890,Z5632,Z1890,Z1890⟩,⟨Z2677,(R Z6476 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z187 76),Z3854,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1076 93),(R (R Z5100 u22 22) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2093,(R Z5777 u32 32),Z2093,Z2093⟩,⟨(R u118 Z2877 118),(R Z6792 u64 64),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4207,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5254,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2311 45),Z6050,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3139 109),(R Z7065 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4556 u32 32),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u87 Z1618 87),(R Z5434 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,(R (R Z7341 u16 16) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7822 u40 40) u64 64),(R u1 Z41 1)⟩,⟨Z971,Z4844,Z971,Z971⟩,⟨(R (R Z1967 u40 40) u54 54),(R Z5668 u32 32),(R (R Z1967 u40 40) u54 54),(R (R Z1967 u40 40) u54 54)⟩,⟨(R u118 Z2770 118),(R Z6558 u92 92),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z247,Z3970,Z247,Z247⟩,⟨(R u87 Z1192 87),(R (R Z5152 u32 32) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5837,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R (R Z6842 u40 40) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),(R Z4274 u32 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1401,Z5290,Z1401,Z1401⟩,⟨(R u45 Z2330 45),Z6102,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7177 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z724,(R Z4588 u32 32),Z724,Z724⟩,⟨Z1745,(R (R Z5464 u22 22) u32 32),Z1745,Z1745⟩,⟨(R u49 Z2530 49),Z6318,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R (R Z7391 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z1000,Z4897,Z1000,Z1000⟩,⟨Z1991,Z5691,Z1991,Z1991⟩,⟨Z2789,Z6682,Z2789,Z2789⟩⟩,⟨⟨(R Z294 u78 78),Z4026,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1276 u29 29),(R Z5192 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2210 43),Z5956,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2989,Z6896,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z4368 u22 22),Z478,Z478⟩,⟨(R u93 Z1509 93),(R Z5314 u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6160,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3293,(R (R Z7251 u40 40) u92 92),Z3293,Z3293⟩⟩,⟨⟨Z775,Z4704,Z775,Z775⟩,⟨Z1784,(R Z5492 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2586 49),Z6374,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3514,(R Z7443 u64 64),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3799,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1025,(R (R Z5078 u32 32) u78 78),Z1025,Z1025⟩,⟨Z2077,(R Z5757 u32 32),Z2077,Z2077⟩,⟨(R u87 Z2831 87),(R Z6766 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4160 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1312 30),(R Z5220 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2237 107),(R Z6006 u40 40),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),Z6969,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4476 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1599 93),Z5361,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2482 u108 108),Z6214,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3314,(R (R Z7314 u16 16) u40 40),Z3314,Z3314⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4769 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1862 u40 40),Z5597,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2649 u60 60),Z6430,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3578,(R (R Z7525 u40 40) u92 92),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,(R (R Z7568 u88 88) u92 92),(R u1 Z5 1)⟩,⟨Z883,Z4778,Z883,Z883⟩,⟨Z1870,(R Z5612 u32 32),Z1870,Z1870⟩,⟨Z2660,Z6444,Z2660,Z2660⟩⟩,⟨⟨Z174,Z3827,Z174,Z174⟩,⟨(R Z1039 u92 92),(R Z5086 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2082,(R Z5763 u32 32),Z2082,Z2082⟩,⟨Z2847,(R Z6772 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z342 87),(R Z4176 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1320 30),Z5241,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2243 43),Z6020,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3089 124),(R Z7016 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4497,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,(R Z5377 u32 32),Z1605,Z1605⟩,⟨(R u49 Z2491 49),(R Z6232 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,(R (R Z7322 u16 16) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R (R Z7677 u40 40) u64 64) u88 88),(R u65 Z27 65)⟩,⟨Z932,Z4826,Z932,Z932⟩,⟨(R u109 Z1918 109),Z5641,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6490 u64 64) u88 88),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1128 118),(R Z5129 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2098,(R Z5784 u32 32),Z2098,Z2098⟩,⟨Z2893,(R Z6805 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z381,Z4224,Z381,Z381⟩,⟨Z1363,(R Z5271 u32 32),Z1363,Z1363⟩,⟨(R u109 Z2316 109),Z6074,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7112 u40 40) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4566 u32 32),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5441 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u113 Z2515 113),(R Z6284 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,(R (R Z7357 u16 16) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z4860 u32 32),Z989,Z989⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨(R u118 Z2777 118),(R Z6626 u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3997,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5166 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2177,Z5852,Z2177,Z2177⟩,⟨(R Z2972 u60 60),Z6864,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4330 u22 22) u32 32),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1411 u92 92),Z5297,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2336 45),Z6112,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3239,(R (R Z7187 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R Z749 u16 16),Z4636,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,(R (R Z5469 u22 22) u32 32),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z6332,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z7406,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5061 u78 78),Z1005,Z1005⟩,⟨(R Z2021 u40 40),Z5697,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2804,(R Z6725 u40 40),Z2804,Z2804⟩⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,⟨Z1284,Z5206,Z1284,Z1284⟩,⟨(R u43 Z2217 43),(R Z5966 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3011 43),(R (R Z6920 u16 16) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z495,(R Z4430 u32 32),Z495,Z495⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5321 u22 22),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6174,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3300,(R Z7291 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z811,Z4731,Z811,Z811⟩,⟨(R u107 Z1819 107),(R Z5501 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3524,(R (R Z7452 u64 64) u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,Z7613,(R u1 Z11 1)⟩,⟨(R Z906 u22 22),Z4783,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1879,Z5619,Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z6453 u88 88) u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z179,Z3831,Z179,Z179⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z5092 u22 22) u32 32) u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2086,(R Z5768 u32 32),Z2086,Z2086⟩,⟨(R (R (R Z2866 u40 40) u54 54) u64 64),(R Z6777 u16 16),(R (R (R Z2866 u40 40) u54 54) u64 64),(R (R (R Z2866 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4196 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1326 30),Z5246,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2300 45),Z6032,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7026 u40 40) u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4505,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1610 93),Z5406,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2496 49),(R Z6240 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,(R (R Z7332 u16 16) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z7710,(R u65 Z32 65)⟩,⟨(R Z957 u23 23),Z4834,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),Z5649,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z6510 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),(R Z5134 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2102,Z5805,Z2102,Z2102⟩,⟨(R u113 Z2928 113),(R Z6817 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z388,Z4236,Z388,Z388⟩,⟨Z1372,(R Z5276 u32 32),Z1372,Z1372⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u30 Z3177 30),(R Z7152 u40 40),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4574 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5446 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),Z6294,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3403,(R (R Z7371 u16 16) u40 40),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z4864 u32 32),Z993,Z993⟩,⟨Z1982,Z5682,Z1982,Z1982⟩,⟨(R u118 Z2781 118),(R Z6652 u64 64),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z273 u22 22),Z4001,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z5179 u78 78),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2200,Z5859,Z2200,Z2200⟩,⟨Z2978,(R Z6872 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5302,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2356 109),Z6120,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,Z7200,Z3252,Z3252⟩⟩,⟨⟨Z753,Z4656,Z753,Z753⟩,⟨Z1774,(R Z5479 u22 22),Z1774,Z1774⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6348 u64 64),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3493,(R (R Z7428 u40 40) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R Z5068 u78 78),Z1009,Z1009⟩,⟨Z2032,Z5703,Z2032,Z2032⟩,⟨(R u87 Z2820 87),(R Z6742 u40 40),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z315,(R Z4142 u78 78),Z315,Z315⟩,⟨(R u93 Z1292 93),(R (R Z5212 u22 22) u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2224 43),Z5980,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3019 43),(R (R Z6926 u16 16) u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32),(R Z5342 u32 32),(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32),(R (R u30 (R (R Z1540 u22 22) u29 29) 30) u32 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6186 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3304,(R (R Z7297 u16 16) u92 92),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z821 76),(R (R Z4753 u22 22) u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1837,(R Z5508 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z6404 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,(R Z7477 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R (R (R Z7646 u40 40) u88 88) u92 92),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4803 u22 22) u32 32),Z921,Z921⟩,⟨(R Z1887 u108 108),Z5626,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2672 124),(R Z6468 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u76 Z184 76),Z3845,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5096 u22 22) u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2090,(R Z5773 u32 32),Z2090,Z2090⟩,⟨Z2871,(R Z6783 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z356,Z4204,Z356,Z356⟩,⟨Z1353,Z5251,Z1353,Z1353⟩,⟨(R u45 Z2308 45),Z6044,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3117 45),(R Z7057 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z602 76),Z4511,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1614 93),Z5417,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R (R (R Z7337 u16 16) u40 40) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R (R (R Z7758 u40 40) u64 64) u92 92),(R u1 Z38 1)⟩,⟨(R u87 Z968 87),Z4841,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1964 u40 40) u54 54),(R Z5665 u32 32),(R (R Z1964 u40 40) u54 54),(R (R Z1964 u40 40) u54 54)⟩,⟨(R u118 Z2764 118),(R (R Z6548 u40 40) u92 92),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),(R (R Z5149 u32 32) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5827,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2952,(R (R Z6828 u64 64) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z397,Z4246,Z397,Z397⟩,⟨Z1386,Z5284,Z1386,Z1386⟩,⟨(R u109 Z2326 109),Z6096,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R Z7171 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u30 Z679 30),(R Z4583 u32 32),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1731,(R Z5450 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6309 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7385 u16 16) u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z4892,Z997,Z997⟩,⟨Z1987,Z5687,Z1987,Z1987⟩,⟨(R u118 Z2785 118),(R (R Z6670 u40 40) u64 64),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z285,(R Z4012 u32 32),Z285,Z285⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z5186 u78 78),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R Z2204 u108 108),Z5871,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6883 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,(R Z4356 u22 22),Z459,Z459⟩,⟨(R u93 Z1504 93),Z5308,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2361 109),Z6138,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3262,(R Z7238 u92 92),Z3262,Z3262⟩⟩,⟨⟨Z772,Z4690,Z772,Z772⟩,⟨Z1780,(R Z5486 u22 22),Z1780,Z1780⟩,⟨Z2575,Z6358,Z2575,Z2575⟩,⟨Z3500,Z7436,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1014,(R (R Z5073 u22 22) u78 78),Z1014,Z1014⟩,⟨Z2047,(R Z5754 u32 32),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R Z6758 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z328,(R (R Z4151 u32 32) u78 78),Z328,Z328⟩,⟨Z1304,(R Z5216 u22 22),Z1304,Z1304⟩,⟨(R u107 Z2234 107),(R Z5990 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z6931 u16 16) u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u43 Z528 43),Z4467,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1591,(R Z5353 u32 32),Z1591,Z1591⟩,⟨Z2476,Z6202,Z2476,Z2476⟩,⟨(R u124 Z3308 124),(R (R Z7306 u16 16) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1858 u40 40),Z5593,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2634,Z6424,Z2634,Z2634⟩,⟨Z3557,(R (R Z7506 u40 40) u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7667 u40 40) u88 88),(R u65 Z23 65)⟩,⟨Z926,(R Z4808 u22 22),Z926,Z926⟩,⟨(R u45 Z1892 45),Z5636,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6482 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,⟨(R u93 Z1077 93),(R (R Z5101 u22 22) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2094,(R Z5778 u32 32),Z2094,Z2094⟩,⟨(R u118 Z2878 118),(R Z6794 u88 88),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4208,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5256,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2312 45),(R Z6054 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7067 u16 16) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4558 u32 32),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1661,(R Z5435 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2511 113),(R Z6266 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R (R Z7836 u40 40) u64 64),(R u1 Z42 1)⟩,⟨(R u87 Z979 87),Z4845,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1969 u40 40) u54 54),(R Z5670 u32 32),(R (R Z1969 u40 40) u54 54),(R (R Z1969 u40 40) u54 54)⟩,⟨(R u118 Z2773 118),(R Z6562 u92 92),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z249,(R Z3980 u78 78),Z249,Z249⟩,⟨(R u87 Z1193 87),(R (R Z5153 u32 32) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨Z2966,(R Z6843 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R Z403 u88 88),(R Z4276 u32 32),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1407 u92 92),Z5291,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2331 45),Z6104,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R (R Z7178 u16 16) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z741,Z4600,Z741,Z741⟩,⟨Z1746,(R (R Z5465 u22 22) u32 32),Z1746,Z1746⟩,⟨(R u49 Z2531 49),Z6322,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R (R Z7396 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,Z4900,Z1001,Z1001⟩,⟨Z1996,Z5692,Z1996,Z1996⟩,⟨Z2792,Z6684,Z2792,Z2792⟩⟩,⟨⟨(R Z295 u78 78),Z4028,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1278,(R Z5193 u22 22),Z1278,Z1278⟩,⟨(R u43 Z2212 43),Z5958,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,(R Z6900 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z480 u12 12),Z4421,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1510 93),(R Z5315 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6166 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3295 124),(R Z7255 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨(R u43 Z1789 43),(R Z5493 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R Z6378 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,(R Z7445 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3800,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1031,(R Z5081 u78 78),Z1031,Z1031⟩,⟨Z2078,(R Z5759 u32 32),Z2078,Z2078⟩,⟨(R u87 Z2832 87),(R (R Z6767 u16 16) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z335,(R Z4164 u78 78),Z335,Z335⟩,⟨(R u30 Z1313 30),(R Z5221 u22 22),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2238 107),(R Z6008 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R (R Z6976 u40 40) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4484,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5373 u32 32),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2483 u108 108),Z6216,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3317,(R Z7315 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1863 u40 40),(R Z5608 u32 32),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u60 60),Z6432,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3581,(R Z7526 u92 92),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R Z7573 u88 88),(R u1 Z6 1)⟩,⟨Z897,Z4779,Z897,Z897⟩,⟨Z1873,(R Z5613 u32 32),Z1873,Z1873⟩,⟨Z2661,(R Z6446 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z175 76),Z3828,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5087 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2083,(R Z5764 u32 32),Z2083,Z2083⟩,⟨(R (R (R Z2861 u40 40) u54 54) u64 64),(R (R Z6773 u16 16) u40 40),(R (R (R Z2861 u40 40) u54 54) u64 64),(R (R (R Z2861 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4184 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z6024,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7017,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4498,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),(R Z5378 u32 32),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2492 49),(R Z6234 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,(R (R Z7326 u16 16) u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R (R Z7681 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z933,(R Z4828 u32 32),Z933,Z933⟩,⟨(R u109 Z1924 109),Z5642,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6492 u64 64) u88 88),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1131 118),(R Z5131 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2099,(R Z5785 u32 32),Z2099,Z2099⟩,⟨(R u49 Z2902 49),(R Z6808 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z383,Z4228,Z383,Z383⟩,⟨Z1365,(R Z5272 u32 32),Z1365,Z1365⟩,⟨(R u109 Z2317 109),Z6076,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7117 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4568 u32 32),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R Z5442 u22 22),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2516 113),(R Z6286 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,(R (R Z7359 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z4861 u32 32),Z990,Z990⟩,⟨(R u118 Z1979 118),Z5679,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 Z2778 118),(R Z6628 u64 64),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z270 u22 22),Z3998,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5172 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2178,Z5855,Z2178,Z2178⟩,⟨(R u124 Z2973 124),(R Z6868 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z429,(R (R Z4331 u22 22) u32 32),Z429,Z429⟩,⟨Z1412,Z5298,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z6114,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3241,Z7191,Z3241,Z3241⟩⟩,⟨⟨Z750,Z4644,Z750,Z750⟩,⟨Z1771,(R (R Z5471 u22 22) u32 32),Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6338,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R Z7410 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5063 u32 32) u78 78),Z1006,Z1006⟩,⟨Z2022,Z5698,Z2022,Z2022⟩,⟨(R Z2810 u23 23),Z6726,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z302,(R Z4124 u78 78),Z302,Z302⟩,⟨(R u93 Z1286 93),Z5207,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2218 43),Z5972,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3015 43),(R (R Z6922 u16 16) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4431 u32 32),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5322 u22 22),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6178,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3301 124),(R Z7293 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z812,Z4732,Z812,Z812⟩,⟨(R u107 Z1827 107),(R Z5502 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6394,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3525,Z7466,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3603,(R (R Z7622 u40 40) u64 64),(R u1 Z12 1)⟩,⟨Z907,(R Z4789 u32 32),Z907,Z907⟩,⟨Z1882,Z5623,Z1882,Z1882⟩,⟨(R u124 Z2668 124),(R (R Z6456 u88 88) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z180,Z3837,Z180,Z180⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5093 u22 22) u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2087,(R Z5769 u32 32),Z2087,Z2087⟩,⟨(R u118 Z2867 118),(R (R Z6778 u16 16) u64 64),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z348,Z4201,Z348,Z348⟩,⟨Z1341,(R Z5248 u32 32),Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z6034,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7036 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z592 76),Z4507,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1611 93),Z5407,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2499 49),(R Z6242 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R (R Z7747 u64 64) u92 92),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),Z4836,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1936 109),Z5652,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z6538 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),(R Z5136 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5816,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z390,Z4237,Z390,Z390⟩,⟨Z1373,Z5278,Z1373,Z1373⟩,⟨(R u109 Z2323 109),Z6090,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3179 u54 54) u64 64),(R Z7157 u64 64),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4576 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5447 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z6296,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3415,(R (R Z7377 u16 16) u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,(R Z4866 u32 32),Z994,Z994⟩,⟨(R u118 Z1983 118),Z5683,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u118 Z2782 118),(R Z6654 u40 40),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z276,Z4003,Z276,Z276⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z5181 u78 78),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨Z2201,Z5862,Z2201,Z2201⟩,⟨(R u124 Z2983 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4344 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),Z5303,(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2357 109),(R Z6124 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7201 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z755,Z4668,Z755,Z755⟩,⟨Z1775,(R Z5480 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7429 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1010,(R Z5069 u78 78),Z1010,Z1010⟩,⟨Z2043,Z5704,Z2043,Z2043⟩,⟨(R u87 Z2822 87),Z6743,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z318,(R Z4144 u78 78),Z318,Z318⟩,⟨(R u93 Z1293 93),(R Z5213 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2225 43),(R Z5982 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6927 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4454,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32),Z5344,(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32),(R (R u30 (R (R Z1541 u22 22) u29 29) 30) u32 32)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6188 u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3305,(R (R Z7301 u16 16) u40 40),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z822 76),(R Z4756 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1840,(R Z5588 u32 32),Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6406,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3551,(R (R Z7478 u40 40) u64 64),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R (R Z7647 u88 88) u92 92),(R u65 Z20 65)⟩,⟨Z922,(R Z4804 u22 22),Z922,Z922⟩,⟨(R Z1888 u108 108),Z5630,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2673,(R (R Z6470 u40 40) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u76 Z185 76),Z3847,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u87 Z1071 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2091,(R Z5774 u32 32),Z2091,Z2091⟩,⟨Z2872,(R Z6787 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z359,Z4205,Z359,Z359⟩,⟨(R (R Z1354 u92 92) u94 94),Z5252,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2309 45),Z6046,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3134 109),(R (R Z7058 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4512,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u87 Z1615 87),(R Z5431 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2508 113),(R (R Z6253 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R (R Z7338 u16 16) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R (R Z7767 u64 64) u92 92),(R u1 Z39 1)⟩,⟨(R u87 Z969 87),Z4842,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1965 u40 40),(R Z5666 u32 32),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u118 Z2768 118),(R Z6550 u92 92),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R (R Z5150 u32 32) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5831,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2956,(R Z6833 u40 40),Z2956,Z2956⟩⟩,⟨⟨(R Z400 u88 88),Z4248,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1398,Z5285,Z1398,Z1398⟩,⟨(R u109 Z2327 109),(R Z6098 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3229,(R Z7173 u16 16),Z3229,Z3229⟩⟩,⟨⟨(R u30 Z688 30),(R Z4584 u32 32),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1742,(R Z5452 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z6310 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R (R Z7386 u16 16) u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z4893,Z998,Z998⟩,⟨(R u118 Z1988 118),Z5688,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u118 Z2786 118),(R (R Z6672 u40 40) u64 64),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,⟨Z1254,(R Z5188 u78 78),Z1254,Z1254⟩,⟨(R Z2205 u108 108),Z5875,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6885 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z466,(R Z4362 u22 22),Z466,Z466⟩,⟨(R u93 Z1505 93),Z5309,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2363 109),(R Z6148 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7242 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z773,Z4692,Z773,Z773⟩,⟨Z1781,(R Z5487 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6362 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z7438 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1018,(R Z5075 u78 78),Z1018,Z1018⟩,⟨Z2048,(R Z5755 u32 32),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R Z6764 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4152 u32 32) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1307,(R Z5217 u22 22),Z1307,Z1307⟩,⟨(R u107 Z2235 107),(R Z5992 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R Z6945 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4468,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z5357,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨Z2477,Z6208,Z2477,Z2477⟩,⟨(R u124 Z3309 124),(R (R Z7308 u16 16) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1859 u40 40),Z5594,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2640,(R Z6426 u40 40),Z2640,Z2640⟩,⟨Z3572,(R Z7507 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7672 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z927,(R Z4809 u22 22),Z927,Z927⟩,⟨(R u45 Z1904 45),Z5637,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2693 49),(R Z6484 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5117 u32 32) u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2095,(R Z5779 u32 32),Z2095,Z2095⟩,⟨(R u118 Z2880 118),(R Z6796 u92 92),(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4214 u32 32),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1360,(R Z5268 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6056 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),(R Z7076 u40 40),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4560 u32 32),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5436 u22 22),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z6272 u16 16) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3376,(R (R Z7343 u16 16) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R (R Z7841 u40 40) u64 64),(R u1 Z43 1)⟩,⟨(R u87 Z980 87),Z4847,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1970,(R Z5671 u32 32),Z1970,Z1970⟩,⟨(R u118 Z2774 118),(R (R Z6566 u64 64) u92 92),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z258,Z3982,Z258,Z258⟩,⟨(R u87 Z1194 87),(R (R Z5155 u32 32) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2169,Z5842,Z2169,Z2169⟩,⟨(R Z2968 u60 60),(R (R Z6847 u64 64) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z404 u88 88),Z4312,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1408 u92 92),Z5292,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),(R Z6105 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3236 u64 64),(R (R Z7182 u16 16) u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(R (R Z5466 u22 22) u32 32),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z6326 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R Z7399 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,Z4903,Z1002,Z1002⟩,⟨(R Z2017 u40 40),Z5693,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2793,(R Z6706 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R Z297 u78 78),Z4032,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1279 u29 29),Z5195,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2213 43),Z5960,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2992,(R Z6916 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z485 u12 12),Z4423,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z5317 u22 22) u32 32),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6168 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3296 124),(R (R Z7256 u64 64) u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u76 Z808 76),Z4716,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u43 Z1792 43),(R Z5494 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z6380 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3519,(R (R Z7447 u40 40) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5082 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2079,(R Z5760 u32 32),Z2079,Z2079⟩,⟨(R u87 Z2833 87),(R Z6768 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4166 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1314 30),Z5235,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2239 107),Z6010,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R (R Z6981 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4488,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1601 93),(R Z5374 u32 32),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u108 108),Z6222,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3318,(R Z7317 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4772,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z5609 u32 32),Z1866,Z1866⟩,⟨Z2651,Z6438,Z2651,Z2651⟩,⟨Z3582,(R (R Z7530 u64 64) u92 92),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3599,(R (R Z7591 u40 40) u92 92),(R u1 Z8 1)⟩,⟨(R Z904 u22 22),Z4780,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1875,(R Z5615 u32 32),Z1875,Z1875⟩,⟨(R u124 Z2662 124),(R Z6448 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u76 Z176 76),Z3829,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5089 u22 22) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2084,(R Z5766 u32 32),Z2084,Z2084⟩,⟨(R (R (R Z2864 u40 40) u54 54) u64 64),(R Z6774 u16 16),(R (R (R Z2864 u40 40) u54 54) u64 64),(R (R (R Z2864 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z344,(R Z4188 u78 78),Z344,Z344⟩,⟨(R u30 Z1324 30),Z5243,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2247 43),(R Z6026 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7021 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4499,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1607 87),(R Z5380 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2494 49),(R Z6236 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3324,(R Z7327 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3653,(R Z7695 u92 92),(R u65 Z29 65)⟩,⟨Z934,Z4831,Z934,Z934⟩,⟨(R u109 Z1925 109),Z5646,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6494 u92 92),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1140 118),(R Z5132 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2100,(R Z5788 u32 32),Z2100,Z2100⟩,⟨Z2916,(R Z6812 u40 40),Z2916,Z2916⟩⟩,⟨⟨Z384,Z4230,Z384,Z384⟩,⟨Z1366,(R Z5273 u32 32),Z1366,Z1366⟩,⟨(R u109 Z2320 109),(R Z6080 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z7131 u40 40) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),(R Z4570 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1678,(R (R Z5444 u22 22) u32 32),Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3394,(R (R Z7360 u16 16) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,(R Z4862 u32 32),Z991,Z991⟩,⟨Z1980,Z5680,Z1980,Z1980⟩,⟨(R u118 Z2779 118),Z6648,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z271 u22 22),Z3999,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5176 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2180,Z5856,Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R Z6869 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4332 u22 22) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5299,Z1415,Z1415⟩,⟨(R u45 Z2338 45),Z6116,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3242,(R Z7192 u92 92),Z3242,Z3242⟩⟩,⟨⟨Z751,Z4648,Z751,Z751⟩,⟨Z1772,(R (R Z5472 u22 22) u32 32),Z1772,Z1772⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6342,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3489,(R Z7422 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R Z5066 u78 78),Z1007,Z1007⟩,⟨Z2028,Z5700,Z2028,Z2028⟩,⟨Z2815,(R Z6730 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z305,(R (R Z4130 u22 22) u78 78),Z305,Z305⟩,⟨(R u93 Z1287 93),(R Z5209 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2222 43),Z5974,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z6924 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4432 u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1518 93),(R Z5325 u22 22),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨(R u124 Z3302 124),(R (R Z7295 u16 16) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z813,(R Z4751 u78 78),Z813,Z813⟩,⟨(R u107 Z1828 107),(R Z5504 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z6398 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3545,(R Z7467 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3604,(R (R Z7644 u88 88) u92 92),(R u1 Z16 1)⟩,⟨(R Z908 u22 22),(R Z4800 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1884 u108 108),Z5624,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2669 124),(R Z6464 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u76 Z181 76),Z3842,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5094 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2088,(R Z5770 u32 32),Z2088,Z2088⟩,⟨(R u118 Z2868 118),Z6779,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨Z1342,Z5249,Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z6036,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,(R Z7054 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z593 76),Z4508,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5410,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2505 49),(R Z6244 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R Z7335 u16 16) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7753 u64 64) u92 92),Z35⟩,⟨(R Z959 u23 23),Z4837,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,(R Z5663 u32 32),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z6542 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R Z5137 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5822,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2942,(R (R Z6823 u40 40) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z392,Z4239,Z392,Z392⟩,⟨Z1383,Z5281,Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u118 Z3195 118),(R Z7160 u40 40),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4581 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6298,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7382 u16 16) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R Z4867 u32 32),Z995,Z995⟩,⟨(R u118 Z1985 118),Z5685,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2783 118),(R Z6662 u40 40),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z277,Z4004,Z277,Z277⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5182 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R Z2202 u108 108),Z5865,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 Z2984 124),(R Z6877 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4350 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),Z5305,(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2358 109),Z6126,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3260,(R (R Z7232 u40 40) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1778,(R Z5482 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R (R Z7433 u64 64) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1011,(R Z5071 u78 78),Z1011,Z1011⟩,⟨Z2044,Z5707,Z2044,Z2044⟩,⟨(R u87 Z2823 87),(R Z6747 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4149 u32 32) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1296,(R Z5214 u22 22),Z1296,Z1296⟩,⟨(R u107 Z2232 107),(R Z5984 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6929 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u32 32),Z5346,(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6190,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3306,(R Z7302 u16 16),Z3306,Z3306⟩⟩,⟨⟨Z823,(R (R Z4758 u32 32) u78 78),Z823,Z823⟩,⟨Z1841,Z5591,Z1841,Z1841⟩,⟨Z2626,(R Z6410 u92 92),Z2626,Z2626⟩,⟨Z3553,(R Z7487 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z923,(R Z4806 u22 22),Z923,Z923⟩,⟨(R Z1889 u108 108),Z5631,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2674 124),(R Z6474 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z186,Z3849,Z186,Z186⟩,⟨(R u87 Z1072 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2092,(R Z5775 u32 32),Z2092,Z2092⟩,⟨Z2874,Z6788,Z2874,Z2874⟩⟩,⟨⟨Z365,Z4206,Z365,Z365⟩,⟨(R (R Z1355 u92 92) u94 94),Z5253,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),Z6048,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3137 109),(R (R Z7062 u16 16) u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4554 u32 32),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R u87 Z1616 87),(R (R Z5433 u22 22) u32 32),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2509 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,(R (R Z7340 u16 16) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R (R Z7768 u64 64) u92 92),(R u1 Z40 1)⟩,⟨Z970,Z4843,Z970,Z970⟩,⟨(R (R Z1966 u40 40) u54 54),(R Z5667 u32 32),(R (R Z1966 u40 40) u54 54),(R (R Z1966 u40 40) u54 54)⟩,⟨(R u118 Z2769 118),(R Z6552 u92 92),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z244,(R Z3934 u32 32),Z244,Z244⟩,⟨(R u87 Z1191 87),(R (R Z5151 u32 32) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5834,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2963,(R Z6838 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z401,Z4252,Z401,Z401⟩,⟨Z1400,Z5286,Z1400,Z1400⟩,⟨(R u109 Z2328 109),(R Z6100 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R (R Z7176 u16 16) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4586 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1743,(R Z5453 u22 22),Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R Z6312 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z999,Z4896,Z999,Z999⟩,⟨(R u118 Z1989 118),Z5689,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z292,Z4020,Z292,Z292⟩,⟨(R Z1275 u29 29),(R Z5189 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨(R u124 Z2988 124),(R Z6895 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z477,(R Z4364 u22 22),Z477,Z477⟩,⟨(R u93 Z1506 93),Z5312,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6152,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3291 124),(R Z7247 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z774,Z4696,Z774,Z774⟩,⟨Z1782,(R Z5489 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z6364 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3510,Z7442,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3795,Z160,Z160⟩,⟨Z1019,(R Z5076 u78 78),Z1019,Z1019⟩,⟨Z2076,(R Z5756 u32 32),Z2076,Z2076⟩,⟨Z2830,(R Z6765 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z332 87),(R Z4156 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1308 30),(R Z5218 u22 22),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2236 107),Z5998,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),Z6966,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4474 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),Z5358,(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,⟨Z2481,(R Z6210 u40 40),Z2481,Z2481⟩,⟨Z3310,(R (R Z7310 u16 16) u92 92),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1860 u40 40),Z5596,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2647,(R Z6428 u40 40),Z2647,Z2647⟩,⟨Z3575,(R (R Z7511 u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7673 u40 40) u88 88),(R u65 Z25 65)⟩,⟨Z930,(R Z4811 u22 22),Z930,Z930⟩,⟨(R u45 Z1905 45),Z5638,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),(R Z6486 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5121 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2096,(R Z5781 u32 32),Z2096,Z2096⟩,⟨Z2883,(R Z6800 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4216 u32 32),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1361,(R Z5269 u32 32),Z1361,Z1361⟩,⟨(R u109 Z2314 109),(R Z6062 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z7080,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,(R Z4562 u32 32),Z618,Z618⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5438 u22 22),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R Z6276 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,(R Z7351 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z981 87),Z4848,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u118 Z1972 118),Z5675,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2775 118),(R (R Z6568 u64 64) u92 92),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z260,Z3984,Z260,Z260⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5156 u32 32) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2175,Z5846,Z2175,Z2175⟩,⟨(R Z2970 u60 60),(R Z6857 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4324 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1409 u92 92),Z5294,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2333 45),(R Z6108 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,(R Z7183 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R (R Z5467 u22 22) u32 32),Z1755,Z1755⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6328 u40 40),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3464,(R Z7401 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R Z5057 u78 78),Z1003,Z1003⟩,⟨(R Z2018 u40 40),Z5694,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2795,(R Z6708 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z298 u78 78),Z4036,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1281 93),(R Z5198 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2214 43),Z5962,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2997,(R Z6918 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z488 76),Z4424,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5318 u22 22),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3297 124),(R Z7271 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u76 Z809 76),Z4720,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1815 107),(R Z5497 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3521,(R Z7448 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3825,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5083 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2080,(R Z5761 u32 32),Z2080,Z2080⟩,⟨Z2834,(R (R Z6769 u16 16) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z340 87),(R Z4168 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1318 30),(R Z5237 u32 32),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2240 107),Z6012,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3079 124),(R Z6996 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4492,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1602 93),(R Z5375 u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2486 u108 108),Z6226,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3320,(R (R Z7319 u16 16) u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4774 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R Z5610 u32 32),Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z6440,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3583,(R Z7551 u64 64),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35010 ok35010)
