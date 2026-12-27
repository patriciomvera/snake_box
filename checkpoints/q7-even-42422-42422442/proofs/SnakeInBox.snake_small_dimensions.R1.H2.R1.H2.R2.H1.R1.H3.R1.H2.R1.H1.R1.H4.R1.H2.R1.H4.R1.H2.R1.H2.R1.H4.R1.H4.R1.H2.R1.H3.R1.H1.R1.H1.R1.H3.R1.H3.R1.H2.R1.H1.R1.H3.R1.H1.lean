import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 6789203551122010554406) (lf 57349)) (node (lf 57727649128485) (lf 9371810759746200797200) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 9298276037806919712880) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 103363488743436) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 3359067) (lf 1071954575231434800) (lf 756683911430455428)) (node (lf 3288686631) (lf 113262583201856) (lf 3288686631) (lf 3288686631)) (node (lf 113813078204559) (lf 1062972119015325738) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 87970862727188) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44533509398543) (lf 1491011) (lf 103366441533496) (lf 44533509398543)) (node (lf 7852236821) (lf 8855301933377975222302) (lf 7852236821) (lf 7852236821)) (node (lf 1777875) (lf 10738532360) (lf 1777875) (lf 1777875)) (node (lf 16175186156) (lf 1044916484390387732) (lf 16175186156) (lf 16175186156))) (node (node (lf 10551960982613777367054) (lf 1135014321366990912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 1144030865799495764) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 7231790286609372577804) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 747687701318516772) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 9372062961325334003728) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258756) (lf 1004396184787566604) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129453998121) (lf 6051198666989325418510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 1062952873400696880) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 116561923440716) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412305) (lf 14161428530) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 90169885884436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87970662170764) (lf 16107462768) (lf 104466221613116) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 9150593953745941037086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 765686708812726280) (lf 6510288981) (lf 6510288981)) (node (lf 8121131093) (lf 90170691551268) (lf 8121131093) (lf 8121131093))) (node (node (lf 105563922088080) (lf 1117009268907638868) (lf 105563922088080) (lf 105563922088080)) (node (lf 12819292319) (lf 7822347334334842257472) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 6936714439023520940044) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68727732084797) (lf 801730896981262372) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 97867943788586) (lf 13221601413)) (node (lf 59926672416811) (lf 12215189544) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 14161182740) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 90169483231246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 3506553) (lf 1099005860212703280) (lf 112711552835717)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (node (lf 1990867) (lf 15839420524) (lf 1990867) (lf 1990867)) (node (lf 132507192090831) (lf 855765297221992468) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116558232961156) (lf 1008913529518686238) (lf 13153992772) (lf 116558232961156)) (node (lf 136351858475176) (lf 8265060171711282511912) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007691) (lf 8560090965708674318344) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 1098971778305130538) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 92368640737296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171361) (lf 8265060189303468556360) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 8707628891700623392780) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 8560118002699601379364) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 59927477723149) (lf 131952938975276) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886822541) (lf 950362886474530852) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 8707664921597154050062) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431687) (lf 3539327) (lf 8560172053591711318066) (lf 113809185431687)) (node (lf 3825623061) (lf 9150341752166807830558) (lf 3825623061) (lf 3825623061)) (node (lf 9003002018649834406036) (lf 9002641686692668473352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 9002839851673342902292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 130857722298476) (lf 1269907)) (node (lf 12013887643) (lf 9150539918246993887276) (lf 12013887643) (lf 12013887643)) (node (lf 1663131) (lf 127552476479496) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 12349341752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035920284480454790) (lf 8855148803294062952464) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747322053) (lf 9298113889528636407886) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 7231925394598193938444) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 127554355527716) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 8560118003799113007142) (lf 1204357)) (node (lf 31339370061833) (lf 8265060158517142978576) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1004392885984198664) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9002893890470824935436) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294115631238) (lf 3408225) (lf 855785088431358000) (lf 900812294115631238)) (node (lf 4228259879) (lf 136352327729216) (lf 4228259879) (lf 4228259879)) (node (lf 999912930287337614) (lf 122607894986800) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057873069) (lf 1098966279941685268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398537) (lf 13423108168) (lf 107764488110136) (lf 44533509398537)) (node (lf 101717107957927) (lf 8855337962174994251806) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 6936714436824497684488) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 8781695095570539806740) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014166282391) (lf 1008916280780783688) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551351550124) (lf 1135043457754038392) (lf 138551351550124) (lf 138551351550124)) (node (lf 1135030266232471756) (lf 9002677717688710758412) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8523833459) (lf 8560036937906308562980) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 846770192460939306) (lf 2483101701)) (node (lf 1044928033423917192) (lf 12215107614) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258696) (lf 1004406080392364044) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108807456308923179341512744) (lf 747685508603494414) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167489035) (lf 3244397) (lf 1071961172301299760) (lf 5167489035)) (node (lf 11142328842870677880846) (lf 138552156323916) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 44535388905489) (lf 14966784056) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 765693303735009300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 16912449571) (lf 1071960072789819452) (lf 10403094675)) (node (lf 1515577) (lf 9298239963929923944478) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 93467615510536) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 765703206855852070) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1008911880453079184) (lf 1144030866671910996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 9150539929242110165056) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709958095064) (lf 9002749775282748817420) (lf 123709958095064) (lf 123709958095064)) (node (lf 14020088513050675216444) (lf 90165322580004) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 101166478721066) (lf 7231862348606289805445)) (node (lf 33538124898317) (lf 123156577386536) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 14966587440) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 765690007347609614) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401546) (lf 3391869) (lf 15838576688) (lf 918828891648401546)) (node (lf 35737416572945) (lf 139653010145376) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 16376389748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485263) (lf 1062930883168043028) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 1134996726899245086) (lf 134153572876356) (lf 2080563207)) (node (lf 12819341483) (lf 900819992575541292) (lf 12819341483) (lf 12819341483)) (node (lf 1827037) (lf 8560117987306438590472) (lf 1827037) (lf 1827037)) (node (lf 16712130803) (lf 129753110380592) (lf 16712130803) (lf 16712130803))) (node (node (lf 1026915284316102818) (lf 109960827043856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115624272032) (lf 8855365006862502707272) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 801717702841729036) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 101166076067876) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 11409162282) (lf 9740061023700435124228)) (node (lf 103915460059277) (lf 12886392896) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 1062972118612672548) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 103363622961166) (lf 15906726059) (lf 15906726059))) (node (node (lf 711647915559436422) (lf 918841536031588368) (lf 11946033202) (lf 711647915559436422)) (node (lf 7852236851) (lf 9150359766565317345310) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 6272532570977943535624) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 846758099175309332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1279055281267048460) (lf 131954483052656) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1126004373065121946) (lf 9372062976718496792620) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6510321749) (lf 720654015100207116) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 12617777212) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 26940786663461) (lf 7084306408210998558736) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 9372081009808703979598) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 97865930522636) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 134151425392676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 104464745218086) (lf 1204359)) (node (lf 101716168335525) (lf 9150539902853831098384) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1044957718224109576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9395896332) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3514795) (lf 1062950674377408560) (lf 9597722763)) (node (lf 7449600049) (lf 113263120072776) (lf 7449600049) (lf 7449600049)) (node (lf 44535523156041) (lf 129756532932656) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 6567779561946705330196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389090457605750792) (lf 14227767331) (lf 8781695115361749106744) (lf 10035389090457605750792)) (node (lf 135802505339063) (lf 9150512888952648220702) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 6789149491433807593480) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104918) (lf 954875284275494988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 8265042170506912530496) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 87970325856268) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 6789167521225479897124) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 1062942977795948586) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 113260301500446) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291179273090748661770) (lf 14161117196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 1044923084010487822) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 3457393) (lf 1062957271447273520) (lf 5167751181)) (node (lf 7583703085) (lf 131955220676686) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 14966882372) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 7231889370199221420052) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 129754989428796) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9372080983420424912926) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 855758700152225800) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205973) (lf 11141382182) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 352291) (lf 1135030259721961539) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9150593972437638709312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958062240) (lf 7231871351402665394188) (lf 123709958062240) (lf 123709958062240)) (node (lf 139105067245757) (lf 11006246948) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 8707709972986590625834) (lf 9597689991)) (node (lf 26941055082509) (lf 139649252048936) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 134154579869812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 846754799298150414) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080514063) (lf 3506557) (lf 8560118010396182773810) (lf 2080514063)) (node (lf 91882494649641645356941328) (lf 138555109113976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704738771141) (lf 6124949611188743929864) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796814) (lf 6789203541226405904404) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282224791) (lf 107214598897704) (lf 1071986461069115472) (lf 12282224791)) (node (lf 12685041819) (lf 9371810775139363586092) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 8560136001704948105224) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 828760198708920370) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9150666034429723279432) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 882782497342357516) (lf 1990819) (lf 1990819)) (node (lf 14093884494345342271550) (lf 8560136017098110894116) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205152083120300036) (lf 3211601) (lf 9003074050948594499626) (lf 9740205152083120300036)) (node (lf 130304812884133) (lf 14228570196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 14966620196) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1071934784022380558) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394321764486) (lf 1080971122617221136) (lf 127555295051826) (lf 927828394321764486)) (node (lf 4094107685) (lf 954863187164561438) (lf 4094107685) (lf 4094107685)) (node (lf 974931) (lf 6272559592575707807752) (lf 974931) (lf 974931)) (node (lf 13577312605488510992432) (lf 9002857866071852417044) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478164998019837231116) (lf 138551552819324) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 532541) (lf 1135012671428460608) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 78074720927756) (lf 6241820749) (lf 6241820749)) (node (lf 136905641238745) (lf 134151156957264) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31339370061863) (lf 864791193677463568) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 9371954912317672259668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 8707691942095406694412) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 8707628905994274553894) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 11140726822) (lf 1335435)) (node (lf 128105521160359) (lf 9371954874934276915216) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 950349690724188172) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 129751768203276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3309923) (lf 855787287454646320) (lf 11476787339)) (node (lf 7449436199) (lf 136352864600136) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412361) (lf 1044951123972915250) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 738671708118220820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992841) (lf 15033172003) (lf 9003074058645175894072) (lf 88520417992841)) (node (lf 135801968418983) (lf 9150539910550412492830) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 6567806576947399835656) (lf 1630359) (lf 1630359)) (node (lf 8121131123) (lf 801730904363253796) (lf 8121131123) (lf 8121131123))) (node (node (lf 106113677910161) (lf 1144026468625399884) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114341567) (lf 8265060184905422045248) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 6272631652368769122316) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 8560054952304818077732) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 7231925411090868355114) (lf 11074084997)) (node (lf 1417261) (lf 136350046027806) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 1044957719029415956) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 738668407435853838) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835723) (lf 3375481) (lf 130849266335792) (lf 112711552835723)) (node (lf 4362477585) (lf 123159530176596) (lf 4362477585) (lf 4362477585)) (node (lf 101553901283135817486237712) (lf 1099005866588143720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735147) (lf 93468420816916) (lf 8523735147) (lf 8523735147))) (node (node (lf 10000416900) (lf 878307491057238046) (lf 9003074061943710777406) (lf 10000416900)) (node (lf 136902151184553) (lf 7600923341861002149928) (lf 136902151184553) (lf 136902151184553)) (node (lf 1117015867454554312) (lf 1062924286098276360) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1135043461982863572) (lf 846770199171924010) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1400995) (lf 1144046259834699888) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 9298239982621621616704) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 9002812838871671652388) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 8560145027595900534826) (lf 10134610055)) (node (lf 59926672416781) (lf 112161729380396) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1004396186398179364) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052578913616040) (lf 1071934784022118414) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301854223) (lf 3408255) (lf 9002857882564526833714) (lf 5301854223)) (node (lf 16308920467) (lf 7084306415907579953182) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 6789032397843495747592) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 97866467393556) (lf 1974385) (lf 1974385))) (node (node (lf 253979) (lf 1008900885470511148) (lf 8781713156148537688168) (lf 253979)) (node (lf 12819259563) (lf 9150485875051465343020) (lf 12819259563) (lf 12819259563)) (node (lf 1728715) (lf 8707745983091911983112) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 11946688562) (lf 16577781943) (lf 16577781943))) (node (node (lf 127004935774343) (lf 139647641436176) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1071933684510490636) (lf 7852597349) (lf 7852597349)) (node (lf 1148555359906676926) (lf 104464611000356) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 92918464454789) (lf 3473749) (lf 846774590507466800) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 16912924796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 1044957720237375526) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 134149948997646) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 11544059948) (lf 130853829984306) (lf 26939175854093)) (node (lf 7852204069) (lf 7379562407478526738462) (lf 7852204069) (lf 7852204069)) (node (lf 974919) (lf 81372987424776) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 8781505944386189901844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 34636696838159) (lf 954870336271843392) (lf 34636696838159) (lf 34636696838159)) (node (lf 499757) (lf 1144027567264612430) (lf 499757) (lf 499757)) (node (lf 761933) (lf 6567707499954620760076) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 15839002732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57728185999399) (lf 7379562399781945344016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 846753701128798220) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 855775192826642470) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 8560090982201348735014) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 7527172381168909221904) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 9372063014101892137072) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 104463000387596) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3391835) (lf 1098976173398310960) (lf 900799099506311300)) (node (lf 4228259883) (lf 116561118134336) (lf 4228259883) (lf 4228259883)) (node (lf 131405532717199) (lf 14161362986) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 801728704534691860) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175837705) (lf 1597622) (lf 9002866893062316474424) (lf 26939175837705)) (node (lf 7852040213) (lf 9150449838557864919070) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033)) (node (lf 16175186152) (lf 1071938082557263892) (lf 16175186152) (lf 16175186152))) (node (node (lf 88521357615247) (lf 1144021520621748288) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980123837) (lf 1117015865104990304) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 666609716033650700) (lf 14832804045) (lf 14832804045)) (node (lf 1121530463204868280) (lf 6789149506826970382372) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1089541) (lf 3227943) (lf 134151559610406) (lf 1089541)) (node (lf 128105521160329) (lf 9372080975723843518480) (lf 128105521160329) (lf 128105521160329)) (node (lf 972888033719779464) (lf 116007872364556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500509225) (lf 666610813397794830) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3342697) (lf 1071960072789655600) (lf 1155085)) (node (lf 7449600039) (lf 123158993305676) (lf 7449600039) (lf 7449600039)) (node (lf 62127843434513) (lf 14966734898) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127393965) (lf 6789149498030877360148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87970662170760) (lf 16107724912) (lf 8707746011679214305340) (lf 87970662170760)) (node (lf 9076626847213796245654) (lf 9298167906335885885470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8560054936911655288840) (lf 5973385289) (lf 5973385289)) (node (lf 8389566565) (lf 1062939682751217700) (lf 8389566565) (lf 8389566565))) (node (node (lf 123156108132496) (lf 1135023662652096547) (lf 123156108132496) (lf 123156108132496)) (node (lf 17114325175) (lf 8265069192104676802624) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 7231862344203410636812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727329366077) (lf 828752495148138532) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8560118005998136262698) (lf 11074183301)) (node (lf 33538124898341) (lf 105564391079976) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 14966489108) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 8781397854696597929998) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774698310208405636) (lf 3187075) (lf 15570108464) (lf 774698310208405636)) (node (lf 35737416605713) (lf 131956428636256) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 15839518828) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 882786895388868628) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14228299908) (lf 1080971123556745246) (lf 127556503011396) (lf 14228299908)) (node (lf 1116998273120780456) (lf 8855446054063609479208) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 614427) (lf 8707664918298619166728) (lf 614427) (lf 614427)) (node (lf 8523817079) (lf 11409817642) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552453) (lf 94567664025616) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 8855355999663247949896) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 8781415867995595816972) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 8707691955289546227748) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 107763548586026) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 136350985551916) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 1004406082002976804) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 8560117990604973473806) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 13087408144) (lf 8707746006181656166450) (lf 113810124972175)) (node (lf 7852204083) (lf 819749700784979998) (lf 7852204083) (lf 7852204083)) (node (lf 9002984002601856041108) (lf 76974940848136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 101165002326036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 107215270101056) (lf 134156257230956) (lf 1269899)) (node (lf 855787295240175770) (lf 8855446056262632734764) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056347) (lf 129751499767816) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 855787294031331388) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8486322021408760414342) (lf 9150296708473952649232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 9371900865823608832078) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 8560090967907697573900) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 9002839861568947552294) (lf 1335429)) (node (lf 57728186064937) (lf 9150503874056812068880) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 122604673695752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812294115631236) (lf 3440993) (lf 882806686598234160) (lf 900812294115631236)) (node (lf 3288653839) (lf 138551351017536) (lf 3288653839) (lf 3288653839)) (node (lf 1071978770998050958) (lf 116011093688368) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127639757) (lf 10738630676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035244958226898321416) (lf 13423370312) (lf 1044936275599687736) (lf 10035244958226898321416)) (node (lf 101717107957911) (lf 9150485867354883948574) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 8560027915313891016712) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 9003056024455457079316) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 1144050657008795768) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 81373255860236) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 91270471270436) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 882798990016774186) (lf 4630585349)) (node (lf 1044936279962468488) (lf 105563719991326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296242312) (lf 950363984375562252) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108807751488355205487591464) (lf 765699907113009166) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3020038157) (lf 3342701) (lf 12751192112) (lf 3020038157)) (node (lf 3288703017) (lf 139651667968076) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192781) (lf 1062965523153518652) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 6567806583544469602324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 16912769148) (lf 12617121852) (lf 12013707411)) (node (lf 4362543145) (lf 9372026940224896368670) (lf 4362543145) (lf 4362543145)) (node (lf 8120901705) (lf 801715503818473480) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 91270202916902) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123158188531856) (lf 1080987068958376032) (lf 123158188531856) (lf 123158188531856)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 90169349013516) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050138345532) (lf 1044925280483147812) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3227973) (lf 7231970447087142141994) (lf 1105927)) (node (lf 59927477723179) (lf 131952670539816) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 116011094507580) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 8560054940210190172174) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828891447050372) (lf 3416479) (lf 15972810800) (lf 918828891447050372)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762089264516544363790356) (lf 5239505895649074839560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452495) (lf 1071938082557001748) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 1062977062656868432) (lf 10671546515)) (node (lf 12819341467) (lf 1008906383632629804) (lf 12819341467) (lf 12819341467)) (node (lf 1810643) (lf 9002839845076273135624) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 130852622024752) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412490009117514285188) (lf 112159850332176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115490054304) (lf 8265096218100487585864) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925315) (lf 828739301008605196) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 7010609514903689986084) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 8707908131370195288106) (lf 79791760605864921497911300)) (node (lf 130304812884139) (lf 13423263816) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472097464460) (lf 1071972720797663268) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846282987) (lf 8560145012202737745934) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600770206283894702214) (lf 1008885487810928656) (lf 8707908135768241799218) (lf 7600770206283894702214)) (node (lf 3422855189) (lf 9371720695450234617886) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 639585917098639368) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 8560136008302017871892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1279072873453092876) (lf 136351656992888) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1126003272882405530) (lf 1008911881861857344) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321741) (lf 639588116121894924) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 12751994942) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 8264898028930557345808) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 7231952416195958210572) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 765703199339659302) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 8560172046994641551398) (lf 1335431)) (node (lf 92919941079177) (lf 9298113855443775946768) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 14966390792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8707908114877520871436) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3539297) (lf 1071957873766367280) (lf 10403029131)) (node (lf 7449485327) (lf 116561655005256) (lf 7449485327) (lf 7449485327)) (node (lf 53331750412365) (lf 134154579509296) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 6789140490831622602772) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605734408) (lf 14228414548) (lf 9003056044246666379320) (lf 10035389090457605734408)) (node (lf 101717107859607) (lf 9298086841542593069086) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 134150351650836) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843104910) (lf 1008918479804039244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 8855337980866691924032) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 846764700271607820) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 6936741473815424745508) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 1098971775351783466) (lf 4630814725)) (node (lf 11611234443) (lf 116558836432926) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 14966423564) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 1071944681774759950) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 13153894448) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 136353267253326) (lf 4362477609) (lf 4362477609)) (node (lf 53331750363153) (lf 130849266360400) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 8560054943508725055508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 17047249022) (lf 130854501072956) (lf 1220629)) (node (lf 106115288719529) (lf 1008906383364194344) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 882780298319101960) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 93469226172458) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9298167925027583557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 8560036924712169029644) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 6789203550022498926628) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 8781496949281563050026) (lf 10134560903)) (node (lf 59926672416805) (lf 12215222316) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 1728672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 882783596853985294) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3539325) (lf 8707691962986127622194) (lf 43432789811215)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 6272523563778688778248) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374734) (lf 6936777493816350752788) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282159239) (lf 864783498371137576) (lf 15838576720) (lf 12282159239)) (node (lf 16845873331) (lf 7527172396562072010796) (lf 16845873331) (lf 16845873331)) (node (lf 1827019) (lf 103363220307976) (lf 1827019) (lf 1827019)) (node (lf 16577880247) (lf 846774597218435122) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144904496058220550) (lf 131951059927056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 9372081006510169096264) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 76971183046668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 8707709969688055742500) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 92918464454791) (lf 3375445) (lf 129753781469226) (lf 92918464454791)) (node (lf 130303739076749) (lf 15033876576) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806795) (lf 122606686961702) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 9530114062) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 1144021517400522768) (lf 8781713126461723738162) (lf 927828394254614662)) (node (lf 4094107669) (lf 1116992773750194206) (lf 4094107669) (lf 4094107669)) (node (lf 679959) (lf 666607514862911496) (lf 679959) (lf 679959)) (node (lf 13577312605488510795824) (lf 103364025614356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1279072875734794252) (lf 139651064447102) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389140541) (lf 1144024268729729096) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 6051198665889813790732) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 1310800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26940786663433) (lf 918834389206007824) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 9150666041026793046100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9002839847275296391180) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 93469628776486) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 9003056034351061729318) (lf 1597579)) (node (lf 128104447402121) (lf 9298239956233342550032) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 1004392886252634124) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642341) (lf 130851279847436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3342691) (lf 882808885621522480) (lf 13624270987)) (node (lf 4228210703) (lf 138551887888456) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434569) (lf 1044957721042681906) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 8560027921910960783380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88520417976457) (lf 15033720928) (lf 129754720993336) (lf 88520417976457)) (node (lf 105015642742935) (lf 9298113863140357341214) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 6936741458422261956616) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 828752502127525924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 123705863954577) (lf 1008922871206674467) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 8855355995265201438784) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 738667307924226060) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 8707628904894762926116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8560090984400371990570) (lf 13221568645)) (node (lf 26941055131685) (lf 138549069316126) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1062965520469164052) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 6789140487533087719438) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95117487743109) (lf 3408249) (lf 655408) (lf 95117487743109)) (node (lf 7583834161) (lf 131955623329876) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 1099005867393450088) (lf 696403) (lf 696403)) (node (lf 69826438291535) (lf 801722100888240148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 116558232961156) (lf 900827138461597726) (lf 129755123646526) (lf 116558232961156)) (node (lf 105565532897448) (lf 8265006128515753967656) (lf 105565532897448) (lf 105565532897448)) (node (lf 761931) (lf 1071931485487235080) (lf 761931) (lf 761931)) (node (lf 1117027414004498644) (lf 882798996190953514) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 9372026958916594040896) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925349) (lf 6789167508031340363788) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 97867541135396) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 104465013653546) (lf 11208351879)) (node (lf 33538124849165) (lf 113261241024556) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 116009482977316) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1098956382188994574) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 3441023) (lf 103366038880306) (lf 87420906365067)) (node (lf 1089971177395601554) (lf 7379454321087469649950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 6936606350433440595976) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 6936804515414115024916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 1008913530458210348) (lf 129757942218856) (lf 10671579283)) (node (lf 12819259547) (lf 7600977387255553949740) (lf 12819259547) (lf 12819259547)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 846777895753318456) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875298439) (lf 6198817656675055681552) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 9298167931624653324364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1098955282677366796) (lf 7047258181) (lf 7047258181)) (node (lf 1148553160883421374) (lf 107763145932836) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 110510650499205) (lf 3490133) (lf 882803388063301680) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 17047142526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 14966636582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 738678309751390228) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 13087637548) (lf 134152364916786) (lf 44531361898509)) (node (lf 7852204053) (lf 7527136360068471586846) (lf 7852204053) (lf 7852204053)) (node (lf 581655) (lf 765699906710355976) (lf 581655) (lf 581655)) (node (lf 132507124990184) (lf 104463537258516) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 1008922876978135124) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 6789068428839538032652) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933496) (lf 15973220462) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241161) (lf 7527136352371890192400) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 9298240000213807661152) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 8560136003903971360780) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 91264834207782) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 8707664934791293583398) (lf 1106053)) (node (lf 57728185999397) (lf 9150485859658302554128) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 9372081028500401651824) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 882782498147827724) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 11945787440) (lf 7379454313395251101828)) (node (lf 3288686607) (lf 123158187999296) (lf 3288686607) (lf 3288686607)) (node (lf 131405532684431) (lf 14966669354) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 828750302298963988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 12886237248) (lf 104465953177656) (lf 44531361882121)) (node (lf 11363716799950966112276) (lf 9298023791147809767454) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777863) (lf 6272631650169745866760) (lf 1777863) (lf 1777863)) (node (lf 16175169768) (lf 9932767252) (lf 16175169768) (lf 16175169768))) (node (node (lf 105014166282395) (lf 918844288233209928) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091053) (lf 1135030263614505056) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 8559955859918876213260) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 6936723459416915230756) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3162411) (lf 801734195516145706) (lf 872488965)) (node (lf 828755251310133384) (lf 92369580261406) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044945627757707400) (lf 122604942131212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820872) (lf 6936642382528994508814) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140957195) (lf 3178861) (lf 1098981670956531760) (lf 1140957195)) (node (lf 7449403407) (lf 131955086458956) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395977) (lf 1044957721445335096) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 6936723450620822208532) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87970662154376) (lf 16644333688) (lf 107764756545596) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 9371954882630858309662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 8707628889501600137224) (lf 8120901717) (lf 8120901717)) (node (lf 8389566549) (lf 1098968479770247204) (lf 8389566549) (lf 8389566549))) (node (node (lf 123158188531870) (lf 1135023662652096579) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114325151) (lf 8855365002464456196160) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 738667310071709708) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 846766893926055972) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 8707691958588081111082) (lf 13221666949)) (node (lf 24741897609229) (lf 112161460944936) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 122606553661476) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 91268994875406) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918813498284261508) (lf 3219847) (lf 1071986461069115440) (lf 918813498284261508)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 15973736558) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 81369229557780) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1116982328389730334) (lf 129755526299716) (lf 1237015)) (node (lf 136352328261800) (lf 9371954888128416448552) (lf 136352328261800) (lf 136352328261800)) (node (lf 1007643) (lf 8781451894593591590920) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 103364830920752) (lf 8523800691) (lf 8523800691))) (node (node (lf 125905692598437) (lf 12214992912) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118368) (lf 9298077857433082495048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 9002776796880513089548) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 8781478931584518651940) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3408207) (lf 1044928579018293290) (lf 1122313)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 1044957720103157796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846266603) (lf 101164599672846) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 878307490117713936) (lf 107764085456946) (lf 113810124955787)) (node (lf 4094058533) (lf 7379472335485979164702) (lf 4094058533) (lf 4094058533)) (node (lf 9003002017000365523092) (lf 720654014831771656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 7010609506107596963860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4093861901) (lf 112163273752652) (lf 134156391448686) (lf 4093861901)) (node (lf 1126004373065187498) (lf 9371954890327439704108) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9224371956932425629850) (lf 130851011411976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 1062952876890751036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981061849222) (lf 9297870661063897497616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 8855446074954330406990) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 8707664920497642422284) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 101166210285606) (lf 1597573)) (node (lf 57727649128457) (lf 9298077826646756917264) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 1004400582565707784) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1071933684510752780) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3473761) (lf 101160438923312) (lf 1006739467)) (node (lf 7449485351) (lf 139650862661696) (lf 7449485351) (lf 7449485351)) (node (lf 1071978770998018190) (lf 122608163455024) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127639725) (lf 6272631656766815633428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389073414974177288) (lf 13691805772) (lf 12348686392) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 8855355976573503766558) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 90169080578056) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 8781713109969049321492) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031895) (lf 1144024269602144328) (lf 105014032031895) (lf 105014032031895)) (node (lf 4362592287) (lf 7600959383852160712768) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 738678309214519308) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 765702099828031524) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 93463857463338) (lf 2483134469)) (node (lf 1044936279962452104) (lf 109961766567966) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 1004407179904008204) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 87970460073998) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167521805) (lf 3375473) (lf 107757508788272) (lf 5167521805)) (node (lf 4362477613) (lf 116562057658446) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 14161510460) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 6789167512429386874900) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 16912449603) (lf 127555966140476) (lf 12013723795)) (node (lf 8120705081) (lf 9298275992726942973982) (lf 8120705081) (lf 8120705081)) (node (lf 15101272277) (lf 828737101985349640) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028069) (lf 846768000148668454) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 303139) (lf 1117015865977405536) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 9371900858127027437632) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976714764448) (lf 6272640659568023879692) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088509751603462204) (lf 1062939679261065252) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 846770193803214890) (lf 1006706695)) (node (lf 59926403964941) (lf 136350717116456) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 10738098256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 93468018163726) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828891648401540) (lf 3441021) (lf 16375513136) (lf 918828891648401540)) (node (lf 62125695639569) (lf 138554572243056) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632852) (lf 5460866824533992112136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017742) (lf 1098959680723877908) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 1071984262045827152) (lf 12282159251)) (node (lf 16845889725) (lf 1116992774689718316) (lf 16845889725) (lf 16845889725)) (node (lf 1810635) (lf 101164197019656) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 134151156957232) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026913085091496068) (lf 113259361976336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 9298113886230101524552) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 846753699786522636) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 7231970443788607258660) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9740205152082650513412) (lf 3539279) (lf 9003056036550084984874) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 13691699276) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1071979317867429924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 882783597659455502) (lf 16040943819) (lf 16040943819))) (node (node (lf 927820697673220230) (lf 1008885487811190800) (lf 8781695112063214223410) (lf 927820697673220230)) (node (lf 7852154917) (lf 864791194616987678) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 6936615357632695353352) (lf 729111) (lf 729111)) (node (lf 62129454063665) (lf 8707709960891962720276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279072875734843412) (lf 136352529563768) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 1126004372394033306) (lf 1080969475899916352) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389402717) (lf 6936615359831718608908) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 1098986071956291652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 828739302619283468) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 6936741474914936373286) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1044926379995037734) (lf 1597575)) (node (lf 128104447402149) (lf 8855446040869469945872) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 116009215295500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3162467) (lf 1098979471933243440) (lf 11476770955)) (node (lf 4228210727) (lf 123158724870216) (lf 4228210727) (lf 4228210727)) (node (lf 62127843434573) (lf 1728560) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 6936714443421567451156) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724190736521) (lf 14227767363) (lf 127555697705016) (lf 79724190736521)) (node (lf 135802102669479) (lf 8265096195010743402526) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 91268592222216) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 765702107344224292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843072142) (lf 1080976073842098252) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575607) (lf 9298059838636526469184) (lf 12953575607) (lf 12953575607)) (node (lf 1827023) (lf 1062937482385784844) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 7010528450110397169700) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 11408900138) (lf 9463472261)) (node (lf 15772000427) (lf 123155906297886) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 950362885400789012) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 10738581518) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743115) (lf 3506545) (lf 127550328799280) (lf 95117487743115)) (node (lf 3288670225) (lf 138552290541646) (lf 3288670225) (lf 3288670225)) (node (lf 62127843385361) (lf 130856044576848) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 8707628896098669903892) (lf 8523751535) (lf 8523751535))) (node (node (lf 172037) (lf 100066498166814) (lf 134153036005436) (lf 172037)) (node (lf 136902151184567) (lf 1144014372185554984) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 74772159791112) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 801734202898137130) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 9371954901322555981888) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 91268860657676) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 6936777502612443775012) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 9002857878166480322602) (lf 11208302727)) (node (lf 33538393350157) (lf 105564659515436) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 1826976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 78070694674446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301739535) (lf 3359103) (lf 9002839868166017318962) (lf 5301739535)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 630578717843881992) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788341966) (lf 8707664924895688933396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 819742003734659206) (lf 878307491728326696) (lf 15972810832) (lf 819742003734659206)) (node (lf 12684976283) (lf 7600959372857044434988) (lf 12684976283) (lf 12684976283)) (node (lf 2056415) (lf 8781505937789120135176) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 97867272945714) (lf 17114783975) (lf 17114783975))) (node (node (lf 100616656707719) (lf 136349106503696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 8265069198701746569292) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044912086343614476) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 9002857874867945439268) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 134151828045866) (lf 110510650499207)) (node (lf 130304812884109) (lf 16107618416) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 1004403883113906214) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 9003083042754686468110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 13087522846) (lf 9003074055346641010738) (lf 1187857)) (node (lf 7852236857) (lf 1135007172259708958) (lf 7852236857) (lf 7852236857)) (node (lf 778311) (lf 7010429355525432049672) (lf 778311) (lf 778311)) (node (lf 13577312605488242360368) (lf 855765298430066708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 1008918478931624012) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 6272559594774731063308) (lf 761941) (lf 761941)) (node (lf 136905641107641) (lf 1071984265401319528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727649128487) (lf 1008906381753581584) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 9298239993616737894484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 101164465455116) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 828753594659766310) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 127554489745446) (lf 1335443)) (node (lf 101716168319113) (lf 9372026932528314974224) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 950350790235832332) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 134149814779916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3211625) (lf 103359462211632) (lf 11476885643)) (node (lf 7449600043) (lf 139651399532616) (lf 7449600043) (lf 7449600043)) (node (lf 44535523123217) (lf 1062965522482430002) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 8707601874500905631764) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 720655664502898824) (lf 15033172035) (lf 130854232637496) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 9371900839435329765406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 7010528434717234380808) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389599349) (lf 846766900637040676) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454623) (lf 1008922871206674499) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 9298077853035035983936) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 6567779557548658819084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 9002776810074652622884) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 8707664936990316838954) (lf 10000375941)) (node (lf 33538393350187) (lf 139648580960286) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 1062972117538930708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 6936714440123032567822) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112709673787525) (lf 3424633) (lf 1062977062656868400) (lf 112709673787525)) (node (lf 7583703057) (lf 136353669906516) (lf 7583703057) (lf 7583703057)) (node (lf 1745107) (lf 15571083368) (lf 1745107) (lf 1745107)) (node (lf 8523735119) (lf 828743699055116308) (lf 8523735119) (lf 8523735119))) (node (node (lf 14228299922) (lf 918841536971112478) (lf 130854635290686) (lf 14228299922)) (node (lf 1116998273120780456) (lf 8855301938875533361192) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1007709) (lf 9127198728) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 1044928582776586282) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 9298276011418640646208) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 6936741460621285212172) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 6936804524210208047140) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 882798990822244394) (lf 13355835527)) (node (lf 59927477723173) (lf 116559775957036) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629957) (lf 122606552743972) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 9529851918) (lf 7315742795) (lf 7315742795))) (node (node (lf 113809185431691) (lf 3473791) (lf 8707718984583891894322) (lf 113809185431691)) (node (lf 4094107699) (lf 8264898036627138740254) (lf 4094107699) (lf 4094107699)) (node (lf 9003002018649834406084) (lf 8559919828922833928200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 7010591491709087449108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 1080971124496269356) (lf 130857453863016) (lf 10671579275)) (node (lf 12819194011) (lf 8265060173910305767468) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 9127460872) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 101165807829048) (lf 2039929) (lf 2039929))) (node (node (lf 819747502366670982) (lf 819742003263946768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115941660810297348) (lf 9150666036628746534988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9395634188) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 1044925280483409956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 1044932977064558640) (lf 110512261111941)) (node (lf 1062952877763674252) (lf 109964048269376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 122606955397162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 747685509006147604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 1490979) (lf 8560136028093227171896) (lf 26939175854089)) (node (lf 4093943829) (lf 7822284265248361283614) (lf 4093943829) (lf 4093943829)) (node (lf 974871) (lf 87970057420808) (lf 974871) (lf 974871)) (node (lf 132507124990184) (lf 8707745989688981749780) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613777399830) (lf 1080971125838446656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1024061) (lf 1117009268035223636) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 6936642381429482881036) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521802424) (lf 16375873652) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31339370061861) (lf 8855301925681393827856) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 9298276029010826690656) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 8707709956493916209164) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 1044926379994775590) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 97867675353126) (lf 1138821)) (node (lf 57727112224777) (lf 9298059812248247402512) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 1004384089891045384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812293645844612) (lf 3375457) (lf 846777889042399280) (lf 900812293645844612)) (node (lf 7449485355) (lf 131954281152576) (lf 7449485355) (lf 7449485355)) (node (lf 1071978770998051014) (lf 122607492284464) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057873101) (lf 846764700808478740) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398541) (lf 13087801408) (lf 8560172056890246201400) (lf 44533509398541)) (node (lf 11363716799950965997588) (lf 9371810767442782191646) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2023641) (lf 738665108900970504) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 8707908119275567382548) (lf 1990771) (lf 1990771))) (node (node (lf 88521357582479) (lf 927851487487967304) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472877) (lf 1144037462869262432) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 8707529812508821061644) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 747687703466000420) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 828755793683021866) (lf 1409359877)) (node (lf 1044936279962468516) (lf 94568603549726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 950362884863918092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 8707529813608332689422) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3020005387) (lf 3195245) (lf 12616958000) (lf 3020005387)) (node (lf 7449600015) (lf 136353133035596) (lf 7449600015) (lf 7449600015)) (node (lf 62127843418185) (lf 1062972119954849848) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 8707610881700160389140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 16644595832) (lf 1044938474622943292) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9150666011339979096094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8781415865796572561416) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 11007164452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1008911880453079184) (lf 1135023667417153620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833759) (lf 9371873836529263165504) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890961569) (lf 8707601870102859120652) (lf 123709890961569) (lf 123709890961569)) (node (lf 14020088513050675347516) (lf 855774093315014692) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 9002839863767970807850) (lf 13221798021)) (node (lf 59926403964965) (lf 116559507521576) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 14161281072) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 6936741461720796839950) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 1099008059235991600) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 138553498501216) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135043605) (lf 16376291444) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735759) (lf 1044916484390125588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 1116999920575774750) (lf 130855037943876) (lf 2080563219)) (node (lf 12819341491) (lf 864791195556511788) (lf 12819341491) (lf 12819341491)) (node (lf 104576584825608356753915930) (lf 6936804508817045258248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 10738073648) (lf 8523800679) (lf 8523800679))) (node (node (lf 774711505958748292) (lf 105562780467216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115624304800) (lf 8265069196502723313736) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892547) (lf 93467883945996) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 9002839860469435924516) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 1071950177185169450) (lf 40134926016521)) (node (lf 130303739125925) (lf 139649520484396) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 1062965521542905892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 846754800640425998) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955783) (lf 900827137522073616) (lf 1044932977064804402) (lf 113810124955783)) (node (lf 4094058517) (lf 8855211861385427648542) (lf 4094058517) (lf 4094058517)) (node (lf 729171) (lf 6051171642093026263048) (lf 729171) (lf 729171)) (node (lf 62129722695761) (lf 7231970434992514236436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4093812749) (lf 123158390030432) (lf 4093812749) (lf 4093812749)) (node (lf 1126004373065187482) (lf 9372026947921477763116) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 1098981673909780540) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1384489) (lf 9371657637358869921808) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 9150593980134220103758) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 9002812825677532119052) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 130852890460196) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 103365233573926) (lf 1138823)) (node (lf 57728185999369) (lf 9371864802941729341456) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1004403881100640264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1098955282677628940) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3490145) (lf 1044936275599491120) (lf 2885787659)) (node (lf 4228259855) (lf 112163608428616) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092016033906830) (lf 127558314950704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 738671705970737172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090457605750796) (lf 13826023502) (lf 8707908139066776682552) (lf 10035389090457605750796)) (node (lf 105015777091751) (lf 9371864810638310735902) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 747672308155727880) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 9003074038853966594068) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191075032088930599054) (lf 927853686511222860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 7822320312737077985344) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 765699906978791436) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 6567806592340562624548) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 1044928579018031146) (lf 4630618117)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1062972117002059788) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 87970460336142) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217707533) (lf 3408241) (lf 1044942872669356080) (lf 42334217707533)) (node (lf 3288702993) (lf 123159127523406) (lf 3288702993) (lf 3288702993)) (node (lf 62127843418129) (lf 14966816828) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007367613317292) (lf 6936741465019331723284) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013756563) (lf 16913031292) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 8120639529) (lf 9372062969021915398174) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 846751500763267080) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028053) (lf 1071947981517602854) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 319523) (lf 1135030259721961507) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 8855446067257749012544) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095008) (lf 747674507178983436) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 1098968476816900132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 8560136020396645777450) (lf 2617319431)) (node (lf 33538393350181) (lf 138549740404776) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 129757338665068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 828740400520232974) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3473789) (lf 6936804531906789441586) (lf 1171471)) (node (lf 62126769446929) (lf 139654083887216) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726246480931749908) (lf 720652915320127496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788374758) (lf 9932505108) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546503) (lf 100066833752104) (lf 15570108496) (lf 10671546503)) (node (lf 12685041835) (lf 1144014372453990444) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 846751502105542664) (lf 2056413) (lf 2056413)) (node (lf 16712130743) (lf 1310768) (lf 16712130743) (lf 16712130743))) (node (node (lf 1026915284114751620) (lf 116557896908816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 8855446071655795523656) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 855760899175481356) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 846766895268331556) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9740205152083120300038) (lf 3178833) (lf 127554758180906) (lf 9740205152083120300038)) (node (lf 103915460010125) (lf 13825917006) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 14161313828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943787) (lf 1062927584633421838) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764490) (lf 1008913528579162128) (lf 9003056040948131495986) (lf 927828394321764490)) (node (lf 7852154901) (lf 918834390145531934) (lf 7852154901) (lf 7852154901)) (node (lf 680007) (lf 6051198663690790535176) (lf 680007) (lf 680007)) (node (lf 13577312605488510992464) (lf 8781496937186935144468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1279072875734843404) (lf 138550680248444) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1548349) (lf 1116998272918945856) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 639588118269378572) (lf 794717) (lf 794717)) (node (lf 136905775456441) (lf 13154648132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 9298167936022699835476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 8560117989505461846028) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 8560054953404329705510) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1071947978161913894) (lf 1204363)) (node (lf 101716168335497) (lf 9298167898639304491024) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 122606285062156) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9003074034455920082956) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3195235) (lf 12348489776) (lf 13624254603)) (node (lf 2886000655) (lf 131954818023496) (lf 2886000655) (lf 2886000655)) (node (lf 44535523155985) (lf 1826864) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091597) (lf 7231862348601457147924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520417992845) (lf 14228676692) (lf 8781713129760258621496) (lf 88520417992845)) (node (lf 105015642841255) (lf 8855392005370522796062) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 765686706665242632) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 90170691289124) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 1135019269370642508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7600977398250670227520) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 10738565132) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 765702101975515172) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 6789203553321033809962) (lf 10000343173)) (node (lf 1053936882281627786) (lf 131951999451166) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 1004410478975811604) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 6272631653468280750094) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787531) (lf 3252619) (lf 129749620490288) (lf 112709673787531)) (node (lf 7583703081) (lf 139651802185806) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192721) (lf 134154579509328) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 9002776801278559600660) (lf 7584211023) (lf 7584211023))) (node (node (lf 696341) (lf 107214598815774) (lf 127556100358206) (lf 696341)) (node (lf 136901614297257) (lf 7527136365566029725736) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885001) (lf 1044909887320358920) (lf 16711885001) (lf 16711885001)) (node (lf 1135043461982863588) (lf 828755800662409258) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 9150666030031676768320) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 765688905688498188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 8707664933691781955620) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 103365502009386) (lf 13355786375)) (node (lf 59927477755949) (lf 109962706092076) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871749) (lf 1004393987374891044) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579047833768) (lf 1044913185855242254) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789794827) (lf 3383707) (lf 101167015591986) (lf 43432789794827)) (node (lf 16308953267) (lf 819747501761691678) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 6567671468958578475016) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983758) (lf 9002812830075578630164) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269787) (lf 918841537910636588) (lf 16375513168) (lf 1269787)) (node (lf 16845873323) (lf 8265042159511796252716) (lf 16845873323) (lf 16845873323)) (node (lf 1826971) (lf 104462731952136) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 1098976176351641650) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875314855) (lf 138548129792016) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1062926485121531916) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443547838) (lf 103365099356196) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 110512261111943) (lf 3424597) (lf 828760191729549360) (lf 110512261111943)) (node (lf 846771849111306380) (lf 16644489336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 1044951123167608870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 13087604776) (lf 129754318340146) (lf 9346855575561)) (node (lf 3825508373) (lf 1144014371514466334) (lf 3825508373) (lf 3825508373)) (node (lf 778263) (lf 8707529810309797806088) (lf 778263) (lf 778263)) (node (lf 13577312604388730732592) (lf 8707718968091217477652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 34636696870935) (lf 918841539252813888) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389140541) (lf 1135019268498227276) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 666609713886167052) (lf 8389369933) (lf 8389369933)) (node (lf 136904835801273) (lf 15570567272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174537) (lf 1144014370574942224) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 9372081013107238862932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7231970430594467725324) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 846767993437683750) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 9003074048749571244070) (lf 1597587)) (node (lf 128105521160357) (lf 9298275985030361579536) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 1004393985764278284) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 720657313769357326) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3228009) (lf 1044938474622779440) (lf 13624500363)) (node (lf 7449436175) (lf 113263388508236) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192783) (lf 1062972119552196658) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 9002749779680795328532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 15033983072) (lf 134152767569976) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 8855446048566051340318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7231889363602151653384) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 882795697656070180) (lf 8121131109) (lf 8121131109))) (node (node (lf 123708011454609) (lf 1008922877850550356) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 9371864829330008408128) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 6789140486433576091660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 93469494558756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 9002812842170206535722) (lf 11074117765)) (node (lf 26941055131661) (lf 94569274638376) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1098994317488193556) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 738668409583337486) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3449251) (lf 1071984262045827120) (lf 112711552868493)) (node (lf 26941055115281) (lf 138552693194836) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 1099008065611399276) (lf 1728707) (lf 1728707)) (node (lf 140203907735787) (lf 846758097833033748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558232961156) (lf 954870333990141982) (lf 134153170223166) (lf 116558232961156)) (node (lf 136352328261814) (lf 9150449844055423057960) (lf 136352328261814) (lf 136352328261814)) (node (lf 761883) (lf 7231925392399170682888) (lf 761883) (lf 761883)) (node (lf 1135043461982748884) (lf 1062942981286101034) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3020234789) (lf 86871082516496) (lf 3020234789) (lf 3020234789)) (node (lf 106115691389089) (lf 7600977402648716738632) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 7231889365801174908940) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 7010591500505180471332) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 8560172049193664806954) (lf 11208417415)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1004403882979688484) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 6936777490517815869454) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 3506559) (lf 104465550524466) (lf 87420906365063)) (node (lf 3825623077) (lf 8855193846986918133790) (lf 3825623077) (lf 3825623077)) (node (lf 8117540287063797563540) (lf 8707493781512778776584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 8707691946493453205524) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 1135014320024813612) (lf 134155988795496) (lf 1302683)) (node (lf 16845889707) (lf 8265069181109560524844) (lf 16845889707) (lf 16845889707)) (node (lf 2056395) (lf 9003056017858387312648) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 1098979474886524984) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981128999074) (lf 7084261372214724771856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115943859833552900) (lf 8265096221399022469198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 6789203536828359393292) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 11006509092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 3359063) (lf 1062947375842476080) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 112163071557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 1004406082405629994) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 765699907515662356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 1491107) (lf 9002857885863061717048) (lf 44531361898505)) (node (lf 7852236837) (lf 8265006123018195828766) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038938879508502) (lf 1098966279136378888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507124990184) (lf 9002893894868871446548) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613777399822) (lf 1116999922857476160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 1135023666544738388) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 6272640672762163413028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786647049) (lf 9298023783451228373008) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 9372081019704308629600) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 9002857861673805905932) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 11140464678) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p37473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1222963c4bd0b061382962c4bd09c14b0e1f084dca58310cc23352bf9082496c0bf52bd897a1372045c891111d0226044800501154aee2c087c0a5730ae41da52618c764982904c6030bd2482295bc59101a2060295ac4ed0b41499e25d9266a5671afc36185d2a4df163c93752b191ae221a957c599073605440c8526f8b42221c46b880f11aa49ba944c58f251149c62bd9270a55b057406d818ea55745dc1d992a9911e4a9e4488840a54b14dc3238780a4e749cc43a52a3910e4a8646b88d4a53f191c382527b8aea12ec8bb8889119621d493d529d8f264a6e2c386970f854a661bb924ca52f057c2cc917906ce052c0a882daa52b04dc93b5293910e45da948c3a102a245e2938c39124e14a3e3238702a51b1f3446a88d710720eca945c6b50f9d4a262b6924d24ea232427588cb11121682934c59324d14a1e15d83b4a50b0ff42145283a33a1ea2940c8cb119149fe4668877099949f643d889111a21ea2428c8751196214293dc137099921de45f8876a4ef15d493b52798a6a16a293bc4bb0a4213348d39176a4eb163c3c3924d0f9a2324939c8cb11b149c62c78787249a2324465881111b249be0be84fd0f9949b63cc874b24d7165c1cc87d6a4d314d42d65267899a21dc45f880702d9499630187d4a4c71ea42d0919da33a2322930c74b0b2e18bc2e987970d7e1f5292fc7170f514976393872d0ba5496e4488814a4b31d3c3be4805919620122d6c5810b59495e28d877ca4ab223c44888c0a4a70ecc407925191ae20e2927c5970e961f5a926c7870f51492e407924991ae200a357c5930d5d491e298877c838300cc0e052458b060f8426f52438876463a920c0952391184630986110a3948fe33786cea44b1e64903c7570fad46b60db8613240d0cf60db833d062a14743099224867b06dc0ef833d0e9a46b291ec03d019548ee04a80c2a47317dc26d873ea46f17a432852358bd619428fcc27523f122ae4558818a407182490152338f6e17c435640cd8c1e1b3a064c0c9000e0332918c5370a394746307866f23a20792917c5f70e6d016607480590a392b6e282850715b548b630186cea45715f427052298e9e489e29b864d0efd489603081e0a447026411b51f9807a032c8fc838888b315948b88459019548860dd870f05b52136442884ca43f116c2318564a43b1edc1c4521b8256486601e8138a42f18142e9521588020082909c3cd098e0f72908c52f0a39483e2f58652a41b011426d8140a417106c32952098df2194a903c06103c546b6309851c8f0701148d6477b8ef6141c3c1489f916e227a902c16302c20082901c05b03c91fce46287f2a403172436751ff80b608dc2e181e4a3fb17d435351fb8bfe1b8c31351f98f761ecc8b851f7a3c21ab21fbc3d108c20fda8b6c1b522d9229622e84570ac91f1e2db88a5118622523dfc7bf0a9e1f1a8fac3d107ed47ce030851ca3e3180c32951ef8c0619428f6c1b5007e09bc0e351eb80b60782455c8c510551f8e3f188aa9043230c41051e9836a011c2fd81cca3cf177c1e6802f08960f7c39286829047229434047df8fbe208a413c827113716dc3f1889aa3cb0f4c02e84850c1a101a8f1c6a523c319943338564a3bf174c01081db0ba600843ac91dd82a60c928edc1b50bf21c3c0e7800905b547663878736a3af001400381e10b8608da412c669046d1fc641287f0a3ab0f4402385fb07e5474e1e880470bf60fd2412c8c310494746007823688df1424192446988de1534234484b916e212a8e7c1b5008e17ec0e551cd9152206e45b881aa39702648e4c66f046d1abe2be852d0b551aae35585bb0d5d3bae3fc8e9b91ae203a6aac5ed0c9d03c62f987bc81df03bc00780f0943f1c3c39d4a1194221c9450f4d1d9a3a457a693cd271d360c047e84d2785fe0c0c7754d1da2c61b6c8b2429d9a3a349c698829d1a75349e14382831aa9347668b8d27052234728e3c09f0ac9471638785eb0e69470e2e986c50d5147063078b0b8cc61b5a584c3b7117a22fc41e4adb8b261f542af84868cb3196456d8b0b0c3e2c2242ac8b310a946fe2c985330b5546f65168a370c3a28e232cc65915c2187456f46598c42188c59346578cb216e432b51bb8b2612f4296851c9a1707d40f48d0aa373164c29a85aca32b164c8ca51918b2a464220dc41b082e14728dbc66f0da119c63388236a36b0dac8d9c79d0f36174a8d8d181032e46be0ae802088570ffc20081e4884b10ac2828424a35b0f4426d85f707ed46a606891a8a35719b43358564a353035451851a7911218b646588748c5718b42d9862aa34b15d4265816b234721dc45f8806a34315bc0b5859f233f20148cec8cb1111466e1b8832d076121ae217844e8fcb1f9443551998a66164c8c7854d0b5113de27e84f70f99465e2ca83fd232b10cc24451938b2646461fe848ca31f0ff42c98488a31b1e643ec518b8b2615fc2d451898f261f128c3c43308c91b566878d2d03f234da369c6d50b861b4a8c2c7cd2307205444888de90e319cc2b2436590922314438436386ca158c1b151818296056c0cb517f8bd6193a8bec68b0d3a174a8bdc68d0d3e174a8bcc15f032145de2c585210ad216828bac19102b604e28b9c56b095a113a8b8c093012e15928b7c5cd0b7645b602181cea2d704ac16d5169835a07028b3c03d0189) (ReplayFast.packedGroup 6 0x4e260bd854308f14e1e008813ea70b10cc23553838a6e4e06323877890ff21fc3b2537f806a02027fcc4bd0e663fe2932c75524c94df6399872b25654dee3c6888ea6f31a1498353778b2a0ff428e537585f60c0c7de52ad8b324ab29b9c3a102a20c8293fc72524fd4b7e2c992dea6e3164c29b85b0859b0b3437a536f8e4a4d9a9b6c8d110bf224442f527f897615ec1be927ea6d721ec468527f8f5204dc93f536981b6037c01053678af60df498845a18b1616829b2c43326c715fc232431f8e861e1c2bd837d0e3a0c7c3d4536191761d829afc4b10de94b9e0da92e6a6bb20e41da47918f221e3c2e94853917e214a9abc69126ad2036422880ca6b716042d453598b0216ba9abc6850ba54b262c09304a4f312445ae526f8ece22e446ac8d70b1e23543e645ad8b2616b2903d2550ecd461693784ed09d646122d7c593033616ba5a7c59907fa4b22447c599074e481a43ac0bd0041132e25d84ca8fc302b40b744dd8fc2164c2c0927910e90f9e26e92c307ce1aa243aca3f14aa223c3f085810b52147c29682b3071a298c8cd883b119621d45a78a5ca6ab201441d534b8cc64c1a5b3c8630ff12d3e2ba8b668fc31f8452f44e18a6213823f0ca3f111e1f8452a934b169e4d4e9958a66a4cf15d493353518f02181c28e534da69a1de29a7c74b0ef92d3e2b7815906560dc49a585910f262d3c927838b0566203c1d8534d8df20d1c3df534b8ade05642c8934aa62b04dc0b651cb85de0ba40b64b4d8b2e4c545a547e1969a297a001c003110a1f825a6d1cb269a2da42cb931516994d362b7888f14aa05642c88a3f26970e44407932386564c8a8e4c1b923914d2639985d2a397223c52a8a3f06620e348e5533f826605b25b3c4bb026e4cfa3fdc8050ff5223e4478b67144d21ee448887aa67f1c842664801908a20025b3c581244a2d9a99dc581244b14d42d4c5930b51218e46b886296cf295451f832b2676295451f896103362d9c1a293490566164c912933f13dd4d2651f82c9212d2d9e1a18b67147d4cee51f8a5507420d0c5b352a980ce295a4b0c581261d20960dc8824911f223c51349598ef24a9c930488f92c225644478a5ea3af151429e816c911f28fc52a832b06de162c2b78a5307424ccc94881ab01c60acc1dc88411122223c2d191770b42296c249849914ba147c52c91d714ad2d96358928e89c312f4270495992c24cec0a883a1266629541b78a3f06564aa44ac8345056642241c78b650eae4b2c192860f23d54d1e25d8525026e1c842ba84cca58712f49615345815a125c0875245897a49129a1c59907424892954d2a914c54d06449884307714cee4b08a5506de28fc5a58b4d2553162c19592a8a64f162c99352a9a5ea223c44888412551472e15991ca916322cc45852578a12495a929c5870d2e1ef25a3c74d0c5e1de2571c5870f7925864b08597168e4c5457151cb8b16494a7fcc3e709b92d1e5a38793074a057c1b381bb16a23fe43c9924f16993fe63c983a5249e0d0c51f833116cf0acc84b4b478f26057c1d2836703762d1c5a8c75723964b2a4b0c793147e3fe45a88aeb12c2057c5a783a126660da404c82370cde19a415983710e02428484e90a30dba2d9a7fcca551ff2289a8ebc4bd0e5e161496144e18e5e13827fcd33b14a61e4c0af836906ce06ec99982d523ae02649488a3f0356046411b85bb03920acc1c78d311ff207b47d351d78132016c8eb91eb0b8e008299fc38f21554cf641c83b6a6770e8452946d59ffa083c36a52a985660ee2929d2a925e923262c89252863f1d9418f88c8a57f164415c80d1257e0ed28e5c7990746057c8e59332a30b163c8c25339a61a1d92946c58f25194cde1ce859724494cd63c39330a66716640a8815f032d4cc61be871d24c54cbe28c851706414cb62198564a657165c98a53298e56174a993d2f5111e22444209325865a4c8e1b883b2a5e7162c2b6878725e54c8609b85750e42499a98fc3950b26489218fc8cb11750c7618e851b063d4c76405889111a146168c2817ca6371d5c97ec59725f94c662a7855106cd4c5e25d871b09994c561d19224a62749441da52918b324a42988c13724cd4c3e2c985aea61b18b445d530b8e8649d2931c58b0a5215b4931530989760f64264487fa54222e227fc8d710fe13fa983c7510eaa174a954d2a9076d4c162c985330b51210e4228842a6072374434c8b310d14c0634b846aa5ff1c5c96a52fd8f1a1f5a97dc58125a94be638e8764a5ef0e0c1e352f58a5215bc2d052f38f9a4a8c2d051cba3960da2978c599074a45e2977c61d0ecd4a2e2c783932515167629384b10b394bb62608564a5ab0e0c96a52eb8a124ad2974c6850f221ef2973c5ef039149260b6924911a94ad62cc92b4a5cb149c259859ea56b0e5c8bc44e18b0a1382407c8391082235c448880f111e4ad40be52e38722163c35a82bb076a20e446b880f11aa05f427e87d0a5c31ad437a522b897a48aa40bc845102d4b7e2bf85aaa5bb158c3e052db85fe3eea96cc67922c54b5e3a687490ba5494e929817ca5ab1e4c3e052d39072210446b8891101e223c0be853f0b41494692888d4a5a3165c1cf81910ac61f5a958d2b1101d4b3e3cb87950ba54b3601e8139002e032a953c4c10f2a1c5240ac815254e0ed2965c5970f320e943ee52c981c6)) (q (ReplayFast.packedGroup 6 0x425aa57ca5d0a42297aa56c84f103d52ae85984c71d9d1b2636586c90ba552a62f983f2a94f05640be54a5880e1472a51c1371de5528606993eea7a715c443593d30991527e264949da61a1d82a4dc7390e4a04dc1be8ef0a933200c74d8863292f514c0bd5495826e362aa49c0d102fd52462e28736a91f17dc1f7548d8a464dbaa45c52526dd5226a3b9487a33e1682a42c8c12907022c2d054818e1a1cdaa3fc091018551f64428764a8f70ff424353c7900a4a049e354798a821142a3bc15902d94de63489378a8eb10bc2a354738e921c52a38c6970e090fc602083f0a8df0fec9cf53d18ad2148425283d927a151b60708020a8d70fd42f9846aa8d3016c0f248238b6e208aa33c74b0f01519608b8488a8c7102c2078d5ca8c34ac42cf47c78f8e1a0aa2fc78d28bb1d2c3ea545b85ae1c52702c0ad1c09516632185d28e7f0fec39f54578bf647d2a2ac8691119514e27d8478a8a3124c9cf544f8a8605eaa26c6630d51512e02a8226a89314cc2d85447874e0642a22c6490ef549c61f09270a6734ce4266544380820fcaa20c47726061f2aa1fc51b032150f62af846ca8771d5c1d387dca873033c0cb543781aa0432a1ac4512867217440454318c9a190c1f9542f80a2020aa11c0c90cf2508aa16c3a5284950ae0419429802204e2a13c78724fd50963cc87d6a84702b470c542190d2204aa0fc7870f95507627e8764a83700ec01a8468a833157c235941788ca01041fa5415807a030aa08c86325425042a09d3470e424ce28bed17d086a1192a08c477281f15043e5540d8a8a1f32a05c07d07d2108aa04c5d3280f10e43608486a80b185c37f54038f0e50063a187caa7ff00dc04153fd802e04e2428c5c50e69105620a885109914fee04c91c88fcb1f9446853f98e861f329fbc6bd0fa14fd68d5848308794fce1fe8488a7e32d1c3c887c0a5e71d0c97953ef87f611e2440c627110222729f6c5f10d4d4fae21a8564a7d3146424453e780fe192c0928123084a01049f2c091019545d60a99174a7c7496c0c053e18a0a16a29efc15f032d4f762b4871b22ee469c26453db8f6615929ecc56f0b4205649ebc8871d3605ea9eac07f0a6e193494253d390ba21e29e8c4cb0c5a22242cf46ef88ee1bbc45ac7e511694f3e0a58020a79b1d0c9e5c7870f994f260af818ea78f475c3d4539da73a109a9e2c5f707e54f0e21984868e7f1adc23e47398e7e16f439c53c18a6a16c2455d16911560b429dfc42f08f14ef62a18478a777052c09853b98c1e0792441c78d0fb1000e0018882a76f496c46f93b58d6a1f429d9c7570fad4ec631f822ca75f192c21253ad911218b49a351dd83aa47729d5c09501954e969d28760a75315f429685a8a74f011c2fd81cea74b13e420953a38f1a1f529d0d37d0fa94e7e2178476a73b145c3bf539b8a821eaa9ccc5170f014e5e02283f2a713038c2198488a6eb14d48c553118c9a109297ac78725154b962f683eea5a7235c38152998c8e49c61fe8420a34314c48d051ff806e00ec26f51d182a6015e02b851ca3870fac95e51b187fa108a8d2c7170266138a8d0c57d0b5145d60a680209a1716349c443e7897a0f9a46bc6632385232e2ba9310918b162c969480f8b16203a461c599236122fe25d91a4917b162c8d048b78b3245d2459c37724e1229e18093749147162c97241c18bce070244cc57b2531225e2c592f4912306e48ff4845837247422d2c1f31a1505fe2c8817e8463162c2d241b1836208c21edc3cd07b50f761e683dc87bf0f341ef44798b1a11e2266c4bb0999132625d84c8899f12ec26745a38b16168a3e6c58f0f9905ee2c8817a830316440c047cf8b1e1f3a3e5c58f0f951f4e2c787d288ff163423f447d8b1a11f223bc58d08ed11ee2c6847a906b211441a47ff91221ffa405c89110151fae45b87ea910323144404849918a212240cc8c51031225646288a690bb22cc42e47fd91661ff2442c8bf117920c645f883090af232c42b485b9196216a2a3c8d70a8d20a646b8828906f20dc451484f906e213a3f6c8850fd916de46185b68863230c21845b7912a16da441c8990b6d220644b85b68a8f22042a348579106151a218c8570861074e30081af835e074a2cec58b0b3905f62c8817c8b3f162c2cf412d8e1e04b418582daa58714bc2c192c28fa3163c3e84ff98b0a3fe2932c59724c94e560cf930ea40706dc90152238372488a914c337245147ae0db91eaa48306e49204a1f8bf2287a215c1b708554e4e30791b68ce306e4338518d8b2e46320e7c1b5039d07360da81cc87df0f441f743f587a20fd238ac4c10e2904c62618130839306d40e441cb836a072a0e3c1b5038d078e0db81e283cb06dc0f245ab8b2616aa0f0c1b703c1077e0db81de83bb06dc0ee44e5897a139226fc4bd09bd138e25e84e2887b0f5421e43f187a20fc21f9c3d107e512262ca84888b63164c2d8440787a6101a11bc1b9046d122e2ca848a890f1654243448d8b2a1232247c595091d1f762cb87dc8fab165c3ea47d98b2e1f6216dc1bb05b545ae0dd916a832b16640ca418f8b32063a8bcc59922f106462cc8190832716640c947d78b2e1f5a3edc5970fb54cce1d09332a7231e34927531b873a4c6a953c751254d4e3e299918aa30316648c041978b32065a9c6c3ff0a394e2e255867922a5) (q (ReplayFast.packedGroup 6 0x15ac2cf55c78082571604880c4ab87025406255c1836e06d411455bf80861392adec043008e137aaddc5c70b961b42adcc5c10016174409c8737258956de301864f2b6b16ec368537d83ca1d5430787dca6f34df49bc8700ab6722c437955b186fe05baad7c52f250956b60dd81b906c556ae2a08476ab531c3cad3c5f10e6d567e95e959f258956961e085aaab47057c0d155a1a58a4af4095959f808a04e2acec54f0aa20da2acdc7912901566630881e491874604acb8197118615842028488ab2f14640a784892b2b10ec0105593891a122c28c95918ac2065a922c52f2489563e0568e02ab1b12bc0568dd2ab17199c21e55898a5e10a2ac3c2370cde19a43804f2f85163cbaac2c03d0082137aac1c61d22b946beab591aea7431e443e153798f1a4de49d05581852e39429b4c5e9045146be9b4956b032a064c0a791aeaaff01e40398020aa1700fca85557d812203b2935c79924d555ee03f8122aaf318a4abbc837103d55c60cc9570aaeb057c0c95573880a03842445571872e0f1aab7c7211ef955b62e4873aa75f01fc9d755098e865422a96d56d2a5a0bac1738f1caadb3a0c7a982fd1e3155ae0ad814b032155a6a5683daa777056c9dd5567872e064aab2c14b25694d9eab29367066629caab2c56f26ce5594a8883330b422224316934714e1559619c833314ed558e2c395618d461f0aaafc62900d655763f688a0aab7056c2b255598c7e1c12aabc0952aab00d4062555389265546217847aaa8f04dc745553986f23da29b3c33906660ca4a9c83c1077e06745148a772aa2551c0ac8a71283229e42929366aaa329dca828a7128271494a09554f8d321f0aaa6c1371de1552e0568aaaaa931acc3e855478b0252faaa2c16105b552fe97e878d0ea21f04a5f87c2aa831c4c16d53cf829e4f3aa9cc333067229dc1998a71026e15d4292954106660ca4a9c9505267154e609b9541027a0ce43cc83990fae141c2d69538aa8714942958a92aa831c5c97d9418aa7f070c010553da87e16ac968c5070a124b42a1fc5510a9e0e7ca1f953b873e1f5aa9cc7391d1154de2bf930eaa6b01fc2998428aa671a643df55318b921aa2a97c43d0ac954b674382e51cf549f639c8f7c906749f426647978f2e1f72182c4cd10660c12a95d15721d20bb47ef55298cfe1eaaa93c69904fd390e14782910512390aa90d5212a52549c814825b1b6d54a611d8251049e36f2a93c243048a3732a90d5211f4a366c1248f8caa4354846cc82551f25549611d8253049e4142a91c243048e4282a90c23f047a3682a8fc12702a954768528ddb049240ca9c3c005270d546e02195198bf2073aa88c5292a21545e34c8278aa2b01148fa55138a7a1682a88c5251571543e30386050a3954362908523152953ae2f594eaa95f090c1279034a5b752bca8692db21b5543617482ed1fad52be7f494af2269542e2fa8273039d54262b49338aa0f0f64265487f8f0e21fc3e655058e8629eaa81c70f22d554061b3867106c553fe0038236a9eb09b441254c3812a530aa70cc71195e0b9465154af85ca43eaa45c2350ba520ce43d8832a8331c8438e8abea5ff35a467281031c594aa625b85a2917b14a445e4e998ade14a4a434415882a297222ad4d90841105697f8a550aea11540cf819d14c2270c51381591d3229949648a570a46294c20a8a630e4204dc9a388cb10fa0dbc406816b0f2602b4a7f527ba592160434b941925353a660ac89c30aea294c20a948b14c5105629a94e1066a1d3c8c58717254a1e0452c8a570c2e19241ec84a90a4628fc954841488ab4bfc52a94f514c20e0c22a4e0f866a1d3c952445588aa1c5ca57927b14bd1156a578a5f0aea1efc33b869714b245dc444885b1d3206644e180c9095a02b422a84510a86383c45e4e998aea52bc52f8a530f7e1a4434b8a5922ee22243168805144e056409b84cd099651dc0b58447072a535409e81c905fe3a62a7fd29b14b1383e2638e0e8287161c34b8464827b050c004813ca9fb0e5c1e154fb8a6e4a62a7cd45508f953d6a5794f5284e2992a7bc5370c8e1082a7aca6729e34cac52954df8c12079297fd2ff14b9508e16b873ca5ff2954a6f819d033e508ca7894f30e86270c513815925fe04dc2928575099a21f4316880d117605ac3b080ad0c3a29649c78a56a5ff160497f54f3a676298aa78ca532636299aa11ca5529be294c2ba84bb033a067c5328a270b22056498f8a670f0e53c453185250e861c6ca11857f271e295c30e8761117222ec2a3862d250210b426487a507ae19dc23254f18a6a462ca1154e18a6a496619a9258a847270c53286d90d56508c52c54df94ba537ca7054efa75a45daa76c03f01854b8615e92e09123026444854eb8bd21efaa6fd4df14a62954a74c33529cf0e0ca72c3950785538e09b84cca9bf537c52e94e194be45dc444862d268e298aa6fca5d295e2954532926d284e299a8fec66923f953762a685a8a9b7025411b54d9807647d2a6bc3d50ac9535619983c2a56f0e4c95b54d38ad2167aa68c6c7090d533e30b86f4a99b180c96754cb8a36065aa64c673013e08daa63c03f039d53163a18764a98716ec11b54c18c7219142e954bf8be21ceaa5ec5f12977198c2e954b98f320d9aa5bd2a125e9513e069944f08f552d63268780a967034c08654b183fe) (ReplayFast.packedGroup 6 0x5a0e4bb83d912f159764cc898d07b226a2a2cc0dd08761222a02d62d0d4a19943ea53f78d625012958c57d09bd1eb631b94588f4f1e9c29e87ac991b0564b2e4c7f8b464ac40bf4c7d902e23849fb4c6398fa318c63f824f18b1318e11e8c6298fb323462e824318f930266148c0887ef01042f983f6ad0331c4657824f192d59fe002800701e52c4e06880d5162559f60dd81b906d553d604a94f4acf71c542e94c0b80aa0202604cc0918154946abb862698f70edc92887d0982728fc63d8c9703d207cc0fa8c711826584c65e4c638476318ab3cc00b019525a601f8968acef17bc640c03f0395313e6388c850476325a617cc45189e094c6244c21990230841238c2e9903091412f8c80aceb306c62c824d18d159ce6448259194d59b618783a8985318240ef4c25acda3094614824f183559b6b368c5d04aa318ab38c20104a228fab37c00f046d59b6128825b1919597e64b8c33047e3212b09c5ef044200e40e54c75843631d2632c7ed103930462e186a89813302460881ff18c930261008c08991f10bc3c39612981731746058207191d329630481e295f32bf41ec8af898eb182402a81e2981308346044c738c1e077a62fc05b03b9315e304965e981f329462b8c0f191207ac1018c7298af32940f38c5d18be07c41048c572cce3022607c1e703d207f40ff8c752cce303a639c1e7194a31ccb338c0aacd701540f0566980aa0772b33c0552ccb18240f05663966a0e4c56b5661ac221f3a5c7c527171d597e0f080150ba559763c39184985b183c0f04c1f983e0a24616565b809e06bab2cc7432821595e02880f2acab16542cb86d2aca71b8cb28c5ff0c51593e26d9514ac9b16542cb86f90da531b68e0828718d9592e34785d2ac9319bcb24416b82b215bc0b554d38a42534ab24c60f0dad591e3f5882cac8b183c8f556418132016c0794ca5ac823294644820118bd590e17982f71fa95906b208c8f040a3172b20c1fd04163192b1fcfc72226080484a563d8402081c696563b8a6e021ab1cc02922d14736030805b09111a068e68680aaf317fc2ee95792c6f00b48b443f3a3aa0fcc01d822c8b6b16cc2da8680ac6b213c3f74ed1ac6a3b4417e8fb2ac6b0b9c1728e92ac671af43e755c587f6126423c4bd78d6e127c23d4bd18a52149c5e8431b8a361f543eb860f063607925e4c035022a57125e1cbc9178612645eb563185ee0b847d0562fac5e0bdc1708fb6ac5f3f0c17590d2977f12ac5df4bc1892a126c5e04bbf893e12c45df4bc9892612945e4562d8cc61a92b15ce8b1e4e0bdc7b0562980a6581ab13c5310b0a1cbc95e56258d8a100c24356238b0610cc34983eb08c94e7629b939ca967125ca5956218bd217c43bc561f8a4e12642cf561d85260a947fd561b8a4e08c2a08c52707f6126435e82312822221ab0cca7d258629fab0bc05b26f9585627484fb0b3e4ac40be5613893e1accb0887cb09d613e42cf945508ed584646e88df10d2022c23b84e90b3d583e6e68fa504be4282b01c6430efd579633485f504ce1aa2a5fc265007e032a7f1c2672bb925461978a4081e34bf43a89391070625443df95e501e216fc3c687c30b0a1cea4a8cfe30b0e1614af280f1001a172c00d85bf07060eac97b895101961054b018237039654824a8cfe30b0a579407885810ace0e0c97e874127224c6c34c83c306524d9c4a889669fc7579407885cb07064e447f194beab6714a411895b3111958360058019018557960dc838303760d8a7e8c5f30bee1efa681cfd1040207d41068d029fa3579410381ef1a1d03c60788fd0a09f413cb0690a6abcb5794683560d9f62096c6ee560b9f5e096c6ed504fa09e3f5c1288e00a09f093c12a8daa9fa30e0c1e1936727224c6c1a04f999f32413c7e8823b213d3e66b05823d049e3e62b05cfab048640ba078c58501e158262c3869d0f85581e01b8086abab001caea56058df248da903c01b001a032a4b6d3190f8525a62fa81ca92a325444b4920712d9580e1c19601a6ce0f0aaffc801112557f605681129fc73f8c97e55fb8bf2072241ac721106957e6a758650abef363c1218d8c93e702c405589f2abeb00fc0e3534ba6ce0d02078c38325fa141c3c687d9272252fc3e180f126955186a30817aabe7400480582ef1d453f8e283878d0b0a03c47f155f18476090411f8fb321a6542c6ef55e1a10a425c17182e105be4334767951b1f6103c62c2873301e24af2a34c80502d13f8eaf0801b28d120d69a3813710fa20d41834f9d9f3a3f8c1208faeabdf36a47f182591f5d57b61768f12abd73ec46d582591fc957a616f8f26abcf416c855823b048208fc7ec913b2a16380aaf0c5850f1a4c1c39995e10f7957960fd8f80a40f14a430f92070b41577e8428fbb04a643da7c7cf8f2bbe41fc11d8fb6abbf09041238fa0abab005c0a04f8fa07a40941298f8ea8d3141ca3495df260e0054aea55e3abc657947dc82fb1d21579617c82f71dad578e86a8ed106063ecaaf0c5072b3e4af42f995dea643149499055df803a007c98355dd8bea0722aedc03d028151a6005800d260d05ce307946882d305a429f8172abb31f24a828a76abaf575c25684b71549575e4e984ab1395575609c802107a2137aae9c5290b4157462c286910e661ef2ae7c47b2b9b14ec2cf55cb8fb21f6c3aa92ceab93)))) (q (q (ReplayFast.packedGroup 6 0x1d5c1d187daaf1f17cc1f748558a562152a3ec3910e865b741d984ed28fa20f2a4fc71d0e422fba9d2c3fd0a66115421085f72f1e1f128c9c525293d22ee3a192a12daa464c3e84855899221e4316885511764e92bd1c61f0ec52c265848764af4319cc21e579f859e0ee2435c49710d55e768d98564af372214a0e57998d621f6a229d36d08a55286254842f294148ae296922aaf2f13e49cf51b18a6646c290ac3d324295e5694087a6af2714b4ac29758af231d0cb6e445587fa14cc22a96e0af1f17cc2f48420a327033c35891929dd73bac0874adb8d8e2b6c2d4578d8eae1f52bc5c64b0dfd5e2611d8fd68c9f17a4327578785660aec5a157858e361ea2039c07300415e0e1c993ccaf0315dcb74577f8f1a553ab72c49501b25b92039d17503aa01cc0708063880a018abbec07f08515dee01f9714a92316e4a485779865a2a12bbbd0ff05fa3f1a768ced11f7a433c1758edaaeeb16fc2e7873697eb1c743908bf4ae7716e4b9d4f0b9d9a3c3c3748f0aaee716fc2e3864eaee30894901822c891f171c1e985cb07aa123a99cc52526715dbe048976d80a203a2bb5ca4700ce273abb4d3670795515e0239456aecf010c0e6576580fe08aabb1c0432e355d8604880e8aebf1d643a9917aaebb1c443ad575b83ba077c02f8610aeb314b491593c525615d5e0f0805f06415d561c990888803100490855318b7a54c2ba9c24f1fc95d4603981d504495d3e0da81b904ed5d3611694c12e85477e0dd82d523bd5d2e95093f8ae930b9c86b5747a10e0b9c83b57458a0e14241915743845a0894304917eae83199c2f985650f3a1a92b9fc12b06cd4c5e29293168ccf17cc33386a4ae7b17d40e6573b8b861a92b9cc5070a120c82b9bc5bb0b921cdab9ac0d308f15cceb8f95a6ae63014404057278f0e5c9a9d9c39d27655cbe2dd85c90e69445e1978a48a21f424488786e3222d5bc611396f104595cb67bd8f4f0dc63ddab95c7570fb55ca684b911d0dc64452b93d6ad27995c962818564ae471c3cb7957218be217cc272571f8b7a17243524bcb8a4a14ac5e5571d885e124c35e96110fa1572624995c8ae3717d40e7546d812a031a06ec0dd28d95c661198368ae2f19fc1bd87a6ae2b17e40e657138be21cd2b88d057206a093c7cf570f877e3da2b86c1bf05563ec2b85c59507fa4842b84d11f07823df2b83c56109115c1625284ad13915c0e1cc918ca897512c116570185fa3c9ab7fc23b1e4d5bf634485d288df141c237544ba896020ab7dd12b20d2092c8a956f98cfe02bc22856f787320f0ab7ac493174954562f99514ade717e439b47978be258b43cb86a4a38f165c3cc91c706d15bc602a81e4addf06fc79356eda9021cdc16b8366aadb16ecab643e78a5e0f9ab75c54502fd5ba61b983b3119220ec2a292812dcf0dcc38e87a898f70aec3a186b5071e31eab72c6b72aa15b8e002800701d15b862999284adbf508423c56dd872223242a2928cadb71eaca3cc53d28f15b6638e96d78cf21e9ab6ace9b254205fc2a293f8aa473eb4a919030ada71c743908baaada30f4c25f851c816b02d405d8020ad9f48dc2f48c10ad9b38741768de8ad973f2484b91152ce237d2b64d1092236112c6fa4f9d9f3a5b24129823b20e15b2686382472065376e6ed84c71aed5b1eb638259047e4182b63d0b1049a40aab62c5bb0b861952b61d09b214a131c75f56c1a23e3b8c26391088ed3100403140718852108c2f691f480df014401a8084800301bc00080708ec71d8c2758768926f1d0c35987d12606554249ac935126e00824a4c94912960082b5fc7570ea20b6ab5ec5ab0a0a142424496bb8ac2063aa83c5712a0d315e0db8c56aa1314a4a8447e18af21f82977c52725dd4fd62a693f4a57f0e3495f56a186725a825e1cbbf17852f0624f8bc0ac7b0814b1e564385f6590aa91c23b2a4551dea888abca81714bca0553dd8a424f72218c56f28ed0f3e1e784309167056445956058c06581218dc05f063552fe04a94bead7314d49a7544782a2511a0e0c1ad03811c4e38885c90b8a1b4438987dca56314b4958553d833a54f27fcc52f1ff15ade292936ea91304dca4451858f0e0e448c256b5902a05faacac48d09161014aca46f78b3a12c444688b10ded5ace3aa8751259e4acc3ec5211897a4842b58c49907f611dab57c56527eb026c9fa536fa6de151493f55c582be16643c985870ac952262b485212911269e21795c492bf255c4af89970cfa26da4aec7210e3a269a419c7251065255e4ab86790cfe25724abc9950cf6255ab56c8d925021e92b55c52d0afa4af2b53c3d50b960f4c2e396a6a6c70f441ea9362ad530f441e985c70b7e14cc210842300fe19428a6c0b111d1452e8a590b50dbe4532b53c6cf090d5a96af18ee105be3a7a247c6cf091d5a362b187c29a071adc35e89b88b4b340cb4685a51f1207fc68956a389fa05f2b50c64904555a7e1c383caad3b003400d814301955a6e1ae8564ad330b7cb4bd695208a094c81356958476091c84856938e2e148c465498f8f261f0a4c3c98f092612944c3498f931e12644c2414387a20f540a1569187a20f542c3869708d95a3e6e58df1048236eaa68c3d507a65342b46cd031a6e3eac0f68ffca9ef0f441e994f6ad1714c426f568982a20c92b43c1550a395a1674182ed1cf5) (q (ReplayFast.packedGroup 6 0x4a841c994990fa20a4c7a351cb80062a1429485790b42222431684c923964d1c54151cb94862a1454687430a5215e42d0888b110a472c53e8623123a1d9a8e5c585150a2a343a185290af216844458885111220140ac875d0a5e0d1448e87650e2e472cad08f50b017000cbeb5809a2e2032abddc07f286945f62c3807f25860f8439584250c7245f4a605779897a1654219918708d615941f680b702c201cab59d2c509ca14bc8ea527dad661f5a460c78d118147d624c8ba4942717cc8fa491d865e290a48cc961099120f679381e91e61051e09580430281000e26489612f760cb4bbc8a130a5613240a3838d1586246448e8ac9264a000c41c883d15464a84442869724f95de63ae832d2ef1601e12f8f48b00b0aec1568a60afff12c4bff5803901e0ed2be2c4b104614de6282848891834de492948b991725f1446058018bf60fd22d9c5b32cb55ffe443961aaffb4cac19f535f8c3a4d7a9e2c4df278a4b12bfdc3fb2c36221c4319450a90b520c420526f8e8649bc3b3853d290949be3a1926eaff3161c05f86a327095fde02181c6afeb0a5c7a157f39a023c9c0f68f30afe314a441c88412f8b4a8404597c4afdf06ec0db8326afdb20ec40291d6afcf1a5c3804a13899225845094c7b865a31eabbcd32b16db0cfc7b04a1389922db40a3838d02b25de49928be106e220ec41e8ab91192201444285850a5e269c38b97e7258a284c55157eba65629cabf4c72b28b55f9e38b872125862ae2beac2c514bd5f464438896af9f0a2c79854999d364fde0ac817ea4fb1d0c3e893f70ecd1da60ea876896db2a54535932726560e4454e44c981ae2a2c3ae84c90e36131493e416782ce365a264c0d715061abc06b8b6d14fa2a142648a8709623dca264c0d714d2132406b8159150a15b45b68a7d0a562fdc44488052fa24a0444392a10b061d740ba97d52fce5f3c1be84310f4e04cc33b92c509be526423585f707121584b7657e7950a05d438b92c7026610c41bf949914a95f5606b8a8516da29f42958bf711124a0444392a110c615b4283871d2f9e0df4998924d0a821e1454687dd0d621b1cb588a80af5f0e4c0bf4b6d8992160c06b9245237e04cc542852917ee222440297e68993035c53f8b6d2f5e035c54180d714d21c6c06b97d509920f64a248a7cafab21cc950932b2f062a32bd7c6af16db035c3ae97d516da5fa4bd78b98afd3035c2948bf711124a0453f837d2db15f8e2f985f125792db6bea80d7175e4cc43c38bbb26562db2bead7e301ae5f5454257e786fa10c2beac0d714fe5f54bf2d3310f0e2a32bf1c0d714d15ebe33c8f792e665ebabf0c86d102e05eab72c8632dc95f7e9958b6aa8675f6cbe0943328f15f6e2bd97daafbb145c283977d8c965df2bedc37f0cfe5f04becd31d0f555f4605180bf2fa15f5e9958a68afab14a45fb88872542218cbe787570fb61ac43638a812fa7124c06c9550afa305bc1bf8a54af9f0e2c1d193cd15195f362e186a6af9719dcb47824d04b2409abdac37b2f695f261f08466af8f014401040a98e3602a299fc3b526aa05ba509c579267d22fe05683d9117d281e5098a0707b22832be2d51327f151aea358466af870ae415d8a1aaf8315e4058816eaf7f0ea47b54eeb9dd605fabdec0b114a50fae1f584e4af770aec7a75795af2a2222bdcc0ef1c6922d635b88b4af6f02ac0b757b58cf61e9abd9c05b01d15ec6ac280c4af370fa48ff95852b7a0122bc8d32b14d9205640a817caf032b6c363854d0a9e121c28b87d4adb719e42bd80ad095e05bc404880d10ba234cb6d56e9819e028c09056dd846e0db2a37c49128dd5b561c680d905765ad2b2bc2b90576274aab7c52917ed4c5e2b9931681af035cab789af15aa2b1c1c89326aadf1abc4d78be1157d52662c1869b017e11ac0908125086e10ccb2b547d87c21092a1ac0bf024950764079286a4cf08748f6522fa40a159206bc9af01ae4cac0a38b8482f305e423e4bff8e72157c2a7948107d617c42324bf78ada168245ac6f5116a11f206bc9af01ae54dc9958b76935f0e344d74bcd908621f24d8c9b1094612d454849b19392126c4e649af86e61c7419683b3107a22144d396e90a7e23224d3c4ed2839269626f922f2589268e06c89a690ab0e340bf471f8aee1eac2a0844c8e334c740b746bb9e9e34040ff8f268597034c217949902dd035e06b838d06e61c741969781076620f4276979a81af035c0a3c38d264d035e06b86af028d05260ac92be828f0cb44d789b106e22e149958bff000613b4bc840d781ae15ac29485a11126210c1c69324826b0b2c1dc40d78eba1ce4bd7956f01ae2f344d289a30a562dfc35d80038af205641b8832d0e860e44a3e9791264a4a3438c871f028e052441c883b107a1e2c9508805110a1f440b6816f0ece17fc09a80028153129c42a40038152000a5f0c5250e42499a45dc0ad286a1f8206bd7b12ade2fbc2bc8b7f01ae1aee9958bf681af0dc40ac832d134626943a1839128fa5b741d9928d0e321c7c0a38149107220ec3c592a111765b5440287d117c205b435d80d7026a000aab7c75d0e7255ba933c159026e0dc493357b18eba1ce4bd7c71d1ef94efe24993beaf5b1b1cbd257ab865e5e8abd4c3d9099121562b883d90c3a2152264c5250ae21322bd3c759271951b6132946caf4b) (ReplayFast.packedGroup 6 0x628e143906eaba3430c3af90cca29f453c86186e12175453e37286e3229d4ca62c295d126521ef2c50c04d004a03dc035589f89425cd2c4ed347026e21f44068168a02f001c0764fd385120a4480b4da19fa63682a65d6af2995626e9be9617029e065abcdc52f2f3543fe40688d32499435687f8fb921b20bc486a50ffb1363f5416f90feb1370b741728fc69943610465048d58f0e0e440ac8377102a0ed427e88d4b133218c95095ceb0671d343a485d324ba60cac4bc6c728bd5e5e95088630d7a5e5c3e558958cd219941b45893890e122c20280e8b123472400781e0b11f1cf4b458736811b0234059588d80aa084c043588b9f463f040fa8f82ac1f0cbc5314e939d260bbc7e34fd39fa6583c12782511bf9583e7e98dd704b6583a7e9c25d04be094c6e64da19fa636846cd82612c1d368612b8da09fa73eb46d382551fa53c7e7928e7b098e3c7aa52c61129494aee3c692bab1130cb453b54758ad612b42d1458d8b1a15aca3a4b67885e125c06a847b16ce4d12c43c5850f1a1ef2c42cf13223e0bdc7f45883825204e2c31c4bd09821cf2c30c38f276913be1d5817888eb13bc23a88568fbb1d5c3ee55cf88fa11ec27c940ea8b70b541848021038608a23e9c0e328b6066c2a68551091214640c7453b8942573c44398630a7506060c0817f09f613f42a1854508fe4c0c3e9578d8942618427488872f1962063cc87d4b0ff1dcc2f594910ca961e61879878b0fb103c1ed587b84ce5c6ac3cc21103b961de19c83cab0eb3b6c77082ff1d2561ce2c2872f25a961c61679341255161be2759274b0db19a4911586b8ade1682babc31d0b8a1d4cbab44f7872213dac07c38b02fd5f863208635259d13de9508e9b09ed5e360c0817f09da5e32ae7c8631d36603a274c8132b9e21a4274847c8a77168c118853b2fc15cd62b685a2a77b4ef44439734b0d3004c00c80e8a3871cc429891c2ad7b4d2c19f545b83365af29fac56127e94a761c1929c97971d4ca2d46678a522f2a22bc4570ccd541e291950680df045403755b9803a56e28c2c56d2309565e0a59596a52f56b494b5867886a19d2c2ec53130b96196387873ca56f0e4c95b585d8e5e49629ccc505273161561c986b530a95bae307923ea56f3a6cb7592b6ae6b034c250985d046214fc29d84e902fe5084b9a57b381325ecabf0c4ed2fc15bae06896eab0c714fc2d157e181a65f8423d544f81a61284c2e85a30716221c3ee8e9b10c61ac4a27586189424ef227bc17f0302151427b585f8966586ac2ec4a10b464ef4443580b8c6a0ffc2104d0b81b2602a451c173045111e625080d30a4e228c1fd888708f2218c685585ba4420d9ac2cc6030ba5615e324878091ab235441c5855910e614e74d92a10f9e1f442a296a2b0a317e439e48c5872220e442088c52542022ca8984f68def188437b583d84fa5cf413b437b86f660f295bd2a11d360e4c27b92b69b4309646d0584f910e168aab0c7932ac161363d6822cb09717bc8b658498c6a1e02c23c5f10e790faea8c83eb039d61163c98368a3bf0b5c8ef58438f0e1eaa6b7cd6f02063952c1fc393307d610626184c105b54d3e3a5934f0ef2192419d583f8f0e58cc9f188df09da022c5fb53e3ac66237c06c93e2a3eb46ac3674b8d971a47d45c94b8d89622e32c1ec67b0f5560ee29892c6b07317dc2325837872658cac1ac01500360f4c0748488b06718ec3bd53bd90c63a6c069818102fe13ec9de579789265e5a45cc529117160c61c98a8cb05f18f4c17546d807e51b2c17c6310ba5028621b80a0a9af12fca6b582d849240d2c15c2ad076960a634d846ab04f16fc2e7873ab04b15b492658238d2e11a2c10c6a30f8946768ce87aab03f0cb49a0581dac460f4c9e1581b8c961082c0cc4330915588e25e859508665894b115817956e4cb62ca932ca92f218c74d85450a82525ac0ac3ed09bd57362ca84332c4a461c349868725d9513eae6944eb02718a41ed981190922272a27c4a1289d603e069944f2b9b13ec23e447990263a6c43488872b9a11e2c06c5952c4a4bb2c05c7d50fae1ac41c595cf02fe14fc2a1859f28aa11eabcec4a10ad6167c4438e9b10c65de2b11d6232f394bb62e991b325d95e3629f859eaef310bc0699496ab9f204c74d8869110e573ab8ec7c30f821a4439d56e588061232a4ec5412d614c363909347261a1d8aa4cc2d502614c062c39300a3eb12c48fa5487911220148bec37902dd05ae2b7948702d53136a4e84cc971b127c5c6491988061472460c04508451d9e2b5971c8ecb12acb7a44ffadca221a264d2a7256505e648c95370992000c3c9891902b22a14294856f0b42221c444888b111a3a6c402862d110a22c49a38a8302f22a1c27f861d09621d9c27e817d02f61d0c5348a8d2f1a1ac4a4c44ff920a241c21f8a7d2c3245f438b97ab148505e60018a850a5215bc2d088890c5a4d1c541888b110a201444392a110c613243c98905120e24642c381590b221a5c4608a8d14d21d0c3b287670c2e188c521977915021bfc24c83fb0d62313427f81790fa11d9e3b3876105ea0bec0b64765920a241c21f8a7d2c3245f438b891d0ec9526614786f4a397002c00e8138923324640018a7f150a15e429485a1110e602c54691cb07265264067957b14fa12940018a8d0e8614a42bc85a1110e))) (q (ReplayFast.packedGroup 6 0x65fe041997d801e030acbdc773068901b60368001009a03d4a3f8e2ab2f3091c7a15977847217e4a639975b2a66542cb2c8212cb5363ecb28d931b1e092c6ca5973898e3dba501c447020a280acb8c74905b565becb78f1504b63ce2cb7c249048a3c72cb6c5c90e7965ae05880ab139565a63db97370d59282e0558a0ab2cf1d7c79b5965b2ca3cfc1248f64b2cb09841268f38b2c73ddc3af8f60941702c45055961b2c2363c11d8d8cb2c3094411f8f14b2bf655ccaecd971e9e08fc7a1595bb02218aacacc5c90d5913468b695190e7a623c26895bcb2af08e406459558472654c0649950b2a7654c12c824d1e65654e79f823f1e9165466c88d950482363aca7c1592925600e0ac83770ade600aca6d1cf09c5652e0cd9290b2930e44c2955cf902e2384409886901a61accae75947a682460c94559458a665374a3d59438a6e1d3c19b94b4b283179c1ee94ada95a0702a37d46f2a0d56fe02395beadf30e1caa756b1897a14c419a851d064a1e04303864923d54f3e9e7851c88fb0fec24e847c92b310bcb7c487f8e96256240ac5250e361d0c43f44fd82b220541da84fd107220ec950880523ae1f32a94c57b06fe54a2a07d61f0d7a221c43192a1281e5ac2c9fc585097a138439796270f7a011445294a8b27b06940bc546f90e6218ca37593b8e965092c9cc19f0d5d4db69b687aab26f06641e559358ef21df43d6833ab26715140b756df8a5a462aa59c0ad2dbe1fe4a5959318e561e4c8b58366b25f00d4041992d801e0312c95c57f08cd64a63269900b24f16040ce930eb24b0a443e559238a5e108ac90c19d0b594fbe24e93ee90d715e4056886aaf2f1e1cbcb591f8b0a15928c2c1592309647698e8898b2373a6ca53591989d61682c8bc6bd1ef564562c386a3319d644e06a9898b22305641c8837702de200c74d92a1294e13f49e5590f86520c7a38cc71924994d0606897ae87730cb41dc4331912e0cc49a043b185660ec2c86d5ff0b450b2e0ac80ad092e0b2aad8c0ab2b61524e1c69492b2170e3c3b348338ae6148c41959098bda1de2c83c5b90c061cf43bc56618ad6124cb305903b206620c922590586e25222c81c5610aa20f9405e8466b20314dc21457678bf25d9ac7fc1bb036e0c72c3ec5db30f941760af8799074a0da26b2cd6522ba103c8a34d21a0ba103c69058fda266415c14c900eb1f7548413b8a54859b187c16658f98b0a4b52226c2df21e9104e22686db082522d606a88b4934325744d0409b813603b2c7bcd9101ee33f2c7ad68312e930066008f16b1e709347c657cd8b725f32600cf33048a3642508ca110e42273a4ddd6d3177a1c945d449a193421c944dd4bf597ea30043928bf291930e440ac878706ee4a3427e88c8afe35fc41da52318ca619443a79230b0eb44d43af912caeef61d44539776a19f0bfc7d94fbd85d243527dacfbd05c60be47da4fbd9f7a0bb486740f1873203c2c78c021240a5c6298ac57526290cf619e975aaacf0674ab358ef90c64a849cf98ed89f21f2a89bc743226d63ae19a874f064163a61bc97c086f715ec1bd58e78956168ac72c73d0efd638e1ca83c4b1c30dfcbe056618d7a10bcb3058df871e4c9a979c52925e55216a4283b4a90713aca4158dd81b2069c71a58db82b20ddc40a58d9a7d6174ac6bc06103c163563a5942ca81b1d2cc404135865604d2462c839118a203c95084eb2819634e35a9852b07344c47eb824720ad49ee34b85810f861efc93d855f307163462c08699319f1e4c1c287c2a6bb0e44c29935cb19b1a4c2e957598afa47fcbac58c58bd21dea05cc0b901820082b90c74b0fb54b16b9084e5258a118429794429ecf18248f54f5f9ebe3a1c7b382fb1eb53d7e7af8e8505ea3a227afc2f306023d7abb5d76b152543662f683f49f73111420683da9e97195c2f5812d0e1e1944a87852f0e753cbe11c86a89e57142418981e29e4b0bac1778f24867b0c4c19e4ed7811e06c632f81b09da71a6c23441e3a35a078c02f851c9d231074c624e298dbe3dea152c2a51e963cbc71942a59c520a4c1528f2a9c5338b41468e28810b003c003808485fb3a4417e8ed305fe0b9476b4e919d223ee47ea82ef1f693ee617383011f713a467488e9505d23a7a769c2fd1da60bb477842fd86060bf417590d8b1973d3c71a80f91b2d632600780070101107e20f808898cb00ac632806aab8f571c5e484228fbb05443ee98c78ac6065ac62c5ed0ca95de61cf80f0aafb0144abe415b82b6063ab6fc8631d360564bbc561581b20e340bf96152dbd4cf61c892b705724cf2c61d8c305ee0bac86b58c39dc60b7c76c41ed83da07fc7ff58c19d160bac7ac58bfb17e630475082e71f75630617e82e51db162fe7eb8ef305d6436ac5ecd53081e4492063c01b001a031ac5dc5eb0ed61cdac5cc011002e03b2c5ac007316924de24a8936b16f185c382554d8e4a55329ebc15927ae168ac5ac099307962ce39d87be98cb31940e058b18af215ec5ed58af900a22242d14c0998125d6aa30c1590a5215bca3058ad8a524f6263fc15918fd62ae0cd91beb15351d4affd5ff021d497e92f922aac6b0e940af9425231a146c9fd8196a4ab176c20780012c6a0f6a89bc5290c3a167492a87609aaf42ac80881f503e607a489b8d571fb2629e01c98a58bde07329edc7bb27b5) (q (ReplayFast.packedGroup 6 0x149c1fd842f07b2104cbfd4e319eea38c435980d311e516b69d185acb3c73f9470c824520e539e60698e78b3c3066ca9b59dfa0ae429c12091309da702fc76953a38a0e56ec9d159dda562546cb5559db8b3606923eec3a70fb94d863d4928126c1606e1e883d30a66606acc5c3d1001a0f5400d857f23164e3c296946b08ca1a6c06154b58a6e0ce4a5a56a5921e172c2e386d90d661b348aa55e3873e662a749d6a52bc60b8c1768e92b3b356eca2f50cf8d7a243a7a8d0d51ea2433c7da4f51a1aa0bd47da494985ee3d4249fc3d1001a007c00d8015127e589c4a459d79f6641dc11d9036b39b15bc2bd85753399675610481f71ffd39ae0698e6ab3a725dc0cf88e8ad235a74b4859d1ac3e168c485849f29ee248ace7c3d11352589c4de59cd87a226ccb13899eb3971604a6b59c58e9e6712a6bc79329ad5b46298874f2da1035e0d280d6a9af16640af94d6b3930e0c3c983d1001a173c00f85bf0f8204e4958873ab38f06742d556a5abc65a9417082eb1f8d67162c985352da1670e19a98e2b14f0884c5359c18a424dbacdec74f337966fe1e8800d003e04e495859bd8b320544b684c8d87263232cddc55b0aaa14722a4c5490a96543acdcc0bd00f60492affd5ff0b3d5a362a8968c92db1e4c4b659b78d6e2e9aa1cc157287166d62c292bcb3670e0c1c086aa941f02c40558a0eadfb1a54b7e52138bb2103c90959b18a6a1de2cd7c5f930c966b61e183cb0232062cbb659ab843a5c52cd4c0f9199d669eb8a8778a02f001480b4dbb9b96367c11d8dba889f217422759a581165cd29f8d3f107a2589acd1cbf709d64f2a9f8c53127e158beb178edeaa03540411b85c905b51c4e38982dab34307f47ff54df844a537c116593f870655c2c30c6b331dd601615d9800ab57192438253538f2664fa775c4af1dd52c265298b0926a5563e09e8ee2a9e70fec24d86b32b5650028cdc1eb211d2c2653294f3300a466c4e18b0914aa3cec1ca929d144e296406483932b1d2c269648a570a56270c3a1838f05720cb4584872127522972c02c58126b24e5451393a914aa2f8452e519b94c2668452a98050e8661844708843071e466acd0d9a10b024e52cd0c7431386298435a8c7b14aa3cec513839302b21f44ccfd183268166760ac837125c553cea798a64b3371b4c86559998a6a665e3a78649066e1e02ccac56108c9664e1a2964506496406a2b8228b0af1d4c16b8320ae57664ca3a519f815a51d48cf8168abfb0ae4afe5293b2924a4aae7c29330a52d2629a98568f8f128c5a447898de61e243c587c6a9670eac0d04b5187122d425acc49729652d261c88b4890b321642284b498d66573c069818095cb5124b958a5527822d644b080d715ca4a445a45801a6261f3a3f7c03d0fdd5cae52b83ab30014bae97585b0a9b3066c9e045f78a6a4c1432392a50afa1dec28b85f6a0b30e9cb954e6b815a35a2725ce4b050a0a3c82c4e4b9cd60a0c7255043ab7a5462731d0091cc60a5c82154a5836e06d411345f7884264042fb94d8a813145c3a49408a49747cca524eeb82b20344775417d82b210c4925817caab7130caad5993a33e1f82438c87106d9664635e847ea0033e0c1759000b31f15cc266598d8e9a18bc3c054bd8e0a52f4381598b83320f22a15c037285566260489166b1c70e0cc71587d805661f2775c2bd015a3baacc3c015003e0554b6859858a621e02cbcd00904023fd2266c523099953363a59721299a1f5acbbcff71ca20a5c81459558eee1692ca9d3770ca565461878c72b02300dc09f5801a8924c142be8414ac47160cb1153f1ac4e1cbc2c28fd127e149e60ca81930a36158ca9d4f418b8a195279ed5dd2bf61efa79dc19d25213cdeafd95bf038d0b2e2bc82ca96af1ca49594adb95b61b1c2a7945c96a72d4c24c927896a72d5c2498b529e531af45b34cfb809a103c035955d0c550d361a5834d243d18962ed840b0dc20f6cc088624909f624c0774459808211620d7c5ed288501b611c9988804f009c1208f4e804f213c79b98011e76178403699791e2a19dc11c9977035e087410f8cfb32a63ccc79e802732a23ca4cc341af9e82178420481c70392002402180390b7a17bc73f8cfb1e7a484c4238821035d213ecbc8f150cee08e442799771e82071c02182fb1cfd3ca644e8e7f007e3ca2427d9791e2a600479d85e100da10240f386770472654c7999951007e54647a094c70bde3cf4374875f0c56227442492131cfe213c67d807f32aa659e961813ca42700c49095801b2f23c5479ac239274d3ca6424884e835f0bbc79a82db06123ca4027860103f606ba715c5832b7d01b6cbc8f150cee08e4ca99951007e071c11c99791e2a19dcca99951007e3ccca8c8f410bbe38ac67d81e700da45b42f785fb1e7a3cec20786e9109e2134450998732ce18aa427c02b081e0f74c3e84c5087e1fbe0a08017247901b611c99791e2a19dcca99951007e38ac67d8e7f004e3cec8ea980108be0faa013c02703ce08e4cbc8f150cee654cca8803f330a213c3f7806d081e3cf4cc4c5ef298d661e0f38211043e3ca479e8601081e1ba43145985804e08e4cbc8f150cee654cca8803f2a323d042ef9213081e3cf42f781ce9c5765e478a8677047200e4ca98f3332a2660c1098f29051638ac08a947eb30708e4cc0c039038d) (ReplayFast.packedGroup 6 0x2020bbc17709fe23d2435d36333d664aa27fc927127a24fc4a58967001a005427f8083003615fc062817701d6243c43589431aba238c0698d6e930b0b6c98c497381b238ca4b3c4ff124e24fc4b2c19f2781252e27f893f1296067ca24494b89fe249c29a83d1001a0f4c00a894a928714d41e8800d07a600549e0819f1286252e2109a090845250e4a199d3093a26124a1c4970922239a49fc86b120d24f6493922509fd21ae435893592064cac499486b924e13fc435933b125d21ae27f89271206243c3c38391338a05149f144278da262020bbc177084e24d443583ab322e259a49dc0271e9124d64938535337a240a435c427124e13fc4358535337a258a435c01b002a03b4ab34427924e53644358177084d21ae0cd84ff82ee247a213d29112cd104e2bf819b237105de493841302ee63544994177924e387c0bb8413084e243c249856b0d7a11e4c858767071613fc0678567b132613a27fd3332aea06644b14479892615ac27584f90b3e51549cf4427884e243c24f898729ee2652213c42731aa2662213c90f08f22654a7b898509fe109c4bb44ffac36221c43192a10d7a0e3ca4e963288f3243c21389770d661f241c784790b4625944439333019e626223cc59b0ace14f42b694d7132d109e0cc929112c9104e70f89270826109c23c890f132a127cd0095bb13325e944b24479924e387c209847909fe56ecbd28a7489ff243c249842708f268044dc4479921e124c2b5842709fe168a213c01f001a005400d89350b96171c4a1890f127a109c49c86d109265e944a68c8f0d6624fca69888710c65142213c5cb0b8e250c487849324da1b34cfd894c8827387c493890f29ee261c209842708f2503435e894c88f3243c4938e1f29ee261c209940d29ee21ac29384792b92221c43189a288f368044cc442788f224ec29397fb3402109a49dd4f7281a21aed00898c88f353dc23c4413a9ee261c48786b1082611e649e97fb1275104ea7b8413130a149c4c3890f0b96171c21387c90dad109e4cc874b0f32342a209d4f7130e243c2e585c7082649b436b44138d625fec2b5842f29ee67dc4ba41779c3e249c48788e3084e104c43580d502ee1ac448784a108f21d2ca12838b2f1a24f44a5955128aa627a23cc6b1121e128429d893d129625343c38e0482ef12840bb894b281a68044de41779cda05dca06894c82ef15b4250940d133239bc9de89731c1e2634293847902ee5e72737c4a113060e349de4e6d894268043c384a1127a383635e8e058ad610bcb0898ef0f96221c275859e936f384407c90ba90d7104c00a801b01d6238c48783d1094253dc43580d31cda38bc1e896270b36069c9369a012cb921ae3cf83d1001a006c49e893f12760f640628e048827243c47184a107a20f4c70689b70f3e21ac069893d128624e449f99d9059e104ca69894d127622343598537084222c4a67486b802a006c075890f10d6238a4dbc015003603ac48788e30942172c2df86a5136e1d2c3cc80d51cde433c4a189950ad6513a867c4a1219e4ef429d838b2f31433e49e8679129526de2df85cb0d4a005400d80eb121e1284d0289b7271639cc06989429c1b005400d80eb121e238c250926d10d6034c4a196a5129921ae2508e72884f249c70f84272f2e67cc1cb815f0b9e007c00d80150f260e0c1b399f105b5109e4938e1f31aa5e5c48788e309420f4400683d30036433c4bb89810ad6589c4bc80c50a4202b42cf88891126216c400886b2d0625d429b8e0d0c8e109c03294369c1b260c48785cb0b8e1b344be86b31c19433e4938e1f31aa243c471859b001a172c00d85c7018a645c86786cd2bfa25942509a06abfb003400d80c5094226644dc80ad0d6e3832867c9271c3e68341e8962711c66354bcb890f09420f4c86799cf1332534c444889310b62004435965d0a6e191c21380652bf9433e2b788e3121e12842d18887219e644ad06c9271c3e5e5ccf9d9f312e126de4de96a5136d682e15c8b66b41319340405a07815a1af47065a05932a5a944cc5797921e238cc6a99f312ca25cc250856d0b465e5c4435a0181b21af41c984e9030167de0ac9614b22f06ac9484c8f8ad6323aa28d45109f2642a70fc9271c3e645c4714e1f924e0f5425f99ff122e148470f95c526de24bace8d2911205387e48799ff122e003400f813b322e166c00d801501d623d40d180d3026e387a3d0c7a123ad67361b88430b22f243c2cd99f7339a645cce88887340224cad01c0d92f5d680635e839330a5645ec8b88f4b3ff0f44006801f027267f62c1968ab3ef171c2e5879928ba1b44c8b814307a23b4cc9d838b24da24bc47a890711f60ab4c015917921e172c2e399f731aa1b5c948991712e567ee3599154b3ef066448398d507a2166cce683d5097e571448799f708d219dcce88889250224bc49999f986ee610acfbc1172666240acfac6b722a964ae1e883d532553dd63688f74aacf057cab359f380360054cf8c0ed266567be0cf9536933f1c6c4cf59ed81b239dacf5c0bf0d4d2506006801b087e0314477890f002a068c0758e6b128167a61e883d533cf160c23359e58a5e59862c283d1001a007c09c84dea747340c71949979366265cb3089bc9f2f4134816824f1f2d3dd635b8e3290a726d42b4d38f1555104e24f94d31116214c444885b0ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x24f617582ef1fd124d62c19814921f52ac86646d58daa243c7d481f51fb9243e0f781e921691b5680a8ffb04023e1a0fccfc304b2367a0fbc1f703f21b5410582091a2507e60fb8d111fea083480441f783ee07e40f981f51a9107e60fb8d2d03f6423a0fbc1f103f207dc69b4205840a243cc4581f103f23eaa102c93532f207f41028ffc926b3e0c7c0820b1f11243e0f481ef233524363349232921716eccb648f3abda3a82477d70513a212a454a48e99af636241718d7891b7178cb1c486b892e256242ac2eb1291214e7a78f31051a3dea3adcf7b1ee61b747bc4667960a2bf438d8b028b1b4bc428d92ca89ff0e5c071957482ef0b0c1ba83b481d7148493f4003921e05dc46d800302b203ac27f8897110e3a6c333858d1301199e0bb890f11b603ac27f8897110e3a6c0ac86670b1a258a333c90f02ee236c07584ff112e221c74d932b0cce60fc4c1466782b2163606c885489ff000c49780eb120e05dc46d800309fe240c995893312ba22ca27fc17711b6000c07584ff07a25aac38b88b3126913fe0ba80d712f503ae48788db000603ac4c3891f125e60fc49944f38f0e5f6a0a1c99f136503ae2e780030b7e05dc3ae80eb27521cd2075c003125e243c0bb88db0006050c279801502ea006c3ae84ff2d5203ac2df871b0b1a5c0c9c7962d1cf223c496c88e88b1b16340bb88db028605d43ae85330b26173c2e3875b330d16360bb890f11b6050c279801502ea006c3ae84ff2d5203ac2e585c7263e1b34499871b11c6034c73a86b3124513ce1e896ab122d050e0018177121e242c1e896ab02862574279453b8b9616fc43544f3921a24fc3ae9773124618748af414387a25aacaa1895d122e12441e883d927a63db4056819f11c5000e33388530a76000c46d8177121e172c2e388ef01e2050c4ad86990dae1c020a1c90f02ee236c001853b10a623bc0a184f309262432279c56f0a5203c40a181590b3e221c06c9a0128c2525c4cc84f30b1923be0a1897b12ee14a421784932b92221c43180d928a65182333c8530a76000c46d817502ee243c11c86672d2223bc4a0899291df23bc0ac85290ade268ca43859e8ccf050c48682392d3a05641e8800d0b7e02c433393af33ca54440e5891f092657246d28889100a5f041278dd290c335f46bb824f1ae5199e333849309222622333c2392d3a056448388610b0a199c48f80b10af210bcae48889100a216cbe0845104ae3772430c383016215e421787930f8619dc2288861101a63a2429c53b10a523be055914c91cf16043e3c1a1261d14ee48780030a764b240a193a9121624341e8849122820f6448b45ad885e124cb0a453b8036236c0ba801501e60eac0bb890f327a0eac0ba98dc80071e4c46d8177121e24f42d687c701e214ec4d5897d000615bc478944f0eae29d229dc7c701e216b449e88db02ee243c0bc88e712f6239429d86b12f4a258a473c7c701e216b446d8175127a05dc2e58179002a006c075890f0b8e239c0698f7491cf236c4878c7f11dd1f1e49e85cb0b8e1b3446d8175121e006c00a80f31a0625ca2d6c93d0b5a1f1c429c1770b021d74ce489068f8f172c2e386cd11b605d40bb890f003600543e384ef01d623c406993a28f8f236c1d585cb0b8e1b342cd817502ee243c006801b002a05e407587c7271e031447388f31cd6214a473c6b312e51f1e1d581790eba5dcc718861d131a1f1c47345ad8b5a24f64c38923121e05dc46d8d0b137224f42e585c70d9a26d43598932936b38cc4da81750eba38343ae97732b062632719c7430722552446f925b01b2060249ec9b91a1605dc48785cb0b8e25f44bd8c8f13061b34359893c9c1b5aa40d0493d92fa1d7449e89752ee6560a49ec00d00364e3cb548977018a24f44724c8fa656258a4dccc8f1c1a26e470fd32b14e938366478d0b11b6243c24f8e0d2656259c4b14e0d921e127c46d89671305323e68588db02ee243c64787c912fa225c4438d033291342e46d8177121e342c706852902b261ac4438e9b3405383607889329c0b02ac0874d0b8b96171c07886cd124624cc46d8175121e006c00a86b31a16067c0758e7701a6238a685c90f0d660f448a383832266236c0ba801b002a67b407581172196386c8aa844704aa264cc8a895a991f127cd004c7f893e259e2b780d9071a31fa46dc967123e23d400d801512064a4446d93329317146ca1648db833603b2433c86711b653ca4b3c8f51316259a4ded775027213924d1c4a1092623a24cbc4c71b1526461e8800d003e04e4bba84e29317006c00a99d1033267c4481496791ea241c4c38933132226a40bb890f131614bcbe883d107a64a844cb89a32522259c99949a3928625c24cbc59b035667424c5c991135205dc4d18997131526a62c294d69347243cb2c8176932f0e3c9794991930e05dc487893313221d0c44b88872542265635e838f0fa126464878177130e264449985cf0eba16fc39a85cb0b8e25e44c0871b0dae1af48b2499182ee14a448783d5097e57144c88977132a25e24c8c3d5097e57144c38177121e265c4d194ef1321268e0bb87433216243a4cbc3d5097e571429489a9133226569d695c8930f4cac48149678232108a4a5c4931c19250e35e9402927f15fc9ca998a927b02b470d44ff8a660f4400683d3002a5124c0d8423033e) (ReplayFast.packedGroup 6 0x36ac7d8823f1f3d604601b8138aff718bc92e57e984b23f0a881d8851f7f3efc17c82fb1d413efe77183031f913b768818edd06063efabecc5f9298d5f46af090490476090411f8fc92236542c6fa57cb842a4b9abe4d25731d55f1e1238ec8ad2b5a548134e8d9d6a3aa41298e8ca1b3010486c5541821203f46b7552fabd6094c1288e1890a316e442851efa7fa620ca9747db87320f1a328d26d073219448f787550fb50f161cb83c4a9070144c6480eca403057c1b44ffd8da64e2c22a4b678d6e2d9a7e0c5c524013eae1b1954106d13d763c98f558b0e60825a2c8d1101605a256ecadd07262d12790cf211eba0b7c7aa4823a65649b41a0465d8b0614c495e44f189e2080c1048faa89e3423c0ff8fc088870e449e587450e8e13c43c3858f0af6056445988d529066444408928110ae3ff432e85df04b2110c411548382b2520abe2c2bb14e949f63cc927caf6f12bc33c936caf532224a3a57a1876a20e4420979da542022ccd1579985720e3c98993ccaf2f15ec25780ad0cf24db43f057939bd23eec1229040af1b0b7c1718fe8aeef08dca6481630ac9532e28694caaeeb5abc0cb5773aee65dd484182df1f5d5dd617c82e31f415dce84a8fa305da41da1d8c32b07614f1e19c87ad0ef548ae2bd93c6a38f5aac9cb922aa3470dc409b93151e8f468ca834e2f87823d3a716c3a5238d17862f0802f07b533f604c80ec99cb33946ae8e2f01fa3d1a672ccfd020204246724cfd99fa03fc71651698bba081c8b4576f8fd6485a608c5b918215d663938714ae9b1a8ca2957258b0e11aab3dc1b906b259eab84c58326595c16298851cad4f160c9c256a59a023dbc793840d00655a8e29b8422ad3717d4138916caa2315bcc578168a6db150c2a2936d08a151dea3b95110a422b12b48d59f02795a3e7ec82df21bd5a0e40184ed323559768538e690516403aa14c0052851596634d9643817e11aab1ccfc905c23eeaaa7d7672a9d586e0eb8324ac2b04dc54153fd800e4ff2b08c611064d57f6bd385d2abdb14c49f487310ef1576e14a8f30ab935c2489a5583866a560c92c53e98bda17ac95e52b9a7d2065a4b9c973257156ee0d28f68ab131d2c29a96b92b0717ac3c0556985c23bcaab0d1cb317d553e8f485f9311d552602198a4a6d317d49b455438bea17c486a54178866505c9c254d7a4960c92a41c3912d464f2a167c2cf11a94a361d9928d29062102a51c13d2945534617a82f324ed4fb63db93eca99f156425e854b08d6515a509c227040a28fa01dc4bd0a161404509978f007610a2a5dc2132cd552e60c581a498d70a1c63547f18fe202caa55c1192e61527610f98a4a90f142c2808428a8c30cd439d4c0b842e302aa29c03b1425513e301944ea8a3152c28085a896c31c9438e8b60a89f130425f85e9297550de02680fd00d54e7e3db939ea7eb12f42619810a7c700d425f84c301225f1a9ebc4bd0986576a9e9c5012e490d961ed8365097137f611e8dfca14308e4120916d1ae9375e6eb90a11b6e092c6e650a184c209348144dd79bae40c412490a0a77b5f2cb47823f20894eb6be590909b4f369c1288259047e3e6a6d3cd991b4e08ec6e04d998482094c6cc53a5a3aa5d9c95e444d85f2113293ac37724e94dae96c936b11314e8e0ac8787328d4e7e2f89862a71716e42dd86cea613005400d80e8a60741d414c9022a5b3148c98452cb8a9a121a93fd0d5068e3a4a93cc73921a949be9378e0b228211248a24a03881a280a240c5950a1612042b2526fa4de454c2238e18a4df11142258e10a4b7026407450d5aeee496cb218e9505f23bc27dacb9507b22eaa7a8cf511f6a43527dec011002e03a27a8cfbd1ea1496ebbb964305e20bd474f48a98fbe22a292ac35f2d35485e012810500d547f63a992169bb7376c6e84231846215b48ce4dbb9b7647f47d1823f1f2147f61288245204d3006cb08c00a38f057ca5c51c387de523cc8443ad875a425a8cdc1a3078d453695194029e571c6cbd44e05858e3812472cf2b12fa0af44724f2b85760ae447843dd881e0f72462c391118913d628d8f2a88eb13d423a514780564952867c091316940562b793d692b314a4937403380662562435c57710d53ff62bd99f89feb05d4ced4fdd873e49e27dcc03332813e2629697589f0f17847dc4d138b0e344a4d1c5e713453e0e13391fc9eeb1d2ccd84f6d822a5dba20fc223083d39e601c988c9cef1c2cc5d4d0b8ade62c263fc3d51a151da63cd8c7e82a7054c3b4448f891e000a73ad6a7000539be2ac93f49cdb00e4cd5496984e625a204fc09f2f4139ae2c191c29c6753440014e3185720abc52a4e0da3d6170c9114da5b09a5d326c4c581274935ce2c1981c989b149462643eb8b060faa689c3832ac134460b191c69a1760d40014d038a4e5f1263fc7532fd12476196891c8ed301dc3b44bcb8b065f224dcc5812a9d26d62be97929357010c09c49a380660f7a4cfc7cb260611f24ccc5b90b8a1d3431b8993b30a1cf245dc4ad315121762bc885d0a861504bec87e090bb15e40568451117621742a288cf0f5526360568577100a4a043f081690a8a2626099925e930f0564ad849739082022c954496386ea5eda4aec79b1795256eafd994c92b3179cab481c0929301041fb84612b1252a24a0c351235524fe12982591b19)) (q (ReplayFast.packedGroup 6 0x399282dce9527e139966148e64a02307c45af8b550432088c09283bf1ccb390481a8fff052a42aa720ce4120220a0c7f94e4185020a2482d41f196be2d54a9088d707560f2c20a88fb0b0a25b40f58a3f25b2046463a81f11cca3e7c72082971f15399673290351cba0a5c7ff4e659cca0a1417890569ccb0bc473441f1a092399414b900c83d707c41018c7503d6425c0f4900c83d707accd041f19f923ec410481f11a1a31d47c54b5596be0eac5aa83cb2d3a046c72184150b0a25b496c931b947e35361018fc91f6208246864203840635340fe8d3c8407080ca5852d9a9d618cc11281b726ae4e82908cf97047a3ea27d6d04d047642725aacb5f16aa390eb888e432f12429a721d4af047a3ec25aace430df21a1434b88d707563eb451f8b5512da105483cc83d18ea1aea5aace430d2e1e7c58486850df23eb48128a3f1f3653ac5af85d30c0e182441e8117091a2d527d6cf9b29d64d9c319896d204a174a7cdc3d307aa121c0014e4391ae1efc3b9834120a64d9a6fed8391bfa390c11e82571f35390e7d6824b1f1937f6c1c952504ba548a6ebc21f2ced304e0da8dd703912d7e1c190790b0a390c5af83ab0e024fec920811f024237f46094e4396be41e42c283ab1c86105434894f52422073c82752118d0a2d7ca7f50798f261f0c7218b5f0d0a235c11b809d002e001c3e186910f824ff40e7922106ce0efc6435055af7a29b27fbc09531193fb619c877a9f2b121c7c2d3fb29921222721cb5f0d0a53d411b80990241337649f984c9827368420a4b5f83721a641c387bf31a2633c11a858516be235c4818a710e0a5feca778a7696bf235c53945718ae24b6246bc8d729cd2d6e38086030e0925b62c2878f0e561f0246bc96d30ba3374c42819f07060efc19990550d321a5c34886850f2656b43b48c1306d20d8c2ab8561061a0c2c18488d70232045ca908a3f0b4a1be45aa970b2c4a19525aac003305e2d5483491550532406246bcc250ba6235c72186f90c1a48447c285a50daa046ca908b5596a62d7c5ad84a516a93e1651f90791efe3e547c28fd69f2b38e47c6829b1f4d3e1611e82891f293dfe7bf8f81047a3e127f5cfeb1fda08ec7fb4feb849e090c7f55079abce52bc734828f214d390e83c98fd2636090c51f94611aae390c7ff5461848628fc14c81e921954c6e82d8e43206941e67f38f9f053e390246bcc2511ae122a609c96d0b0a62141c183bf0f2641543428699066612f466e8c13046d30961e984890005304e0b1809506ce5ddc1848c25182541564b690538b0a263e1c1898e9d2b06ecab0496db10a0e0c1d58e95082a1a643df870529d6539c4b682d728c13a56a749885033e414c66e819907064c6c09e90551d2a542438b90d505fa0efc184837920f204dc1818a331f970e4c7e555098e2e04f486a82fd077e0c241bc8eb720f33afc77282891d493a56a3b931b1d2a0ca4a734e95a0f23a540ac837911960e4c55e88b929893a5609e8a3306f204dc76d95091d2a0ccc0df8ae0a0f341e45978b0f163a0de4058989ca0f305641bc88cb1581415694d94710d2e1e3ca7598b2a0a73374c42819f07060eac82a94e7077e0cd4ad69053082a1a6413c87bf12da1c143808235304e0b5ca759858a0ab62140cc819f1469414e0ac8ac515720de4990505187262b22812c0192cf13716a8e8dc51bfe08fc82a4dc584aa08f46e24dd78c661e4266ecdd70d320e0c3df902512d9334666881f503e63372668ccd1041a36ca814ccd51b5e07ec6ea4dc1a052370475e50299b825d1a4b6c39512d94096a7398cf066a161450f4dfdb14e1c126e0cdfd05e637026fecebf05ba3aea6ebc3831e7a0ccca734dcb849237726e1d02906023aa26bbcd771b5b08fc11e8e009aef35dc12a8dc3051a36b26bbd053051a3fb2173cd771bae40a481282e71d5135de6e58dc905c235da6ebc249210e3afc6e0c2e120f136f66eb8dbd1b8208fc6fe4dc19b7a414412a8dc09b7b095c12c82411b793a3e00b80090195317662e8e8eb11b00d4065588b84764252c42c39525ed613e25e991eb09b28fc7a78f31107a07d49738f76907b20f47a75807a3da071c01c811cad2b40d412990729f473e7c74e8fb08f671edc3d9871526ad31a66348fa29f6741dc7d9825321a53e8eb4a8fa29b4f009c79f8da71e913cfe0138f3e9b4f08ec791493f9b4e24fc79182511b29369e78b98071b21329e6d38ca6ad2f00e4b0995190ef559ce2c293a7208666d281fc58509c940de11f8ebb1d9a0b8c75e4eb7826e2b02756c25920493aae7558ead208e0bbc81b4eab9d563adc170903e9d570bec1718eaaac733aa412c8d74a06740cc6e2825920e14ef69de823f049a3b229decd770482361a9d6d3bd275948b6afd92e70ef53f0e82192bc9d3b08ec1208fe49b6f08ec1288dc6848b09147d84d9b8cc61be49164ca7b3c6329c12f98f2994f366c1238db698d35a5c6344c8985063f62634cf9104823f0a62ece8d04823a7260dcc5d18d2306a643d8c32c723a82634cc6904a6327c16f8ca698d3322416f8c8698bb59ccc268c6904b23172c26c2df04be327ac1fc2531e21543ea878654ac6358c4c1f8ebd05d641dac1fc2f705be3aeab18cfa32c623a3ac1ac0170012030ac10c5852f35091681a82451bb96076864825f1bb9606e04a923cb02b) (q (ReplayFast.packedGroup 6 0x1f760cc80e30236629c6d0827f0fba4ccc19d47dda6662d7a039c7051c760a7c07182e700e6046cabf98a71b4209fc47c4073853e01cc0da81b91bfa09e447c407381c6047c382863f05ce01cc10a8063298d01ce071811f0e0a192471d8199053e1ecc03986c7091a1f7420288c3867e537a3d9c2391bfa5324920848a80e71c1432480e305ce047c30b8e3b03320a7c3e987b304f202ec461813900e60d6464347b394aa297c5318a67065a0e3c4ac40739c76066407182e700e61eca731c0e305ce09fc13c811b03724ccc7e7806286e70dcccbb4e3b81c638ec7314ea3a4ba1efa731c29f01c60b9c7bf8f970a3212242af85612cf90a7e071829f05ce3e847bf8e3b824600d40904d7785ce55fc0914c65881a31923d9d5ab067d0a7e14f84ff0f660e2407193331f420b9c520957f023e018c6bb827504321c126bbc38901c6047c137838901c60b9c08f80bb118604e4509c347190d0a7e7ea832b01c60b9c27f8fa10f660e2499981e71f9e018cc08811b0676284c7318fad1aee0d1cb188ea303d238ec7e2829f1f213a8e8008ea29cc7629c01c81e711860d1cb8a8fb71cc607d4af9406381c6047c05d80b52b2e018a7f5c1eb04093f56071933309fe29a27e7cc73235a12327d6c1e701c60b9c4619593017631cc6bbc27b0df20812509c4ff0f660e2407193331f420b9c1348263069e047cc08957f1f591ece07183850f6608dca6486c109151ece1c284ff1f42038c1738a13023636ec010803f070a36ec07193330f66537c19f86491aee08a26ddd5730866416a3d9c38501c64ccc173833b0f661b14360931b1b761a5c919923d220536ee999833b0f2631a43828f412ff618ec92b98330ba64f7c1a397588f67038c17387b294270e14071933309fe3e84173811f2afe59a4cc08a130f67564c24683470a2e100c3d9870094270cec36286c11f9e3d046dd8a3f03d6284a7e7d25d0ef61be46538b5e9f6f3af484a82ef20ed3ebe48e832b14993eb619d8c869f43038c99988fe9f2f038c9e44f7f81c60084acb96bb2ae513fe0cc84fe9e83247453b4f158f262d5496a4e479c8e3c5412782511bfd3c56b0590a49c8f3f547d782551b5138de7cb8e3704863eb271bd2111f9d113671b8dd704a6113271bc2df05c657ba1adc35b21ae3eec17c90fa9baf36747d082591f6d35862de8f4096bf07ac51f412f825e2d7c1c3869904fa02ec3df968d2a2e1e4cc67836b0b0a287cad59714984b309416e9568984b436c1798ed8825f0e0c09748d79efa0c0c745435baf1a3f24176911e831b1a4434b962725ae01149c194a8823b317cb34811c825f04bc0c6803f03e35c6ca8c87be831b0d6c6b081f1025e063446b8c2516be3e343818f17022e38e414b8c731efd0d6e6eb8b5f025e35841ad828b1c6e045c78a435b83e22d7c46b818d184a35841ad4dd796be07c446b818d184a3584140835b86b63dfa6b0cb5f11ae07c4097818d184a37f43488f9928e23584127823b1bae1024a21904b08163e5a6ebc8d703e204bc0c68c251ac208ec1278b5f1f321b643818feb0402177407a828b1c8e045468d80291e6535865af88d703e204bc0c68c251bae33740148f991ac217746fe869128e21b6407a870320223ccc7f5cc731fd5416e002800f019540462048411081e510c8564f33809e1804aaf4dd796be046c08a83cb078e1c0cca88feb1e66090cac04d6183de081c7f5966919bb34bc1218d16984b28fc6128d61218607bc1038fff19ba34f26b0c20103fe07a46b08cdd203930967f08fb1041a07d46868cdd1f15063646b81f120f24d9c4b6812f28e24b34c5f8e8f05b504be0f88b5f11ae3094a90812f1bae25b482d916b20223a549fe92db0e66134cb30818d0f5e566c96c86fd024e183c21ed57f045106366128b5f2a4204bc46b81f11bae25b48b5901129c24b6c26996610e664ff474a8585097a51c43e1868525a64d5c21e91ef0aca00140048079045218440aa8199031a0f1a96cc7af2b361bf4306860b3375404646b81f1184a2d7ca9090111bae416c1a05011942641e41adcc730e0504be8088b5f184a54840f888d71bae25b41ad812f20f25b2cb078a3ea0f3089c1168cdd80aa35da097c3bf317e0b6c097984486b730945af952111ae07c4a388cdd1bae3a544b6858520221a1434883cb078e0d04c5f93e705b60d6c00b8009003e1e4c9e292d3087a4f4a6ebc3ab082a0f2c9b38dd6a0232d7c612952103e20eac270841530ee375e51f8f271eee08047a74cdd96be3094a9081f111ae0eac3df86fd1bae1cbc20a83cb078e61dcca88cdc9baf414c1d5841526960f2a612cc250bf2073c01c812503e230942fc81cf00723cf400288d723b62d7c1b183bf1aee08aa612d3a70f7e5d8c6124dcbaba2425a6e1c79306d536b660990a7305a377267dc02b19f5309679e87bf03e240fc9b38c251b5a0014b8d4dad91ae35de9dc8702984b1efc79e81f1045601e4b8d42e787aa30920f8c1f11bae0b9a5aac55106d50b9e0f88b5529d62d7c46b81cf2f96531c00480431b7a1be41738dc51aee370c6e590a685cf48846bb82e6982736b482b82551b8d2d560f88b55036a53ac1d584150b0a25b447d81c9182618cc9ab87c29baf087c79e4b55ac260f2c6eb812483e32d7c46b8b552a42404451f9079202207c45af88d7077e) (ReplayFast.packedGroup 6 0x383c538486d957a02944118a33157e0b2c4e7815925a621b2069cb191542029441182cb02b22a4c0698aad1f4a2af454989cf095229c4ccc976b011235727d2d78115824b644e742cb833e04bc4b28abf059616c455e8ac10a3e3e941ca8a709f4b643c1e44f7f9b76537a775cddd1ae20404708463d8d2a18f438244f382b213ca6ddc0053259208e0528e21014a2c6455088230b0228cc55d8f7f272a273c5acc3931dd5208e0528b19157e28cc55d8823139e4e8c436cac1263e29c2411ca3315762a8455f86790af2208c560878725ea2364940837d0f55208e0cf82cb87320f249b3882281a7273c0698b5905965284bb5836f10da580440b980e91771d2cb109404814b2c6455080a507062ae47d2812f139e02b46dd8a71072e4ccca6a80cf148e0ad445d4dbb96322a8455c80a51f4a04bc4e79475110e3a6c7bf8dbb14653e9655c8b1915422aec7d28a7125224ccc0cc80cf139e0af4980c0ad11753e9655c80a51f4a3dfa052c0a514e14bce1c095709f9f0df442ec679095e2172052cfcf014a2ae27e7ca711f9e2ae28f7c55f0ac20d9a87fd281100a63842a2952897e715342af87c096ff1dec3a4873c96fb15ec1be871d26c12c6686c953721b2067451990d926ea2af486c8b192316141c935929d033e273c5be8b7e8ff72d6c38087fb086647ba5bfc15917024b4c5bf4b7da1b22c648c5850724d64e3c94e9375033e273c2bf83ab16fa105455f8ac10af6261c1bf871d21fd2df61ca83810d3653545ad87010e0a1fecb6284330dad2c6686c857f1632489455e4b1996324364c8a83830afe1e4c3e1868b2c12164c538875d07061e4c3e083950e76130416b977706c52c6697990d916324dd45f94b19a5e643640ce857f16fa489458c4b7da5e64364980857f244a2df29a0c3990f321f5c98dc50723154c0686c8abf263e067c4e793a315814bce53890d9033a28cc55f8159263e067c4e792d315814b660ac92d3a682460cbc152bf8c061e0286cc43f03622ae23fdc70508ca4364235411382d21fec08948b58c3a0fec15e88b4a4af1f5c8f598c6a42315bc95451ef886a1b5a39fc0d90e7d46b61ce993aa2fb1a1cc6650a9857642a286bc37105760e3c1da883910824a84045991927690ee61b883b8a153225c1b8981ea0f3091c8644f5d870a3d7282dc38f2f41404615997a0a00317bc2fc877e9fab0dd4c1549a3871a268a7e2c375055a5fc27c9c2b330053a5ebe283b4922f413c48ad4f51c85244e179830129892446cd288d091bf1af424f9898904f2224c3541d18b72508c3bd41b18ade29c42cd8aa103622a0c0e88abf06ee209c94893330356038c5568fc50f0e0e3c35e98010f9e4bcc94482b311be2af438b8a47011648a4b0f8a92904f2a0c51991851f891d1e1c682bb30050746541859b0f2607449489333074206ac07181170e8e4dec5604747955a245c48987c9071e1af49938abd0e8a2aec36982bb21511d1634b93010e0a494c21a97fa83a32a0c7e28a331f4a074455d4723910e4adc4e741d18d2e05642b7838d101e0dc499383b1157a56ac52341b1954229c474b8fcf014b2afc7e2837d252206644e79333019e05441ca8911122a15bc3c39331157a1d3c19a832503a23f5455d86b51f260af4b9a990d110e222405580a510524a8494082a9283e49343d5865f03621d143a38723104d3f569528a9330be2224940924d0e2e51143bd862f23d53f3e55f8a33191a3f169958ac0991b15bc6464e979d2e3dfc2b78fa525224ccc7c98199019e168c4e78893100238146898a5c9f5b287c13f4fa58d6a28cc1c99853110e61ac27684eb276e529a43ac0b710e93e8628c93de9f2f56c42a2837a9f2712dc24f89cf09fe2ab27c8c0ab02d13dfe0788ac09d2f4a7455d4e95815645f2731c39331a5262e4c592f09c771e646934e21833a4baa6ddc1592681349e0af8599074a50b4a65918c99df1c5c30b8f7498cb1ad415d935c96bf0dc409a49a3901e267e1b892868f6705641b892be89031af44cf4373813e495217ec35706aa027c2b2429fab7a4e94b8a96b2813715fc996407380ba142c2b284810135018ea5689a280971b6407a80e305ce0a7c71d819900e6018c0f38e6306e63a54abf811f05fa1be4a7a822d04521ecc11c80b500960754ab98405067e15342af856112921d74b45836b24423194b0a8b5f1e26349c17f8cef1d2e33ec7104b5f96be3bc2632c371226a2d7e5af8c65050a3afc1818fa498cb38f41818e2496bf412c7c98d1b18ca41323d9c0e305ce55fc114822d023e1f746dd81e5061262fa17ec0e3023e1f7417398192b26122caca854d0abe10e405d82fd0ba61ab43e0870f317d0bf62de93692a8617c418782db05f90dce0da950b2afe047a031c0731c76066414f87b316be0cec03186f918e60dca031c0e31cc6066419d9593091a06248d6837301c60b9c24691ad00c6145c282848b0ab2464419d85990bd2543c3be92211da20cac5204e638272604401e811e96bf038c9994063836a018cb9e47dd8d8a5b92031d5dd0072018a3d9ce3b0332038c9998a6886e7290410281f700725cf2039ce3b053e1c1403987010fba038c08f895903320b9c36286c11cc61ecc51f92411d2a35341a28ea306e5256601f98a486e71b140cc80e31cc61ecc51f8dbb14aa29940f082b306e5)))) (q (q (ReplayFast.packedGroup 6 0x416a3a2d31313291bee315955d0001044e3a2933b026a1d14a6c93750a6a166411884c51dca1d3c0a883a12666666406787fd02264c14323854b0ef25e9c9bb91eb064e508c2dd85f10dae1bea404d7ef0e0652f4b2282d7064d044e1b8880902263b044e48523284d20261b88aa9151e1e1c09b88328ffb0dc42ba8ad51556276409b8a51015a05a439282c9100e202443b87fd2a0e133c9a28a9d07ae4a6455b4ee58e8a536477294b68227275c54d8a4f015a12a41648067026e044a772d37514da0dc453c89c51d8304dc39280ad323a05a26bfcf4702d12b9e19b94448e8b04d45738231098a3be43a2813d16a60e8409b94ac96a704dc8bb8889100a1e4c93b871724a650141b8905502d11d163c984c50756247c48d813d026e0dc4539874f07424ccc94881ab01c6046408b838f1d823bd45578d7f0e8a3b94156838516a53be63c983ab026e2b24498893314f61d3c99992910356046408b87451afe2aac9e88a9c9aff191c29b938308521c0c393860d297933d6216848a95cf08c41d583b715ce0dc453c8ac726664a4409b91770356221c444838f01c64a844028ab523ae58ca573cf91076f2b54ce08ac885730ae4bd04135826a4cecaa18231026a0edc567917711122014290838f0aea13141d58a7519ea069409e813706e252147438431055a0e145734cf5959e45dc444862d0a420e3c2ba84c5075604f409b92770996179494883a1266606ac08b811901c603d46bf8cf51dea1b4c0178447081a3be435e8364aa8f0a4cca4554395860ede11885752a86551c29091771112224c4028843076e28f409b99ccaa8f4dbc564554384624dbcaa143b7871e0aec1db94d12909550e1d58ac906e245dc443888910c6201453d931526664a442a180cf03562f5c0718ab680f301e4a6f47f98946381435998990ff154ce55591a315394b062c392c089fb0e4427e54178afe505aa65c51d0c22635aa30c72528c104d611894cb026a2b3411894cb026a2b549b7c371026e538209ac1351f230e3ca914135959e0ddc9b793c50a4620ec54e8135328629426e7cdcf1f222c229e2c13727890b3e51a82cf13a1483e3be920f0f0154960db81b50449548e1bb85750e4a61bca13551d80fe2a6aa8bc159262954261b894e185760e3ca3797ed0769532e53c94b706ee1e1ca378a74a96f08c453d54b1852613da971c15925c62b0aa57cacf0e8e2b52a56c38f1df5528635a838f0f0e6012a37c6b5071e6012a30c38d119550161c29532a7e35afc71653e78c961c129e2c72524552cb63928bfc96432c84ce08b2c917f148c45f4dd98d42592a6e7c37506ee2c226d7c5b90c7e5bc21d7d121075e4402151cdcf1bb20a8c6d75257852a36d2118d32b046204dc1d5833f31121314ac7473f89361cfa82cd05902a20e9c3ab93b50c1e495a9dbd18105b54ed63ab83a72d114e961d2918ca74750b41d2851b27bd4e861d2937182be0db2042c035010a03129aed68d2cf92b6e13c895904f910ae13c977b04f908c611893a10a6a10ac9958371075664ec1c5934f0e2e232a215c3ab27461e64a2e86b126ea2b6c29a874b098a50b4995935d06764dc432381a12efa4ebc03f842b32014e8e3cc945d0d624dd456d85f731aa4d765168a3126ba28ba312c5ff0c494e86262813d0e960eaca1681a52a8d4a0e9418bf6a7370dc4465535d826e51ba465c159262a5a0c46549af8b8a26ba969d2cf28b9465e9b797c29f4b1b240774e97b1aa33be0d093c095eb221c74d89c5329e28a255ec0d517ad297624c8a96935f1724368499fa32e29aa3d0c0e3303108c6c6a82310f420eac41fc1a5098a04f4aa347a18a6a462cbc8423184624cac514933b02b24e44995838b0aea5fac407899f14e91c7e25586f2846308c438f87a126562bd23d0c74b06ee28dc51a82bb327662041c586b1076a19e441d883f250222c4b6b8cef0de11c7e118871f265629e238fc1590aea0ddc3d0932b135e05b453a8377071a056415d96d52d6a0ed453780cf1076466438f84a714d526be1c6880510763a5a3d0c38d15860aecc6d84ed26dd08c6290986b1126210c3d08a37095608c23d0c38d3382267c56642318a4261ac4449281100a28ec51b83770cf25b5c118871fa502216c33c871f2dad08c63d082308e3f131c38f4723957a3e949698c7b0e462b049958a708e4728cc05289af157e29740d28ab909de1c8c44b4a5d94660e340ac858131a216a452e850506ea0ab49ae96b50d621af4067848d15594d6634a9558a6971e7c98dd8d116113e9655e92d318f63e9455c81b1112e221c43198df158229c499997a5019e1ac4363955315593e967d28ac10f320e94bc087d713164634556850703361ac48c589cf34162a827d2c38f1f4a2afc9ac98d1139e29741ba80ab02ee20e441d92a1100a4fe42a2853d02dd3e961bb8fa514e111f606a847ca5fb4cac5f84c7b98f62aea693c7930b020e9497e931b1a4d31ee9698abd14e24cac63d8ac0a5eb0aec1dc4b67857a2d9a969c0a5150511ee37988ad115e218c940939b08f53e96ca59799139d2c6621c867495270e041e1486dab8609e2411c67d14c90b2e3d594b7118d034e15b90c2814b02940698f3b14e1034e58c8aa1014a208c16589cf015a034c3cf92c931a22c2454980c909520abc6e940d3904628cc55f80d310da) (q (ReplayFast.packedGroup 6 0x292a5f7d32b14512d962938a2c928f14c42c1983b2b3e56840938b6487cf08c408983e71336251a413c43102fa20144134a47871a203c1d8482789da209a4cec32b071e4a324cdca71265628cc5609185157d251e4cd899d17de2c5436c837116f64bf4221c57b02b22324459844305f649221f3c11304620f9c5198abf0e8e2aea1f3c113157108c64a3933b04610b2627099bf07cd08c60898231128e46841644809b1724602164cef9139e1664538815107424cccccc8809148e0224bb582c91a792026ccc99c50e9e14d498286470a961de4bd388089df32afc77c83770f0e51bc55d4ef9a342635456049478462044c4a38ef89f43542453a4947928e0eac0d5929114e1232e4658be29df308c41d581ab252229e411883ab03564a4477c8f9306ee271415cc38f05713e4e1d581ab1f234a445394f47815a51d4b9588890a86216c8b94ef984623be278fc6111db93be6c6a83ab03564a4453d4edd897a39ac2c18d7fa36663625c0c74d25ae46cc9f54b5389262d4caa94479a65a1e748d992d712310fa61f484e287f302b4bdb96da84635364118811307f211e2465c7170e830e3c94443f9928e0dc4465856f0a6212f42cc874117021d3c0a883a126661474a6580cf01c60fe41928329071e0ecc94688390a821e1c431999115692e061c78a79202229023a0c5310b321d043a7815107424ccc19b91dd01c62e023a0c38f14f21e1c944946f0e2e29d4324928d06521dfc28b87411afe4a8c9e54d7f8b42149c535807f3251232e1b88531097a29cc948933312362b1c06d80e302321e1c1c7946f155e2b0c35e88cb30020acc5244b658e9e14c425e8b6506412f8e3a78337248d251e4d48946970314c425e874f0a3a0cdcca19351080d2ab6a2c804a88f343645508ab914e24ccc0718aad0d7a11e4c854413897a5f8c8f14231a9b2044cc6a82310825251e27083e7a39613843978585097a16640af8793128e1f043de838523c206341f342319dba08c4270872f0b0a14c425e85990756567cad081271afe29ea118c23117024ccc09e80e31d6e2f8c2498f049dbb2fc4270872f0b0a14c425e85990756567cad08127170e35fe3a783a126e62d9619383370679104ec6a841302262b045648531097a342c2cc8a7b0e9e0544999851d019e038c1fc8aab156e124c9df8b53a8aa168a465c1510b321d3c28e83a10c920cdc9b98325045a0b549259215008e109238fc6790e3d104e20988ca928f16640af93529197044c4a3843f31aa08c429884bd0b3229ec3a7815125220e84999851d1196046406f8b2f23ca101c3178702965f191ca3e4b278ade16842938a9c9643160c73599ff0a6212f492283e13016472c2e9990327d5251e21f811302be635411884bd0b06251c3698ac9159e2adc24f99f4928f16640719389303218348fa4945a3c21a9a465c0e31f424e22118c1b117e1044e590879f11962d4c1188113026e0e3c9b78945128d2c860898ad11f222d4a588c13302d12b862bf9828928f2c246e7935502ed232e465811313a9232e1b88113026e2d4c11888cb09fa0e44156952326de298c5688945b1a22b2a465c1130462232c0898a389197652c53b483f8336652c19f8e848bef056c025423186e2232c11891771112201444392a1071e2d9429081130aea20fca4282b305760ab42fb8947128a2c845708b2715d204dc3c983850d3249dc0b491d70e2e028cb19895d0f8a09f413f8b110a9a08d40e296250ba508c65b288cb022608c4c828b2e96cb0dc44658b5322ee2224402888725420e3c08983ab14ee4c5494893330a8a06acb1980e315652d4e118811315a5232e0898ac4907f044ca448af28ffb154496e45f7a9624a4a26ec2ad0e890fbe1a4834f06410ede1919863299504d63a687492df9044e089813507564cec41f4135876e0ca409a811304620fbc26e8159072217dc29a937511922aa43fe874f06e2232c8d1871727022a6a3fec329119229e22fbc13502260edc26e839106520dc4a9192ab158d137651d83770f0e509c9e284eb0a4623645168b650f950fbe51e8ad506ee51821dbc135022608c426283ab076e1e4c2fb933b034a04f43fe874f254a13741c88b530e2e2b9c92994050ef64b9c31d83ef1e3e0be493f8edc96a70e449cd44dd87564cec0d287fd0e9e4a94262813d0f262d4c38b8ae724a650143bd84dd25ce18ec1f78f1f037e28925a9d29514691ff65a98a728bef1e4c53d874f254a28f40ac9533153a0dc4b499252876f04d40898231076e35fc2fb91771112201477c8a3b144a0ddc3fe45f7846204d408983b71afe3d1c3a78f930a6a4dd42fb877d0e2e41540ac88b31536468c55450558aea28ec517936b14593e4e51a88d5958e292415988d49e8f08c409a8113076e35fc5148a7911aa0acc5204d7f9afe2b2477a8ad514a20e347c94ef5b3822cc26bfd3750bee28f40ac9532876f08c46bf83b722ee2224402838f1dea3be61b895169deb044ca918a3a9d83461453c43b78b360eda6bfc113026a08c46bf8ec133323bd438b92292a1a509c5634ec1826a19242ba838f14e614d4a228b49331a529438b87410e9249d47604ef5946a3b964598ac69d83192449794bc9aff19242628ac90a6a6664a228b49331a1d24ad5873d0bea5bc2547c0ad1afd28260588a089067097c6c947fd8566) (ReplayFast.packedGroup 6 0x4e824f3c2693035279601491688bc3112c2f0490d84d624324f0c02b1f0d276e02d987893472f84089499da64e044a2a9c5531cdd266e44b811280271d7400949878d861afc36380030ba525cea2f86bf0d86625c001925c92335704a2d48ed8e9e5ac2475d5251b49235604c99ac91971d34a0448c98ee63d2a462c1e71aad22ce9eb91f889a317e426848998be265a2447c57b130d20ee97f98f701fa66a2407c75d07560cfc1968f5a8e8f45c4bd84745900a56c23a0d325022516b60c687592c21058e0b1843725d913f6734828b214d109e3a8842684634e9ccee41138026044c118872289ef15ec40292811622497a118d3a9046111f6058931a88871af423e440781ea0fb623880d52f710f9e360823516310ed62ca875912310ec625086bd0acd0e8e35e8b5286ef5614ade827a862f0a1482b423180260eac1d88231034a2b1451c8ad30ade4614462839115a20dc41da83b3104e29dc1708377070a3d8c7a98359062e3ce41408f2c86ef0ab4531423180262b141d88ad3124e24942cc81130e4612f411883ab02be0ddc2c287930aca0dc41f38a63070a0e8c94883a1266606ac8f7836901be036c07182d50042027c1f68ed287cf0e3c2b78013124e24940898723055a0ed4a428839107613ac95088050e8a1f3455985452c465f04553437780260ec4569838f158a15bc56883770f0e4a249468a7705c60be417d83a121be3f6477d82d513550ec699583a3802629da167c2df210908c61188013059e15bc51c8acb02b2268a167c01315890aee39991888463004c1d5823103564a4453b423184620aec2b7801315a6435c56542bb80261e644478a768573403414490968463004c5fc8b832666038c15d8be70d6e4cacccd4013822608c4009853527524cec1d883a30e9e0ae43be8717059e28ca15cc2b914650ec69d48ac126560e8e9d48a70859f22cc55f42b98652232455f418da36621c42e9414980fe4c42009c01302920ae4b1383d10a621cbc5a3858525d213848e5818d0f264ca215cc231022628cc55c856f14e20eac0d2813d26560dc45608391118a3da47b58e8b07660d1c0bec2e11eb1052600982310226052415c82cf074613842b7813306e210c4402888902fa16821d1ca3726560dc4270813329c228f2167c2b9158613848e5962707a201149fe917507560694167932b07621384b1380450e5e161429884bd0ed20e8a1d8c4e102660dc456497d509f90e8e1e88f5d070a4624a54917b24525e9cbc38c48859f13840998371163e4caca708b2485730b3c15c837102b215bc1d88aba859f0ae40d8856f162e12ac1b885a31126210c9958b1d071e4a1a15ccbeb26562fc4cce8b14829308c4009811302920e8c16784e102660ae41c88371104d0ae62b782b909c204cc53a83710862201441d888916be48442d18d03166a27dc24f8b7327aa2de2167c2cf05722bda1d1c2b9170e0b3e27081331f410ae6b1383d109c21cbc2c285310e964e44a2f878d310e57b43bc87c10cc649941a397592396174a0a4cb7b101e2bc2009c2310226004c1d1814907ce1ecc1188a3b0462044c00983a302920f9c167932b06e20ae451e43e7859e4cac1f389d7230a27621f3c2cf07ce4cac2b7837113ce27943c38407133a276a203c9e51196279a1f3c99b059f1b6451a932b0f660dc450c88eb11da110c50b4149874608c40098113059e4cac1f3837102b215bc203814909ed101e0a491850e8e28721f3d32b0ade0dc42038b3116520f9c4f24407a6560dc4203874f0e8216b2401c1e700c51d0651b83710ade4aa4c38888906524a049238717113228f22d6c37113ce52844f044f78762286a167c23100260dc427b82cf029228646328a14859f2c7c59182cf164913de99583a2880f2c6c2b789cf03620fe458b43a3822608c400983a287cf0e3c4b943a387ce0e8c51483ab080e23fc29885970e9650349a7998708a62d5a1d1c37107462bc21f3c37114520564539856f076229d21d1c159139e2decb9581b0802708c41f380130745114e29887310c761de20bfc0030b2a5b42009c01307560694229874102fe13dc2b785ad230a0e444629323149d16b627b856f02b20dc45238a5089ef2354564417f82b22f8c38b8b210ade05fc8c28391118a0dc41da84f71006221c0b7986b0146149ca8e812489ef551c27b417f8ade05641b88ad5071a600c1568a6702fe5eec9ea8aab0b5a2ada0bfc56f02b22c9c44388891d3620140bf96e902dd2c867728ac88e83004c1b88741146a28f451d856f0f0e267451247418026114c5f18717146a28f451d83710e81114e514840794e63b0453d41558cfe02c4bed95290a86114a009d32b0756503436186c71c661d2c2cb8531097a06949a787290e624acc0098019003a03cc0aa851d080e4a94abd833a82fb0e34276817c901f203c53a496786c655141b449218b06619c6ec9042874708c41d189210ade259c0ac8b2106e20ec45664b21a30a52ba4b3ca3b06e228dca508a3c924328d41b892e315910e8e11883e72fd62fbc1d18acd101f05642b789a287630e34a0e43a382b215bc3cc859706ee1d1c491892114ea5e941d187290e621b2455885ad12ce2a9424c8b21152d0e8e53a97a50746248449181590ade1d2c2cb8531075625744a38aa5071a16b44078ab107660ec436483292c06))) (q (ReplayFast.packedGroup 6 0x28c2be857b25021eac33b924d0e2e004c4c68a7f2c324e142218a80875b0e3c1c08a29072306747b4438f802629a21c6c7592c350dd64d583ea86e31664bba4331838a36ba162d5a9190d0b0e84282eb1f610ae61c2869923110ace00180e305cd06f630f930c82ef422c2639094822702ac50440d7800e0f8a009c1bd02260eac00980d702ee069415984ef146a289c4cd889310860e3c7ea42b382ee035c08983ab037a06940bc8bef14790ab63c3837a82ef044c156874301ae06f40bb933301c60acc1ba8331155e0e3c26e42b3802606f41988a5e82ef044c156838f02ee3f1415c42ad837a004c15982c3055a0eac48d8ac926f62d42161c1bd056629cc156c99b1126210c08982ad07710ace0098a6702ee4dec00988f907562d420bbc01314a5035e06b82b3076605da159c11301ae0eb44cd889310860acc16283b885670eb44cd88871d360dc400987411385035e15981771336224c42180d700260b0c4df89c307223f52161c99b1126210c1c6899b110e3a6c3a0417781ae044c0de801314be274451a837501560b0c0ac8391267e05dc29e84a2871b0e3c0bb40d7837a0eac0d59291138a06f41d581ab2522035c4cd88931086004c1c7817714a50ace159838d265627621c6c3ad1336224c4218889100a221c74d856f06e20acc0de83ab03560e343a0896302b228dcbd6840714611d06009994f144d0e360098a67147a0e340bb43ad856606f49958ac886e30acc0de83ab322d0ace15c82b315ea266a159c1bd075606ac4c58a7a80270dc415981bd075606940898013146a05e44e8832d26790ace159837180260cc61c7899c8567044c0098743037a0e3c06b82b92666038c55789950e82238206bc1bd1f25004e159833101ae044c1b881bd0756004c0d284ef075a0ece4cd88931086044c36c965707710eb608984ef037a1ecc4e84371802606f451a899b1126210c97a811280270e1436c81bd00260eac1d28e2d20ba08cc1b8815125224ccc3ab97a50356037c071811933264e4c00191b7276a180c48c4371822642a415cc1bd14e5035e198932b01ae0dc415c4331837a2b244cd88931086044c97a82b3856606f41d58175034a044c198899b110e05e474d83ad26560564a4989c4875b0acc198899b110e3a6c08983ab037a05d40d2817902b2524c4ec43318566035c1c281bd075605d40d2811315924cac1b8880e81af044c0de83ab02ea035a159c331076606f4089801307560acc0d28a3d265620e2159c3850f2606f400983ab02be59f41598923159e38b41d2905d046629d40a88757288e50ec99982d5332606ac06f80e3023246dc01081c32726180c11442b3870a1e4c0af967d037a0eac1d6937b07424a44999893306ce06ac08b80df01b60dc415982d52a4e54fc52843ad870a044c00983ab065a0cfc53d83a5220a0eb48804331876606f45648a35037a4dec53942b385660cc21d9c371037a044c15c932b159e2b54564832d0e3a225c444888b250222143d387630cee62da15cc11300260eac196833f1452057c1d9838b14f61e64c4d82b8876706f41d9910510820e94045899b159120e61d5832d16d920d653583d914d91bd6ccf93f88b5b17b4a0b45258936187437a44a3ae9620e223ec0c91c010f8e21b946a860b128c45a41bda75206f44d180130e4506f6089832d06e24ea400983e30b5a11f436c8c7b0a4a15d409b8721106a0c1498681bd05a6187441f8581027a27bc9828a2c93df16044f7819b237e29ac9bd8a9c93df27bc9bd89d893df5af4643483fa752004c39c81130b5a11f436c8c7b268e21dc466832d261a185c390813706e204f441f8f0b0cee1e9c51d483f80261b641d5811327521ce463d8721026e04f41968ee1067e4d1c43e88430a4a652c8cb83b88b5b044c19693a9002616b23a0c8430e8111f65788ae10f3e044c9d480130e4614942ba81370e420dc4196830505a620d40de813d07c6627441f847d26565af476d8ee1070a1edc584825f2c5d11f63cf8aab08fa2caa41fd3a900261c8c0898371313a160409b813d065a0eac71d883f143a283cc6889ee95e32b843cf81132752004c391934710fa210c1b8832d106a6274c8a8b0904a20ee2570c1132752004c391934710ee233443e880d0aea04dc3908371065a04f41d587391dc20cfc8eb96e726562b521f1c113065a0dc49d4801307c61b6463d979f179a4d1a1f1c113065a4ea400985ad07c6044c19683712752004c1d5813d0e4615d409b8721268e4c84c4e887d10ee1514056880d119a2aacb738dcf15c21604c688e3b16192b8639c97fd1dc10f8e089832d2752004c1f185ad8e86504c39143e382260cb41b893a900260eac39185250aea04dc3909347106a4c84c4e830510e621f443b81570a86151405180ab05a6218c40688cd2dce373cc8a81bd027a15fc21f80f50b261ce47498e89187e0d1419f81a103ce25740a883a12666033c570800316224fbc0198af11dfe14cc1f1892b0b592b862bf8433265a2b843cc8c0496234cac5f44af1a6562f4a37ac6b30dea22b443192a129e52b06a458368957f15f49824abb9c3e2b3a55cd42b1f1126d6296857d2b0a03149fe89b494e33e6caca4a478f264d72519c3ab1f5d286612c8d98942f1d3cac143dd8bb60f724add7f712b50cc6198811289eb143c27a49f78f32) (q (ReplayFast.packedGroup 6 0x55c73585830a6212f42cc891b123e27441c8810b2b460e5c5c082c72c4613dc0a883351c1e535a163cac704722b0c4a2867b058e432227bc19b14e5055e085819b13a202ac1c88ac502ae62740524157833627445628157158e161c1c884f707061e4c1cb9565256a4a5c284872b2b3d13de25e819b13a22b140ab8ac70ad2042c1c884f70b0e27443c9929d2b464ccc9968ac3019e1fe455744f7870612f42c389d10f264a74ad18397265a2b0c55782c70a4a2a5429787ff2489055e2b4810b0156066c1c8871d075a234443d9347014a1c741d688d11016231c43187870af61d0c48d891f02de05a40ab85430266491454a84f7158629ccb119333155e033c9f7439183360e421d9c39318fa680a0cdc5690216066c49183b30e824dd44b28239019265ac700888f014a04f409b883e911f30c429a8593047215f411895a51b5637d416f8ddd1bd254bc1a897e323ed1d060ac93a90e82029223ec71d05910ece23e83b290870e0c700447d88fa246241fc23932d603246c5447d847214b4c9c9921070626fc055918b08f90ece1d980a5027a201c9ba823912ca0324cb59494900f029439c813d026e3c4c25dc72528322b42220d42714750ece2be92250a5a15f4ce38a3b076628e20cdc569033612ec22042c9907e223a0cdc5690216210c11c80131456066c541813d2c2a0b2493483891de50b260098807101a234c277933b1515066e2be82c92372066c00989c7015608e41c4937508f9210e085801314562a249d48a832c2a4d1c43e8a69101a4a44403c013033605a405589c68ad3042c46e8ac9108623e42b4868315a915a642188f90a6a250c0ac857b2752029475b872502e2201c406887711a6663cb8b85691539250e05580b113b22aac0cf92de91f3210c47c8923a75224661c183e291f32b4c56a871d27521ce475b813d1e2523765648843147a3cec53d468387061a0a3f0d5a12b3e0534c754387857a0ad45a1410b870e042c52f4747a2025c3c89044cfa40a00848d997188217133c1c3810b070229cc1ca852391f22b22267c3870723004c542438782160e443cf8b090976148c1c383e3070e0e5489099150f2616042c9852d3272133c70083932a962762291c3870f2664542914591833e5a7a291c5810b260f8c2969939099e380453680ad138912ee99d84ba899f12f43a344bb80262a240ac932127522a0a1c8c10b0b2212ec00984cf072229943f080a5082a509c2918ae48fc314d40ac99391386294c92c8717075a234440587e126ea29621c8c391327223744e28395070223e61c9912091bb0e049ba88dc899f12ec2678a650946298a267c8f91232029439c813d026e133c568941907023bc248cd93913aa128c4eb48f982b21d0405283812dbe23762be80f5260a429c55c89b5116b354c0818e008e8321043a04591821612ec53393a90721133e1c0954c8977210c220c1590b22004c545857b0f0e4ea454196150976509c3928523075a29f446388d1271e151c405887b14fe05c422084ce91530d2c1a883209087004c54648418e4a4c5441fd31d0759128e1c984a290730a14734480f8d6a1af45d247ff827a1e4c1b399312b411f2e8d98ac08f6706649484079800a070c03c4769897a3c7a3b1c38129c90e461c083e2860b1d4c16b93728217042c1c8830500262a143b18a5e860b042c1c88a3514be2b245628013150a0e1c1f183970f260e1c0af8369046a0d9c2c296f915860c1495a92af2aca142491095a0860b1ad40af85990f26613c25e839706ce246c48f819913a229cc999815105ae0c1454a8ff90a5e57f2182c4b5060a2abc241912887234cec1c84763870e1a0ec3983e287231e7c1c88b0883a71a0c45481d28723004c1c88a2b070e28f42c098d1319e28dc35a91331b364c148de912c87231d8c1c383908ec7004c5468a890e8616042c998d10f26057c1c28a870d6a1d8c541813d2c2a15d43908c35189a3bbc2b286170c3a1b4c53e84331b111d8e1c2815f0f26004c48289070b02164c2968a6926660544ca583a10ed201cc1b48367237608d4ad087592691042e0858a5f0216004c52a8a271e76294a3a0d32115a113de295861d16f913be39283ad8af64932085c3ad0216004c5428ac9158e28d41c085992666057c0a89291033227442778ac507c6004c542839531d60b5c19a874f064a15ec48d891f097a14c4476861115863b741fc8aa289df2b1c2bd8013150a0e041ca875d0e3a128c92688c72542500c35886b505222b0c85296ed0d2a17ac37f410b82160e5479d8381147628f41d98a3908370cd41e143b38af61c7492688d110f64d1c087d3a90149042e2c98013120e2a2c5468905145615ec3c3994b07424ccc0af8151138e033c0858a890a6a043c54386b507f229fc2bf83b30f9613aca138a83097a251c9c78e6b08f21c5c54089b1249a626446343b38026236446e93c510d20ecc541410f8e9e14d40099375333229fc52182b51e522a0491293a90a962a0cb0a9377151e29f2085c013151615ec48285930eba1c7425196b7249a2a0c46388d1097a15f429692a110161ffca0189430d621ad41488a81150e35cc53f80ad02d2042c087813300ca12a495889a514fa1d4c20d9284875b0eb453944dd80262daa251c71d0771101ec538d5287c7528c05243b98af64c2a1d9c78709ee) (ReplayFast.packedGroup 6 0x429c807828b1cd21fa44d88923103526c64d890a68fd344c480790a70026079c7eb825314aa09e44e18d5304461fa488049c38bc6094c0098406937f087446a49a3812a258e08d955491df0f846aa4375807e60d41ba481b812a0994a7645b5963a427220ec40f32b661f2037d00f0b6a01bc896841d11de206c85381f51c0244c4374912b020e0a2c4f689bf1cd1206e853912d03ea28fc2da801322621ba459e841d16e6206a477d00f0b6a01bc896841d214e07d400991310dd22cf440d80390472677c12c81cb2986380240dd0a703ea44c47eb8253147e09fc2f6c2890516448473483971ed9107685381f522621ba42eb8d53083a17b440d8e0111b7040c01289c31e65206e0fa88da8bdb429c898823933be096470094c3190110766a991310bae429c37480131fae094c203c029141a44aa037d00f0bda354cc5385ed1aa644c48538b6d080e28fc7eb827f22562db40378409083a258c89245ed8b6a429c89885ed103644aa46dcb73147d206e2038b6d00261bac084828d05a244cc4168b250fd6102400045eda262429c5b684071fae206c46d8409103a213414691330bda47c244ac28d2265206e02790a722623f5c01488db103a1fb403587df821244aa2dac9d10e0a429c89880130c8e2db42038a3f0b6a354c47790a700df01bc4d145b58c8e101c5b686d922560424168882d1056206c3ef884b112a236c4f08fd7224a475421f85b52cb5015e029805693a31c14853913100262d8c4e88d530e020a2c7349131214e2db489586031d224494c538a3f22623f5c13f8963081201ba4e8cb6d147e1b64027828d226644ac08482d1105a206c46d8fd715ca27447008b7384ca26c25b6c23904b2094c70096771fad2d8e20390a696bf00e4b8a4b5d8472030a557c5513329223e0278aae8bdb17b44474b57825660425a9c12d0a392d460e481c70b7653fa5a3c54f28792d160098b9a966b4a6c2af97249663004c59e4b2b80262eba594c05f24612c9e9958c72964b17bc8f8405995e20162590d3993251251e0028946963f24745198a8893cb18042ee86272aee58da103c5dd040e49444f24843897a5c1214fc52d053d03460688842963b03fc7284b1792b22c5a58dc00f000e021a58cd1d52d4e474a58bd8a7023d2c5639492469623160c9f44b0d8b8a182cc834af98b8a641a18dc597044a537c18d91f295eb26643bd4af18b324f3a572c6030bde1952570ce3d1cbe0bac7124a8f951e353c0808cec95831d3c19d4aaf804a01aa551caa319b603e46764aa381fa040c6b649938ef651743a5879513252a5654a8d51041243f254ac20d0416351a340c5e30d02236a4cac40f13292a3e08480fd1ccd283608488aa9413045c1e549ef81fa22aa4e8c4090fd6485c89549c3882244aa4dfc1191ed126d61329240904300e402a821301011fa614487e7a2420d642b445b3821210fc2308969224a079c20685b3228e44b22d9c02b03ce0854807804f00d61f9c3f48821109216cc1ed49b18502415a1d7d0a7075e0f0c52a499d933a415a4d1c28b1cd12676140900e9337198c38149958056176ca1b955d2ca5263618a851c92c7111401949478b7207824a2c6db2ca1250e2f994429247045c7b44919852644ca47cc5e90d5923bec53827e906720cc82b487d814644c413f844b10f92376224912a911f44944f0912a90fb4754892487b8236413a435c18b1ed1219601a973090bf62f489644a797822f1c2538bd490af271c53e80671485210e51680671449101e0fa81e903e644b42038fd690835854779483f8aee610a411cafb0cf22c1223ec47d17f6208c5ed4833850e44ca23ec47d16c619e45ae47ff815602c450647f98b7a17243534741977a05e4582471998ba3a3411d97c68b1f2be457d41718aea4c5c43e8877101a23340b885452f0911de21786b3092a163c42b886511b263b423b46838af61c622b4c2df21b5149609c98832e7d148e0138f6489ef094478e44ef9eca20cc78e44a3806a65fa23ec67b0cfe2f621fcc4d923c10e461a795e085975f8c4a242c783e63e2a0cdd3a90279055612897e882170b1c0aa8391033615a408583f907c629cc3d98a35072a1d3c19a853130ba2b1c2bd8787059608e452481bf1f9640040e443f9858e05541c8819b0ad2042c1c18ac70af61e1c53987b3146a0fe4052942709de54344638e0f25424a2c56143f98f6628d41c18ac70f0e14c423e82cbb32e0fe41658ac288fb14c43d98a35072a08e4524895b037e0e4c7ec43f98cee19ecad58ac2858f0b1c0cd839102aa29cc3d98a35072a0e0c29142c78722055427b87b3033615a45628ac7094628d20abc5bd32b10556085823902ae03240cd89d101560e44421819b02ae2a8c1c8856902162b1c3c382c7158a2744a9488d110be21ac557867f0af202ac0aa83f92fb60f5c561936d29f623ba163c9d10f0e54a4468885f10d62abc43d88c7254202aca0193470d620294a9488d1101619fc2bc81552fb605a41eb936d026623bca3d852f0a9a137a0abc19b13a20e442b4810b02ae05d40d18a73058e2b1419a847d31c62b1a23eca73066a1d3c0ac82c910821c5c92380a4858f27440ba81a308fa2b1c1c18f6882af066c51a815703363e420abc19b146a055c08589d101560e442b48683158e0b1c0528137168a13ba163c19b146a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ac208828720ae61b44e894f504723f5cabc8e00912b0a1c82b8653b0da274411c889f1fad0e760b98333073a0f0a2f1d0a71cd224648538e6900d601a4331860f051e278436745b380d618242d985e323d6194603582150432276a2f1d1330bc639a22d9ccaf195a01a42d9821907860e646cd45b38bd22674329406ba01e429c44a900f1aa601ac85385b3225a07cc36c804f002601a4895810908220a2c734865105a20a0441690570fd653d44f445b380d21be444a406ba01e429c44a900f0b6613f46a990a703e6013c009806900d644b4328912b02121bb420882d12c8e00a2328c23927f6390ca858c1280d701a42f486511b3500a6034921700d6380401489691fad27a690b8e008b6759740f38d53201e013c0098069214e4da48958109051a44cc2d989e9225a08a437684112a160b44700976f105927a685380691b360a244f0c399224116ce853806904724feca268e430b66304a4edd4e52ee10e76331860f0d9e0e740b949d184ce61b2066c663019921ae2dc886a931b0c4c4c649bf8bea09cc3564653994a005430492370bd2194c29b81b70cc6513cb2692d703c521ae2e186ac87bb00ac1ee479589821e5443587d69363004c5db4945822a55f246ecbc3179e2f642488be490fb198c30192090da21214b51486b8b2e4952253cbbf094d03e643580f910f922d601c81cc913f177401488aa912314c4394877882b7052c0ad486b90d635b243ece5101f642722f0c6690bc121ae6e681011bf120ae3248fe281f3041c07c8e668fe731846458251184d17863c997768baf00e42f044079afa37dc2638dfe875f22d46978dcd020a4272149c6490672089a10dc61524b9082e2f898c4811b65bc6c9406980d244c4009821b080e429c10581e7042a084c108912d1aa61ba414989b51c02096408182d1105a20ac3f587f30bae39a40468a55108a0eba2ebc9bf0e0a5baa046c025214e040c898825931420234204887c852744c420380690416085489685d70436429c37482131aa608440f38013226621ac1e583c3052639a434089d11c0203d412c82d1225620b4208889f128921ae20380690416085489691332262086c37e90a70dd208448808013175e20cc734829122420d6486d82e1104e21ac580420b80d2086c203820b1122183cb228c73297626d44f083952666466a448c069080e086c10590a72266178c7348c5f05220e548904833a266178e14990a68417429c009820b0c1e59145938c73297639a44da8d53154627844f48209051e4ccc880966d2241082e8538013226232bc65691330dbe178c59e8b1d225a0a44149820b224239a44ed91008bc7429c89986fd1ece0a4c7344407843601a441985e31122183c203923f07321e64995926b26fa0044a1496bf317d101e2038fd69123178c41990a7043601a4899889104fe0a4414991211cd20d6402d868107965da419c833320a60794a4892da912301a410d90a70bc644cc1488293224239a41ca88908bc720cc7eb821b00d223743078407247e26fc9d195ba880f44c485382530bc61b64203870491bb004c7eb9131214e094c52a827f00d244cc1488293224239a441cc6811ed120ce7eb9131214e094c2f1821b00d220e4899883311ba28fc13f8291052644847348c5f0d020c3c1e548dd906644c47eb85e3214e094c41c81fd03fe08048808d53225a31d4304833506121c0491a92da90673f5c89885e3214e094c41988398026183cb2288db1cd259ac36c8d5303fe00a44f74833a262429c00991330dbe20cc3808b3c9067429c0ff82011631086e10d91311362429a10dd057002644c403488391066079c10d82130422429ccef8d5307960f0c3f48e690d0238040478103004a0b4441587f311ba02ca340c1171411086e419883920ae01a47eb90a7050e44cc10d8b2500aa085c1e18247872a4ee210dc01320ae079c89882470bc6429c32f821904360f2c1e18d5300521fa434088ab1cd202b407a8a091c012c9611687e9066605cc734440783ce004c10d84071aa52c762f78923933a30a241cc01300d220cc41c82150426429ccef8d5314aa1fa413e8e690e0a44ac084892313f920e6898905700263f5c123827914a920ce82b8069214e20ccb228838906720cc8534b19a25a599c6a94a958e165bca506c6092bf1282602d818b2ec127b654a909f210e083c69749e1ac8a047a422c395108927460c597b28b6b2a3c2da8d2e937f4cac0b9499d8c1259940308b2891b7183c593923e91ab183cc4845ed8b7216ecb3781e08bc358eccd3406f800a65f2034c06f03ce44c48078069214e26742f68e010bc244b42eb86e9051639a446a89bf11b5178689890a71c02096400981e7051639a446a8221043e354c1e1828d020644cc301866f073248fc36b86d90c960b448958b19105a4494425840d0bc12356853827f13a117b6853900f11aa0a2c73489e1214e403c2f6822891ab429c89889b111a9270e11c823691ab429c0f3828b1cd227b47eb89c31aa6088c46a49ed9036087c504499d933a429a034c013226201a489690a70dd21c1454348db91b6354a034d131214e26c4034487d887e21f23f4c317214d01a6853806f0026403c89881e70fd2380412c8a5504fe08846a9804f0206009416880691059278613289d1a7f62252034c7eb00d126c6375912a8fd3) (ReplayFast.packedGroup 6 0x12c454845f794ea127c5374499a686064a1d1c0a508f6469ca69438f871e12ac510438f954a127c54f41938bee0e3c2fb81930ade004c4828907151a4ccc94880cf01b6037c0718119022e2a0435e83a30ace29fc24c8a7d11fe2a2cc1183e507c2008409e82d5277523fe009878701d64cc45418b2f151117de0c982b30f6629ec0cc83970bee04bc2b78aad2bb223fc53c8a6f235e503c3c38a6b3372252a556c199256a14241cb812f07924bcc19c8a7914a629043c380eb055606fc052895b1f6117de2fb851902962ab22fbc0e3255a17da23dc56f0b360294a3b84bb29c5064e0c9838f0026064c5438a8d0d6a15bc99980cf01c62e045404193b27e06642b7815f072e4bcc3d984ff2aca064c06780db16fa0dbc23d4b8f94f229d453d8a410d6a0df415b90a2970f0df456a4b81893e159a23dca7914a629d453d8a6f0cf60ac435a847a96fb54047d54b7b953a509c54d4b358d3202fc59a4b79823206aa551c0bf15452dce255891090c3376c4308e47049e131c6d14b6d9c2a37d43af8e1c96d361d48804b6381560dfc0b440d581aa12842b780ab055e64324a5ca6f129629b259ec0012cd2403c8908289214d2ce6531883315a121e62b68878966f1254c30439d8db20e724f2c1ef13c92ca60f38b1e95eb18dc57a44bb898a12ea50cc25914312376c448a68894f129c46e429f8afa0a7a4cac2391c611e76106899487cf1e741f34b278a6e602a592c5e3079515de052857691231d244484865822a219258ac749162913d628a84f49643178c93d49b98bc626e24a1c461128524862f192ba8b87170c49044798b2a11e258ec66f2cf5058e11c97d0803300640b143a38ad60e8a58cc1fb1e652c3629f936c90e31e744384a19a1422862039c51100e52c1e668902895fb0e0c78a4aed866a5f224ccc99929212a8e6ec827e9443124c5584a09857a275a4fec2bd13b1053e62f81dd029e4f7a4f7c56f015612dcaff49e994f220cc4e247cd910e2224950880532661f324bdc01312f5117e0098b0688b3117c22c49e1aa5e6074af54245848a36dcc0a49db918e5e7446849d180262bfa4cec1a51ed526265b488331441255676490b1098e431a4a9c521171d209e4138aec924715b49414919897a14c4a6548db8cf602c42559432913f14c43bc46f18cf60ac43784895a1fe5ea243ec175327920ce2bd88328e8b15ecab7874511110fa629783e8832b038c9c48519032911ee24f847a90f34674ab74027804e3de2422c28f053640d241fd0c91d3a41ca41cc23f20e520ce9088889100a4a047cb48079bea425c12c911a8bc720cc2f1926d10660e0c9d488071067178c00997d68fcb5b643f295508a873cc41408f4e889f21e42a1844e905f523c972877a905b4ccc9db480f82661384b0a47eb961a1b5a3f4c4c50fcf004cb0a47df9d1665cc7be444382b2110ca109a028f2b004c5de46d180262ee2329c013160919469d989c48bc7166c2d9c36f021504162b981048aef004c57e456990ea11a227ec61d218111767928f5706063c621cec80f336d0b2e25e82ca862f524436842d18cf220fa148c2d906d905b64c4816c851b0ecc54042099ee23d340848cfe820b15dc55040cd8202041c665406b820a35aa034c48d091614142a685aa809b27540338a98805300a485380011aa6004c0268069201e5914899806b225a08343718b3c80d7013401480691ece403a034c029214e00046a9801303e62cf4034912d0dda44aa034c001002600a46a990a703e6254c59d8b3d12aa013403485e922560a34255849f22662cdc59c86630c06581421985d310fa4b5c1408d9b08ba1e5482b404d8052429c0008d53002639a4b2e804d225a083459e86e32266236c18b404d805201a42f4965d195a32bc4914029a14e354c3ef802903ce429c6a9801300d244ac035912d0dda194c026912b214e01ac89686ed03ce354c00980cd04223f5c721889e819b01ac89590a7225a1bb400080131aa610445c9842507ae27f45d7802900d22c844d880cd174a124c5cd846107c2304c63d8a5527ba1a8c5dc40cda256429c89686ed0026038c5808ff51ed101ae01480690bd201340db8609042a08647eb910100d619a4901932b019a3e6c2e982d70ad101ae85380010026415cc7d828310724482026c029214e00048078289224252e47b44029a14e00046a9801300d239a407e8029225a44ac3768411175e27f45c9811f084a11844a48b9b07fa5bd2014ce6909fa403c10a821922023f5c85387e9051e1f9a000cd5300d2429c1ce8001041a082489686f922660a443a3400180020e7403580291cd259147b38702805300041ce90a700d6354c48c80fd009a1b6400980690df244ac896841100521fb441782d1051e0a1411c9121108a415a000d0a71aa61f7c00091330b66079c1ce86d9214e354c00980690ca2225489640018b66079c1ce86d9214e01ac6a9801300d21be40b9912b225a0ccca6a8109082208b41e589d10d02304c168882d0fd600022d9c39d214e01ac6a98e69123239a485380fd0b6644b40f386d9002601a489584110bc6415ca7a8e0131421fb441782d1051e08e442291208bc739a414290a68b6701a437c8832873b429c0358d530b6644b4106839d0bc6591489986e314950e768538d530b6644b4106806b00d2178c1ce91330dc6)) (q (ReplayFast.packedGroup 6 0x59e0b38e8a83a3338c6fa820f1c2905fe3a6938c809f004c0278a69009e064c2cd9916829700fc062410da9a23b8a075c9a90b0a45ec15d85d281cf016c8f5966503a10356a2286492de217e40e79697000a0794b504065838a174a027c065072e013c3cc819301ce0354716905d14ea54ec3ec93a32d7e1b1c0088cfc81ab064c0278065138a035444b8889100a5de42b7838114a63a542a2933114f103560c9804f072e64ec03280e7138a5de43cc815f15a22b2cce080a52a761f6406a86c714c620241c093f081cf057c032804f0f320e5cc9d977903261b640739211096e222494083a301d638b40868111029605fc1be8a7882ff29e4b6c8a6c82972b447e78aa6822312f4b84410d90121c4a075c38113d2294a073c17f00cb4cac027c04f14f6019402780eb072e052c1c1815f0f260da42cc80e714ee225c444862d268e02942c2984f29925be453a40e78f3e484425b88871112222c44692a10c5a22144588a770a524d1c052984f299208e435a890111fa50041cf8545015a5cac48988bc80cb05fc027c39702be052c1c1879306d203ac0c985992666033c0278ad3112e221c44488630c5a4d1c05284bd0b0a613c21689d929925be456789fd17ae4c0455b932d1555013e182839702be052c1c1879306d24ccc04c80cf06ce0b5c16a95ad01d6064c2cc856f062e225c444889310b618b44009347014a12f44d48585309e10b433994c92df2013c1d88ab101ce4cb401095d7154a02b4980810d08a20ad4032867714961f1419981c311d5013e1cb815f02960e0c3c983690b3203ac99980cf060a0c5c44b88890c5a4d1c052984f299208e444688b11126200444392a1105208bc3cf84b70d6a0af49709401059a56cc98082a90222186c3c5804f03a50c5e1c1879306ce0c5c565929d154e535498082b514990c5e2b783b11566484425b86b5057a2234980990d11622a9c05180ab0de610cc5318677309e3eb47aa4305872e052c1c1815f0f260d9c16a933306d256b407581930ade275444b88871112222c3168885268e02942cc984f0ce6161425e852911c60264067977700e65be44e986b511be2734073932d09060084aeb9129122610f478189c9008a6044c91414b829629ec0a580eb14f24cd453b414b81d6057c0c99333019e052c4ec8b8715aa2b4cce0889726621c740528887111215142a08785245612f4431972b02662aac2c19245265a2a749f78ab6829703ac0a58ad1112e2224316847b112e223445888931002221c9508743125e24ac0c989d72666033c0a8839702be15bc1d88ab5062e2b34b118aa9015a12b4980810d055e0ad403283d714ca293c1b78333071a0c143e581c527610f5e0568887254215bcb9587cd0a8a649218bc529125a24a44eb8a09096e4c044f7839e82976704052819301d64cd44ea8925124e0df499980cf072e057c2b7814b15960354531838107622accb118aa728ea467c9808889056a4a0452683ad066605440af8305071a229c0e287ca81ab2494493889501aa2a9cb118ab282972ce425b8381225503ae1cb815f002603ac1c198730f26029409e836907c604dc1bc92771d161c5c17f84151eba1efc75094052bc903ae0758a7901d60df418b99c1014a0f5c53a815f0b3611e40a589311266299c44a80d51556588c55b4479872e0e041e183391679052ece080a506fa0e5c529878702be064c44a80ab14da67fc0a58717075a248c46885270116202cb9a8169094204cc92289092c462a420a5c5310b06052c00e959e87af48444449281110e218c42e8833097a0e5c0af81930ade0f5c4988aab0b06052c38b87a90a821e1455e981687af0e5c0c983ad0e2e294c1c095ad14da052e29884bd02be160c73599ff2b3e052c23c8808862f03ac0bf41958a622c54cc68edc82ff064c4e240eb872e057c0c9859902a24ccc19a874f019e0c14c7f832501d605fc49781950a621da4554930111da2824566419581d605fc3a7839702a20cd419280a5027a148409b92770e2e06545668e0f15ce3efc5bd8e79149e019c67c4195814a14842b78137252245dc444862d09960f5c44688b11126200440292770e2e04f4075817f15aa1d3c1cb8151066a0c9499980cf0326004c25b8317082a0e0450490d502224b844108617081e4e745bd417f872e0544999859906fa670405288ed0b320cd4182815102fe14c41cb98ff02be1d3c19287690326575cb9a8889250216345678aa5075a467c0ca8f468b1b5cd4444880502a2166425e874f072e0cd419285310c220c140bf98ff02be1da4419979714b20e043e587312c06532a075c74f072e054419a832531fe0c14999815f032616644eb89d911c60df43c380eb014a14c43b488ed1396274caeb891105a113fe0a8839b0b3214c419a874f332e126648c8324887b1d0c89b82f525dd0e7e97086b5057a186c30c878928010c5e74a94391c09064e0c98013093229a20cac3d72349064e0c98195073e64ec0cc956b2ef21e6471995e3287e4ecca9d8fdd25a20d04b5e875101b6585cacf95b92de639dc21e41958932064c1cf993b03325de40ca858d09fe55d4358838f019e29d453c8a7714de29b41be87e4832b12640c9839f32760664ab597790b3206540af858d25e2142428783170bee0e8a18bc58323560c5cacf44b18962127c52e44b19562) (q (ReplayFast.packedGroup 6 0xb320a7c0670f2603b4b7c8381253a1a64a028585029e4c641df816b085608cc10d98d1021a083c41d89f4841f083c8b3952c843755545af9526829f488450f8009059903b6033879302d60e040a78387219e17dc68982a302be0e5cc9383692cfa08d410d83d300ba03b420182a504da3a8a10dc2a300ce17dc1c083970f26057c1b38599029e05ac1a087750eda086a1a0c381072e1e4c0af8369324e344c1a04387829e019c3c9816b07020a8c0af83972ace4f7c1b483671a2604b41a0c7bf04da0a9602789eb16862d041c3958c8547019c0a7816b068261cc15183bf24d2043459942a380ce0e0425d421bb0822d4a0a7c0670f2605ac1c0814f18be086c2cc815f072e0d041b4836730e661041e3813d030e0a8c152800905b648842de85c50e221efc133826d0b4a482c02442a582d6053c10d83970682019c3c9838102be0d9c1e3818705466104689967d06d2433c62f80c5054a123c34f82670b4a1dcc3bb876f25aa1524ca9448f8f7e5c5413f42a5b082166462f8003101233f416d805d0b7a1c440e6995500b10a8ec2080892956520c29b9377001265c210dc38102d6053c8678c5f00ce03c4b718789096e61a4077805d322a0314c1e8235068261cc09e933b03460f1c31e821b07022fccc49421b8ee61db410d414f80ce1e4c078816b07020a940af83972ace053c8c0836906ce344c16d92211f821efc136804f13ea1c4c15180ad16e90a960b58575077e0a940ef966903ba16e400281cd0d750a962fb80670aea0efcc39813d322a03c4247816b07020a943698fc1271618f441481b5041e073413e800922f60b6c30697071b8520a613b82791b76366c9bf85a48c7b4e2cb2a8793037208d41ac923f25ae1834a968267039a1efc3e1800500121dd42a596868aeb019c1c085f709770f1c99d81a285d32e1c085406780ce3884174406785d2019c0cf93c105d2019cc9c80a50702067c3ed85750b360ca40858b8710022b4425d81370e864ce2033c2e902d6019c98f83350c7a27045268a51144a4b6452748218b361b523fdc393215518f61748067072a4c7c2cd87fb0c792006052813d29351fee15a810b21562e1c1c987a88c7b18f408547a986fa28ea31ec37d13ad019e0b58a4105d24ea40b582e90f520efc2fb8381100218f405285930a6a4dd404489c50ff647a415a806710511fee15a87fa8c7b4dd429a926d070256b498294f70c8e15f4ace929f0c7a1c0c11a813508aa2be436b4801a4da271415a8801104202240338d311a5e2e1c1c98a28905320d46994821b28a4c148cc8fc126323ef416d48018da62e3a3fdc7d9192a5d6a3f2cd671ab6131c67c47e18fb234340f48d1480cf019c53547d99a7a07b47d847cda71e1a6c2bf87fa8f530ba49e085f68f174c1ca124789a19e03a23b4c5bd05b51c4e15a82b7142918660ef81dd0b8a004416d42e985d2186436342e9809e0ba230dd14d112d0ba630c86c705d20cd430c8a7914f6323451442e98c3205ac389816b06820e5430c83810c362b5451d832907262b4445c9121118a14a4a62830905d2437a30dc61b191a4cd451c461b947a2b4c44b888b110a0ca45c3871d214e186c3a34713944a293c6468a508dab0df408546c782160df4563461fa66a28f2292d669181101ee01b852480eb01ec03a917500420b54193441b894e1b52007c01b001e001c00b841a8c334cac30c461b934e0a3cc564619a4da17de0b583408a430e041e342a782160df45c2416b82d64d9c19993a914e505ae0b582a707321482153c3330b1a0e04ad6816b06660ce419482a70bee14861998339065214822fbce330bed0a9e53b86190a520a9a1f1c56f112e168c1f18aca8c3329dc38e8a788bef4d6493e42a7b0d6221c445888d1d3622144588a7714ea269c1538a788a431484c35888b110a29e453b950525f105ae199816b0b1b013c514416ba6ce16143c996f901e20ccc19c832925aa1c5c0b585218a5229da0b5d86b110e222c0b58885298a29ea265cf692e023a2a25bd309091d128616b975689330ec41c096f689075c8c38788ea87631d8c1d8447b8e9e126223cc37f059111466468b8a88832624601443da48a2a7220dd5ad31e10f9e25e8583320635fa1f1c4ab154d0f5e13b827f046a1a921d8cc8d14f50e7e23294f508cd0c5e25598550b450b465b982d0860b3c641708f1a85ff14c43f0410d814a043409b804f0b360c120b3c335072a04bcccb8ae72b565ce42f89422821b02940869177111218b40b3812f291267041b78a79025e0e5420d847a82d70c5c5c5416782ce02940869177110e05ac07894ef15a6398c565416b82ce02948bb88890c5a11ea0b3c10d014a148409b9489338205ac93b836f29a20bfc0518717073e04f453c8ee325aa1efc0b38ea106720efc7f1959c873f0cd4a7380a5021a52248bb99c124da221c5c38e6315990436052810d026e013c93b872114710436086812f073d043609e83b1073e0e0c052813707c6043419c804f14ea2b5c15b8ece876353a41cf43a386f200a21cfd26d014a0e7c0278ef4873f0294290804f08810a9e9ec94a7019e0a3c06c82a70e3e4d7c537899f14d90c5e7318a74860b04f40d18e8a81a728e4512861f01a50196b7e83e700c90b36436827e857738bc85342a9abd23d62107d50b2ef61efa0e9c6db2171) (ReplayFast.packedGroup 6 0x3c4a738a7a837b2b3cbd58a508293355427140eb8702039c00799370292039c075819f158e06f40a4926d0da905260de820f029203ac073819f1a1649b45548ad5159a0c5c51d420f837a49b400780e701d60ec40a4819f1a1628bc1078a37095619e43c3973511124a043d487aa82930adc07380eb033e052436a830b1709052615b82a701ce03ac0cf81bd021a160c0a483e115aa2b3451d8a9b1cc65ffa1f0c00f021a0ec4107837d145a1e1c293892314521c5c1ca82fe82930f840a444a19cc621ca15bd26d03790a9e0de926d099a160c07380eb33fe02fcba7819f001e0a9c1ca84a105fe1c5caa7827f154619dc26786c70a6e15bc08e8acd056e2a6a29bc56f01ce067c00783b1041e1e1c3d288d101162d945fb42a7837a49b407380eb033e0a9c53c81bd24da003c1d88a288a43149410244cf87c22c9a266c0e701d6067c0de926d021a1b1a23dd85514e90ade15b86f6837b06f41b88ad1001e0f0c36a8499072a2bca0dec0e7001e0f0c1c583cb033e0dc40de8ac7072a11ea0dec00f06fa1b5438e83b9037912ee497800f093223d223dc00f1452126453c44518e9a4afa076d3a91641039e0738451267603b2228c0e7001e539c22884bb08f606745798451033a2774073858101e26344c8a98cf15ee29d45778677057a1ad405684af0de622b445792a110b651e4a00447b88f6013c53944bb81ce03c425d98d1322a29d44e28a6d16b229ea25dc17508f7068c228c00f2d3e039a1f9d86926123e921f1c531332d0f5ea4f8b2d17d9039e18580e714f10f16b9b848281db003c1c080ec8663171431b874d31c9039e18580e682d71b9c84f40e782d60f1400780e70a6a2bd423d83d70c924dd419883f3091e4ac455c942903ca08aa1ebc16b2752039c007816b0bc60f1457a84bb0a6a2c9423d96f7033a12dc1f183d7105e04f405283c307161c9422899af184a1d1cba48ee287af5bc432183d687c72bd4c9783e31b7654940e281c304ca48148d980c506d6005ccd782db0e921df225dc16b26ea0f12247cb7f0f0111ee0b583c501ce003c57a864d296a5bc43bd8749038a2afc39e43c582d64ea41e24451ad8244d420dc2f31e250f8ec978f7e878b05ac2f1880085b346cc902802106ce0b643e543b58af604dc39284cc81db0f2c07681a2870f56b40e281c3099d05ae0b580ed801e0e04a7e40e781ce293c1c380ed02d6013c0738a488737160c17f438781ce29021b8c399001e2a4a185c00f0ec5039e1c080e7072a003c1e140ed8b364c7c36a40e781da039c0ce800f061614d44e282b50b26425c64a975b1fd6675469e808931925db401c938f1cba031485d80fb1bb90c2e07680e7001e0674b7b89c514f228a453b92d914f5039e007830b02d6039c0b5804f170a05ac185926d06190d063a6853730910c2e0b5804f06162ff4007804f1706416436a430b82d6013c1858ac6861b013c36a430b82d6003c027911706fa4402163d755054b3a6c1c995cf2f5d0a8e5798451171105ae0d180ec81cf0e6c0a8874f064a166423d98eb01ce4cca076c16b01d9083e0078ac9037b0ec451e416b872a1482076c00f164a03b208ec04f001e289424c8a4e81db003c1c083c514f229cc0078499145103ae00783ca80eb3cc4bfa8e3480e7429c000900f03d207d47eb98a72259019e0f38f4f1e6220f40f98b5f1a01003e194816b037a0cd4039838100ce0e5403a800f01e2293408e87171492034e294889711162214a628a5080eb067c1e3400f80ce03c4039812f037a1ecc1ca800f158603b415b90aa801f05ac03380f100e604bc08e81bd0f660cd410783290e2e03ac2c298cf001e5c54bb3979b0cae034a007c067070206f41ca95ad00e604bc0788e752ebe083c3c9800f066a1ecc08e871702d60ca403a80d387c6221c4458885054a0a8c06942a595962b3c29494c485475e8c7318ad280eb56b450680750cad03ae052810d01d5083ec8a8066837b01cc03385f7037a067c93441bdb0e606f208ec06700e605ac1078395077e4b542c08585014a04740a7883d23d208ce09e87de823b0e043df811d0c3209b457e420f8702019c3c9800f2b5a3d54039812f01e205ac290819f1cea4b543df854b0b0a4c64ace8267041e2574baf830b061245ec0a78335033e01d432b8539076a106a03ac07503d9086e244848b080648fa107c0670a424b540398585033e06f60868a7281db414451a40eb958a06f4561407380ce03b419a820f00e61604c67869f27520e541c080ea80e701cc076839507020f1c0d1816b043501ce03993a9046507b63f087d903da0b1a119c067070203b41ca80730b02633c34f820f066a03ae09e873b05ae0d8c13398be80e703b41ca8381078e019cc8a820f2b5a0cd43c9816b0346568c2cc933302a20da41b382350e1e0c341848233097a161407596f906e201cc464861484671c3c50f873b29d61a7c2d2886504fd083e076839500ce1e4c0b58381280a0f1c3fe92d50f7e0da41b385810b0a099c18481a3014a083c10dc04f1491083e3df813d041e013c389420f8fb25d34487414f821a2922076c0670f2605ac1c080ed253a1a64b7c9405041e00249109319072e0e040b5806701da4a7434c9405041e00342158235148e053c5ad8ea2829f0e040b5806701da4a7434c9405041e5b8c0a7420fae2a)))) (q (q (ReplayFast.packedGroup 6 0x19a418e85ed0d59029e2cd81a3014d0ab66d0923b1bf90136027804c8293577490f824481d70f244f0811b1a9901360268073001e0e54075833331fe052416888871112218c94082cb0a0e14bcb9c91dd05aa0df416388fb14c2289c52b87a7055a1cfc33b8a5914b6160c43a93848597003c039814905a22224402804d01d60bc452c837d05a2222494082ca85e3003c3cf8395066663fc4c884bd0b0605a4ba883c306de0bc409992c7126a2694b9b92050f360bfe16b985706da1454bbb42f18862475c9988ae885a3225c53142cb855a0b1e38e8a62855b1e9c33c8a608293013407583330f3e0e5403982c70292147cb9c8bf705aa222494090ff05965c8c00793a706fe26ac99b84e50b062aac15698250e3a2f72165c333072a1e7c0a4973905aa142428383c306660e548ee98ff0f3e003c1f79337048a39d408d8875259a0b2a0a4c395001e0524164d3a702d2153c2a882c909c64ff44d5916f02565b72164d7372e465464a7f836c82934cdc0078395066663fc0b789912ea2278408d8117045a089430482c9259a3a3c0a4864523660b44271895d2b3e0fa420b94c10a9a032c04a84890da619d2168c4bd2e6e39dc241932f0642108ca05851509aa6022165d103078a321a0a4c225045a1824ba18148859363fc2c18875162223bc95e814d30ae1cda163c0eb072a04720b4d3a71f8503ae03980eb266e039a075c04d001e166c1bf80eb02d20f0401482a7b30221ea0b4d33702d105be3558583054d05a60758395009a15b400783c302d2141c284851f08de0fbc5fb8889100a4a040b781c7128e07220b7c37f048a028c08d816f1a9a15140ac837b15bd05a6007895b00e61e7c075804d02d21aac4f0811b1a9a0ade5289335149905a6007895b0f3e01cc4c8839531fe03ac1bf804d0b060a9c4f080a3023602f405b8d4d22ea2944c2b89a5026605a440688d3055a292a153c9910ff25f34ad397e32b42567c2e991b302c219a41b640eb80e60dfc05382bb06fe1e7c2b6800f1ed20a9c28f852f17ee195c4448f77100a19640ac816f04b259c40758f78854f3154007895b1e4e0944129823b1b2e3de47a199b308c60d5416542a3869e235418e40ebabba3c9a046d96f2bee0232026d33700e60134073c00f01ce2ba499a8aea809b01cc2cd81a3072a013429780eb023b0ccc1e440eb8f3e166c0d1837f1ed2003c4ad8f2701d63d8415d825304a208ec7bc8d971e8666cc3fc95a708c64b1404a941481d70be417b811c809b166c0d1800f01d601341998f6105f20bec1718f271d163d64107c12b135501360448d010e3a013452641f585f23df208ec37f2456222444b8441304a2344405843116c6278a075c0eb0a8a1e1c220956f11121d1494097b5143903ae1bf892324c6149c5e888331409022eb9195a7194d01ce03984ff0115029e1ca83c88117003c99b808b01ce289a045c74f066a01cc9238717001e14c4ccb95fb266e022cb868a5081170dfc70786d90f0e609446392a1124613ac293941f145a1ae40534073809e46b4007811d01ce022c03940e7991a299a045d1ad023a05641ca856d06fe19ec46d808b2f6a610c38b839b1555022e0ac856d0b16231c4688e9b0116202cc35859d2e6a10c427684e709d604cc0bd80e7019e03ac21e8aaa823b28dc0078a27235a14c42b6867b023a1c5cbda88d1119e022c458859d147a28b415886b50de61bc438f849f0c2e28bc9388a30814f0dfc0ac856d0b161e1c1648683304a5f6c49180a7118e234427384eb0a4e4a840458547283e5cd423983cf10de12e208ec67b06fe0e548d682ff0b06047458788db016212ac586411d86fe0b44517407386fe05641ca91ad0ada162c56787872fb62a942c182ff0e2e0eb43418923118e028c27385270a8e01cc54b40eba5421e1ca0f85470d6233d2073c38f248a12c2039c42d1795003e1858073001e07d407380eb025e2e12007c073001e0e04b7b86d480e701cc07380eb025e003c151811d0c922bd4107830b294a043458a89712df9047607380eb025e0e041538a3b0702003c07380eb2dee0adc0978a7915a2003c1ca98ff023a05642b78381054e039c075812f0e86574c25d888715363a6c1c982a52822529c9fb908921322ad40a280cf05e21f74c2b80651f4d0ade07380eb025e2b52151c381054e003c07380eb2dee01cc09782a30c92511457a8a93294a1c5c1c5820f0cee0adc0868499162a2534b7e42b78ada1e1c4ed87a4841f56ac075411d801e0e54c7f838101d6039c9d797dd0c9601fcbb283d123ba08b40e181c503ae0b6400b838680e70c2c03980e701d607d40978b8506e21b54039c07301d6039c097830b14f101ce075800f09320474185810d0a6266340ef8381009e07d41be807315ad04760fa80e701d604bc08e8ac706e21b5408ec0e701d604bc107839505462b4444b888701ce03ac0978381001e5bdc027811d065e2b5451d8159058d0a8e00783812dee013c24c8a39009e187a107c0e701d604bc53c80e701d604bc1c0800f2dee013c151800f09320e04b7b8529009e254418f8af683eb039c007819f164907ce805909503d207cc0fa8fc71a96629c88940eb81d6003ca73820f01d629cc073800f0b210a9eab880e6841f03ac086800f30e6539c53b80eb001e539c107858d08f6225a107c0eb001e) (q (ReplayFast.packedGroup 6 0x5415988f5120e0134646812f14f1005600a80d58026241a061c25d1f61005600a85cb001e006c11b85bf01aa1a9c06140d5a4da005425b85cb001e006c11b83d5097e16fc06195c50d51030e007800d0036030c19140158b96003c00d8237001a030c191800f24da00342e385bf039e005419c864901aa650ca254015802a171c0f0800d01023e6c6cd85a511ed0c8e00782c1001a16fc0e78ca680f701ec291427d9b7a09f416042ab8556677c81a824b21910c7e472800f05820abc15888f084db09b49d542e5886a478423242d1b1823c9a160c2d129e20b940098a55063e61cc160841533850b06160801314aa04345a5431f8daa2992160c01305820b9616882e514ca1b54172831f2752004c53284150e722d847be431f85a22d32172c2d10f3e2c2452f42d1802629540268a528593178c3ed42c1a7824ea420a42bfb06e06068c18180829f053c0b342abb3be08f412b9072854f004c5cc42a580c22632151c1b92915083613494da83db332417c8c7083a71d640e8c325068e0c8a0dec1bd216a42f436e90be837b06f437386e1218906f60e990b682cf452c37286eb22b1053e37186ed22a10526027810a81d73084b3a40e79d325f02058c0b104ba096c6ca40b19b1a098479140a7847a35d42638dbe811b09541248ea9098e40aa03dc93b047a3cfa026d33700020ccc0534001809a0e540008383001e57ecaee918916a25672026c00f016228fc053808d066a0ca40008793025e0e0c1ca83ab00f610542c2804d0f8101ee7938f6909960b9403d8f5906125fca058c0a7066a023400083830b3602c48278e430236039c09e814f317e0c240f640e78b0a53d44c740d381a6093c12e8f4881a73c5c12b8f2281630de419480eb05763c745268251112e034c444830328d1029ea738000809b1c5c1688a63111622140de4001811a000402687b3072a029c0588ad514762b440ac88970726221c15290aa8163665c2988166814f003c1ca808d009a29943d98ad5159a28ec15887fa800301340078a650b36029c0588a4f029266040e395dd25ce00fc0738dbd0dfa000446a8b0704aa05be13090c8829301340588a4f014e003c53296ef0782390c827811d812a561a075c379037e3c72058c0a7009a003c5328395078603acafd95dd25ce47b437e877b0546293c05893ac81d70e541e183c9014e0134046800f14ca0474527810d01d635340a4811b048a0a8c33488f90e050476053804d011a293c70783950792003c5328d4d02362c6cac3824481630cbc56840a7809a003c532859b014e293c058998125ce0e8c073c3c1041902c62cd804d011a003c53296ef0782413c08d83a2814f0134046800f14ca0e5405383c3149e0434073998125ce47b479b81d10b0602c455440e7872a0f0c1e498ff001e03ac6a6816f0236141c28483ef0489029e007922d0e9e0e54c7f804d011a04342988a17021a293c58a8531001e299407581bf0d565f34638892f07ce483a046c395009a003c2cd804f0346023497b8a64811b013c2cd81a301ce043425e8395001e029c1c18793253a16143e180c918aa5354aee85e10119029e027859b034654e4027859b03460e5408e804d014e38bc52782bf13ad06f629494c50379039e0738395009e166c8cd42259b22364c1278d8c81cf0134007838314ca029c1998e2f01ce293a053c04f014d039e15f82c1143501ce1558fa71f1a0a547c0404d821a01cc99b804d009e039a106ce2f1a0208347bb41af86ea0322026c04f0099053604c94c90ce21592026c04d029a0ccc1ca933700e61e7c007859b054e068c0d794d5044a0b2423782150e090bfe9d384690e0a18fca634225a74e15b433b971b2a165d8c01c822511320bfc27188890a3e1682112c58308ce047c219967e835f166c15381a3072a053419998ff009a4cdc039879f001e5d44a6a822513c24f9c08b870505ce1c045ad863f248246cc18f92cd035e0d8428498570e6e440a1b0c4e309be1cdc2a882d706d90c7e05e8875240a0b541b642258b36068c2b68677044a0bfc444889715a628e42798aa685ff0dfc18f4225844a67a41228355069e0c740eb82fe844b5d44c7f811b022e02f4116822505ce481430482fe864312f42c180bd245d0c7e94090ff30862aaa17fd8ff097a160c349868722fa46cc17f4317941e37fa163c2cb04890a9e1ca811d029b0e5499b8073029a003c2cd837f058e068c1e082a700010b1e1bf82bb097a15b400782c712b6071cafd851f007e56fc5fb858311124a0487f8aab30860c2e12c8d96858f0dfc15d800f078e3154793823b04a609447a18f79058e365c1aa83570d76487c7fb414d872a4cdc2b6800f06fe05349d3895b3302071caee92e70a3e5ce401f8bf708d2222494090ff1556610c52289ed069e074412c82f1849a40d20a6c395029a0f0a163ca510f0e21e452642b786c253249e9414d814e0e5499b8073001e053416380eb056d0b1e3cf8899058e09149669102829b029c0268395266e01cc3cf800f029203ac3808a510d62186c5264149897a053428185070a125ce445483ef06a605220a6c6870d26160cc7f8991029a02dc05e846123be45d495e98570642524473b94bc829b1a1c349858331fe09141a782a3063a1c0c706860923fa047c32a832123fe49140a6813885970d3c1ad42c7869e) (ReplayFast.packedGroup 6 0x26641a081d32c5235340d296a51e4107d620a81f483db07b42b28cc705f231ba20ac0010bc65e941e281a487df4124143911c878b0dbc0a443239f62425c17c90cc83eb00041c48271078a07d4191984683eb3d840fa8f268647178cb99877106460f5e000838904e231547b08f2708260b7c1a88f58878b000c1388239003a10fc6ec860903a60c74237850f0a2a0d441a988a5027a13142c195a11ede3c9c0338062846f3aac11b83c485cb178c1eb420583ce077c10242c7858e37cc1768dde858f0b7c17c8de68003000c00787f904f20b0400e8001273e17c4ad393ed308e14c433186650cd2160c2e1824508c25614c478c4f08c2620c172400184f20fbc00082c706b6440c1a88353069e4f5c642921e858f0fbc00782c705810fce7d88fe10dda3f7a117cc711866094464b400184f20fbc00782c1045e091423084632f9a178c1f9803d27ae04f496192bd0cba04e428185070c9e60d41a6926b0792579c0cc811b045a353400043f3801e0b041178245258a0294487823b1fd23f6c2638ea087df003c3fc827905824e9c7c1950b2d360f4c05283e9921e0f8411f83e79c3a265c70543e1a0ea3ae4263906287ab320c64a823f18610f4e2c199fd2b4e13921e8c03d027204ac1ad43cf98020b0211bc2fb05de08da1e2d03711d10ec6923813c875b000ccc696fc816302c42774227875a40cc11384c72c710eb6120824d1bb50eae1d583ad05c2286475443ad9d5a36e21d5d3bd048209341708dc886eb3af412c8d7a84f3003c13c85e305820e0c1ba430b801e0b041858f4e87374eb41b882e1070d0e061c0839b21a60bbc88c439b87020bec17090f486e341fc6f2823f207909e613c99b31ef109e613c99b306de003c1e083712192446c1cd8f112a3645b48b185bd05c643dc8b5932b07470134085439b801e0b0417d82e122c643dcbec834f107238621b8c383001e178c23e837105810e4600782c1049a09641c89034871f0b846f24387a77a3ad21c0cf0f1daa0b8c76f437b9bae41fc1288de484f366cc2f1800f05820e0c13c837588fa0dc6026837084f3003c1608fe513c2432411d9073069e279c13c95de86e329d433e867b16ed0d8600782c113c24b34643834f064b3e8c17b87188003598c0008adc864713642c4431f801e329c16042e79f1e5a647d142938782369a13cc2eb307e3b3a0fccdd71d420b840fc425f878224fa0aad773089a3ecc0aa8df305da367a11bd5f120ed089eb638dbe837f00dc4604171800664d400ec013003a24120a1c699058105067938f5905da3df2078c1a505a1035649e88f2818f06e40da974f2a420b02039c2791bfa0b0200ec0c7070601cc063801d077606d40db80d51fd6253a06ac395003901ce00e8395036a031c00e83bb036e089c00782c10b9a17040a086490d4e035200ec00f058206d40db801d01e201cc149814192de17442e08737028225aa039c00f058206e40da81b7129e06fc03940f181e2031a0a0c1b9036a1c74866907504763fa2078c5e3009a246a00ec00f058217442e681b9036a007400585c103761a9c7c780d531fe0cd439b8f9d05de04e438c40d5837206d44b78a750cf620fa063c00f058206e40da8e42815316e4ada401fa12e4124120911a8037013453a400381aa000c02689028007000c06a80f1002b003c160800d86f2042a001c0d5001e000c00a83d1001a007c00d92070b0626f200dc00307a20f54cf3800f001a172c2df86ad039e0aca001c013064a006c4c0800f058205042f1800d0b9616fc0019395033e0b9c7cd857f27ca4fec3568d8e80070c9400d8981001e05042f1800307aa172c1e985bf028602a47ca86ad018e09f20a1c01b064a260400781410b9616fc353936312be050a00dc01b002a1c8c38d8926815364aca9b83233315006e0a085e30b9e00542df83250e6a0f441ea80a902e2006c2bf9363073e44d483a869b058208f4866401b8282178c2e780150b7e0c9439a85cb003625dc00782c1046e1ab489a90750496458a0b8c0a902e2097c00185cb07a6171c36793c282e305c4054825f8b9e00542df83250e6a172c4bb86a506c105c60a085cf002a16fc19287350b8e14ec1b89363271e54f4327897504be0c7c27e897c815316fc192843f0b9605c435281410b9e005439a837512fa02a433c96a911ca431a1bac5bf064a172c35285cf002a1cd41b0c00f12ae458a054c01512fe25e44ba80a912f90cbea0192731e5505c60b8843f0b9e00542df83250e6a0f442e5914922ae11148b186ad001e63d20b8c00302823e6c173843f07a216fc8d8845517921be4937414182e2050412f801329de25e212fc015002625fa0b8c14112f5050e2e780150b7e0c9439a89a122c5050600782c1064a04344d9837f002a26b40a180a50b9e16fc39a800d003e05040e79347026e21dc74f8171119a097c3d34325802a0c94009832f135a04344bf432f80260c94197836106ea25ec49c8983112e05644438e9b2f5e033c1734375865e0d8463f812f1ce90c962c08325065f0dd4007801b0b960e0c3c9832e86eb013cce5897a86e3000c2e783d30b7e4f0c1f9919486c303c40098c8e865f08dc1cb9200864b31fc9ca80d48647045c17342b3801e2784160401581aa00542e585c71f3649b43674015802a0acc4b280d4856738cc499891f0026))) (q (ReplayFast.packedGroup 6 0x4b32322c239244518f611c923c8c3f08e4920461b8472473a30cc23923b5185634782c08c0b1a3416045f7847245ba138c271058109ce13982c08387070c16041cf8472073a13ac275058109be13782c0870b0e14160426584ca0b02134c2690581030606082c084d709ac160426784ce0b02131c263058108d611a82c0839308e40e441cb8472072a0e3c239038d17b634482c08ba71a6c16045cf84721aaa2e5c2390d59032e11c80ca84ff09fc160427b84f60b022e3c69f058107160e282c08b871a54160427784ee0b022e0c2390d4d0e2611c8388817702ec16045bf9eaa0b022cec6a305811646006858db22a0b022c5c5e30e5e589c7e891c6817f02fc1604575a82a4f5caea858322e1138e595800f058229d4995800c8527003c16084e30525090e6418243047a08ec63042439916090c62d456d8b021f122b4c2571c25152600782c10706028c2a3c3f9209d131e2638255047a334a263ccd50492345a1b0c4c706c242f2263c23d04ae41aa149c0a5014f0a4c053825504ae381c70b84c71b0d0fe600783831e7902366e2808d2d86101c11f8eaf098e412a053c95504c2376a046c08d014e376a1b0c24b205d03260078279025e0322149d6c3080e09647769123098e44ba069c0d31eca3c741298f44823b0d8400782c1023a0a4a1b0c00f058204741fc8c6905ee0d822a2d4292c0d0fe600782c1023a0fe229dc66f084d0d861b08fc8823b09e4159800f02390fe665392cd0e310c86209832116461ecc5c24321801e0fe4160400380060c82151c00305450b6600182d880cb000c03240b9800602e229cc0030f150656001819480b3000c02c45378006572a293c00315e1148e00192d28a43000c6bf4019800600620c6c003031904d600181348a2b000c6ec450f800621d2264c003099113fe00192d689fb000c9e344f380062c72277c00324f9139e00191fc89bf000cb7e44d580064d5a267c0031195133600194cc81bb000c06e44cb800621fa25fc003265112ee00197e08973000cae644b780064bb2258c003301902d600180b48933000c3d644838006481223dc003298111ce00186c888af000c3c8445180064972226c00324c111060019306887b000c9674431800646ca216c0032369109e00185d28043000c0104415a66a29e2209c00f05820de4c9c80a5033e178c09e81371d0d0fe61bf810a87e753d469143ef847a34121e7c00f29b50d2e85e909f04c23752196c0030ad10cae00783ce860b003c82782c0858b29041958a688417004c57d4205971a2e445d1849b175d00ce10280330a620c12019c20b006600041c4827105890c16001820b0be2081400e8729060a198c22885d2860b00cc000838904e2284c1824323897a229426a9740860b5c840008033071209c42f1836f02920694b154287850e215418242879d063a1416f8e7a841700cc000838904e2440a102c03300020e241389103190e07b62f89864806700cc09e41db8bc60dbc009842d1675074e2cb87970696104a09cc1e70a4100ce00180330a62074c000838904e209ac00e877b1122082c3c085130e9e4b5c8b58663050e0fe2019c1d300020e2413880332e3e5ccc1ad916b265604e49c5962c827304e4b94911f0da21c744d8413986b60b5409c8b29006e08b448e8a33167d044611681e08067000c00081d3071209c4135801d0b0600cc6ec95a706b60c8c1a3916b05aa04440eb81db0c1e4b0c09c9607008a353459883ef229e24746b28a98822311bcad0403380020e24347827104ea17143cd8111084e00041c4827504e2178c347879b022217142c181d304d619dc36680330e2e1c3c26d82cf08ce15841b6838b07de07b48a783f305be43e20f6cb2b0da226c42b6832d2e4e2eea019c5c500020e2434782710d42160c21f81d3047200744ae835b06a204ac10281ed08ae105409c9115221200cc01b946283db000c3cd85c525da07b46544287859e0d2c14341118b0610cc088835102c20d6c90684668763069c2188f6083a7000c0e986030cc60ec400e85e91f82174a1d8c00303a6180c00e85e90cc6174c8d9962d0ea20ec43eb89af06960d1c0888739254d0ec600181d30c0600742f486630ba61d441d8800303a6180c00e85e90cc6174c1ebc7290279074e1eb8e7731020dbc0a48001071209c40e9971f07ae178c21e870f087e171411c8441089a45fc91c8409006610c403f81a5286911361b78b150c9a042c00981b12912254c582942708bd1106000971f087e17141b79237162a10b4085443d8b8a079c91b8b1502790b3e7d882cf212d0a1e143910505064122143c1f505be43e414390408863069c15443d783a65c7c2e28001071209c41ad87110762659c32740339f9200cc88441f59f3e0a1c7f341d380020e2413881d322d607d41eb835a885b004c0d8948915b10f5e0018001071200746ec860504d62664c408e6506de05241d441f58006074c8b585e900020e24138826b003a5cec8d981f506da15440af835b2b4e611c3b880010bc606941eb4415a57a14c446e41f583a645ac000838904e20d2c0fa43f9a73e0fe4c2341f586b6569cc23877109b210520e9c001071209c40fa834b068e0e841ad95a7308e1dc426c81d3082b104c1a0cca918e20b7c65141d380060e24138835b308e136cad38239003a178c21f8dd90c12) (q (ReplayFast.packedGroup 6 0x3ec476783032199117622e96851d110116022803304d60dbc00785c7268605222e3c5e3034a3d0c7a781a505020a0c798830f1339074e7a182831e9d05fe3d98ca080ff3ec486682ed21090116019801d001e04f419f833b0a6201fc3db859d0b8e1814b1384ff008a50c43bc407f806604f4007833f0a62074ca14801d00fe154409484832d2200dc0bf41d3827a540c8b595a10b065c7a03fc00f00660cfc2f1836f00fe074c3d0460d8c1a4c0c17690410532401a3d0c27102fe0502306d0f905da45920bfc00f00660cec0f3813d067e14c425e84c5285209c41b7876d09b61dcc11481e52e76183c21f98810f4256640a4951e80ff04f40078033067e14c425e833b27fa50a4138801d0bc600dc11180211122049c03f81ab285631540a0817f0be2136428a91e280ff00cc007833f0bc60dbc03f81d3834a63540a4407f84e20504019800f067601fc9fe9429003a00dc0108127042e088c09e833f0a6212f42f185f10eda136c26c860d03a663549e485270036038c8f2914f040b08148aa41d3801e00cc19f876d0676079c29884c504e20ea47938f6f03a610fc031460d84d600741b684313376183442947b398de0bb46634033870a00ca3d0cc7100c632c23b2cca318e20bb466446d185be4432359c70f311d1aa62f181a485870b0c767466b803a11043ea89932901186e218836c8b230c3c19d444da0be593c83643278eae0c9a06ac0d51f76113487d450fa27e3f641818efa89c7235c7934453868e17c4b16918d2e5a006a226c3031db1100e36c8013080506c61b7948903610816009820488071d9424f8b96865b138c3b28b9a864309d408f4291a0820bb483a4227988a31241288c168437408c7c582ed200d06f679a846c83271d2c00e84530e5213bc4c3844d0776264a07bd5411ade03dc6e941678d524172050c8710e69014e029804f0b66059c0c980e308664e24ab98b4f0806086c36780a10cc619ac41d858323a611a415580be8327059c02986d282cf059ccf080530036004c0278bb5037a16cc0c9837d226506f635886b30f422e8a0c9d9e102ce1ecc0278590831f32b40bacc3104aa32520b3d93f02ea064c190415d844e255203dc1bd029e1ba40b3405380f6014c2e980bf023e037c029883c824313fc42140df84421c1206dc013016f013c542405380f606d406d819902b604840918053016d036ecf0807b009e4ccc26e40b780f6037c0da80db031e186c3fd8aae814302dc0ae80a080a7014c28740db824202dc06d40df807e00e408f40db82b635da03dc0db00f6174c3d682910b0e037c0cc838908c636b206fc07b0ba60a4423185f5107e049203dc2910b061b4406f8587065a01ec08b846904fa186c8e986892f1501ee06f82910b0e1b4419687010d1201ea3d9c013009e2eca196c1b507123cd40cc956506591b4614885830da2474c9f3883c85230a443d9883da3d21b423d9c2910f6600243fd81cb0bde1c123fdc5f50396174a3d9c29101b6037c0da80210a1e011c368866d8cea11a2148c0db01be06d441e82910042011c1964291836a20f433686ff0c6617bc3fd8435084e15842af822101b6037c00481cf0f66062c148466d907a2d6c41e866d05fe071407181b50dae1c1427798a703161eca148c2d904c60a423fdc7fb10ab3cd4232466d81b6037c336866b107520f62e985f5107a20fe01c81ce907b037c41e80db0ba61a1c4e1869710aa20ec22d883e90ab036c2e9868713861a5c231883f824a06641c48dac90771664aad81b50042143c41d483d8ba617d40e7855f0a9e00fc41dc04708cd20d62ed840b0bfe604a419c5db081e2c62417cde91b160bbc70e48299d9e421417790cc904b1fe4585480dafc6172a405d5ab067520268bb87252f2915d655d87c900370eb400d8014875b004c5434239847215d20abc23902ad0b061d682c0829b08e40a64801ac860b0215bc239056d01e603c82c085470a8c16042ff84720bfa0b4c23902d10ab611c82ac8ffb60a416042d985b20b02032c065058102e605c82c08f9b1f3416047fbacb20b02166c2cd0581003e00782c08ff308e44354459847211623f7cb350581128e11c84a28fc308e45a847df847258320d7c239035d01be11c806e8bc308e42f0447d847211f23edc2390ff11f6611c916c8f9708e4afa47c584725052118c23904611ecea1a82c085730ae4160437786ee0b0209ac1350581145628a82c08f5b08e441247ab95b60b02215c42b05811ea69ac82c08f4b558c1604797847260223c8c23927c907c611c81f08f1708e43f7478984723a3a3bec23920491dbe11c8f848ec708e47ca47598472601a3a6c23918211d1e11c99dc8e8b08e4c25473f84725f6239dc23929d91cd611c97768e3f08e4b4b4719aff20b02389c2392ce51bde11c98348de708e49f644df89be0b02378c2392fed1b9e11c92e68dc308e4c3646d19da60b02268c23909a11b2611c921c8d8f08e444c46b9847248ca35ac2392bf51ab611c94c68d57633c16046a9847258d2353c23929910fae11c83ea8d4b08e4a8c46a393720b02350d77f05811a7e11c971a8d3708e4bb14699847254c205ac0b505811a5611c96ce8d1f08e4b09468d847259da344c23927f51a0e11c91c88cfb08e4af0467b847251fa33ac2392bb919c611c95868cb308e4a8d46578472) (ReplayFast.packedGroup 6 0xd92090c32900aa00b40cb81330066174c0a1827104ea19dc1b7800f0e2e1e0c0c48307035a0cf44188219119a10946d58fe11a1a3f6c3d38fdf0822111c5e2406180b600b4135827103e9017e4e789f907b227ea02dc02d04e23ec202ac02d04d609c47c58f9f05023ec2016c27100aa185c016805f0452003c09483450eba016c01986d904ea086c4f296cc80bf00b4094805b00aa065c01986d904ea007400781df00be018419f831503ae04b2030c1e70bba1d7419b81e50bfa081c313889d103258dc0e0405f8b8617b400e800f00c2017c9c381d903aa137c19f94730aaa04820efc197285200cc0078129068a16443ae802d00aa1b641358c2d03c217f4103829c805b00b40948197006e302c0ef81e900b609ac140829083d3016c138821a805b00b40efc05b04e201fa016c02d00b609d4b6641c199c20bb466b41ad842e0cf2016c055040203d42ee80330db200b4302412984e20d6c02dc05b032e015409480330286177413a85d30f0607a440f883703de1ce426281ad1f7242ca0d6d0b3081642ea094c0330252016c0cb85d30f06015436c82750bba382c8a0802d020e1812094c1fd00b600cc02a85dd035a050c13583cd0382207c41b81290bfe47ecb29875d081e5244ad387071136198469490412cd60b7c10b90488253016c0e0881d109a07f401981970ba61e0c9cf80550c2e17b40a186d904e209d4101875d29221ce40ef84c502523ee41ee840b03fd080e02d81c1103e20dc0fe8033032e174c3c1939f00aa177430b85ed0db209c413a86270c5617f4207840b03be04a40ffc299042e35720efc5970b2a1b5c662412983c2077c09482a5062507f6019827103fa016c0cb85d30f061b6413a8299059d07f601981fd0286170ca40800f067e09ac25641fd832e015413a826b0066174c3c1805b03fa17740f741fd8bba227440c81c12c6e07a46d882811b7d07be3ae80330db2007431385fd07ae137a0f4c1c12c6e374202dc033032e4e7c02a826b04e208040f78fff03ce050c007805b03120cf429285550aae0c3c1b6405b83ce185c607963d06260b0202ac1970066050c1358271001e07a4101805b03ce01549cf81ff181e0c4c16084f11a9207f469b42c18286007401b966b0b8a5244b1d82c083ff07740c4833c80ab079c190840105da434464d8c9920fa0cf40ff80551a8110060f38cb9218258fc65d81ff067a357c02ac03700aa58ec1a2405b83d2080c02d840105da457a200c1e9040643c2190c2df05f243ba02dc1e90406065c01985d30db209d43c1805b08020b7c19044018db2423c8838def0e2a442a190d0e71bc6438438a907c8627007402f8055045a04a430894cb0e16137a094c011000a134c09f405ba73e07a410181970066050c135801d001e016c0ee812900c2017c0ec84df0e1614740c4c77509a61ce2094c00f04d607a40ee939f0252141c28d83152b3104a60f480330b86050c094818903ca5244307940c8313007418784ee8253003c13581e9040607749cf803302860c4c094966d061e0794a4886130eea14740c48f76862700cc2e1826b003a10c4307915d3146430a094c26b26e2003c13581e903ba065c019939f02860db409485c703ca524430987752d0d07762cc85970aaa155cb36836c80b74e7c0198143001e100402d81e103ba1714a48861306260c84c2344018a0e144c19e405b80be018401985c30286016cc238737064332f4421405b80aa016c01985d30f0617140ef830f0066174c13582750642392c21290b51baa42bc5018d36840700cc0a182710c12080c64b82cf00fe1dcc10c84f530fe39dc39c840103c1080e019801d0c12137c007844d03ce077cb35895d32f6080a226c033003a182426f84c104e2003c226835b0eca086419e8777068911360078033032e174c36c82750f060a643b9821906890a663d086d121d107a60cb80330ba61b641358275092e113437c829903d218343c185e70f431e8416f8de90e2a43923d0d1090e2a37d22f3c0330286003c2e1826b0ee6520419f84ad8b8e057c1d0836c83d30a64138800f03d207f410d81e732f6403214cc0330df209ac81a8fff0532432a226d0c3092e065c01985d30db209ac1388275003a003c2268c7718f2400c6d98fef05da0b7c0168107011e406c80487832026179c22387150166079c2d287f510960d1419d83db026a1dd48e884092c0d113624b81970066170c2e986d904d607a42568715050240ec176844c8e2b041c01685e70c0b004c45544ad84ea385224bc497203200cc37c826b22aa0a648344497a16a4074135828120c90f4e55089cf095a125c5ef4197832e0f4cc6a83c4832f0f4c0cb80330b86050c1358271001e52040af836d07420cfc64343d384e20b44191c5e3001e0692102c10101f6335207bc0ff01ed01ae6b7810900d5065e13880d4825b170c26f84310e2900ce01983d304d60dbc4fb8148808b1edc06a4033868e178c00787b303560f4c2cc8033008a1edc2f8812d03da0d448ec819706a663543b9811901c60c8c00d8425229e1b4c1024045808a09ac13886050a1e0a0c7cf87a11d711ece1e98045006609c422984e28f430c0c83a4453825a0d441a3819087a7011401982710bc6003c0d28c5505a23a2c79383031efa1edc2f881ed0e1e0d448ec83530ee60c8c1e984528c0b))))) (q (q (q (ReplayFast.packedGroup 6 0x15342688157087e1b643ae81e7000e1cfc38186830472091c126841d1d6208fc6c0424d99e208fc66642479d6608fc6c242399d8e33cc20e8ec2819b0334aa08d5c843707442a685f90cb23cd4359808b01e60ca439f821a840743ac6a190e320fe43cc3ce8e60825b0ca410a86830dfa04b453a41d1811603cc194873f0cb21edc0e8820304371a9c1cd4203870606a439787b701161cfc32c834f0fce0e1a0e8c1a90f721ec43db808b01e60ca439f86b50cb2080c30c835103a21d3c9e982150f01080e194839b04060d542b28c9f05c230f2101cc9d05c230ea0d4c08b01e60ca439f86a50cb206a4b918739152a5cdc1c4821b0d8e24d49358203072a5ce2101c5e3040629da10dc329000e08664e1839a840729ec20a8a7283af0e3c6c341a9811603cc194873f0cb21edc0d4839b04060e0c46e41a98f721ec43db808b01e60ca435286b50bc619642fc81b50e1e18641a88347143e12f4389979b0a06142423793d3071a0854213852108721c142539152811703cc39f86b50cb217e40da867703520eac045870f0c3208540eb842704320e2411c87b9143e12f410d8712847308642fc867701e6196439f81a907561c3c0da808b0d6a18640eb8427042a0c6419483890f721e04280821b8a06250437e807b075908660d485f90cee03cc32c873f0756186479a86b50bc60e0c026972330ca67f41f1847c84071a94003834f06520d24b9c89c30e2655b2045c67701e60ca439f86590bf20eac3878619068e11bc0e8808b0e26287a0e8c6590bf21a941a380f30652186423786b5007208ac79a876b0c9207440a8820330ca67f413c838884070e0c38986a903a507fe0278bb083530d3c079873f0cb207fc12c81a883ff0ca433e41a99bd20b846c540f384060e24079873f0d6a07fc0d482110f621ee410c90c90e7e03cc35a81ff035208443d887b90432377412690350e7e1ad40ff80f3035208443d887b90432325c64a86a70ac9086610c834f04320d2410d913b0512408210dc21b0142096460e82891855086e12c8c1e8433081c12c8838840f371c1208e18840706a41e0873f01e608066cb8f7904b23d3a0d4c73f01e6201a0b1c3751dbd001632c8f3503ea1a9401c80050d6a081c10140f38f6e07fc100820709a2055c386939f1e6a06a499685f90cb21acc3528039000e001439f87ad06da178c1de80f307420cfc0b141a9a73e07fc3db8201040e13443868157265a17242e285f90cb23cd435981f50d4a00e400380050e7e1ad42f1864904321c0c36b98d501e706a4079811e819b550406642198c920f04381868302c5081e32c8f3503ea1edc35a85e30a9e0e241de82070d8e24342c4836d07c61862103c6591e6a07d42a787b70d4a001c35a8583335e1ce41b686490d061c0a100c6591e6a07d43528039000a1ad4101820083eb1edc0fa85cf0fb667f4c2342038f6e080c2c187390712192419c96a10e06091c1e442038f6e1b1c36481570ff25a84c2383e303c908063db81ff0cb20e2435284d10e1a17e479a86b3000e1eb4100836c83ff3cd439f85510ac207fc3db84d108ce055a100c3bb02c507fe0ff83550e7e4eb41e0997483ff1cfc0af85e3034a0d54cba41fd8c0614ea0fac7b72e6e1bca0f7c21d330507a611c995683c30d5405041df8dc2047a0eec7bd15c616143c54121858e04820bec00f03ba4cac0be41ddafca2a220bec00f14d10186b47910480ab004c2f1800f150a003c515817d0aea0184191802506de3ddc7bc94890db62a0c7bd87290e5e01542f18a850e2e00741b7856f0aea28ac545948915061cc42398a81093e03642d19015110e13b4a4b892283b328ac02ac055151907561a782d082fb0184012870480c30c8c0be85e3001e0d3c1a380608043009400e813d27fa50a41a7812b09b20ddc01041c185523d820bec1c10c9218dc3b886430646009400e817d027a1ca426c849908620a8c1bb988303aa006c7a78c551ef246ac71441d58b2e46aca2e417d8ee60c8c1438263042a07540be8f6083ab3a0473e82811cfd074e00996151d150706321838530c5065e00d818983121b9437591608313454c36f9154825b04b40c4909120fe0b8476441898312065c1708ecb0db63b1a0cbd08f0db6424a0c4d0810db641f2096c12d0dbe1ba478490ed05c24442096d10f025a0b8478386e31e1904b687586e321e504a64228e4d05063972019c40f0df5009600785e300660694012826b00c3074c4ce4033804a00cc2e1801d06de13bc0a4405b8bc606aa02acc8d151500961a38024805b0cec324833e804b00cc2e185ed003a01540308441004a1be4304843d0fa9009603082710066050c01285c30bda00b402d41219b3a0b8c6d4405b8cd60d6a016c06104e209ac019802d00aa016c0128121032e170c00e84c9273e0c4c99593b880c300cc02a80610c1e1be413a82710db200b402d85ed0dae11c40cb85d3004a0d6c3c18fe11b563f7c7ed8107081600bc2ed81288243165c2ca8c6d18b1009602a826b001e04840ee80248243016c02a802d006609ac138801d0982320c26f860f18d5009602a819704ea09c401985ed0ba6170c016805b0242009413581f4804b007437c860f09921b5c6d5952b1fd23f8408385d9004a085cb35402588e23f8436c8d0d004a10440948fdb2a2a56bc9cb4129888e) (q (ReplayFast.packedGroup 6 0xfc020845b256238dc25b885101ee080c080829999ba341a035c06b098d0a4e00384a3283600e43d69520829b03d44ca834301123d0413840c18bc6174c060814c8407080c675429181ea03e425185b484eb10dc353823884e3393c69680ff21190396072826ba316082429687cc8183030410c424d85aa0cfa072c5e301ea0604072867b0306062c9d4857f0b524e3ca35855f23de0adc1b440e58302060c07280f5202d08e613e873b00e503969d4818101ca03d42bf82390016093402084b8849b10cc2bf85e3270a119c3d683e523a6548211cc4330afe19ec9c7946a84370674a9b418181ea15fc0c08433271e086c007918b275214148ca96e30471086e07a821a847319eca35418181da08e458980f501de0604104857f01da2fa49828e73093a2f4a0c0c0ed04722c4c9ba824d03021d0c568424d847203b451d418181da2ad41c986bd03021f42123c27d0d36548211cc20926ea4e3c11c8ad315662a642218a38847303d4123938f01de082411c91a9049a043c38d8e7304d6127454e8479145909ae55b8479146109365468a8114fa1e1c3a18480848f54dc00781a0847354dc07a94b2841308248c585070afe4d04a1687c684370684a9b4209802615fc9ca97d6829b05349ba80ed001e0d142f193a9027a49e20a6d1e9029a174c23489590e0905368f487cb0cd904b60968c5b18ce095c630412d825a093c12e8c90825b32ac1298c8a81af15fc353839f01ae02540964135812a15fc353839f025b01045ae40d78d4e15fc23587ad231614cc29680d681e7354c6b387a31ac50196066814d00ca4ea4009978101e64dd409e812d2c2a04d2102c37d173904d61fe8f05026a0c344ff4135861a2e742548b94825b03340a680f3278248942a6854b0a6a164c0dc87630912061c28e84cf026a18ec38240f3819a01949d4801301e50196007819d00c903ce09e87391376585478940cd819a15fc3e38433001e462c2828762819b004c02c81a127821abc47380cd138d03a62a69378819b033404c976d0e7226ec10440cd99ca555cc6540658d4e1d8c28285b080b301642f1800f0d4e1d8c282840526b6496c245866f32ae1c142e5805f8bea413a02cc5e300b2003c353995727521d8c282840507fa4d6c92d92e500ca122c34180072baa017c352829280b3239cbc085e300b2017c06680992dc60b346cd8246819b033411c8488819b141410d4065af02366c045405f81e604b202cc8e700265e042f1946d00b21a9c3478763080a0ff48ea874724b6122c02e8d9b13f627fc02f867f06fe448a02cc05928da239c00997810b360194c53946d11ce004c02e89df02b227fc8f491b1053e27e4a4689ce80cb0884032805d80d60172032c6d513fd01766ae80cd0409016647397810bc606e404c80e900ba501c12686330c92087c03280590a5a1ce49c381a11ebd016626080e900ba5b8c2f785e30b260164273871107524c640d085aa849b5b8cc524247909e08e62a687c6844b120c2584205840a33aa10dc1a10b6108660e1827e829b4d6c4b085010a0a0534244855f0d4e1a8a0a6c5810b26060c0a6934a8407093c67340f78bc603dc07f80fd219a3b141818fa881ef03dc7118e5b060638e207bc109151e093c71f406b81ee01aa0fac4330d2612c20ebc1d7044a095427b41d7844a3d1412d8f16825b178c6d082ad32ae01049b240f38cd217a42e5408b891a122c28294dc806742b42308dd2804700ac41a40058cb217e435286b50e7e3cd401c808b03520744c318023025a6144386800501e600cc67b8c0704360932079c75d03ce3b240fa81570db2192421f82388067196404581d1025a66bcc2885c901e60ca435280070e7e00cc3798218806700140e8812d30a21724cd781a90eba022c07983290d6a079c79a873f0cb21b643248033087e055c0eb839b1dfa3c1c081864519f6389a019c1a90d6a192436c80050eba022c0f38f350cb200cc77e841d1e0d00ce0d486b50c921b6400281d1025a614438680230bf2618c3ae81e71e6a1cfc32c8033083a30dc6c0823f04363ac2019c00503a204b4c28870d004617e4c31873f0cb2091c61c821a800b074409698510b9266bc04580f30d4a001c39f82e1000a1bcc4e18370800b196435a8f35011606a40e8812d335e614407982e104d60a443ae81e70e7e1b64324800502ae075c87590e3020600ca002c6b50d4a00e407983290352192436c86591e6a022c0e8812d335e6144170826b05221c342e480230eba079c003873f0bf210fc13a823f04e20d543418645040600149e9848e85231d740f3907f20f607d40ab86d90c9210fc20e907c84d7074409699af0d4a00e41358d2a825b07440d48f350cb267f41c4827903523cd432c968b0aa20014298808b01e60ca43528039000e1cfc35a86490456665c30c812d073509ae01185f903a2618c04586a500721cfccd798511a86303466b870d047e346410dc355000a1592011c1d103521d7407986b503ce1a9401c8023000e3cd439f86590bf2153435984d12d16086c0fa81570c9210fc13582e1052235746958d411a7e335c312823f1a8a1a0c68c429185c210fc36c829120fa107483d42918db210fc13a823f020609c4370811f026e273a13acde3083a3782138d03b083a40e2135c6b50d4a00e40d486591e6a086c0fa864903a2) (ReplayFast.packedGroup 6 0x4841638d9e80bf017c0074059870601641cb83c30156003c0c993670a8d064ec7c80ef8cd2003c2f885cb0f5e243402c8397019206640ce83c301de0fe406883330012568cc2d40ef921a03ba04fc669001e027c2e585f5019202ac0de8669001e027c2e585f10bea02ac07b409f80b2003c1c183970b321524b0084bd0b0a178202cc669037203240078193033e016404f8a0b0462173c34c874d08a213f42a4423183260164064819f001e027c5058669046209c4064819f0bc602ac00785cb0be217ccb5580a51c8e1c943ff42318a6a19a40dc800f0bea20ac2e592c909fe162c1fc93670f01027e0c982310b02003c2c980ab1862178202cc09f00b25792118c1930bc619a4055800f0b9617d42f885f32d5602941188861080d08c60c98669001e172c2f885f32d5657543d641cb98de31c42b241a39846093c60c41938192068c3348193001e3cbc09785ca832717d406480ab001e064c0dec3c1209d064e2f885f5001e03de165904e81db43540958f5081930324334800f01da172c2f885f501ee04961a7814081ef0324334800f01da172c2fa80ab03ad03b600780c90cd203b479785f10be603dc2c28233014903de06480ed001e19a479785f125a903b6064866901da0e0c003869101a203be055830481a3073c007408d801e5674046869e81930324055832a819302ac007869f00720494caf40bf815636b2046c06f001e56fc0238043011a0292055d50b29ea003c0558e4281630a6412783ef1a0d02aea8580250cae02c4055834f121a3a4a055c0b1004a195ca85910304f2009406481570162195ca8580f72e6e17c43328663251e250cc47855101560db41de82868157009406481570cae17c413c878901ee5cdc331928f1286623c2a8984703261c5ca8582d3017e02aa058c0d1121a02c2068c3c1004a195ca8584e281630eec13c80c9004a055c3c4865701ee5cdc2f886650cc60cd4947922112860db42a8988e8157198c332836f2e0602ac1dd836d07460b6a055c02506de02ac05899d6817f0ca41b786570f12440c64380b187464882055d04731163f1a040c6a7043606f202bc0570101029e2fa80430395027e00785e3209e003c2099956813b46343eb86830a1a344202cc09d0bc60f2c2098059013a1abc04f94490016178c1e380bf071602ac16480a68157027c97d40a7801e655c05283290eba029c50387ff14223822053c71b06fe205418b4059813a4bac005800f01ea655c04f809d0d5e1d742f180a700b209d2053c09d289203d435793670016003ccab80f501de02240558ccf01a235a204fc09d0d5e002c04f875d001e178c4b0972f014e01cc1e780b0814f055cb89409d8016003c2f1819f32ae0274053809f209d029e3ae819f0016003ccab809d04ee178c827800f0bc608c4391945726ce0fe437880a704ff19a42fa85ca846308c400742778016178c037827d0bea027c13a857d260a471a13ac06f001e1c8ca2b93670de2023204fc00f0d6a08c49b3409d84ea178c1e1819d033e002c0078277019a027c33487ad013a5bdc1af827f0b9620942f4870284ff16049e9935a84ef067c005800f32ae178c6d64275833e002c00799570bc6067413e80cd0e022d6c33796f70dad09c62c0800f0b26263ca2885e084d719a407641c9838e072400487688473003c101c2031c85086e3d6800730f508262f884610d6505be853816f1bb907d61c981f484070aaca858dac83fb390c3568dac83eb4adc44395d30a7e14f437a40338f8200cc3df41bb8e2e0ae20c0c00b32ad05b62b598e6829b4ccc5bc929082770aec7b0402b805620ca09ac1ef0e3d043e08b9988820306e40fe40ff8bc615b207ecca704f503de35c802481db270c00740e583761c3c21340d78f1a493c4b984cb28ba1d2c9a640c18afa15da05fd78f28ae0fc4018406f9b5a09da035c0d90d7a0afa019c78f09a900c66d0827e8047153c5aa400b8016004c011400b801608242bf937501da178c00799ef23164c1408789d913ae275428f89c90ae61c6c3c3874306fe4d841dc8623138a0e2ca6a89c08047002c2bf8023006208249ba80ed14562a345458a890f0e05642bd837f00664f341dc88d90e362014940816d0e4500ce5158209306100c601885d3001608242bf93751456271c5468a89017e1d0c9c28159051900c6005857f004716bc4e3400b801654da00cc0131515002e13580f501ae03040c085e326ea03949c7829102be0064349800b01ea01ac041801100464ea41fa40238bc654842bf84670e8e157c09d836b143e02343914019a6ea060410d80e5271e4ccc0a680f500de128c46193750302086c076820901ca4e3c2f182912666053406086870afe164c34980f500162d7400c863302be1f7c0fa8943094653d405181e7087e1b643a395d510a203dc0118d5d020233cc6998d3b1a6e00c441a402383ce10fc07e802301fe04d401990b5219a084420e875f04e1008e72c8e571caa008c729413581fe587485c40f7a38203dc07e8e5d01fe40b414b8ffa81fb03f4084823d1c9103de6ae80f7020308f40808ce881ef33ac68b82971a1d03062f1800b01ea15fc13a88550559002e07a857f0bc6001c060800b04ea08e409a846a8017178c07a937501da06049c780c105260394148815f0016001c2bf85930d261a1c3d6806b007a))) (q (ReplayFast.packedGroup 6 0x53c864407b87120ef413c8f35000a078400e87cb0d5a16e42dd85bd0bde13f41158233021a160c11b91870a0e5094366807a821b043417242378b0605a2119c01b17ea49ac2c1850702d108ae3568389000a17bc0f082310c3e08ac8b14231ae06347400d422b800a43341209074842b078410a82071bb908561c483c1000a0d3c70e8df505c637a2107c20f1bce0b846f9420f85f60bbc6ef41fb83f60e041088215041e407c1449138842b3bdc1448ea6841f0bbc802828921b907ee8638ec905de41fa0f2c21f0dcd027e11f8259013d07861c481c9878200020dec56503960c0c62041a38bc62bfc58194ef0aed027e83881a31d6a3cd483085e50de2027c9d682e3041e40f204fcf3520c207bc04f8d2483473cd483085e505f60bbc822903d03de349404f86e7039241ac18492131fe2211c30081fb32c9027e0f3821f042241ac7f89031081e180404f82b10c51067ea448bb0833b330c64b825318e10666b81875b0035064e3c9818f86920d3c0f04171815a15e445f950707b2113a0abc013101d0516cc68426825f46343eb866308810486250934680d70e4c03541138e0a2b9438040ef809e2cea06bd48106d902fe87b82ef1e2102e68208eb905de41d2057c0771401027e207889d114221243f6987d015e223a04ed26b0eae1d4400785e30f320e64b81809f0cde270c04e80171309027e2f183990f3249ac3ab875112cd008e93680231d2d017e02f87f304aa096c62d4023a752104cc6a80d70a6a16a42a7945d0d9602e42a695730a964f0405f918b267622ec3a585e30b2e4cac0f280ef0ee60cec9ea91c3022666bc7368023297e027a089c03100e6268c11440efa656035c29a85a90a9e517436580b90a964f0405f918b267622ec3a585e32b12619401180ef006202544b181170636466490740ef81ae14d42d4854f28ba1d2c3c0854b2316165ca2b94bf314e46c404fc11f090a14740a28535027a64ec1c580bf23164cec45d8013013e2c042bb88230b1e1fa477e409fa676529c408862d0026027c53e83b51515035e3cc80bf267602e4a2e89af01521cf2064c86908fd02e6b5c8f75003a178c05c821f0c6e190c29180c90cde198c03940c9803a3dd405c8643099a5ae410f8921017e14d42f18499254e462c1ac88bb00e502e605c8f75017e1d2c29a879928ba47c4936932b0b7616f40b840b98e9602fc7ba86410c6a007425d84cd0a4613cc326853512424e3c45d85e300e602e413e40bfa4da02fc026932b281a1afc29a801d01ae032400597810e96178c2cb93c10b524ea42a5813d01de008c08995ab0c922d24b1085cb29ea099c0908ae1023e06b4009812e82a73b9c77484471af904beb0a8ebf05163a92090c1191145044e99598d506760b14a338ed1162e59fcc5240ef8a6a4d3ca0686bf0d86007406b80e503da202cac440c9a4da004c29a801d01ae0df454540bfb1aa49b407a8cee81735dec4ac8f74809b02e402680150f32004c32889c680ef01dc026c9c5009a02e600989c68157004c4f840778f9216ca023c0bf008e01dc285850123d2527410e842880ef02fc8f480bf00ee3cd41378025299d01de03b8121015501de090811301de03243cf80bf097a515c2fd81b50982143439e922700ee08ac00989bb192632fc65b86eb0c962a1a03bc5590986152c03b80b908d5048608980c90f3e02fc25e94570bf606d42ac84c10a9614041fb81210ffa185428a873d08f60cc400989bb192632e465b86ed150d048605f84bd07ee063a089c0bf1e6a003a077c50b0a0208541098428819302fc25e945701923cd413785590a96009423540c9897a02fc2fd84c10192048439e80bf097a515c2ad87a4819302fc02380c9293a02fc0649487043a47a2064c11301de03242a58121097a02fca2b81b50ab2130c23593e30172054c8f44113825e521a064c0bf1e6a142c280812f017e12f4a2b850d0efe156c00785bf04ce055c06481130f2a658c6284157a3d202fa097c0bf097a515c0da85590982152c2808f3523d2003c097847b019218548c58801034e314a077d84101dd04be1328267299d044e0d09535034903be2ae855b024203bc25e80bf28ae15642a5846b0ab604842ae811282433cd405f411384ca0daa077c26706d503262ae855b0982130c1b4836b07420b6a05fc50b0a02108c2858501314e1082055ccc1195a095c64a409f814a004c541402b82060ac4015408d84aa372a02fc1a30fe5016602f800f00b202fc2f18113009a27ca02cc0590156003c12280c9017e0ef4055805900be0234007815701de569c2e787f9003a17d40e7869b1e6a10c4277809f2b7e0294487823f07c1027e004855106da0b6c02685b2811b067c00783830a9204bc03782470bea073c046803900520954124809f05e63aa2077c059001e03bc1c1820281df032402c80ab001e173c11c83c1048a034633a80052889027e12a8249204d017e02c80ab001e027c02f86630b960e0c6d6405f819202ac05f83c11bea017c007809f017e073c00480c9078200141c18157077a03bcb4d80590156034416d804d0019034611b88e905c2379a05fc0bf001d02361df80d106660234004922106c502fe02c80be81df220c29b85cd0b95027e2fa805f80b202ac122800e80b30324055800f0cd2027c07780590b9617d402f83c1069e) (q (ReplayFast.packedGroup 6 0xca7a800301d601ec01e836f069e048c092800500fe043478995c905c243ea092c03d00f60d3c6434123800600041a780d1190d03de00e812280f700f400180590cd2007407b800100f61a4c09e8123962a14c40a240f7800603ae3dd87b725a901ee00180eb0d3608bc03d40eb80061a6c01e873901ed00f601e813d000600f434d83c1044e01ee00180590b0612f41ab86690e6900f601e936700f601fe0018059000a38acc3d403d869e000c33a803c80f70d3c01ec3c105a1000e001803d000a097c01e8005000601ec00e8383069e0d241aa80eb02ba0f2409e814f097a2c5426c85310e6266340c64003869201ec03f8383012a000c1e48671029d000e002809506ae00741e081d50c7a1f1409e94290d4e30bc001407b807a06a44f0803d07065cdc106403d869e01ec01e80990d12048c092811707821f1474941258e02066201ec07b069e00f4091c25f02a900f603d834f02ee0254092803d0c7a1f14a14813d258605fc1e08123010f088c043417f80f60b2a092c383024a1c140a7412580f604920bbce930782117203dc07f0056003c03d81e502ee063c344817e831f0e0c00786fd046209e40868e2b07d505fe015807b0782003c0c7875902fd063e0bb802b00f60f040078f35069e0d249b384e50b0652fc18581fa82ff003c40d820080f700ac0078383069e0d241e4807b049e07843a286fd001e4ff43414177805605dc007407f805601fc06a800f069e05fc3bd874503c105fe015807f001e0ce43f040d5801e47b40368fec80ff00ac1a4834f15da003c1ab835501aa1d940bf89e1027a279c22c865c80570d240ec807f04c600ac0bbc5f702ed00ae03f82630436063c1a7802b1051065e2c38080831f01fc1ab834f032e063c571950b105d065e0cf807e831f01fc1a794bf105d01fe1a785e306b60844995895d031e009403f834504664a4499981ab01c60924369819684931c1438087a9020108ce2f181a50281063e1a7876501aa0d5c1c4813d097a16140c74211869e0cfc1ad41e78cde14e20ecd93b0255074e6f48dab05d6362a099cc8730ca440a095c3c501cf178c0d280e7027a074a07ec5e3034a03f4270823309c503f62f181a51e4e079c29884c504923dbcb138389004a01540318f790282112c90d8d9681cf14c426285e3034a0dbc0ec813301ce079c08580fd1e4e09247b79627071200940318fb91ef21294225951081fb178c0d289ab008604ac7ac80fd0d4a015207ecf7d05c63d3c7b0833704223cc414497be81cf076403395492ece1dec560889e80cf178c0d282710712009462a80e70a6212f407e8021042a0cf403340fd8bc6069407e814084e314c439785852c4e56848f4814083b3138400985e303b22a12132d5c5034100560cd93a906f2004c00a85e31081096e48589c2813b19a42e04015813a166c00a416f82c605ba128d11f06023b8a127d50b00da1c12124c4db09ae56840a04247a28a1ba48a14239a19237748599035005e023c76b844b0fe108de3dd91e084670e2402a422b84aa337a10cc25704c233520b5c2190dd605aa10cd1270dd24272107c13d25861512103cc15188e095462541eb84aa31220d1c0390d3d067e1c4826281cf004c521407786de16cc03b8809144500361b78013001a067c07381a2839f1b4c8aa40eb98360d3c075418983121c0400d41b183620d6c0e7802501f906c62f1800f039e17ac91c87391cee476439b820703d64dcc1d89373001e004c0d881f883d7131400781eb1ac2079c46e80251f92446c8848063088a44320f5c00f0812192c7a081eb041d081e10385eb23b25cdca48801b004a1b3c0c482ce841f3f247dc9108840f073c3cc8207001e178c1078e77285a08560d281c0841f073c3cc835b040f04ac1a396bf0fad073e88185eb004a321c8ec87b90d5502be00980ae838f0e9c0e341b18bc621f40e740e783620564073419f833e2ea20ffc9d10956082a0fcc5e3176205f43ca41e18702078412c82331f6d05760ae963083c3083c47441cf802628aa0cfc0130bc60dbc0ff819f1605071e0a8832681fb0d3c90d80fc8367178c1b78013104e2daa0bbd3fd138502ee05d8218827f010ca4e889f027d058ea97802b040e38640b182571c36380434483491ae20a3c701402b84b2095411f913120e600148b1802b00860d3c05f402b84b209548988f35228a00148b1823f20e6073c0e385ef069e456c87b82e3223607bc1088d63005640820b1d52f040e386436f865b04ae38040028f351c3a382c2ef83cd02ee079c0b181cf0bde0d3c70a8de90bfe06cc17187091bea22042db821d0e42211c1ee8ce282c7010c0b141778de2058e1a7882e829f053c1c4415d82ba07e20a7c14f00f607841e08c8705ce078403d814f07820acc1ab827927ae04f41a08583031d057612882531be20b7c1bd414f80f607841c483c1069e31a407e921b0649027e03d838907820b2c1c483c100f607847ce8c6905f23e8a03dc1e1000a3cd41c483c100f608540a780a502c6057404f8259069e0e020b1c1e1071201ec10a814f078200143a2877b045505760ae834f046605dc0b1423384660bec170908284673b341718eba845704341c89162829f01ec10a8f3503c20e2413c8b47077a0f040028583046e11b42728507086610d43ec87450fae16e4366801b0722) (ReplayFast.packedGroup 6 0x1a6c2fa867700b213bc71580a5005601da02dc05b00c502ae305975c80eb0164715936680c7007c0088d971a02018c03a81031e9d01d6057932b0155018e001995d001d00863c98ae2803f007c010801f001e1bdc90c995707820e0c017873f2a1606bc06a810d014500be01b9103190e118c1044021801e000c013950b010d007e00185e30356007c010826f2a16009a010c0031e86178c271962b05a2114c1a3899d03b203bc19f401f8bc606ac00893fd027a486c3e29167098a09bc21f86bb1e4e050403184db1edd00460088021005e007c059807524360702059c01f0022321c0598011212e000c824834705064412059c01f0022321c00180b31f3e3ec41a38c8881670bdc76780031d72007c0088c87068e0a0c77d401f805e0044001826f2a16007c017826f2a161cfc05198a700060bec07e80eb0166090483740eb805e542c137873f0042004476780eb0cf903f6017826f2a161cfc05182fb05c6008478890f701d70e241a981dc816700bc137950b0e7e028c17d82e30d5a16ec2dc80210006007412086e91d7241041c48353028e621c25f801a805f0084008802f0006371c6fa80b30072629c6ee82811b6a084cb8a877b163d02ce01780111bea36ac17b82df1b162d5c6f44021802200bc001801d001e00846198df5016636ac18f82f905be016470e97930f6e0d44ad481ed032a0002059c021001e00e40914021801e00d4010873f2a1604d405180b30e76655c9fe83eb07060432059c021001e542c001811b004d028e001907522c609048664021804200dc007402180220084047c3d12205008602c800f002200742f8939f0f6e0004343808f01460d041a6802103d21f142b18bff032a5752010c11b0791004601092670022003c033c3c1010d00de0018fa301d65a52008c021006e0044933806702360b42043c00300af3d0c02b8f2680cf0d1c0108037023604540ec8e351e9e0d1410b97ce806f000c02d8037068e07641a282171c823d3a02bc23b1e9d00de010805b24ce00441684021802200bc02b8021006e39b4417834703b20d1201bc02f0022074c0108057068e380c0018dc706760c2492b402580060092010c003006d004600180110042015c1a28037801e07bc12240218022008419f807500ce4864093813d006e056c45b8115128a0c44b85942a80eb046c02d4067802200841a2821700063db4354807480430ca4001836f001e0f040f78f432dfe04ea008c003004200440078339330609141078656802300849fa80370222004490c9429027a04ac09385310e961de428e8419010d0046017802100ae0cec3a78b572d9a36acc5385d7002204fa02bc003043a0092010ce6d00420ce402b4025848a009202bc13d025607641d280fc804339b401b8003003a008400783bb066a0914a8186570166620c09e8545164e39ac30d40218eea1db473693f5006e000c19d8111035a019c02b86a90236091401081c70255019e9fa8775005e1db473680370202365c08a9219027a056c03341118b2e04aa080cc5500ad03be18495da8167136c09e40a3ab5203dcc32408f8266321c07b95a8805f00bc0518003048a00bc0518003004b009413d402f822200e408081cd005e16e4b358542805f00bc051803902460492017c111007204040e685d523d25c540518123004a629c07a813924de004c0478025001e178c0a28247005e02cc3fa87f710961f8c1ed83df098a05348ad862101de076a0a6c65f0dd2479c8af4145804a028c00182388273028cc5380390246003c012810123d2004c382846924de2e6a088c039020247a40518123314e0444001903520de009483986e9001e028c38284691689040605180390246000c1098101206a3fcc1458e4d1e860464092c00f00b5044600180a30072048c0129073089241a2080c0a3042600e409181111ffe0a5c72e8295215604047a741238d3e0282088c281047e084c00182851c8239147988101801e178c0c58119034d03c610e88b481d7000c7d18e9d20f10286001816321920bc46ee4061817220bc11f88288057243c3f2810307cd000e00183850006098c00785e3069e01840788003001e0d240ec8263069e0184643833f26560b0c0159491046a00942f19333252206ac07186d703110186001800f00560d240ec8739097a009413485e309b61364050859900c206ac075833f2666038c23482fc81d7000c007802b0692076439c84db014250a4a48834f04c6178c0d880eb029a044418e40eb80060d2400781d904c606c4015873909a6136c25e84c5004a09a446e81391f925b24031910880c3000c007802b0692076439c84db0142134c1aa81912522146c19f80608143000c007802b0692076439c84c5069e098c01282690bc6069410a8f791e4e365c7b783450896200a030c003001e00ac1a481d90e7212f4a48834f04c606c403082cf06825bc47a081e30512403203fc63b0ee661941db407b9992072c1818c42807b001c12d400380f6000c364807b000a00f44f0407b800600aa01ec003005600f4001834903b255b4106403d897a01ec03f87330e561ee401e95850a06064a01ec095007a032a03fc003071101ee03d807f069e053c00282d080ff12f400287b70f7206740c9407b897a00141ab800307120d3c26c87b706920d540ce80a0807b5f9c08094708007)))) (q (q (ReplayFast.packedGroup 6 0x187c039400d801a028438041139e6a02ba046cb6d011a064a087c00f009e2ed2084c1f7029103ce09b842502fd038e7bb8f7308163dba054c013015103263ab815126ed02fe3e887cf09d6544a05cc1590ade13a40bd84ed09f653e42cf406b82b203640359a030766150440984f9019102ce1fe8533231e4644921855908721b3c30586030a4e3ff40df98208153003c544409b8f2604a204ac00f02f101ee009807b2656003c02780bf1a4e137203dc0a9009e02e4009942d001e1d5c0118b6f001e1d5c026802300f6052442b83431e82022415a8d2c80f7003c1d2815b012a059c0e287570eaa008c03d833f2de101ee02683a502b602540b381c5274a146c8bc93df0eaa143401180b302be1e6403d863f2b6e193c6aa809b00625aacc97810f0e4603cc38d890f0212455a05cd42d0eae02e2054d8d5274602a41d2815b1316059c04a81170b861ea4089803081530e940ad918d2746025407180a881ff1c5c07f417f8026003c53e4175801e06aa0a4c013001e290a07bc0fd01ee1034095413780a6052420880b1035104ce00793a90fcd042e0be817f0ef103c6c5380f1091d0356007801306fa08147da8bab015a04dc6c0409f8266027c20680da8187094417a841a817f003c5b840b9801e1372030c00f10f900f601e8060810305d4085403d81a600f42c18080807b034c0cb803d0d4902569d283a503ce02ca007c0b9018602e400780bf012a270c2dd86ac817f02fca8580b9801e021e05781c70172035404340b981725d4a0e3c08f017243220e0c68d00090006000820682d700040b540bb800202ea0dec001053102c600080b080bf000402f412d800204b20a9c00102a506ce00081d681e7000407941b1800216d20d7c00103f900ce0008032835b00040f841a98002217a0b3c00102cd069e00086a0833f00041a540c78002031a0ccc00105b1065600082cc832700045b4418f80021fba0c6c001075d03e600080f8831300046d6417f80021eaa0bec001085505de000896c82df00046e04169800209f20b1c001312900c6000803082bb0004b8e415b800256b20aac0012cf9053e00096fa829b0004b40414980023e620a2c0012b3901be000806e8283000498c413f800210b209dc0011bf504e600087c0826b00046fb413380024492097c001209504ae000909a825300043e14127800244a2092c0012145048e0009132823b00047e6411180023422039c00100e504360008ee882170004656410380020da2080c00106cd03f6000909c81ef000469740ef80020daa076c00106c503ae000904c81cf000468d40db800244aa061c001001e030c34f800704d6080a06bc25504b2019a06ac25300cd034e000820281a3086469c40c3800205bc00740bf80020aac00740b984ae030a025c04b0b1900a600080288167000482e40af8002245a052c0a3014a1034694823d1a790296859823d20c5028e85d823d20d10286000816f136a0aaa04fc0011aa5023e00090a6810f00047eb407b800208d403a8e2c80ef36ec9dc40758bd60392033c0012261018e13f800b1f050186000904e80b3000432c8059209d016e00084c1048606e4334842680b3000432c891480ab00042c2984f27a605a46314053800238da025c0011c850116000824d01d900de00082aa805f00040d380d2804b00043df401f800200346d0401185ae5af2006c00d012a19c2006c0011bf9002600080d2800b00040b740038eea0d12000c0030002003c2f180da80070004007800301ce07641c5932b0366000400785e3000606940ec83471eb2039c99582ef05c23df47b080550675000e000800f0bc6004c001836f2fbe042a001c0130002003c0be8003070a194a001c0030002003c00f85e310f9000e0008013001e0e140fc4001804a028400085e3000a00240d2802500061a6c6004009800a0044000838906de04f42c28e3b029100160008005068e07641a8802500220e243c9801f0006007401787bb0f6e0f54b2f8245046e4f6c09185f52d66001c004812f1e5e562c025800c805f00940504005804a00041c480a10f6e0012012c025005e00dc39f8053008a20a40518241017d01160178001071200dc39f8f35207e004401f87910d5a16f43c4804480a700bc0008389006e1cfc79a903f002200fc3c886ad0b7a1e2400180b9008b0d1c16d81d9105a4cac0064037804a00da017c0110cad009600880010bc600944598599034a3152012c00107121edca85801f000601141a3850f004a045c094402580020e24a8587b709c5004600083890f26161c00880252a16116c3db802f008a0d4403d921f037a331a017c011004a00041c487b72a16007c05e879327ae486cc418765243d0096008800107121e4c571873f006d0046012801f00020e2479a92c10022007405081d102461a74345869b000a0d1c29c811f00a659fa002c00300c100061c1800104f2016408e824f0141000600080052a16016c349868700c6019c01780f70279018e02d80050d26000400f950b017a000c04383bd078200bc047921b3106035a02dc001000a542c0e48086800b00dc00080030e7e47b417f809f004d00060508003048a048c0028f350d3619d47158075014a000448783e101a208fc0868e1c803f0044001801d003e018c02d800f077a0f041c182450246028400280011e6a) (q (ReplayFast.packedGroup 6 0x160400980108087002c00b857d28ae153402193f3179246c2021c00b002e15342c0978102fe010c5e4848b0d6202143e9811b278202a404a80ed01c2037419780c0810b002c021800301be0212021c0170b025e042cd80c30fa6010c08b93c10152025436a80dc8087030c00594bf002e153424586c10fa658942a8854f036a000cbc080430e09030e00594bf007e655c06280910185010e2f780428187005c2a684890a2e1464282804d036215f42c0854b0006575438280c30c92042a061c5ef0b26543c10f8739018503e63e986af237e02540bf80ed01c203741978576805f49cca01400f801e00ba079c00f03fd03c600782648033003c00c40b7801e02da077c00f02ad00b6007802c81db003c10540e9801e2742073c00f06590396007840281c7003c15340e1801e117a06ec00f0ca5035600787e8819b003c1ce40bb801e1d02058c00f0ccd02ae00796d28133003c0d2408b801e2e7a044c00f1731020e0078ba080ff003c5d34079801e2a0203bc00f174501a60078bac80c7003c53f405d801e2a2a028c00f150901260078a68808b003c5da4017802e00e60018704802f48940059305002e00e421d8045009a0124110814b00b901262f7865515ca181c2464045802e00e421c85610abe002c98285ef244a06d4bc087d30fba1954110811f297e010e041842680734f842444017a60a17bc91281b50006002c00a86c115ca154c987801701c2045c0b486890176089200bc015261e002c36286c10bde164c0078553036a06840c184b6802b000c3804011801e002c00c9615027a054a003c1bd0162044411d80e68007000c37c80110116005c0c593a92f02005400381430f2616049ad86e10a0a121c2b0808302b9001e00780030df2004400b97810116062c00a93a90e720ea44ae8007003a17a401c8633035e137a01cc00f00061be400880172f02022c0c5801527521ce41d4895d328a17a4b628345163e315c054814900321c740f94007801e007437c85e90cd2001c1ac8267084e0d6c3198344802b003c00b80030df20044045818b2f020ea49d49225267615342a78551090e055428c874f0a6a18bc3248593002a01fc4ae84de802f00740cd80170072000c37c854d090e1014b1285810aa2152c005994527525e3c04585e902c605142e594f502f6026402481988073000c37c854d090e10142c08011328a022c9d4811900864ffc11082230072440a021c0030df2022c0088119328a022201cc649044608848e28c86802f000c37c8011328a022c2f485a90a0a501c00b80510232022420f93ff0c66088488180e5190d005e00780030df216a428284870ac2157ca038501244a002cca293a92f1e022c2f4815b02060404a7a813702f6471402280170fa6019200bc7c701d20372008c5b1261e14149654003802e1c0c00880030a9a00e403491cd277230b4187822c8073000c2c085510a9e152c00b80630e061b1433196e102fe002c9d4978f035217d40bd89bf084e4ea4bc0800b010604fc3e9814701aa0132001c00f002e018c00887030cc65b840bf800b27525e3c0d497810b52140428280430b7a00e40bd80790f8e0ea43cd807705ae257404197450ac20584001848901ba0de40e1407980724c3c008801700161f4c0c5804d00ba655c1394077801e1c0c2d48505261e018cbc0879b00ee1f1c041856102c2122406e86812c8a06240e140778f365e0400587d303160614026807700b900e600b800b2dc24ea4bc787030b52141403180430a024c3c008859300d201e4a7a835d06be5abc08f803880f35e04005806f0d0212242af856100ef020c99987d300ed018e0db81b500d1010e362866300c5004638186c50cc6002c00b96e127525e3c00880430b5214140ad806389be109c3b785f501e5010e2c085510a9e004438186c502aa051426f8063015d004600b96e10e06198c2de84c10022010c0a2814129ea03340bd82d7023e05cc03440438aa2153c26097810b26010c8f280790322169c28e87490ea602ac08040798a12061c2d840438aa2153495c40118e06198c98785a90a0a142400880432b221222021c5d10b7a002c2a981830961004600785a90a0a489498784c10ba216f400580172dc24ea4bc787030d8a164c3e387230862038c2b081610912037408b80ef00de03b450f804305ae00441f4817300f20422077c4c10b7a198c0bd80e983360122071d6af020653d408f4083801e03bc08182d7075101a62d28229029100d608a811b00d1005e00b80e9006a002c2e18181023616c4065850528b1005e0718017007301940374017802e170c00593a908aa514c0a180e300724ea4026800b010650bc9c380d501f1005e005801701e200e438186630252172a078c01700161c0c331806f00be05e200bc5f5015d001e33489c30dc2001c00b8a7081c7038c2fa80af0b85038e33b80e3007204a400987030d6203c2094c1ad028503c69d49781025214d4078417b8016099c0bcc1370b95038e00793a900161154a2980e30232022c3ee80c700de198c2138013098204dc09e81330032054e0078a7f06fa054a0b3c00f145504de2c981430b021782094c7230152003c0898a8b0e861c6c2b987872d5a507a089c00f1519038e071817e81d3044c08a811b0b6203a49874113a752002c22a992e801b044c00680048143) (ReplayFast.packedGroup 6 0xc63a78647251e1de448587ea8017005c0058027003611c400980cd0da64e3c8aa849b02fd00ae00a80ec8017002c00b4027a6560032010c6d50031005635e806a801f00942ba400d80260122004c49f0d6e036405c40078002050c294889702b253bc443888b00d23a6c442839334065ebc3a198530106033c35886ff0916185c2a681bb0ec10016006801a8003001404d800700120004002995708b6462c987850101e1001e00480070002003c0259956801f1e4c0038001000a04b4039819d002a19cc0078564802b001c039819d025a001400a4009804e001e00080071036001c0328020800f01b40c44001800a00ac00485e90002031c01a86970d0a00dc325863302fe109c01981770e1e0164a47803b000e00c410f816f04aa00e416e82f31af100ee3478223190d00e66f68deb081a336201bc02b000201dc0434035800206240188001004300ac00295e5007a1e4c09c4001805600844a1817f0002046ca7a80a5000d00c6057802a804300ac00480210c6a18e4318896900961a52010c02b2a160084025802a804300ac00485e9006a00c4010950b029900d6023805a804300fc0104031805600242f48457036a021a010c0050f2d002601580010042046c004894308c20fdc02085f3129200ec28883ff0efa14bc002805f0f2d002600080210236001c004823d084a05fc0158031006a00dc20694f520c900dea7a905e806b046c003823d07e500c608d8007047a10940bf803108161044a7a8d1e8063046ca7a8d20801310940bf8009006200e469a4031881610446994009884a00240bf4027800a00c401540218042164c01580050b52140401b40218056000404c85990085002685a8d37081a42ba000c035004e00d40008021297e0022010c001017a00d401086a5001100fe01f8086806b0004a7a950b00ad000610081b3000a00d4cae80010bc1010e0028081006f17840c440358346001c0f58c168057001404d402981ce127c24a8088802b1e4c39a4005802a16142c3808728ae01bc0148071000a05fc01a840b00ce00ac06b812a806b067c06b8569027500162c3806f010e1614a2b8015005200dc002854d0b0201c4100811927e600d43828574806f001c212817f00a652fc0218360805300542c28587010e515c037868f005205fc01b8053800e00ac20680d1043208aa015c06701ae09848584029810e1a3c00280150b0a161ca2b806f0b02153401493af262215d4054803528f64fcc5a7868900aa014a014c087002a0702002c0150b0e655c00240158b0a161c043806f0b0215343da8029009a655c031817f009a515c0c495e5002a1c0ca3d868f0c96029c01583d2802b0624344801480c712cc25480e28053021c3da858700c60624af28025015201f4014868f043a023203ec675010d01de7f1818880df01bc06d8255217501be2c3806f1c2101c62c380d3297e021a037c0db014653d406d9153029e0974a5f8fde80db00fc0d640679ba2381c12b813480bb2d9c0264055822e05a2012c06500ba0094ad5805502f9019602e8025010e1cfc0024063aa1602ba012c02500bb050c043950b0436062202ac0250e4e1cb45ad82a280a715d404a80f2801f057c00740438822102c6ac824b1a3d00e6856840f216900a608f86e10311003600980cc800f010c0068007008211844a185f307ee14bc3be80cb04da024c04b8039005214441ff841700be613c03140398b9e1d3422b80548053010c006800708c2655c4a183f70a5e5df44a4868d015d001e01c8007005100d607280e3092a00b60098076800f00e4006804300a600d42f4805d0b9e02742318007005901760298039001a010c02e874d009753d4025405da676003401c8065006a4c143274053808600344b480390aea00d402986390c0605fc02e80f680a700d401c800d00a614cc29a864e80a7003401c918b26b6173a003c0f7000e014c037840d0476047201cc03900e2010a01cc00d008601340d880910e7602ba006c00d009a0abc047400d80ce010c0068575007205ac03680a080eb02dc0b3400d80860034038c09f010e05fc01a93af0d1900de04394bf006d01be097840d01d5010e021800480cb160401440639336172a02fc54f0cca115c40640438312077c021405d81b61b940914043831a013201cc0390dd61b74092403981fa1b7c0934035884a06a40bf403180de08bc02f85e0805f1d8433b80fe805b4c140bf401f90c6124c06c97d3277e525c23a40178026018a00aceeb002a03ec0838e5c802b26dc7394011802601fa001c00b2f02000c0088015002e01340098031022a00d408d86b127822584054801f0912153407c401f81521abc3e983fd02fe02ec04a80ed01c215dc058802f0ae1005e07a80150022000c0058017319255540184017802e05fc07a80150022000c005807d003e065200bc40901ea00540088003001664bc018401580e205fc00a93a9002e004cbc0800b005a141429a876f01521c8c9a580390c2e044c02e81050e361d0c021402d802e02142d4855100ca000c3828017002a0044018861f0d82101428c86c5037202d40cd9499026200b403a9102810b00440018031010a16a42d8854d28c90216032801680e34ea4008800300160ff429991b100e201040184043a3260f6403140178022000c03940118086002c00b857d28ae))) (q (ReplayFast.packedGroup 4 0x3b3a010c00d003e002c00a804f004100560a8801300461d5c9bd807b01525c2c2998723015604f439c80c901aa30fa005c01300f200260048015001605d200ac0152522003200ac00907da0132004c015005615d40148009009e2fba015c029002a15d424f86b708e2073a014c00d265600ac00c8001002a15d435b800b08e2004c2c68029039d00ae006932b0da900560138014803f004c05b40158016004c0198019003e00ac00a80b701d100ae0198019004a02a400f8743005615bc35e847109261d9c2b3828f05360a8485c902d2c923fea015c04f005600040c7401f8016009405480010026043c02280e10ade14a40ac986b110e222400f818f011500ce00981130daa002c0098c8d00e9002e0058031804e208400c400b8002002c018934b003500c62c08001034e15d2005c00d2656004c0058112805f004c089400b8db211c436980310016125435b8581015210bc21f8593005e05fc02e98ab217232d40198937227a0a141b9906680670a3c1418fd31ce25904833402f8e860fec30e852b10ce510437788850f0a00ba018c02308e200c436c86d30016125435b859b2676049c659801905d219e424a842f0af21e1c23b8b3702ca2162018c00d004614d4005847100364cec9d4803102fe124499d8019275204cc09e837d0219) (q (ReplayFast.packedGroup 3 0x48440b6804d0e32005a002c00d0012004c001802d000a00646468014800b0024001802d0ade004c000802700220e4c00294a709da16844438e63003600940a180a90d56161400340059d36205c44388e12ba602fc05480250009000e006932b005e4ea400580310012004c03c80030036000c99d80a9024231ea005c00b0026059a00ad32b00fd002e00f93a9003e002c00187d3009a003400a801b057a008401180a90b020004391813d01aa00740bf84b50c3a00a4219859d08ca16b4780402982fe12d439180d502e2005a00ec00300361f4c026801d0a660ff49c780b32b8e005c05684af1b05008e9d480ef027a) (ReplayFast.packedGroup 1 0xb00060034009800101520184026800503ea4cac08940058026000c02840018006004c0288027000a004c0898c8d003200040078e63110e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37473 : (runProg 6 (evenMask 217) (s37473,get4 s37473 0) p37473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z7512,(R u1 Z3 1)⟩,⟨Z1002,Z4867,Z1002,Z1002⟩,⟨(R u107 Z1819 107),Z5869,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3733,(R Z7640 u88 88),(R Z188 u76 76)⟩,⟨(R u23 Z1149 23),(R (R Z5014 u12 12) u76 76),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2035,Z6436,Z2035,Z2035⟩,⟨Z2757,(R (R Z7176 u16 16) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z363,(R (R (R Z4075 u12 12) u27 27) u76 76),(R (R Z7740 u64 64) u128 128),Z363⟩,⟨(R u26 Z1326 26),Z5273,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2226 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7278 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4584,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1547 93),(R Z5697 u27 27),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2358 109),Z6910,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3103 u128 128),(R Z7399 u88 88),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7563 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1031,Z4902,Z1031,Z1031⟩,⟨(R Z1884 u104 104),Z6052,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2647,Z7038,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3799,(R Z7656 u88 88),Z244⟩,⟨(R u23 Z1165 23),(R (R Z5030 u12 12) u76 76),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2058,(R (R Z6530 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2779,(R (R Z7201 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4106 u12 12) u76 76),(R (R Z7775 u64 64) u128 128),(R (R Z403 u88 88) u104 104)⟩,⟨Z1409,Z5304,Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R Z6812 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u26 Z2962 26),(R (R Z7301 u16 16) u104 104),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4684,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u93 Z1610 93),Z5768,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6937,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3165,(R Z7423 u88 88),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7587 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1099,(R (R (R Z4940 u12 12) u27 27) u76 76),Z1099,Z1099⟩,⟨Z1950,(R (R Z6230 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2668,(R (R Z7081 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z292,Z3863,(R Z7680 u88 88),Z292⟩,⟨Z1214,(R (R Z5046 u12 12) u76 76),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6698 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2816,(R Z7230 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4236,(R (R (R Z7822 u64 64) u104 104) u128 128),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5392,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2309 45),Z6834,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R Z7330 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z906,(R (R Z4735 u12 12) u76 76),Z906,Z906⟩,⟨Z1663,Z5791,Z1663,Z1663⟩,⟨(R u113 Z2510 113),Z6967,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),Z7448,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z7614,(R u65 Z130 65)⟩,⟨Z1115,(R (R Z4962 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1988,Z6314,Z1988,Z1988⟩,⟨(R u49 Z2694 49),Z7124,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z333,Z3886,Z7713,Z333⟩,⟨(R u26 Z1310 26),Z5205,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2204,Z6729,Z2204,Z2204⟩,⟨Z2846,Z7255,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4366,(R (R Z7850 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),Z5496,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2326 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4780,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1768,Z5841,Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z6985,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7482 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z7526,(R u65 Z21 65)⟩,⟨Z1006,Z4878,Z1006,Z1006⟩,⟨Z1837,Z5972,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7020,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3759,(R Z7644 u88 88),(R Z192 u76 76)⟩,⟨(R u23 Z1153 23),(R (R Z5018 u12 12) u76 76),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2044 u104 104),(R Z6456 u88 88),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2764,(R Z7186 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z372,(R (R Z4086 u12 12) u76 76),(R (R Z7753 u64 64) u128 128),Z372⟩,⟨Z1388,Z5281,Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6784,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),Z7284,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z756,Z4604,Z756,Z756⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5705 u27 27),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R Z2381 u78 78),Z6915,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3117 45),Z7406,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R Z7569 u88 88),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z4925 u12 12) u27 27) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1888 u104 104),Z6068,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2651,(R Z7054 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u14 Z256 14),Z3813,(R Z7664 u88 88),(R u14 Z256 14)⟩,⟨(R u23 Z1171 23),(R (R Z5034 u12 12) u76 76),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2062,(R (R Z6568 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2783,(R Z7215 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4113 u12 12) u76 76),(R Z7784 u104 104),(R u65 Z437 65)⟩,⟨Z1413,Z5308,Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,(R Z7307 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z828 u76 76),Z4692,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R Z1623 u87 87),Z5776,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6944,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3181 u64 64),(R (R Z7428 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3633,(R (R Z7596 u64 64) u128 128),Z87⟩,⟨Z1103,(R (R Z4947 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1959,(R (R Z6248 u16 16) u88 88),Z1959,Z1959⟩,⟨Z2672,(R Z7101 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R Z297 u78 78),Z3874,(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z297 u78 78)⟩,⟨Z1218,(R (R Z5050 u12 12) u76 76),Z1218,Z1218⟩,⟨Z2176,(R (R Z6712 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2827,(R Z7234 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),Z4246,(R (R Z7832 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R u93 Z1494 93),(R Z5445 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3028 107),(R (R Z7339 u16 16) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4742 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5798,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6971 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R (R Z7452 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3684,(R (R (R Z7622 u64 64) u104 104) u128 128),(R Z162 u12 12)⟩,⟨Z1129,(R (R (R Z4992 u12 12) u27 27) u76 76),Z1129,Z1129⟩,⟨(R Z1992 u104 104),Z6336,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4020,(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z347 u87 87)⟩,⟨(R u26 Z1314 26),Z5219,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),Z6735,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,(R Z7259 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R Z4500 u27 27),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨(R u93 Z1516 93),Z5507,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2330 45),(R Z6885 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z990,Z4789,Z990,Z990⟩,⟨Z1772,Z5852,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R Z7488 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7545 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1017,Z4891,Z1017,Z1017⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7648 u88 88),(R u65 Z221 65)⟩,⟨(R u23 Z1157 23),(R (R Z5022 u12 12) u76 76),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2050,(R Z6478 u88 88),Z2050,Z2050⟩,⟨Z2771,Z7191,Z2771,Z2771⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4097 u12 12) u76 76),Z7760,(R Z378 u16 16)⟩,⟨Z1393,Z5295,Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z6796,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z773,Z4628,Z773,Z773⟩,⟨Z1582,Z5756,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6920 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),Z7413,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R Z7574 u88 88),(R u1 Z44 1)⟩,⟨(R Z1067 u29 29),(R (R Z4930 u12 12) u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1913,(R (R Z6098 u64 64) u128 128),Z1913,Z1913⟩,⟨Z2660,(R Z7063 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u14 Z267 14),Z3829,(R Z7669 u88 88),(R u14 Z267 14)⟩,⟨(R u23 Z1205 23),(R (R Z5038 u12 12) u76 76),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2066,(R (R Z6652 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2787,Z7220,Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4118 u12 12) u76 76),(R (R Z7793 u64 64) u128 128),Z455⟩,⟨Z1431,Z5312,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z6821 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2986,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4703,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1646 u16 16),Z5780,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6952,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3191,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,Z7601,(R u65 Z115 65)⟩,⟨Z1107,(R (R Z4951 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1967,(R Z6286 u16 16),Z1967,Z1967⟩,⟨Z2676,(R Z7109 u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u23 Z308 23),Z3878,Z7692,(R u23 Z308 23)⟩,⟨Z1227,(R (R Z5054 u12 12) u76 76),Z1227,Z1227⟩,⟨Z2195,Z6717,Z2195,Z2195⟩,⟨(R Z2836 u87 87),Z7238,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4268 u27 27),(R Z7837 u104 104),(R u107 Z557 107)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6851,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R Z7343 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z936,(R (R Z4746 u12 12) u76 76),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5811,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6975 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3236 u64 64),Z7456,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3690,Z7628,(R Z167 u12 12)⟩,⟨Z1139,(R (R (R Z4996 u12 12) u27 27) u76 76),Z1139,Z1139⟩,⟨Z1996,(R (R Z6348 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R Z7160 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4036,(R (R Z7726 u64 64) u128 128),(R Z351 u87 87)⟩,⟨(R u26 Z1318 26),(R Z5252 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2217 43),Z6751,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2862 u64 64),Z7263,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z696 14),(R Z4508 u27 27),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u26 (R u14 Z1531 14) 26),(R Z5670 u27 27),(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨(R u45 Z2334 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3092,(R (R Z7386 u16 16) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z994,(R Z4839 u27 27),Z994,Z994⟩,⟨Z1779,Z5856,Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z6997,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u65 Z29 65)⟩,⟨Z1024,Z4897,Z1024,Z1024⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨Z2633,(R (R Z7033 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7652 u88 88),(R u65 Z232 65)⟩,⟨(R u23 Z1161 23),(R (R Z5026 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2054,Z6514,Z2054,Z2054⟩,⟨Z2775,(R Z7196 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z384,(R (R Z4101 u12 12) u76 76),Z7764,Z384⟩,⟨Z1401,Z5300,Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z6807,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2950 26),(R Z7296 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨(R u93 Z1602 93),Z5763,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6933,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7418,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7581,(R u65 Z64 65)⟩,⟨Z1095,(R (R Z4934 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z6216,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7070 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z283,Z3858,(R (R Z7675 u88 88) u104 104),Z283⟩,⟨(R u23 Z1209 23),(R (R Z5042 u12 12) u76 76),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2072,Z6682,Z2072,Z2072⟩,⟨(R u23 Z2802 23),(R (R Z7226 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4216,Z7813,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1457,Z5375,Z1457,Z1457⟩,⟨(R Z2294 u76 76),(R Z6825 u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z2995 u90 90),(R Z7323 u16 16),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5784,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,Z7442,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,Z7607,(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4958 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1976,Z6300,Z1976,Z1976⟩,⟨Z2680,(R Z7115 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u23 Z320 23),Z3882,Z7703,(R u23 Z320 23)⟩,⟨(R u93 Z1299 93),Z5198,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2200,Z6721,Z2200,Z2200⟩,⟨Z2840,(R (R Z7247 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4350,Z7843,(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1503 93),Z5478,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2322 109),Z6865,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z972,(R (R Z4750 u12 12) u76 76),Z972,Z972⟩,⟨Z1742,Z5828,Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z6979 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z179,Z3712,(R Z7634 u88 88),Z179⟩,⟨(R Z1143 u88 88),(R (R (R Z5000 u12 12) u27 27) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2018,Z6384,Z2018,Z2018⟩,⟨Z2748,(R (R Z7172 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z356,(R (R Z4062 u12 12) u76 76),(R (R Z7731 u64 64) u128 128),Z356⟩,⟨(R u26 Z1322 26),Z5268,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2222 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,Z7269,Z2867,Z2867⟩⟩,⟨⟨Z741,Z4568,Z741,Z741⟩,⟨(R u26 (R u14 Z1536 14) 26),(R Z5692 u27 27),(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6906,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z998,Z4859,Z998,Z998⟩,⟨Z1784,Z5863,Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z7003 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R Z7504 u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7517,(R u1 Z18 1)⟩,⟨Z1003,Z4868,Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z5870,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R Z7641 u88 88),(R Z189 u76 76)⟩,⟨(R u23 Z1150 23),(R (R Z5015 u12 12) u76 76),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2038,(R (R Z6446 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2759,(R Z7177 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z365,(R (R (R Z4076 u12 12) u27 27) u76 76),Z7746,Z365⟩,⟨(R u26 Z1327 26),Z5274,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),Z6779,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7280 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z752,Z4588,Z752,Z752⟩,⟨(R u93 Z1549 93),(R Z5699 u27 27),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2360 109),(R Z6911 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3104 u128 128),Z7401,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R (R Z7566 u64 64) u128 128),Z35⟩,⟨Z1035,Z4903,Z1035,Z1035⟩,⟨(R Z1885 u104 104),(R Z6054 u88 88),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2648,(R Z7041 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3800,(R Z7657 u88 88),Z247⟩,⟨(R u23 Z1166 23),(R (R Z5031 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2059,(R (R Z6532 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2780,Z7205,Z2780,Z2780⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4108 u12 12) u76 76),Z7778,(R (R Z404 u88 88) u104 104)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z6813,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2964 26),(R Z7303 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4685,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u93 Z1611 93),Z5769,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6939,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3176,(R Z7424 u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7592,(R u65 Z69 65)⟩,⟨Z1100,(R (R Z4942 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1953,(R (R Z6232 u64 64) u128 128),Z1953,Z1953⟩,⟨Z2669,Z7092,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z294 u78 78)⟩,⟨Z1215,(R (R Z5047 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,(R Z7231 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4240,(R (R Z7826 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R Z1464 u76 76),Z5408,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2310 45),Z6835,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3005 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z921,(R (R Z4736 u12 12) u76 76),Z921,Z921⟩,⟨(R (R Z1673 u88 88) u128 128),Z5792,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6968,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),Z7449,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R (R Z7617 u64 64) u128 128),Z139⟩,⟨Z1126,(R (R Z4963 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1989,Z6316,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z7132,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z335,(R (R Z3976 u12 12) u76 76),Z7714,Z335⟩,⟨(R u26 Z1311 26),(R Z5210 u27 27),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2205,(R (R Z6730 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2847,(R (R Z7256 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4476 u27 27),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1513 93),Z5499,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2327 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R Z7362 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z986,Z4781,Z986,Z986⟩,⟨Z1769,Z5842,Z1769,Z1769⟩,⟨(R u49 Z2529 49),Z6987,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z7484,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7529,(R u65 Z22 65)⟩,⟨Z1007,Z4880,Z1007,Z1007⟩,⟨Z1849,(R Z5984 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3760,(R Z7645 u88 88),(R Z193 u76 76)⟩,⟨(R u23 Z1154 23),(R (R Z5019 u12 12) u76 76),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2046 u104 104),(R Z6458 u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2768,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4088 u12 12) u76 76),(R Z7754 u104 104),(R Z374 u16 16)⟩,⟨Z1389,Z5282,Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6788,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨Z1572,(R Z5706 u27 27),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7410 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R Z7571 u88 88),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4927 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1889 u104 104),Z6070,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2653,(R Z7055 u16 16),Z2653,Z2653⟩⟩,⟨⟨(R u14 Z261 14),Z3817,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u14 Z261 14)⟩,⟨(R u23 Z1202 23),(R (R Z5035 u12 12) u76 76),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2063,Z6586,Z2063,Z2063⟩,⟨Z2784,Z7216,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u12 12) u76 76),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u65 Z440 65)⟩,⟨(R u26 Z1424 26),Z5309,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2250 43),(R Z6818 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,(R (R Z7308 u16 16) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4696,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1625,Z5777,Z1625,Z1625⟩,⟨(R Z2483 u104 104),(R (R Z6945 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3182 u64 64),(R Z7429 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7598,Z88⟩,⟨Z1104,(R (R Z4948 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1962,(R Z6258 u16 16),Z1962,Z1962⟩,⟨Z2673,Z7102,Z2673,Z2673⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z298 u78 78)⟩,⟨Z1219,(R (R Z5051 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨Z2830,(R Z7235 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z551 107),Z4248,(R Z7833 u104 104),(R u107 Z551 107)⟩,⟨(R u93 Z1495 93),(R Z5449 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6846,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3031 107),(R (R Z7340 u16 16) u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z932,(R (R Z4743 u12 12) u76 76),Z932,Z932⟩,⟨(R (R Z1677 u88 88) u128 128),Z5802,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6972 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),Z7453,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3686,Z7623,Z164⟩,⟨Z1130,(R (R (R Z4993 u12 12) u27 27) u76 76),Z1130,Z1130⟩,⟨(R Z1993 u104 104),Z6338,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2718 113),Z7147,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z348,Z4029,Z7723,Z348⟩,⟨(R u26 Z1315 26),Z5221,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),(R Z6736 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,Z7260,Z2856,Z2856⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4502 u27 27),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u93 Z1517 93),(R Z5667 u27 27),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2331 45),(R Z6889 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z991,Z4794,Z991,Z991⟩,⟨Z1774,Z5853,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6994,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z7489 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,Z7547,(R u65 Z26 65)⟩,⟨Z1018,Z4892,Z1018,Z1018⟩,⟨Z1858,(R (R Z6028 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7027,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R Z7649 u88 88),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),(R (R Z5023 u12 12) u76 76),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2051,(R Z6486 u88 88),Z2051,Z2051⟩,⟨Z2772,Z7192,Z2772,Z2772⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4098 u12 12) u76 76),Z7761,(R Z379 u16 16)⟩,⟨Z1394,Z5296,Z1394,Z1394⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z774,Z4632,Z774,Z774⟩,⟨(R u23 Z1592 23),Z5757,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6923 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7414,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R Z7576 u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1918 109),(R (R Z6100 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,(R Z7065 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z270,Z3830,(R (R (R Z7672 u64 64) u88 88) u128 128),Z270⟩,⟨(R u23 Z1206 23),(R (R Z5039 u12 12) u76 76),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2067,(R Z6661 u104 104),Z2067,Z2067⟩,⟨Z2795,Z7222,Z2795,Z2795⟩⟩,⟨⟨Z459,(R (R Z4120 u12 12) u76 76),(R (R Z7795 u64 64) u128 128),Z459⟩,⟨Z1444,(R Z5358 u27 27),Z1444,Z1444⟩,⟨(R u107 Z2273 107),(R Z6822 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,(R (R Z7320 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5781,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6954,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,Z7434,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,Z7602,(R u65 Z116 65)⟩,⟨Z1108,(R (R (R Z4954 u12 12) u27 27) u76 76),Z1108,Z1108⟩,⟨Z1968,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1968,Z1968⟩,⟨Z2677,(R Z7111 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z309,Z3879,Z7693,Z309⟩,⟨Z1254,(R (R Z5055 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2197,Z6718,Z2197,Z2197⟩,⟨(R Z2837 u87 87),Z7239,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4274,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u107 Z558 107)⟩,⟨(R u93 Z1499 93),Z5473,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3041 107),(R Z7344 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4747 u12 12) u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5816,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6976 u88 88) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,Z7457,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z173,Z3707,(R (R Z7629 u64 64) u128 128),Z173⟩,⟨Z1140,(R (R (R Z4997 u12 12) u27 27) u76 76),Z1140,Z1140⟩,⟨Z1999,(R Z6356 u88 88),Z1999,Z1999⟩,⟨(R u113 Z2726 113),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4048,Z7727,(R Z352 u87 87)⟩,⟨(R u26 Z1319 26),(R Z5255 u27 27),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2218 43),(R Z6752 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2864 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R Z4512 u27 27),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u26 Z1532 26),(R Z5679 u27 27),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2335 45),Z6902,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3093,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z995,(R Z4841 u27 27),Z995,Z995⟩,⟨Z1780,Z5857,Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z6999,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,(R (R Z7500 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,Z7559,(R u65 Z30 65)⟩,⟨Z1025,Z4899,Z1025,Z1025⟩,⟨Z1877,Z6044,Z1877,Z1877⟩,⟨Z2639,(R (R Z7035 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7653 u88 88),(R u65 Z233 65)⟩,⟨(R u23 Z1162 23),(R (R Z5027 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2055,Z6516,Z2055,Z2055⟩,⟨Z2776,Z7197,Z2776,Z2776⟩⟩,⟨⟨Z390,(R (R Z4102 u12 12) u76 76),(R (R Z7765 u64 64) u128 128),Z390⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z6809,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R Z7297 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z812,Z4673,Z812,Z812⟩,⟨Z1604,Z5764,Z1604,Z1604⟩,⟨Z2435,(R Z6934 u88 88),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7419,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7583,(R u65 Z65 65)⟩,⟨Z1096,(R (R Z4935 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z6218,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z7072,Z2665,Z2665⟩⟩,⟨⟨Z285,Z3859,(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),Z285⟩,⟨(R u23 Z1210 23),(R (R Z5043 u12 12) u76 76),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6684,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2804,(R Z7227 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4220,(R (R Z7814 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5377,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2299 45),(R Z6826 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u90 90),(R Z7325 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4724,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,Z5785,Z1652,Z1652⟩,⟨(R u113 Z2507 113),Z6961,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,(R (R Z7443 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R (R Z7611 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1112,(R (R Z4959 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1979,(R Z6302 u88 88),Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R Z7116 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z3883,(R (R Z7704 u64 64) u128 128),Z328⟩,⟨(R Z1304 u90 90),Z5199,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,Z6722,Z2201,Z2201⟩,⟨Z2841,Z7248,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z4352,(R (R Z7845 u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R u93 Z1504 93),Z5481,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2323 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R Z7353 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z982,Z4768,Z982,Z982⟩,⟨Z1754,Z5830,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6980 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3262 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z180,Z3713,(R Z7636 u88 88),Z180⟩,⟨(R Z1144 u88 88),(R (R (R Z5001 u12 12) u27 27) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2020,(R (R Z6400 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2749,(R Z7173 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z357,(R (R Z4064 u12 12) u76 76),(R (R Z7732 u64 64) u128 128),Z357⟩,⟨(R u26 Z1323 26),Z5269,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2223 43),(R Z6766 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 Z1537 26),(R Z5693 u27 27),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6907,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z999,Z4860,Z999,Z999⟩,⟨(R u43 Z1789 43),Z5864,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z7004,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R (R Z7506 u88 88) u104 104),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7518,(R u65 Z19 65)⟩,⟨Z1004,Z4873,Z1004,Z1004⟩,⟨(R u107 Z1828 107),Z5871,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7016 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z190,Z3756,(R (R (R Z7642 u64 64) u88 88) u128 128),Z190⟩,⟨(R u23 Z1151 23),(R (R Z5016 u12 12) u76 76),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2041,(R (R Z6448 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2762,(R Z7178 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z366,(R (R Z4082 u12 12) u76 76),(R (R Z7747 u64 64) u128 128),Z366⟩,⟨(R u26 Z1330 26),Z5275,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2228 107),Z6780,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z7282 u64 64) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z753,Z4592,Z753,Z753⟩,⟨(R u93 Z1554 93),(R Z5700 u27 27),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2361 109),Z6912,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z7402,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7567 u88 88),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R (R Z4921 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1886 u104 104),(R Z6056 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2649,Z7044,Z2649,Z2649⟩⟩,⟨⟨(R u14 Z249 14),Z3810,(R Z7658 u88 88),(R u14 Z249 14)⟩,⟨(R u23 Z1167 23),(R (R Z5032 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2060,Z6552,Z2060,Z2060⟩,⟨Z2781,Z7206,Z2781,Z2781⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4110 u12 12) u76 76),(R (R Z7781 u64 64) u128 128),(R (R Z405 u88 88) u104 104)⟩,⟨Z1411,Z5306,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z6814,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2965 26),(R Z7305 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4687,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u93 Z1614 93),Z5770,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6940 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7425 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7593,(R u65 Z70 65)⟩,⟨Z1101,(R (R Z4944 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1955,(R Z6236 u16 16),Z1955,Z1955⟩,⟨Z2670,(R (R Z7094 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z7682 u88 88),(R Z295 u78 78)⟩,⟨Z1216,(R (R Z5048 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2155,(R (R Z6708 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2819,(R (R Z7232 u88 88) u104 104),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4242,(R (R Z7829 u64 64) u128 128),Z512⟩,⟨(R (R Z1465 u76 76) u90 90),Z5411,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2311 45),Z6836,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R (R Z7334 u16 16) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z922,(R (R (R Z4739 u12 12) u27 27) u76 76),Z922,Z922⟩,⟨(R Z1674 u128 128),Z5794,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2512 113),Z6969,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,Z7450,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3682,(R Z7618 u104 104),Z141⟩,⟨Z1127,(R (R Z4964 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1990 u104 104),Z6332,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2712 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z4012,(R (R Z7717 u64 64) u128 128),Z341⟩,⟨(R u26 Z1312 26),Z5213,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2206,(R Z6732 u16 16),Z2206,Z2206⟩,⟨Z2850,Z7257,Z2850,Z2850⟩⟩,⟨⟨(R u14 Z679 14),(R Z4484 u27 27),(R (R Z7852 u64 64) u128 128),(R u14 Z679 14)⟩,⟨(R u93 Z1514 93),Z5502,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2328 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R Z7366 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4782,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1770,Z5843,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6988,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R Z7485 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R Z7530 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1008,Z4881,Z1008,Z1008⟩,⟨Z1850,Z5988,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z7024 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R (R Z7646 u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),(R (R Z5020 u12 12) u76 76),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2047 u104 104),(R Z6460 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2769,Z7189,Z2769,Z2769⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4092 u12 12) u76 76),(R (R (R Z7758 u64 64) u104 104) u128 128),(R Z375 u16 16)⟩,⟨Z1390,Z5288,Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),Z7287,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z762,Z4620,Z762,Z762⟩,⟨(R u23 Z1580 23),Z5754,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7411 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R (R Z7572 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1890,Z6072,Z1890,Z1890⟩,⟨Z2654,(R (R Z7056 u16 16) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u14 Z262 14),Z3826,(R (R Z7667 u88 88) u104 104),(R u14 Z262 14)⟩,⟨(R u23 Z1203 23),(R (R Z5036 u12 12) u76 76),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2064,(R (R Z6598 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2785,Z7217,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4115 u12 12) u76 76),(R (R Z7790 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u26 Z1426 26),Z5310,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2269 107),(R Z6819 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2983,(R Z7311 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4700,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,Z5778,Z1627,Z1627⟩,⟨(R Z2484 u128 128),Z6946,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3184 u64 64),(R Z7430 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7599 u104 104),(R u1 Z89 1)⟩,⟨Z1105,(R (R Z4949 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1964,(R (R Z6269 u16 16) u104 104),Z1964,Z1964⟩,⟨Z2674,(R (R Z7106 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z299 u78 78),Z3876,(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z299 u78 78)⟩,⟨Z1220,(R (R Z5052 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2178,Z6714,Z2178,Z2178⟩,⟨Z2834,(R Z7236 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R Z7834 u104 104),(R u107 Z554 107)⟩,⟨(R u93 Z1496 93),(R Z5451 u27 27),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3033 107),(R (R Z7341 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4744 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5805,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6973 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),Z7454,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3688,Z7625,(R Z165 u12 12)⟩,⟨Z1131,(R (R (R Z4994 u12 12) u27 27) u76 76),Z1131,Z1131⟩,⟨Z1994,Z6340,Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z7152 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4031,Z7724,(R Z349 u87 87)⟩,⟨(R u26 Z1316 26),(R Z5248 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),Z6739,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2859,Z7261,Z2859,Z2859⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R Z4504 u27 27),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u93 Z1518 93),(R Z5668 u27 27),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2332 45),Z6892,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,(R Z7381 u16 16),Z3082,Z3082⟩⟩,⟨⟨Z992,Z4795,Z992,Z992⟩,⟨Z1775,Z5854,Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z6995 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z7492,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7552 u104 104),(R u65 Z27 65)⟩,⟨Z1019,Z4894,Z1019,Z1019⟩,⟨Z1863,(R Z6038 u16 16),Z1863,Z1863⟩,⟨Z2626,(R (R Z7030 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7650 u88 88),(R u65 Z226 65)⟩,⟨(R u23 Z1159 23),(R (R Z5024 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2052,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2052,Z2052⟩,⟨Z2773,Z7193,Z2773,Z2773⟩⟩,⟨⟨Z380,(R (R Z4099 u12 12) u76 76),(R (R Z7762 u64 64) u128 128),Z380⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u107 Z2237 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R Z7294 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z775,Z4636,Z775,Z775⟩,⟨(R u93 Z1599 93),Z5759,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),Z7415,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1924 109),Z6198,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z276,Z3831,(R (R Z7673 u88 88) u104 104),Z276⟩,⟨(R u23 Z1207 23),(R (R Z5040 u12 12) u76 76),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2068,(R Z6662 u104 104),Z2068,Z2068⟩,⟨(R u23 Z2796 23),Z7223,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),(R Z4206 u27 27),(R (R Z7796 u64 64) u128 128),(R u26 (R u14 Z476 14) 26)⟩,⟨Z1446,(R Z5362 u27 27),Z1446,Z1446⟩,⟨(R u107 Z2274 107),(R (R Z6823 u88 88) u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,(R Z7321 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5782,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3201,Z7435,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,Z7603,(R u65 Z117 65)⟩,⟨Z1109,(R (R Z4956 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1969,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1969,Z1969⟩,⟨Z2678,(R (R Z7112 u88 88) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u23 Z310 23),Z3880,Z7695,(R u23 Z310 23)⟩,⟨(R u93 Z1292 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6719 u88 88),Z2198,Z2198⟩,⟨(R Z2838 u87 87),Z7244,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z559 u76 76),Z4276,(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z559 u76 76)⟩,⟨(R u93 Z1500 93),Z5474,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2320 109),Z6860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),(R (R Z7347 u16 16) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z970,(R (R Z4748 u12 12) u76 76),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5818,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6977 u88 88),Z2522,Z2522⟩,⟨(R Z3258 u128 128),Z7459,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z174,Z3708,(R (R Z7632 u64 64) u128 128),Z174⟩,⟨Z1141,(R (R (R Z4998 u12 12) u27 27) u76 76),Z1141,Z1141⟩,⟨Z2008,Z6364,Z2008,Z2008⟩,⟨Z2731,Z7170,Z2731,Z2731⟩⟩,⟨⟨Z353,(R (R Z4056 u12 12) u76 76),Z7728,Z353⟩,⟨(R u26 Z1320 26),(R Z5256 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2219 43),Z6756,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2865 u64 64),(R Z7266 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨(R u14 Z1533 14),(R Z5682 u27 27),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6904,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3094,(R Z7389 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z996,(R Z4844 u27 27),Z996,Z996⟩,⟨Z1781,Z5858,Z1781,Z1781⟩,⟨(R u113 Z2555 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z7502 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7560 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1029,Z4900,Z1029,Z1029⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨Z2645,(R (R Z7036 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R (R Z7654 u88 88) u104 104),(R u65 Z237 65)⟩,⟨(R u23 Z1163 23),(R (R Z5028 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2056,Z6518,Z2056,Z2056⟩,⟨Z2777,Z7198,Z2777,Z2777⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4103 u12 12) u76 76),(R (R Z7767 u64 64) u128 128),(R Z400 u88 88)⟩,⟨Z1407,Z5302,Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z6810,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u26 Z2959 26),(R Z7298 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z813,Z4675,Z813,Z813⟩,⟨Z1605,Z5766,Z1605,Z1605⟩,⟨(R Z2456 u64 64),Z6935,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7421,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7584,(R u65 Z66 65)⟩,⟨Z1097,(R (R Z4936 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1939,Z6220,Z1939,Z1939⟩,⟨Z2666,Z7073,Z2666,Z2666⟩⟩,⟨⟨Z286,Z3860,(R Z7678 u88 88),Z286⟩,⟨(R u23 Z1211 23),(R (R Z5044 u12 12) u76 76),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u23 Z2807 23),(R Z7228 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4224,(R (R Z7816 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1461 u90 90),Z5378,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2300 45),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2997 u90 90),(R Z7327 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨Z1654,Z5786,Z1654,Z1654⟩,⟨(R u113 Z2508 113),Z6962,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),Z7444,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R Z7612 u104 104),(R u65 Z127 65)⟩,⟨Z1113,(R (R Z4960 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1986,(R Z6304 u88 88),Z1986,Z1986⟩,⟨(R u49 Z2687 49),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z330,Z3884,Z7708,Z330⟩,⟨(R u26 Z1308 26),Z5203,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2202,Z6726,Z2202,Z2202⟩,⟨Z2843,Z7249,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),Z4356,(R (R Z7847 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R u93 Z1506 93),Z5483,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R (R Z7356 u16 16) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z983 u87 87),(R Z4772 u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1755,Z5832,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z7474 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z183,Z3715,(R Z7638 u88 88),Z183⟩,⟨(R Z1145 u88 88),(R (R Z5012 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2021,(R Z6404 u88 88),Z2021,Z2021⟩,⟨Z2750,(R Z7174 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z359,(R (R (R Z4073 u12 12) u27 27) u76 76),Z7736,Z359⟩,⟨(R u26 Z1324 26),Z5271,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2224 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7274,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4576,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 (R u14 Z1538 14) 26),(R Z5695 u27 27),(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u109 Z2356 109),Z6908,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1000,Z4864,Z1000,Z1000⟩,⟨(R u107 Z1815 107),Z5866,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z7005,Z2575,Z2575⟩,⟨Z3395,(R Z7507 u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R Z7521 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1005,Z4874,Z1005,Z1005⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7018,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3758,(R Z7643 u88 88),(R Z191 u76 76)⟩,⟨(R u23 Z1152 23),(R (R Z5017 u12 12) u76 76),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2043 u104 104),(R Z6452 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2763,(R Z7179 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z369,(R (R Z4084 u12 12) u76 76),Z7749,Z369⟩,⟨(R u26 Z1333 26),Z5276,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2229 107),(R Z6781 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,Z7283,Z2893,Z2893⟩⟩,⟨⟨Z755,Z4596,Z755,Z755⟩,⟨Z1560,(R Z5701 u27 27),Z1560,Z1560⟩,⟨(R u109 Z2363 109),Z6913,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3108 45),(R Z7405 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R Z7568 u88 88),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R (R Z4922 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1887,Z6066,Z1887,Z1887⟩,⟨Z2650,Z7049,Z2650,Z2650⟩⟩,⟨⟨(R u14 Z255 14),Z3811,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u14 Z255 14)⟩,⟨(R u23 Z1168 23),(R (R Z5033 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2061,Z6556,Z2061,Z2061⟩,⟨Z2782,Z7211,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u12 12) u76 76),(R Z7782 u104 104),(R u65 Z434 65)⟩,⟨Z1412,Z5307,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z6815,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z827 u78 78),Z4688,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1617,Z5773,Z1617,Z1617⟩,⟨Z2474,Z6942,Z2474,Z2474⟩,⟨(R Z3180 u64 64),(R Z7426 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7595,(R u65 Z71 65)⟩,⟨Z1102,(R (R Z4946 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1956,(R (R Z6246 u16 16) u88 88),Z1956,Z1956⟩,⟨Z2671,Z7098,Z2671,Z2671⟩⟩,⟨⟨Z296,Z3873,(R Z7683 u88 88),Z296⟩,⟨Z1217,(R (R Z5049 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2175,(R (R Z6710 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2821,(R Z7233 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z525 43),Z4244,(R (R Z7831 u64 64) u128 128),(R u43 Z525 43)⟩,⟨(R u93 Z1493 93),(R Z5444 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6839,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4741 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5797,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),Z7451,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3683,(R Z7620 u104 104),Z160⟩,⟨Z1128,(R (R Z4965 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1991 u104 104),Z6334,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7139 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z344,Z4016,(R Z7718 u104 104),Z344⟩,⟨(R u26 Z1313 26),Z5218,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2210 43),Z6733,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2852,Z7258,Z2852,Z2852⟩⟩,⟨⟨(R u14 Z688 14),(R Z4496 u27 27),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1515 93),Z5505,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2329,(R (R Z6883 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R Z7368 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z989,Z4783,Z989,Z989⟩,⟨Z1771,Z5844,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6990,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R (R Z7487 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7538 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1009,Z4882,Z1009,Z1009⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7025 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7647 u88 88),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),(R (R Z5021 u12 12) u76 76),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2048,(R Z6476 u88 88),Z2048,Z2048⟩,⟨Z2770,(R Z7190 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4096 u12 12) u76 76),Z7759,(R Z377 u16 16)⟩,⟨Z1391,Z5291,Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z6794 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z7288,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z772,Z4624,Z772,Z772⟩,⟨(R u23 Z1581 23),Z5755,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),Z7412,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R Z7573 u88 88),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4929 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6088,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z7062 u16 16) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z263,Z3827,(R Z7668 u88 88),Z263⟩,⟨(R u23 Z1204 23),(R (R Z5037 u12 12) u76 76),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2065,(R (R Z6600 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2786,Z7218,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u12 12) u76 76),Z7792,(R u65 Z449 65)⟩,⟨(R u26 Z1428 26),Z5311,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2270 107),(R Z6820 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2984,(R Z7317 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4701,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,Z5779,Z1630,Z1630⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6947 u88 88),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3189,(R Z7432 u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7600,(R u1 Z91 1)⟩,⟨Z1106,(R (R Z4950 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1965,(R Z6280 u16 16),Z1965,Z1965⟩,⟨Z2675,(R Z7108 u88 88),Z2675,Z2675⟩⟩,⟨⟨Z300,Z3877,Z7688,Z300⟩,⟨Z1221,(R (R Z5053 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2180,(R Z6715 u16 16),Z2180,Z2180⟩,⟨(R Z2835 u87 87),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4266 u27 27),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u107 Z556 107)⟩,⟨(R u93 Z1497 93),(R Z5453 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6850 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3035 107),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4745 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5807,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6974 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R Z7455 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3689,(R (R Z7626 u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1138,(R (R (R Z4995 u12 12) u27 27) u76 76),Z1138,Z1138⟩,⟨(R Z1995 u104 104),(R (R Z6346 u64 64) u128 128),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7159 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4032,Z7725,(R Z350 u87 87)⟩,⟨(R u26 Z1317 26),(R Z5250 u27 27),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2216 43),Z6749,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2861 u64 64),Z7262,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z4506 u27 27),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1519,(R Z5669 u27 27),Z1519,Z1519⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6895 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3087,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z993,Z4812,Z993,Z993⟩,⟨Z1778,Z5855,Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z6996,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7554 u104 104),(R u65 Z28 65)⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨Z1866,(R Z6040 u16 16),Z1866,Z1866⟩,⟨Z2628,Z7032,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z227 65)⟩,⟨(R u23 Z1160 23),(R (R Z5025 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2053,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2053,Z2053⟩,⟨Z2774,Z7195,Z2774,Z2774⟩⟩,⟨⟨Z381,(R (R Z4100 u12 12) u76 76),Z7763,Z381⟩,⟨Z1397,Z5299,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6806 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R (R Z7295 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z776,Z4644,Z776,Z776⟩,⟨(R u93 Z1601 93),Z5761,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7417 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7578,(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R (R Z4933 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),Z6208,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2663,Z7069,Z2663,Z2663⟩⟩,⟨⟨Z277,Z3854,(R (R Z7674 u88 88) u104 104),Z277⟩,⟨(R u23 Z1208 23),(R (R Z5041 u12 12) u76 76),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2069,(R Z6666 u104 104),Z2069,Z2069⟩,⟨(R u23 Z2797 23),Z7225,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R Z4208 u27 27),(R (R Z7811 u64 64) u128 128),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1448,Z5374,Z1448,Z1448⟩,⟨(R u107 Z2276 107),(R Z6824 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2994 u90 90),(R Z7322 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4716,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5783,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6959 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,Z7440,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R Z7604 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1110,(R (R Z4957 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1975,Z6296,Z1975,Z1975⟩,⟨Z2679,(R Z7113 u88 88),Z2679,Z2679⟩⟩,⟨⟨Z315,Z3881,(R (R Z7696 u64 64) u128 128),Z315⟩,⟨(R u93 Z1293 93),(R Z5196 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6720,Z2199,Z2199⟩,⟨(R Z2839 u87 87),Z7246,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z618,Z4340,(R (R (R Z7842 u64 64) u104 104) u128 128),Z618⟩,⟨(R u93 Z1501 93),Z5476,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2321 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3044 107),(R Z7351 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z971,(R (R Z4749 u12 12) u76 76),Z971,Z971⟩,⟨Z1731,Z5819,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6978 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u128 128),(R (R Z7460 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3710,(R Z7633 u88 88),Z177⟩,⟨(R Z1142 u88 88),(R (R (R Z4999 u12 12) u27 27) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2017,Z6382,Z2017,Z2017⟩,⟨Z2734,(R (R Z7171 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z354,(R (R Z4060 u12 12) u76 76),(R (R Z7729 u64 64) u128 128),Z354⟩,⟨(R u26 Z1321 26),(R Z5257 u27 27),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2221 43),Z6760,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2866 u64 64),Z7268,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z736,Z4560,Z736,Z736⟩,⟨(R u14 Z1535 14),(R Z5685 u27 27),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2337 45),(R Z6905 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3098,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z997,(R Z4848 u27 27),Z997,Z997⟩,⟨Z1782,Z5862,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z7002,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R Z7503 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,Z7562,(R u65 Z32 65)⟩,⟨Z1030,Z4901,Z1030,Z1030⟩,⟨Z1883,Z6048,Z1883,Z1883⟩,⟨Z2646,(R Z7037 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R Z7655 u88 88),(R u65 Z239 65)⟩,⟨(R u23 Z1164 23),(R (R Z5029 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2057,Z6520,Z2057,Z2057⟩,⟨Z2778,Z7200,Z2778,Z2778⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4104 u12 12) u76 76),(R (R Z7768 u64 64) u128 128),(R (R Z402 u88 88) u104 104)⟩,⟨Z1408,Z5303,Z1408,Z1408⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨(R u26 Z2961 26),(R Z7300 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z823,Z4676,Z823,Z823⟩,⟨Z1608,Z5767,Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z6936,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,(R (R Z7422 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z7586,(R u65 Z67 65)⟩,⟨Z1098,(R (R Z4937 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1943,Z6226,Z1943,Z1943⟩,⟨Z2667,(R Z7076 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z289,Z3861,(R Z7679 u88 88),Z289⟩,⟨Z1213,(R (R Z5045 u12 12) u76 76),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6694,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2815,(R Z7229 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4232,(R (R Z7817 u64 64) u128 128),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5379,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2301 45),Z6832,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u90 90),(R Z7328 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4734 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1657,Z5789,Z1657,Z1657⟩,⟨(R u113 Z2509 113),Z6964,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),Z7445,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,Z7613,(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4961 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1987,Z6312,Z1987,Z1987⟩,⟨(R u49 Z2688 49),Z7119,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,Z3885,(R (R Z7711 u64 64) u128 128),Z331⟩,⟨(R u26 Z1309 26),Z5204,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2203,Z6727,Z2203,Z2203⟩,⟨Z2844,Z7253,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4364,(R (R Z7848 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),Z5489,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2325 109),Z6876,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z7360 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z984 u87 87),Z4774,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1756,Z5838,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6982,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3322,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z186,Z3716,(R Z7639 u88 88),Z186⟩,⟨(R Z1147 u88 88),(R (R Z5013 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2022,Z6416,Z2022,Z2022⟩,⟨Z2754,(R Z7175 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z360,(R (R (R Z4074 u12 12) u27 27) u76 76),Z7739,Z360⟩,⟨(R u26 Z1325 26),Z5272,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2225 43),(R Z6777 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7276,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z748 u16 16),Z4580,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u14 Z1539 14),(R Z5696 u27 27),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 Z2357 109),Z6909,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3102,Z7398,Z3102,Z3102⟩⟩,⟨⟨Z1001,Z4866,Z1001,Z1001⟩,⟨(R u107 Z1818 107),Z5868,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z7007,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3397,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37473 ok37473)
