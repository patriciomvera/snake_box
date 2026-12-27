import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783983) (lf 1062977062656868400) (lf 57349)) (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100906021045) (lf 1004410478438940684) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037))) (node (node (lf 40134925950983) (lf 3162407) (lf 40134925950983) (lf 40134925950983)) (node (lf 95119098552453) (lf 7600896311467144855576) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 130856044986478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1044923084413141012) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3473749) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 105563719991326) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 122608297689136) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 114359947362352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936836693155233928) (lf 10939924496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103915996995733) (lf 112163071557696) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912791167120) (lf 1099005866588143720) (lf 114912791167120) (lf 114912791167120)) (node (lf 16443416757) (lf 1071946878650089508) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 3293443) (lf 8707908135768241799218) (lf 1335431)) (node (lf 837756402512576650) (lf 1143993478645252112) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 950363984509779982) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9002677717688710758412) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370119) (lf 3277107) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766215) (lf 837761893560287260) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 950367284521107492) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118569510) (lf 1071938082557001748) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819194023) (lf 9371783751342576058408) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 1062965522482430002) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 134151156957240) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944596496389) (lf 98966985670684) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825623079) (lf 139651802185806) (lf 3825623079) (lf 3825623079)) (node (lf 121510330671253) (lf 7674485120582419595272) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007273) (lf 801731996895559718) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 1098986069003108408) (lf 4630683653)) (node (lf 105014166282391) (lf 109960827043856) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047669808) (lf 950363984912433172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 9002812825677532119052) (lf 942187) (lf 942187))) (node (node (lf 7379454317793767399558) (lf 3375425) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 1135009369000722460) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 116011094556710) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 1098981673104474132) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 12081004596) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 122608298721342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260282928) (lf 1071986464424575084) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 954846693886673028) (lf 10940039198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542185) (lf 950352988990685192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 6567779555349635563528) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1098971775351849002) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 1062957276816310340) (lf 4764803079)) (node (lf 105563922038928) (lf 774706007527112728) (lf 105563922038928) (lf 105563922038928)) (node (lf 1613893) (lf 116010423418930) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 936826793187737614) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3408201) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 6862945487022662680606) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 950363986388828202) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062939682751217700) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061900174174208146) (lf 109963242962996) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1712209) (lf 1062965523287736382) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 1044925280483147812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253401) (lf 13087752250) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 1062972116733624328) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 1044909887320358920) (lf 5973385289) (lf 5973385289)) (node (lf 16980549869) (lf 114354578456624) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 855781789896474674) (lf 155655)) (node (lf 972865490711117960) (lf 16913031292) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139100905971885) (lf 1071979316256817164) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810587) (lf 9002947931467330224136) (lf 1810587) (lf 1810587))) (node (node (lf 40133852274697) (lf 3162411) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528711) (lf 950350791846445092) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 738671706507608084) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3408215) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460059277) (lf 113260301500446) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 129756532932656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1067481769849749676) (lf 134151156957232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 82814444134824463330082835) (lf 878288798956634136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 1099008066416705644) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1044938478649671716) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 3178761) (lf 9003083062545895768114) (lf 1597579)) (node (lf 1279038238836817932) (lf 92368640737296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575611) (lf 1062972117136277518) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 855771899526365196) (lf 778319) (lf 778319))) (node (node (lf 110510650499205) (lf 3408183) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035920284480454790) (lf 11274616860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 1062965521542905892) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8707664924895688933396) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067773902854) (lf 3309923) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040583339) (lf 9298023796645367906344) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 14161510456) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 127555966599272) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801155093) (lf 116559171977244) (lf 46732801155093) (lf 46732801155093)) (node (lf 7986470969) (lf 116009483362340) (lf 7986470969) (lf 7986470969)) (node (lf 8117540287063797563540) (lf 9002677715489687502856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 1044926379994841126) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 1062977062656868408) (lf 11074084997)) (node (lf 8191210140627843104910) (lf 113259361976336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926222979120) (lf 1062965520469164052) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892581) (lf 1044938477039058956) (lf 1892581) (lf 1892581))) (node (node (lf 1812045835) (lf 3506497) (lf 1812045835) (lf 1812045835)) (node (lf 57728185999397) (lf 954868679756480540) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 950373881725190182) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 8707908119275567382548) (lf 15638012073) (lf 15638012073))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 12886310976) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 116012436914256) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 747687701855387684) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 950357387037261832) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 8560027915313891016712) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 1062952877561839658) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 1071971073140834384) (lf 10134560903)) (node (lf 417827) (lf 7527028270378879615000) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 12617777235) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 936852086116188174) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 58827831861259) (lf 9371702681051725103134) (lf 58827831861259) (lf 58827831861259)) (node (lf 99740291179273090748661770) (lf 1004417077522071594) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 103365234393126) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417992845) (lf 3539325) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638579221) (lf 138550545711156) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 1044951125180874820) (lf 5436465225) (lf 5436465225)) (node (lf 13724936101521842143284) (lf 7010564478907416199204) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 1004380791624548364) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 103363220275208) (lf 1777877) (lf 1777877)) (node (lf 16980353213) (lf 134148203675696) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17047716032) (lf 855787295239290930) (lf 77978150488493595035746308)) (node (lf 1946378251) (lf 774702708455309328) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898681516) (lf 950349690858405902) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1728715) (lf 7010402336126691033100) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 116558433779736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 950357388916310052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 6567806583544469602324) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884133) (lf 954857690277511208) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 122607492333618) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1098976176351641650) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 10200834072) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 138551887888456) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 630578717843881992) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 7674701308757696561188) (lf 974951) (lf 974951)))) (node (node (node (lf 1089541) (lf 3326217) (lf 127555966140472) (lf 1089541)) (node (lf 10551960982613777399830) (lf 1144008873016803344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 950349691261059092) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 9002749775282748817420) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3227961) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 116559775957020) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 1098994318561935396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 882786895388934164) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 16040386703) (lf 7822338313941447966760) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 116011630624824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944113) (lf 936853186835775550) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516071190675) (lf 548892) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544570589206) (lf 950340894362599432) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 729159) (lf 87970057486344) (lf 729159) (lf 729159)) (node (lf 8523833459) (lf 1062952877293404198) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 882809993186279486) (lf 13221601413)) (node (lf 106113677910169) (lf 139647641436176) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559201) (lf 116009483894820) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 8781587004781436207116) (lf 1876131) (lf 1876131))) (node (node (lf 2885902347) (lf 3195205) (lf 2885902347) (lf 2885902347)) (node (lf 57727649128457) (lf 13422362652) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 1062965521677123622) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 747687708834709540) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 3277173) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 1144026467081896012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 129756533588076) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 9002758795676143108132) (lf 16846348531) (lf 16846348531))) (node (node (lf 253975) (lf 1597612) (lf 253975) (lf 253975)) (node (lf 67623924949035) (lf 122608164077576) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827015) (lf 7674593206973476683784) (lf 1827015) (lf 1827015)) (node (lf 208915598884980) (lf 855781789896425520) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1071986466303623276) (lf 11208351879)) (node (lf 1466531) (lf 918828892184739864) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 122608298491966) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 738678309751390228) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 3408207) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736881380117200906) (lf 1144008873956327454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 1071972721200316458) (lf 15772278987) (lf 15772278987)) (node (lf 7315693645) (lf 1071947981517602854) (lf 7315693645) (lf 7315693645))) (node (node (lf 114909770817679) (lf 3441023) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412501) (lf 109963645616186) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 1099000917779185732) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 8707664933691781955620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520954929301) (lf 13825761358) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010609527555859234970) (lf 1004393985764278284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777817) (lf 1098953083654176776) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902529118) (lf 127555966140464) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1098981675117740082) (lf 1335429)) (node (lf 10671579275) (lf 711647907975233552) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 950357387439915022) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 666609713886167052) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3244337) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 756691601501437980) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 116011094540324) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 81367618945044) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 9297969753449839362088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 950363986925699122) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 114359947362360) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496403) (lf 89620801110044) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098977826827436180) (lf 138552156323916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308436063486623764) (lf 720654014831771656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 91263223595046) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 936853181466918968) (lf 1409392645)) (node (lf 88521357615255) (lf 7379562399781945344016) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019871287689374) (lf 116008409235476) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 942181) (lf 882782497342357516) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 1135006070465789980) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 122606686961702) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 1098959680723943444) (lf 7047028777) (lf 7047028777))) (node (node (lf 13892722831) (lf 3309933) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 138549740404776) (lf 130853293572238) (lf 130853293572238)) (node (lf 61028197556295) (lf 130856044576824) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315529777) (lf 1098992669026058320) (lf 7315529777) (lf 7315529777))) (node (node (lf 117108257235077) (lf 139651063988252) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 950349690455752712) (lf 3825639449) (lf 3825639449)) (node (lf 974919) (lf 1044923083607834632) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 93462246850602) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 1071961177536184382) (lf 7231862348606289805445)) (node (lf 88521290481808) (lf 954846689523630104) (lf 88521290481808) (lf 88521290481808)) (node (lf 614467) (lf 116009886548010) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 6567779558648170446862) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 1144030862041055260) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 950357389318963242) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 103365100175396) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 17047060606) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191291231262545068174) (lf 134154580099188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 801730896981262372) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 13087703092) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 950373879711924232) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1630359) (lf 103363220209672) (lf 1630359) (lf 1630359)) (node (lf 16980599029) (lf 1098976173398310960) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 8707908152260916215888) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 7379508360984463310872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840311429) (lf 127557510103144) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 87970862792724) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102815948431499) (lf 7822257243650597011486) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388921869) (lf 14160429104) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 10737877040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114909770817673) (lf 1597475) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987297813) (lf 138550948364346) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 1071972723750453328) (lf 114912858284177) (lf 114912858284177)) (node (lf 16980549845) (lf 855774093315080228) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394325) (lf 14227767363) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227823600260169882) (lf 122604942196748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 1044938476770623496) (lf 1007691) (lf 1007691)) (node (lf 115457101795695841518534718) (lf 1098982770468175920) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 17114783935) (lf 1071984262045827120) (lf 90117)) (node (lf 972865490711134356) (lf 16912449571) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139100906021037) (lf 1004417075508805644) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810643) (lf 8560226073697495678984) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271621) (lf 3211559) (lf 13745036271621) (lf 13745036271621)) (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 130856850292846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1062937482922655764) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3490133) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059301) (lf 9371810767442782191646) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 116012436029488) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 127554087092272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936836693155217544) (lf 13087408144) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702859460787) (lf 113262583201856) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912656949392) (lf 1099005867393450088) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461525) (lf 1098968476816965668) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597575) (lf 3350935) (lf 8781695112063214223410) (lf 1597575)) (node (lf 1279038238836817932) (lf 7084261372214724771856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341883) (lf 1004407180038225934) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 87970325856268) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261111943) (lf 3309875) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503532199) (lf 864783491727163420) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874309) (lf 950373881590972452) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1098959680723877908) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593089371192508422) (lf 3195235) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 7527136365566029725736) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 1071972721737187378) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 104466222415934) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 107214463729692) (lf 29139004497941) (lf 29139004497941)) (node (lf 7986421811) (lf 138552693194836) (lf 7986421811) (lf 7986421811)) (node (lf 134705007206549) (lf 6567707497755597504520) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007257) (lf 9002812839971183280166) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 1044949469739221048) (lf 4630814725)) (node (lf 105014166282383) (lf 9298059812248247402512) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028280) (lf 950367283447365652) (lf 175926223028280) (lf 175926223028280)) (node (lf 876611) (lf 103363488710668) (lf 876611) (lf 876611))) (node (node (lf 7379454317793767399556) (lf 3408193) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 1144016568389681180) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 122608164323366) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 9002893894868871446548) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706439) (lf 3441009) (lf 13892706439) (lf 13892706439)) (node (lf 3288670225) (lf 918836590108311610) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 116011631607876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385142991847472) (lf 1099008062188847212) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 954862087250813074) (lf 13087522846) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953542169) (lf 1004396184519131144) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827033) (lf 738665109437841416) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 855787294702420010) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 1071964476071067716) (lf 2617368583)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 122607493185586) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 9002812826777043746830) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3424585) (lf 11476885643) (lf 11476885643)) (node (lf 127554691580040) (lf 7084306415907579953182) (lf 127554691580040) (lf 127554691580040)) (node (lf 5302231115) (lf 950367284923760682) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1098968479770247204) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 3441021) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376418857106) (lf 112162266251316) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523156041) (lf 1062972120357503038) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 1098968476816900132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 12885426211) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648939) (lf 1071972718918615048) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 801715504221143048) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 127550328602672) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 155659) (lf 2089213) (lf 882803388063350834) (lf 155659)) (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730676) (lf 950340894765252622) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1827019) (lf 720654015100207116) (lf 1827019) (lf 1827019))) (node (node (lf 40134926016521) (lf 3195179) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912860231) (lf 1004393987374891044) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 846766899831537684) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884139) (lf 116558836432926) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 130856849883184) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 97867272749106) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 107213927677976) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 1099009165123027054) (lf 1728707) (lf 1728707)) (node (lf 9298262528114529304756) (lf 1062952877159186468) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335443) (lf 3211529) (lf 104466221613112) (lf 1335443)) (node (lf 156132597465100) (lf 810742500590780432) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691405471) (lf 1071972719321268238) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 936836692819181580) (lf 1040479) (lf 1040479))) (node (node (lf 92919001325701) (lf 3424567) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 1134999473395925020) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 1062972118612672548) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3342691) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419471) (lf 9371810772940340330536) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 14966816824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 129754989854828) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190509573) (lf 116561319460892) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228276263) (lf 116009617580070) (lf 4228276263) (lf 4228276263)) (node (lf 9003002018649834406036) (lf 738678308946083848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523849851) (lf 1098969576328593446) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 3391763) (lf 1071984262045827128) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 116557896908816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 1062972117538930708) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 1062952875548573708) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 12885426204) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 1004417077253636134) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 8781695095570539806740) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3506547) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959857203) (lf 13423181896) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967751) (lf 122609506680912) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395719213236274) (lf 846768000416923684) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080579607) (lf 1409059) (lf 2080579607) (lf 2080579607)) (node (lf 34638576115755) (lf 116007603994632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 747672308155727880) (lf 1728711) (lf 1728711)) (node (lf 9372081034555501134010) (lf 7674701312056231444522) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 1098992670905106512) (lf 11208302727)) (node (lf 1351843) (lf 7822176175558769311768) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 14161510560) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1044938477173276686) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 3391821) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342104577679573002) (lf 837764099294576670) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893214411) (lf 1044951123436044330) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 936839992696242214) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 139650057355316) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523123217) (lf 1062965523690389572) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549875) (lf 7231925407792333471780) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988180) (lf 13690830883) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 116009215295500) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 936823494652919816) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527037) (lf 104466221613104) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 936852088532107314) (lf 1106053)) (node (lf 3959660571) (lf 7526956208386795044880) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 950350790370050062) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 7674485122781442850828) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412490009117514285188) (lf 9298113859841822457880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 1004400584444756004) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 765693304271880212) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3391835) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 11544100904) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 103366039068722) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 12617777208) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013756563) (lf 10939990040) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 139651399532616) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64327403610133) (lf 846753704886501384) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023667) (lf 9002866882067200196644) (lf 2023667) (lf 2023667)))) (node (node (node (lf 872488965) (lf 3178765) (lf 129754989428792) (lf 872488965)) (node (lf 10551960982613777399822) (lf 98965710602256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 950350790772703252) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 76969572433932) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3277113) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 1409052) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 1099000915631702052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 936830091722686484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3342697) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040583311) (lf 112161460944936) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 116012436029496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 1044949473497514064) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108257235091) (lf 1597468) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544167936022) (lf 1004384089891045384) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 974937) (lf 103364831543304) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 7674701309857208188966) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 936853188714823742) (lf 11074183301)) (node (lf 106113677910161) (lf 756688302966538264) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115624304800) (lf 122606553661476) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 87970460073998) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3227973) (lf 5033517067) (lf 5033517067)) (node (lf 57728185999369) (lf 13690830876) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 1071972720931880998) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 90170691289124) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 3342709) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816485367955) (lf 13825835086) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 129757338894444) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 6567806592340562624548) (lf 16577880243) (lf 16577880243))) (node (node (lf 188423) (lf 12080021539) (lf 188423) (lf 188423)) (node (lf 11584834533905444192282) (lf 950363984107126792) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 208915598884972) (lf 1044932977064558640) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 1099008064067895404) (lf 13355835527)) (node (lf 1351717) (lf 954857689203769368) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 116011631378500) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 765699907515662356) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3440975) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550774955) (lf 6862999530218191224862) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1098994318964588586) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 93469226237994) (lf 8389501005) (lf 8389501005))) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638464533) (lf 112162668904506) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1044951125986181200) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 8781451909986754379812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 13826023502) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 950352989259120652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 855787292420718600) (lf 680011) (lf 680011)) (node (lf 14093884496544902398014) (lf 129754989428784) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 8707718984583891894322) (lf 1597573)) (node (lf 12550660251) (lf 756683904920027152) (lf 12550660251) (lf 12550660251)) (node (lf 4362592287) (lf 116008006647822) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 6567707499954620760076) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454791) (lf 3309873) (lf 92918464454791) (lf 92918464454791)) (node (lf 6912548903) (lf 837756396002066460) (lf 6912548903) (lf 6912548903)) (node (lf 13893165191) (lf 122608164306980) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 103364025516052) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3539291) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 7084387486198430908456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 950367285460631602) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 127554087092280) (lf 17114718443) (lf 17114718443))) (node (node (lf 46730922074131) (lf 107212987154460) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857884217955877012) (lf 139651667968076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 639585917098639368) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 103365233475622) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 1062953972912341048) (lf 2483134469)) (node (lf 88521357615247) (lf 105562780467216) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 950357387842568212) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 936825693676109836) (lf 827459) (lf 827459))) (node (node (lf 7379382255801213173892) (lf 3506491) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 864793387331960860) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 950357389050527782) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 855787293226024980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480971) (lf 3342701) (lf 10671480971) (lf 10671480971)) (node (lf 130854635782286) (lf 139649252048936) (lf 130854635782286) (lf 130854635782286)) (node (lf 43435743043599) (lf 134154579509304) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047094321) (lf 1062977066146562152) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136316053) (lf 94568940027934) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 1004392885984198664) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 1098966279136378888) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 103365501911082) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1105927) (lf 3522841) (lf 1098982775300456510) (lf 1105927)) (node (lf 105563922088088) (lf 10200776728) (lf 105563922088088) (lf 105563922088088)) (node (lf 1614019) (lf 122606956314666) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 103363622862862) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 16912449564) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 116009885696042) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 855774099891798052) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 837768498751226002) (lf 102266661453876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8781650092566125297806) (lf 1004417078864248894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329415253) (lf 90163711967268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 12482723875) (lf 10671546515) (lf 10671546515)) (node (lf 11585104749883086422042) (lf 1004417075240370184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023575) (lf 855758700152225800) (lf 2023575) (lf 2023575)) (node (lf 16980599021) (lf 12616925232) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1122313) (lf 3260709) (lf 8781695128555888640080) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 7822230218754297856024) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 127558315409512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 103364831641620) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461066) (lf 3375445) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129205167038635) (lf 102265185058846) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 14965735472) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 12617777200) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 720655664502898824) (lf 107212047613968) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716797751741530132) (lf 139650460008506) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912724066449) (lf 1062977069569114216) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549813) (lf 936838887815708708) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280490633) (lf 14228676692) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187765) (lf 116011094343692) (lf 106115557187765) (lf 106115557187765)) (node (lf 614427) (lf 1062952875280138248) (lf 614427) (lf 614427)) (node (lf 17114816759) (lf 1044949469739221040) (lf 17114816759) (lf 17114816759)))))) (node (node (node (node (node (lf 155653) (lf 17114718399) (lf 1071986461069115440) (lf 155653)) (node (lf 972861642219094152) (lf 16912769148) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557138605) (lf 1044957718492545036) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810635) (lf 8707800026287440527368) (lf 1810635) (lf 1810635))) (node (node (lf 40133852209157) (lf 3227943) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517145063557) (lf 7822284261949826400280) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 134154579869812) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1098966279941685268) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3539285) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 122609505796144) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135037413930598604) (lf 129753110380592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 1144021517400522768) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1071986467847127148) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 855787294299766820) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8781713126461723738162) (lf 1204363)) (node (lf 156132597514260) (lf 86871082516496) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823216705567) (lf 1004417075643023374) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 87970325921804) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 84122371432581) (lf 3424565) (lf 84122371432581) (lf 84122371432581)) (node (lf 127004935774343) (lf 918826688060915740) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 1044951123033391140) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 801722101290909716) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593097067841052682) (lf 3228003) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040419495) (lf 7822284270745919422504) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 1098994319501459506) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 107764757299268) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 102265520603164) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228325415) (lf 139652204838996) (lf 4228325415) (lf 4228325415)) (node (lf 134704470204565) (lf 666607515399782408) (lf 134704470204565) (lf 134704470204565)) (node (lf 1908953) (lf 103365233541158) (lf 1908953) (lf 1908953)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 1062963868517138488) (lf 9463472261)) (node (lf 8191075032088930599054) (lf 112159850332176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028272) (lf 1044951121959649300) (lf 175926223028272) (lf 175926223028272)) (node (lf 942147) (lf 1098955282677432332) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3440961) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 918839882200645660) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 950363986120392742) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 8781587009179482718228) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892837519) (lf 3457393) (lf 13892837519) (lf 13892837519)) (node (lf 4362477585) (lf 12483657786) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929432590) (lf 122608701374532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657384043480219696) (lf 747687701318516772) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 954862087049461892) (lf 918841537642201128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953443865) (lf 116007603929096) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 846766899026231304) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 936852087995236394) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 1044949475376562256) (lf 4764852231)) (node (lf 319523) (lf 6641584554839210524696) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 14161281080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 103363622928398) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3539273) (lf 13624500363) (lf 13624500363)) (node (lf 127554691563656) (lf 92369580261406) (lf 127554691563656) (lf 127554691563656)) (node (lf 5167996939) (lf 1004410480452206634) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 91270202916902) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605734408) (lf 3473789) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1071972722542493758) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101522781798452) (lf 801730897383931940) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 1098994316682887176) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937)) (node (lf 16980484317) (lf 129749620293680) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 548875) (lf 2089153) (lf 1062947375842525234) (lf 548875)) (node (lf 2080612379) (lf 17047249022) (lf 2080612379) (lf 2080612379)) (node (lf 1135012671898730668) (lf 116009215311886) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056415) (lf 639588116121894924) (lf 2056415) (lf 2056415))) (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436549) (lf 112160387203096) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302181895) (lf 950352990869733412) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 7674584206371291693076) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3490135) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 138549069316126) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 134154579509296) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 103366039699506) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 810737553325326360) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 113263120072776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 5239505895649074839560) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 1071960076413943844) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3227913) (lf 107764756545592) (lf 1597587)) (node (lf 1302559) (lf 918828891647868944) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1071979316391034894) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 6567779557548658819084) (lf 778271) (lf 778271))) (node (node (lf 110511187370117) (lf 3506487) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663461) (lf 1144006672784883740) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 1071972720797663268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 103364025581588) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3457383) (lf 9731956875) (lf 9731956875)) (node (lf 12819161231) (lf 7527172394363048755240) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 116011227922488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 130854501482606) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 286748) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544570687510) (lf 116009886015530) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9002984002601856041108) (lf 747685508200841224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615723) (lf 936852087726800934) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 1071986461069115448) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 9298113855443775946768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575613) (lf 1071972719723921428) (lf 12953575613) (lf 12953575613)) (node (lf 1990885) (lf 1071960074803331084) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 31339370061833) (lf 1135012667535654940) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 1044951123167608870) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 8781713109969049321492) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 3178869) (lf 26939175854093) (lf 26939175854093)) (node (lf 3557187603) (lf 954875282731991116) (lf 3557187603) (lf 3557187603)) (node (lf 131405666967695) (lf 127557510332520) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 7674593222366639472676) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 1409187) (lf 1677910023) (lf 1677910023)) (node (lf 67624193450027) (lf 122604673761288) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023635) (lf 747672308692598792) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 97860293378096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 1062977068025610344) (lf 13355786375)) (node (lf 1368227) (lf 92369177608216) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 14966816928) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1062952875682791438) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 1342130966965346338) (lf 918828892587393054) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772262603) (lf 1044957720505810986) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 1044926383753330726) (lf 8389501035) (lf 8389501035))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 1062972120760156228) (lf 5436465169) (lf 5436465169)) (node (lf 16443662549) (lf 7674647265562168016932) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988168) (lf 13690830915) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 122606285062156) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777865) (lf 1044909887320424456) (lf 1777865) (lf 1777865)) (node (lf 9335178535360133824700) (lf 107764756545584) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1044938479589195826) (lf 1138821)) (node (lf 3959676955) (lf 83572547584016) (lf 3959676955) (lf 3959676955)) (node (lf 4362592315) (lf 950352989393338382) (lf 4362592315) (lf 4362592315)) (node (lf 1728667) (lf 8781289767206029213708) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3178801) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412526037914533249156) (lf 138548666662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 116009483042852) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 9002776801278559600660) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3440987) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884109) (lf 7822230227550390878248) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 116011094655026) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735143) (lf 104464342564920) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 113263388508236) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 7010393326728413020168) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089207) (lf 8560226089090658467876) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 130854501072952) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 102264245534736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 950352989795991572) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 103363488645132) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3359035) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061863) (lf 864790088797028380) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 950352991003951142) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1062930883168108564) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 3178861) (lf 10671497359) (lf 10671497359)) (node (lf 104465014505614) (lf 113260972589096) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854109071898083468) (lf 127557509644344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 1062963872007028816) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136283283) (lf 138551552344092) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 116009215262728) (lf 4362543157) (lf 4362543157)) (node (lf 729111) (lf 855771899257929736) (lf 729111) (lf 729111)) (node (lf 8255332411) (lf 8781505954281794551846) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 1044939579771912254) (lf 13221666949)) (node (lf 106113677861009) (lf 837753097467166744) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 116009618112550) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 103364831592462) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 13825064988) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1098994318696153126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 801730904363253796) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398543) (lf 3252619) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213615283) (lf 14228488276) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532684431) (lf 130856045215854) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 765702100364902436) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 12080930868) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 1004407179635572744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826967) (lf 7674611221371986198536) (lf 1826967) (lf 1826967)) (node (lf 1711436586065756268) (lf 1062947375842476080) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 8781587032269226901566) (lf 11208417415)) (node (lf 10773132748219717271556) (lf 11543969816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377247941) (lf 122608701145156) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 87970862727188) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 8634004080183119200394) (lf 1099000916034355242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 103365502828586) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 113262180548666) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 1062965524495695952) (lf 114912858317001) (lf 114912858317001)) (node (lf 134706483601589) (lf 9002812838871671652388) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88520954929289) (lf 14227767331) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227824150619963546) (lf 122604942131212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007699) (lf 882808890184990728) (lf 1007699) (lf 1007699)) (node (lf 14093884496544365527102) (lf 130854501072944) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 9002893911361545863218) (lf 1138823)) (node (lf 12550627475) (lf 900799095143366672) (lf 12550627475) (lf 12550627475)) (node (lf 8523358271) (lf 116011094360078) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 666609714423037964) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 3162419) (lf 110510650499207) (lf 110510650499207)) (node (lf 6912532487) (lf 10603446300) (lf 6912532487) (lf 6912532487)) (node (lf 8486430125394151096454) (lf 950363985986175012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 1044916484390125588) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877763674252) (lf 102265856147496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960662733) (lf 950373882530496562) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943823) (lf 129753110380600) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 92369915805724) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319459988) (lf 116562057658446) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311307415701) (lf 846754804398145544) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023669) (lf 936839987327270950) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1071961172301299768) (lf 4630618117)) (node (lf 105014166282395) (lf 9298023783451228373008) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356228145) (lf 116008409301012) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 1098955282677366796) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3522875) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 954865381221548060) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 116009617260582) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 936852086518841364) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 130854635749518) (lf 9372080988917983051816) (lf 130854635749518) (lf 130854635749518)) (node (lf 61028197556239) (lf 134155384815672) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657385143260479568) (lf 1071984265401319528) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136283269) (lf 837759151492251678) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 950350789967396872) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 6125057697579801018376) (lf 974871) (lf 974871)) (node (lf 16980599019) (lf 801734195918815274) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 936856487249707076) (lf 1006706695)) (node (lf 105563922088080) (lf 1134990677302804504) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 14161281072) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 855761998687109134) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3293511) (lf 10403045515) (lf 10403045515)) (node (lf 92919873962120) (lf 17046683676) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262142083443769480) (lf 116011094589482) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 936838893184614436) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398537) (lf 3375485) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376486105250) (lf 7822284277342989189172) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8781650092566125265038) (lf 1044951124778221630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415221) (lf 103365099257892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546503) (lf 12483584058) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124557991190806554) (lf 1044951121154342920) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002143725928598) (lf 882780298319101960) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980598973) (lf 104457765847088) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 8781713142954398154832) (lf 13745036271623)) (node (lf 10773348927598900822020) (lf 98966247473176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 129756533358700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 855771900063236116) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12550758539) (lf 9297996769550045495326) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 14161510448) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 104464342564912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 878300893047848976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363716797751741415444) (lf 109964048269376) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912791199944) (lf 1062977070374420584) (lf 114912791199944) (lf 114912791199944)) (node (lf 16443547861) (lf 1044925280483213348) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307817394313) (lf 1135023665269669972) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557187757) (lf 122608164110348) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007643) (lf 1071960074534895624) (lf 1007643) (lf 1007643)) (node (lf 17114816751) (lf 1062963868517138480) (lf 17114816751) (lf 17114816751)))))) (node (node (node (node (node (lf 90119) (lf 140204578889919) (lf 103366038847538) (lf 90119)) (node (lf 972865490711134344) (lf 16912449603) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139101174472885) (lf 1062972117002059788) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056413) (lf 8781587002582412951560) (lf 2056413) (lf 2056413))) (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 134155385176180) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 6567779561946705330196) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 12248998395249496195084) (lf 127558314950704) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1135037413930598572) (lf 130852622024752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 734173610880778264) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 138551351017536) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 1099008065611399276) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 936852087592583204) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335435) (lf 3547567) (lf 9003074055346641010738) (lf 1335435)) (node (lf 156132597514252) (lf 7084306408210998558736) (lf 156132597514252) (lf 156132597514252)) (node (lf 8523341855) (lf 1044957718626762766) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 103364831576076) (lf 1826911) (lf 1826911))) (node (node (lf 92918464454789) (lf 3359031) (lf 92918464454789) (lf 92918464454789)) (node (lf 15503515783) (lf 954855485616750620) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1044957720103157796) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 846774596413046804) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593097067841052678) (lf 3260771) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12819193999) (lf 105564391079976) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 1099000916571226162) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 114361827065936) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46730922074117) (lf 107214866432028) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228325399) (lf 139654889193596) (lf 4228325399) (lf 4228325399)) (node (lf 9003002018649834406084) (lf 7674512142180183867400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135256306680024) (lf 936839987327336486) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 1098992666072973368) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 9298077826646756917264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 1044957719029415956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 936852085981970444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3473729) (lf 1006739467) (lf 1006739467)) (node (lf 31338833158153) (lf 927847081589604380) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 950367284655325222) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 9002947938064399990804) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 1144016571477246010) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858300615) (lf 114361826435152) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 6567788577942053109796) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813060) (lf 11275624488) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710483300376) (lf 122604673695752) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2023641) (lf 7674584199774221926408) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 1044938479052324906) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 1062963873886077008) (lf 9597689991)) (node (lf 352291) (lf 7084306412609045069848) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 14966587448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 855787292823371790) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9297915704756752678942) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 950373881993625642) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 91270202982438) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 116560312827956) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523155985) (lf 1071979319612260414) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724904574675183108148) (lf 846774597486788644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 1099000913752653832) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368585) (lf 9002812823478508863496) (lf 14564368585) (lf 14564368585)) (node (lf 16980484285) (lf 130849266139184) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 548883) (lf 2072769) (lf 1098976173398360114) (lf 548883)) (node (lf 1946378259) (lf 1144052856904466556) (lf 1946378259) (lf 1946378259)) (node (lf 1135011022429913260) (lf 122606285078542) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826971) (lf 846754804666581004) (lf 1826971) (lf 1826971))) (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 113259898847256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912794631) (lf 122606552743972) (lf 6912794631) (lf 6912794631)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3539287) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 139648580960286) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 116010422566962) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 936846589766008882) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013707411) (lf 878300893584719896) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 720652915320127496) (lf 1728659) (lf 1728659)) (node (lf 1040503) (lf 1098981674178215972) (lf 1040503) (lf 1040503)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 114361826410552) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 11543904272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 116009215361044) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 738667308461096972) (lf 1827023) (lf 1827023))) (node (node (lf 110512261111941) (lf 3522871) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174565) (lf 112161729380380) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 1071979317867429924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 855765297222058004) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583335) (lf 109962437656616) (lf 16040583335) (lf 16040583335)) (node (lf 8707800064226900869260) (lf 122608297689144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944145) (lf 134153036365940) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840614172431630340) (lf 1335324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512781245633052694) (lf 1004380791356112904) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 9003002017000365523092) (lf 87970057420808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 1044938478783889446) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 1099008059235991608) (lf 11074117765)) (node (lf 88521357598865) (lf 138548129792016) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575585) (lf 1098994317488193556) (lf 12953575585) (lf 12953575585)) (node (lf 1876163) (lf 7674701295563557027852) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 57728186064937) (lf 1144019866924613660) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013001) (lf 1044957720237375526) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 9003074038853966594068) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3228021) (lf 44531361898509) (lf 44531361898509)) (node (lf 7718002739) (lf 13691617356) (lf 7718002739) (lf 7718002739)) (node (lf 131405532717255) (lf 127558315638888) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 204823) (lf 1409091) (lf 204823) (lf 204823)) (node (lf 32439015923739) (lf 116011094310920) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728663) (lf 846767998537875464) (lf 1728663) (lf 1728663)) (node (lf 1711436586065756268) (lf 103366038798384) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 1071984267280367720) (lf 10134610055)) (node (lf 1400995) (lf 810742501127651352) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 116011228725310) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 8781587005880947834894) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3359055) (lf 15944059559941) (lf 15944059559941)) (node (lf 1342130965958639626) (lf 11544018974) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13758980235) (lf 1062965521945559082) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1062940782262845478) (lf 8389501029) (lf 8389501029))) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 9371810782835944980538) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 1071972722945146948) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 8560090981101837107236) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573028832560971784) (lf 13691805772) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001260109995) (lf 1004392886252634124) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 1062924286098341896) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 114361826410544) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1071960077353467954) (lf 1204357)) (node (lf 10671579283) (lf 9297843639466133225488) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 122605076348942) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 720657313635139596) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869320014209028) (lf 3211569) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 122606552809508) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 801722100888240148) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891648401540) (lf 3473755) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846771849111306380) (lf 98967321215016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 122608164421682) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 107762877497400) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 116561923440716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12544182333624451366932) (lf 7674476113383164837896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 9002947946860493013028) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 134153036005432) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 9371783738148436525072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 1004396185324437524) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 855760899175481356) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 12080021532) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 116009617195046) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 1071938082557067284) (lf 7047274537) (lf 7047274537))) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635782310) (lf 116559507521576) (lf 130854635782310) (lf 130854635782310)) (node (lf 1695823) (lf 129756532932664) (lf 1695823) (lf 1695823)) (node (lf 7315726385) (lf 1071971071261786192) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190661) (lf 139648916504604) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 122606285029384) (lf 3825639465) (lf 3825639465)) (node (lf 680007) (lf 936836692550746120) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 8560226090190170095654) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 1062953978281427006) (lf 13221798021)) (node (lf 864779649745617040) (lf 864774695634042904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 565315) (lf 122606687879206) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 936836692953399310) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3293509) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402149) (lf 14227767324) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 116009885630506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 90170691354660) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602810945683) (lf 16912842876) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297862) (lf 130856850522222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 9002776810074652622884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 12080144436) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 950367282642059272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023623) (lf 74770549178376) (lf 2023623) (lf 2023623)) (node (lf 208915598835820) (lf 1071954575231434800) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 9003074061943710777406) (lf 13356032135)) (node (lf 10773348927599102173218) (lf 7084360455804573614104) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111747289221) (lf 122609506451536) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 801728704534691860) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3490127) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 7084387480700872769566) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 116010422517808) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1044928582776586282) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114909770817677) (lf 3539327) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864341) (lf 116560715481146) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858316945) (lf 1062972121565462608) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549861) (lf 103365099323428) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 14228414548) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224218816401005428890) (lf 116007872430092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 679963) (lf 936852085713534984) (lf 679963) (lf 679963)) (node (lf 14093884494345342271550) (lf 936853181466918960) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 9002947954557074407474) (lf 1204359)) (node (lf 12550627467) (lf 9663905808) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 122608164126734) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 8781316788803793485836) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325703) (lf 3227955) (lf 92919001325703) (lf 92919001325703)) (node (lf 10847144904496058220550) (lf 1134993975837704220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 1004407181514620964) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1062930883168043028) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794823) (lf 3514795) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062952877763625100) (lf 9297996775047603634216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1044951123972915250) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452495) (lf 130852622024760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509587) (lf 107213658325020) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325427) (lf 138552290541646) (lf 4228325427) (lf 4228325427)) (node (lf 134705007206597) (lf 7010402333927667777544) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023657) (lf 1044926379994775590) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1098982770468175928) (lf 2483200005)) (node (lf 88521357582479) (lf 9371810759746200797200) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 116011094409236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 801717703244398604) (lf 843843) (lf 843843))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 12482723868) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 122606687027238) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 1062952876085444628) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480967) (lf 3375473) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 864790096044884020) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465414) (lf 116011228954686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260479536) (lf 1099005863165591656) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 810731505810817156) (lf 878304192522305566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825541145) (lf 1004393985495842824) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038938879508502) (lf 738665108900970504) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980598971) (lf 9002812842170206535722) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 1044942878306795588) (lf 2617319431)) (node (lf 864779649745617040) (lf 6198817661073102192664) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663171) (lf 14966587440) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 882783596853985294) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 127554691580068) (lf 1144052852273938460) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443753096) (lf 122608164356138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 1044925284241702948) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089970077883973778) (lf 105565196386356) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8781650092016033906830) (lf 1062953972912513086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300565) (lf 936838887815643172) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 711652314142883974) (lf 12482797626) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559987) (lf 1062965519663857672) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 936823494652854280) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 107756703383600) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 22541666164743) (lf 3326245) (lf 8781713156148537688168) (lf 22541666164743)) (node (lf 99517413531813) (lf 7379535382582227583000) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 129757338665068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 882793497827508244) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797112474236461060) (lf 3424597) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15772115115) (lf 9371783745845017919518) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 14966816816) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 107762877497392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936836693155233932) (lf 918841536031588368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103915996995749) (lf 7822338327135587500096) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912791199888) (lf 1071984268823871592) (lf 114912791199888) (lf 114912791199888)) (node (lf 16443547829) (lf 1062939679261130788) (lf 16443547829) (lf 16443547829))) (node (node (lf 720660063086346376) (lf 1135023667417153620) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399665325) (lf 1004407179904008204) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844098957338) (lf 7674701293364533772296) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 17114816703) (lf 1071971067906097200) (lf 17114816703) (lf 17114816703)))))))
set_option maxRecDepth 524288 in
private def p37620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28b240cc95b10690a76588829d221637446ea82ab1116206444190c722050a766f5910b1ba23754133863d0c7e1a7c70390e907420a741d28de51bfe44f4446881d103637dc18791371b2e06140c780cb002200e46d3513da2163754133913ca1d3374434f8e07162237ac874804f050a28ac19990f4a1d309ac58882e30d060a5c8748dd0a27b0bbc0679102945b0bbc3688a2ca277223444290c6a26f2c4413f8dd104d60d6c1ef91371bfd44be2288db69027204c008510ba27637fc897910b21d337ac1d090e8a26b05341a3510ba21609ac89a8683052e013c5158327227637fa515cd970d9e377c6d0817d029a28aa89dcb11226a0b5c89ccdd1226f0e946f551359622377c70182e3064a4342891c3a500c637fc891829e902f205c00851338d121c1a898c265053e0eac0318dff064e3682891c69f224544be1908dd0a25b255449b448388b6149c241512b88ae19dc2ca8468a2530e7c6f5512784d6014c1c58296a24b148c288861c96232c446fb489d92b2227242dc1ed104f209c42d51238652381a890c6170a61447e3cf85dca23b01cc2ee511788b6120a87cc0770bb943de35186ca92a324f44a850cb865e37fa588d0f71c12377c1358bd921960e2c6d38deb21f2013c187829321b61a0c7008e030b2a0b3c8758b10a1f3432c1bf8de50716369c87b8e090d9e09ac6cb8039222e436c70084570cee165446a846909ee43e42818e050d121b74149870d002a100418050f99b2e445c86d8e0121ee382433b90cb0716369c2ca86cf06fe37943a48dd521f220544a68766a1f3032c865837f1bca09a46f5888922020bbc87c86d3074237fc703832f1ba123563a4881f91aa207c4a88766a22f432c1c58da706fe37940c390f71c121d241348deb0d9e0c0c1888dd51c0a1b4406582ef111a207444f835121f20e846ff8dd1065e4222865cddf222e1a0c34490caa22f43dc704911b1c0219dc22b826b05220a54181830f062200c40298dd51b2e38146d3826701961b44281859505de11a44448959119d43de346826b21ee442488b50cba196380a367c6cf1bd5443e18890ca945b442470246cfa23a379451686cf07920d9488f8e0906ee443c6d3511fa23a379451686cf07920d94135874f06b94476516834b0d9d441670391038666368249dc823127543fe4ac8880945b099c6ea910b04d2379413391031ba91b3e1b290ff04d61b3c344910905211b3e1b290ff2236380422b826b1c0a445c70486710d9e44148858dd5145a0a54018804f00a6365c6d380cb0a06433c87382f0945b38145168ddea23709ac02b868f052944663388457007a140c23487630de9441670283651bbe09ac1488a2d8d064412367ce0506ca377c13586cf0da2381c6ea910b21b60a3c700804f1b2e14bc19585031459445e7028ddf0e6e1e8470150ffa1fe37946f591171bee0c447028ddf0e6e380c16b83a11ba1221640e88849257191c411892aa22f0d94135836906d6369c70480530d1a0a5a88ac45d00e61554355849ca1a7434c6ea510d8da20bb287fd0ff1b4e09ac1b28053221a0a5c3269084a21b37ac8868ddf1bee0c441ef8e051bfe1cdc70182d7074a3742889c70522231b6436d861ca21b43fc6d3818f06ca4432887c18f221b09ac1ad510b860637da881c36504d6440c325864d1bee0f8c1b080250601440e1b2826b052e005400b90d306c2196c18050ff86ca440c87f8e0906ee37aa881d1031bd544261888df6a20f44041768d970da20c4c70251039bbe0ddc6fb8e090622381488182d7220b1cdc70151038f420b8a880c0cb05d543fe135874f0d1a0a5c00b835ea1fb220c87dc95b111543e61e590e9a1d2379287bc291071a37da87ac3a51bfd228640f88a0a19343246fb50f3a1ce20ca864c26b06fe4322878c45b00ae1a3c23f50ef8b22165470090ed88b6015c3478480a1d717a42d650e986fe37da873c9591111439602d82a88a6b0e846f2452f8a6a181429750e389de14c249cc6f501fa24e441cc91d1071438641b90df92aa234a86ec74f06c1436e13580570d1e0a4a86cc59514e5435e4aa8878a1ab19d401f827ca1a70f8c6fb50cda19a0a5a868c7311c0d433e41988cf01fa06b42344925903a249432350cd8d12432e39b8e04a1930f7c1ad835d002e193414b4a2d9b2e36840be814d14591c3e18a870b8e16192c38750c784ce018c14f50c592da21a2861c05f0d360a7a860c0e50c39428631790a0898f131c25b85dca17f42fc39d8739209142fe7f187351fc942f636f8726a1770fdc85cc7c90f8e199a85bd095049a137e10c802e89b3137c2e284d8a16b116c2d2868b09051b7e37086df0c3942ce2f78204a16317bc10350af92c223f2856c21901cd141e2718506a15713cc2af48f78c6217743fd861c900f18c42ee88070c39209641288f6a15306ec10250a78c5e124c27585750ab14296179833aa1471efc179840307e94286249855ca13f1efc3f6509d9b96375c15e8de0a13721a44b68852a13317c410350978fe60fce438891f12e9082610983d683ff08242e481fe87e30fcc30d83f0a12b076c10b824c8def1bdc37e8666a12718b4106908ca1231be437f8666a11f086c123437b86960dea846c41b2117074411850899c0e38143968ddea10f035c06d861ca10b063c1af508384c609e2840c04d0221) (ReplayFast.packedGroup 6 0x45024b5cda112d546264608440929f25544a751878c6610c484751858f861f0433351838b1a1f043ab50eb8b1243aa8c0c96d10d2424a8bfc6310f8a10d4404517d8b12187c2d5517b8b1216aa8bcc46b0b4d45de2bb84eb0a5945d633e8706a2e71bcc3eb51718b12169a8b7c18f06b545b60e781eaa2d7084c1125169844a459e6ef8854a2cb08340e589530461426e84d81eaa2c70774061c4970bb903060608013018545861a28444a2bf21a44b688c1088945763b6877d22b71c6c3908666a2b31dbc3bf8666a2af0694701c5871c054556789843d1df5454e3d787d0a2a30d2c808514f8be2080a8a6c3b907593816315886912d638128a5c219025609128a4c34b041138262f185871c1122be46688aea28f25b44b551438f564506315878f083a1fca89cc62b0f1e109c3f951318fe644be4b5896d1182110a894c2150f5e18b40e8834b08420f5c45b896110d608c2891c96112bd443e3168417042a08c2886c96311fe1662882c903123e259c3e850d3896623f647e896111c137fe2f88dfe91ff255c47f50b592be42264b0896e9c1316640f58e0791fa258442a4e05846216f43f94e038b32380647f895710c208926ffc25103ae080a6f5c5890efa1b7c3334de58ed61ddc3334871923e21c26efc96110bd375620d90931ba3110c6d3c8691b4325b44604d978f561f425ecc20d2126254e112892f90d2235e4b6885c9113075c8474279808609e2440c61f08d616a2357c6b10d5e177240ac26d0d62205243cc65b0cbe064c1b0485985ee199a387c91f10b10ba61748dff022e44a46f24529801a371c08b85291bc91c3644e887485d30ba40068dc71bbe0b046f542e9822e37940068dc704c60ba46e88321065e0cb46ea8e071b42442c446895510f21c32174c1171bca00346e385290e1e37540068dc705d2222c43a8da112b20ccc497470f822e37941948e070d3e44c4440895910ea045c6f2800d1b8e1c36174852986ce37aa174c00d1b8e098c13a82770062010c01f803b0cea19e47008da71b2e381470485272169045e0068dc704c637ac6ef82c1022e44bc8a0887512b222042948dd10e1a37fc1748dd5064e448c6d042e98e1a37fc2948dd1022e44bc8a0887512b237ac0068dc71bbe0b04174888b22091c3689c85298a5237fc08b912f228221d44ac8889001a371c1318321065e0cb48878dd48a53045c897914110ee256c44b887512b222246f5800d1b8e377c1608263087a0d1c2948d97029a368419883231c0e375436991468a53377c08b8deb087a44bc0068dc70582098c8a0887510ee21f44ac895b123a222444b88d7068e1c346ea85291b420cc470390890da61cc41778df71c06000c18a867d0f421f9c704870f228613dc293914d1b4d14a60a48117225e450443e891d11ae21d44ac888904e200346e3826317b22f6c0678df705de1b447028315022613dc29485271c02254c0878025210e1d541b14953801a371c021811704e2005c026835b1b4e0e0c8958e088e1b045c138832521121b7406c830d0601045e8698df7022e37fc6ef800d1b8e37ac21e83c90582098c5ec8bdb07ce0f94386914110ea21dc4ac895b1112225c880910d068e365c70281490a2a0c54089470d9bbe00346e38deb0582098c5ec8bdb06ca0dcc1ba8da71c12254c8a4827910ea25644449101221a0bb46cb8e050d9a145418a87eb0d0a1c328a4c00d1b8e2f645ed914aa28337dc6f5800d1b8e377c1609141229145368958e00822f0f7c6fb41138226005408b514b8cf619d47008e0500aa449485a5149801a371c131827704ea19e44a98e08a28f032c1775145831e06fa8a1c271031e0e041b0865b103945060068dc704c60e0c1c08e091b4e19e401f827aa27f17c489ec7950f4d44de3f3840ca25f37ac0068dc706e60dd46d38e0921bb09c486e510f9c0e3684885c6d3220d222e031826311160a7c31a863d04ee43a4883488b84c62204441895912b621d444582770c6e441a884c06f0bb943760c7838921b9441e06782eea20717b436487a6a1eb115c2818468a1df13dc07c50e9a1ce21d2868c91d11ad433687f88748a2b1454294861ca197063c02681bea10b149430e4b3f8da21bd2588c4570b2a119a515c2712109254e0068dc70062010c01f8e011b4e16940c781c4925f381c174c69f0da60ba241ac0c7029a03d2411c0550b4a071240ac07705510a7602a90b4801b37dc588800d053a0b5c41a400d853a442c6ea826b001a1b443698e051c0e1a2440a8297009e0cc45154815853a442c6ea800d0da6381c6f58df706fe37941cf90ca8d9f208c4a9400d9bee2c4414e82d71c06003434a8e071bbe09ac36783311456013c86646cf96220a7416b8e0306fe379400686951c0e44a4865400d9bee1b3c1bf800d1bc91b3e6f58ddf102a37fc21e8df70d9e44bc59f4815853a2c4416b8e031bbe0cbc868400d96220a7416b8e0322163754133838b071a369c70487490cd624bc40a888912420bbc0068646925f2c4414e82d71c0619ac15586cf125e253435d8767093e43ba864c21f043a00ba516c42907e120d6701910f1bbd20763f387068a6b016c017429d9ba237ac29a8deb1ba243d414e90c885d3099c4408889053e001c177429d853a4424844429da2163754133829d220e2074174913c903b442c6ea8267053a)) (q (ReplayFast.packedGroup 6 0x9de131827684fb098c13e45418c5215022ccc5870b311fce31587f2846f18b411b422f8c5a08ba11ac62d04691fd631587f48fe318ac3f847f98c561fe22a2c6290a8914fe314853e8a8718a42a1427b84c609ea13ac26304e922f646688bc9217247c48548db923e236a432c91f10c900464aa8010909b2554426482d92aa20b2458c955116124464ad8910902f256c40b48d192b6234243bc95b10ed1a864a386a091db251c4764847928e211a46ec95711b922964ab88a491cf2584473418992c20622475c96111d524264b68908916b25b445a48bf917e24ca46cc8bf11b1124648e849090832474420482f923a20ba459c93d1165213e49e884e922b256448a44e992b213a2409c959102520f64ac883c8e97252c3a546a1925a1a82323c9270c8d24564908646922724a432349119246191a2ffc91b0bfd243e48b85fe921b24542ff490b923217fa484c9110bfd239e48985fe8b7f243c2df48dd921616fa46dc90d0b7d212e48485be89d3239c274449191ba124240dc8db0921062642581888023206c00851e18f6608548f0524383a208c63168230a2f3179c30f9178a483075c12347f78c561fda8b7c27122dd44ae020912aa217099c88550ab8c5e42aa14bc26b052d0a56135829488f7116c23d448188b612023abc58d0ead06562c78194852709ac149428f84d60a3a154c26d055116be2c485ae8b5316242d445ad8b1216b227ac45f09e911f622d847c88ff116c23f45598c5e156224ec45d09390c0613783008ab718bc2ad45578c5e155a2aec62f0ab9157e317855e901318c44044dc7801a371a1b0c27106c10d8e138836286bf09c41af435b84e20d6a1aec27106b9092e319824a848b18cc122508f8c66423a123c633048d09263198248a3071e648c150958c66425291fc1d5040148f602580b8849b18cc126523b892a177291cc4930af2137291bc4eb0a6148d602280b8a46715ec26b52318c5e124c2ee522f8fde2042916c37706f23dda915d1b910d547461018207036646f28a5c633229544b625f85dca21b1d8c886486990d225b48e848d3a25a234a701c7631c05250e106918c91c71d0c4a188e2a21b161c88652299206259a913c20d0449489634186caa44701ec1a18164a21b1f440d6910c91fb23f42565221825604bc017521f83ae46a290ed16903cd257e4b0895f0fa1486e31681cb046144be0d2916a8b4f202c2d3429184d60a424b5c19722f5169e5a48b1307762d645a485a7225e2d12220c96b088148663de87bb0ccd485e304861b0fd948564ab88e2a3eb47d40f65213832e0e62433c8cd10cd4846106908a913f255444f520fa322079a906cd031f3a20542ee50898f6618ac211920c916f422445b520d8f1e1fca905c22510ba25b445a92098f66108c8a4520783ae18cc09a8181048a0264052821709bd469e2f591a6a40b042401745978b0e165a757c1a323ee112242bceaf10ad480e0d28e08a39718b48e551c99bbe230a8cbc4870961210e47788429287255c4a1508d8bd2465a2d3c5a7169208343168b130776423420d8341239148060d68224a3db0e548f683969c0706b470148218022247441051ff8776111a8d3c787234d47f633e8666a3f3072c0f545ab8b1218842d5508b8c5a109c84551f18b0e065c2cc51ed80a60a4a8f5c19701d2088a757c95723e1240e48f89029093233442448ef92da23ba0f7c6a30e4d079e0f785b503cd22268a3893e8b4f169c577485f868211222d3d1eb08022d045a4840116260f0442f8a75034610c44058b59083a34b475791ed0b92076c0e181bf0ef2188402a85a690bf2c4c5a483c10c6617c4218880b11122d641278a2f067e1124461896110be47e46d091fb8bfa08928fcc197035a465c5aa51f783d647d68c888c4a32f16248cb51798b1245e28f9c0f10ace0582440c589110125164a38944a3d7202c8f551f1918a11228f5cb59169247ac57751978ef2465a8f5c43123d547be1dd8442a3db086c319908f232a09328f5cb13083a0d047f551ad8bc646b28d3c5890c42469a8f4c1d70c66093c1228207040604ac8f4509d9f3e0b4c84e51e9836246f28f3c1a5044937463168dd0a21f16248d34da7882e072c2218da7221d479689188c2a3c7068c8cd916703d5478621290978c56425a898c62b2261477e8ee83970eea1e2433351dd837a06d401751db8426466a8ecc6210fd9475e0788222a3ab13ac30e51d38c3214ca8e8c85d044d473e432891f12cd425e84b8230a39b17ac10151cb846247266d38446a38f25ac22251c5832e08928e1c5eb22f947064b0885f044946fe05990b0a37b029404c802ea3771ebc88248a9915246e64b088b6914f25b445351b7890e241e4b689070b7d46d63cc879b0ccd46ce2fe91388b5717ac2d548cb919a232a8d8c97311eb251c47a51af868a11228d6c1a503d546363168427231946ae20a8442a35318cc21a908ea34f06ec2d551a588c614128d1c58d0c39468635486caa33f421c017519d8f5644e28cdc1a30449381604481e885231a0c14848d7841a1eac212822511ae38128ccc633233146363d5918d21154666215908ea32f18842d55195826a0982439c8cd10e5464e1d688ab92ae22aa8c8c95710ad463e3cb87930ccd46361f99138a31725844af87d2a25f1ecc6d04dd19ba208c26d0c41d225e) (q (ReplayFast.packedGroup 6 0x1a942ee534f8ade434a9a6c5e30bc22a229a5c68906260a5a9a4c4630b2d4d1e06782eaa68710a49a0c2f307e94cf61798316a6470bcc1fb52c785f6199a457c8af12ed464e844878f0846464a927c78f2327464c4b848a9839e0d2c211878f241222a41d650fba1f6225a8f1ce0b1b32055c72950f58772478a704c213044d244e87382ee9207068c99e4901a2d207a20e3c8651175070e0e38017038523ee8629210903705148534817839e1d8c9a047cf9bbe45aa3a5d153224621aa389c96710ca466a323c5e112011246410891283d7013c087418981be00ba03ecb49101e2d5403e8a7481071eac886407da6864c8c5598b4915de2d5c1298a2f010601f45a24083839e0694109916b22ae21843ac919111fe46b40f48597077e01ec0448461162643d45a5407d84a628bc0e789cf139606942c393230792203410d842b16b218ac3d5878f221a2d041fd808303124b1c3ac8599249e23ec47f8903011201f48a3890712c61fcc3f887cf073e1c5438987170dde1d2c248418996821eac0e78253139a161c99181eb1c12191c42988550eb206140c49347069247b41cb8395051a0702041c80d16b21eac886878f0c5610ac10d83c904a628bc0e789cf139606942c3820f0422191c96387590b32493c47d8083011201f48a38907102e1fc438a871710354b1e1df8b13145e073c2c3934710a623ec0f48089258e2d2a9a3c78f0c56451c48387f1090a1c4438b8b53028a1574126855f0b92176c27587a70d92160a323c78f0f56073c4e789cb03d63824429875b0ebe229c8a387f10e221c5438987170c8e2d4c450814506a20ebc14c833c92271c4c4895345864a2022899c6dd22654d0e5598b49101a2d64106918d16ad4d061dc8e08a67f0d54333533d877207aa99dc45f0c394ce61f987f6a66f1d8c8a953358bb60932999c6a30cfe199a456c8ad115621c4845c97121151b1e36086c70ccd4cc615082dca65f1a14996c6d70ccd4cae3928808a593046c9648542a6530bfc1fa5327823608ba963c07b03ca4b1c87a5325a1be119295cc21525714c8e5aa85e314e94c8613e871f91b221fa38cc71f0e32199a98fc68708fd4c7624e85dca3c307448f0531b8f5e242298cc763035a3b0298bc1d1233a4c563c788dd12e14b46968822ea62747cc3968508a6231a2c23d530f83a208ba45ec3d7117a25a2986c4ef0a654c2e34082e4a613035408753078f8a2022982c4930aad4c0e04f81d90401499e6ef912324cd4c062fc8508a5ff02c417252fd813e076496d52fb89c6242297cc7930ead4bde028847ca5eb176c10152f38c3214c2978c4810d0e14c2977c24d25db04ec09f802ea5d74a9c3f652e98f7e10043f652e7854201e2972c0b103fd4b8e2a281510e854b860eb92daa5bf17142ec8204a4d71e3c93549578e2e255a96ec6c50ccd4b6e2f88204a5b31a3c88b52d79e663bac1598edca5ab176c10352d383ae081a968c5bb0a814b3e142802ea59b108410a9242a5971e4c1ae52c98bf608ba963c4610b2d4b168a388ef0f561c5c3f885b90a894b0e03582dea583175c2af52bf8c2e1fb295ec8f512e61fda869c46321a6165a95dc7110fe14ae6212921aa56f014423f52b58eaa28aa914d2290f9d236e31581cf0f1e236c4ba87f0a56714fc8d887f0a563209c4b4524fa49e1662957c79510214ab60d487630b314aae3bc9170a553065c2d452a78c2e14ca952c5e70efa11c48b852a38a1223b443152a18d921b1423f529f80ce02ea94ec0bb2537007c0df529991ea21ba061c06f01854a5e3d59276a52b486430e51f18eb247c2949c7ab0fe14a4602580450a5d237e8a388dea51f13b4333528d85fa0fd28d9d0c5228e422e8d9908aa517086c1265289808e02ea943c025037d4a164138976a4ef109c93b9138a50716ec257496b8eb225aa2a9c6df0aa613d2940c4930ab124c6243854092232444498527f809611f293ec437049949ee3428706a4f313b430e527792ea21c411a52758272156a939c139030149c60e5820d045d48e605a85ed0d9248e2480c4630b2e1414476890091fb118c47e8596a4df14fc39e8949904a2522936c1db005d49ae3d587f2a4d318642af5267a3f61f42932c13502f5498e3798740a4c323744b887f8a4bf258c3e8525d8d6a1e9a92dc68b08fd49660ed8194a4af16bc878839ca4ab20844894117822e00341ca44918922244a929c68108fd49462f3917aa49f381c0f4524d82da029c490524b8dc60c02924c0570d1e0a5a923c4e30a7d49166ef919aa41b14148e8c5f90fa545968b8916380aa11fa85bd0b701f1441e2758558a2031bac29850f58bda1b2426d85d70f4d4396286861ca1ab14fc867c5fb0449430e38b853ea16f004441b4eaf8c6220426f5c047009616a24b6c06d0bb911d623a917092c3065c2d6495b80a616b24acc6eb0fa5255e3c787f092ab1d6437587ce9297159437985050a7e23bc47449479a0a483249ec76d1bd524ce22b90ce925b17ac8e8492987863aba493c62d22c923561b588d4924709b487249218c6642da13cc67b04f1247e3199162923b0994883491b8ce643d248cc2bf2185245e1339100919b098c86a42338c5a08ca1a8c26906a10a7e132829e85df099c17742eb84ce0baa178c26705e10bb613382ec88cb115c232446788ae119a234c45708d1) (ReplayFast.packedGroup 6 0x15fc0a4817702d6024402e8c0e818b3514021867b0dd6034439982ed0a42042c317863319d22f6c369910b05de309406293fc85db18bc31987330afa33a45ed86d322160bbc61280c501a7059c9fe40d19a8a127c23384650b0e189c66f86d322160bb4177800701a6034494b87330a1223a448483cd1a82307c1968cc280172ecc02885270d0e11fc61b873100152ece1b2827517ce09da005c68700a2149c23f8c470da6120c1b2863310ea21ec873884f05de0314001800b176606ec0888149068e10ec399825b18f63c1c2618bda986f0d943988c470da600d461b90e904e930de1b2803504ea21f44178731186e311e67684c30e6633a261bc49f00a20bbc062800701222f0e0a4811080170144293848308fe16440058bc3099633b2005c63305de031400581af03c204440a483470876096c6364be78cf219bc33d8669006200d401f8d450a4e11fc5d9829d1b063c1c5f34bb39766132c6234c0384c6226444a90d721ce09e413a8277000600d401f86690c6e19bc33c867518060c341778ce5186e33d429385a526a9300e6018d7c989721d487f832706420ca460b8cb91a162c860319296801f0d44007892a95c318c43198ae1084e2c8258dcb1b15c2107c5904c0397c2312c6c48d6d0b4a4f62600c063053d2fbe9db8874938b08cc5f78c01180627146578ca706324fe620293f8994f1a8c31786310dae1c9a4e2cca727f61c44317863306760cdc06a8071138a051a9fdc6310c66326c1ff8438a52f1a7c14f4ca7880a326a601c233194e323c39b8c0299570ffc1fa4c078df6199a601c23317de32ac18a8c9a980308cc5f7830919352cb6031869b053d27160b48c52846708cc181830517f908ce1198bfd165a08cc9fd827f05160a24135860f0c16175431986010b861014188837f071a0e2c12d825d180e06548bd80b3013205b40bc848101ce300c2988c01005e13f44e24b2da7f6175431985c3165a10141c588b0965b08cc5fe48b1840a096a119c30f19fe22c413f8b2d252e0854a028425046621cc4bb9088a80b18c459d529784fe18c459d830f062609fc307860d0c022c741fb83870fda074494b8b38a8031dec3f64b2d84fe5022458d40127f609fc4588173165a5014a04c63315c95016317811b1669500e319825c965b0c3c1898633280a0972458d401019e0c3c18993fb165a10ec4588149280522c69fd9401165a10ec067830f06260d94319940502a22f345f086d105de22344588259280f07841e354058876033ca01d0fb0da2354a596c63304ba0c3c189827f051618cc0bb810b04b617442ea85c3040a06ec9aa84d71aa62f446a58d45094a13f45965401861e337a9ffc19f00214ff60338146a1f743ec1a353fb97da0c3c63653f988123aba9fbc03b04e94fd687482ee915b074421388ad07654fce84a844f04894fc61b98f8ea7df10b49bb8f7501714fb60f9935881ef00f423290e101ed4fae01d9082a7d3131487850fba1f60bba9f3c8d910614f9606582ee91530ee44545377885a094c9bb53e384aa114a9f0c74f06bd4efe0228167277d4f7e2b2856917154f7636b8704a7b701a40f993d0a55717a431092aaa52b188c94a53d989961a040258480a7af063406e802ea7ab1c5c861878f2579410e2f580a5037208027a0c6c50f4d3cf63d382051e0f012c34084cb08fd3aae8228fe10e6e410a6e5c6dd0d120c1c3844dc99e823c1c39b8f3c822b0c1402781149b7f36fc7be8f4f057637226dfcdbf055e0b1c6e94dbf9bda0ac47d4410f8c42188c88b40278032009c0874dbd9b7e0b1415c82d11b7936fe6df82cb0566372a6dfceab1b7d4f4e00b81109b7336e477682b11dbd4f4602380bea79f0e749e6c18f06c54f2e00a802503814f26009801f03814f1e0fb80b8a78b0124807c68905253dd612882469d570afc7a24ea5804a0712743cea51d563dd41bb8e869d570dd41b98eaa9d4b403c75283791ec94f0e02681c4a78301449dfc0d502214ef606c8110a77709b413582e0a773014c02b85a8a76f439c17653b58bf214fa9d6d171275a45ea9d9c21b04b14ec679487311e594ebe8bd9171031e4eb602a81bea757181c30483f4a673109c99c9210a7530a8c35953a78926153426e53a58b0222042bf53a38bb207742ac93a189e600ba440c5e711014e7e2f384dca73b013402885a8a73704c40bd5221a712488295ac3f5256a0fc29ccc2a10669488691084dfa712092c12481dd09bd4e5e0968131005d4e56053809b005d4d2e027934aa72719341ae536f84a64dba9c8c6170a554e3e10d8248a71b17242ec84daa717126c0998558a713085c0ed8246a70f1c7c2325259842e49629c2c2f306394e0e2a6857ea7030114088537f85e60fc29bec7170fed4dee10e835ea6f31d541af526d83ba49b2861c56f09c6121c8615377826a09229bac0f11c2d426e0d285e3041a426a9b9d20923724dc64b79088a6df10b49b6c13504954dae216824aa36f18a48db5203839e480a9b4c3fd26854d9e08c80e910d321a4117521b841a486a9b2c6f326c14d8e0788226a6c31ebc3e948178352205a9afc4f50c394d761a58421202144168828598a6b71f0c40452ada1ae20da8ddc5e30ec646ec95653598316077a9abc68d052d426e0e5909b24354d5602a9116a4c3121c9305353899a12ec2ee53518d4e)))) (q (q (ReplayFast.packedGroup 6 0xb94364857c97ff0b6c024829297f310ec34d4bf585b23022300c60117fe2fe421e8bf48c0310ec30082ed197e100457b4cbf88763aba300c43b1a8218047574cb98162096a300cd01029a500c00583650c661f9c12d81e10c022f345ea8cb927ee00d4557c05d197e21f2300cd630c66096c305860102f202c46ad85310b4e14045574cbf905e023a65cc5d50c66170c200825b040a0e2c57b8c9e98bf317c21d86310c66319c636843d18e23abc657c4010871323e307860d26812dbe17b82f5054e2dbc1544c8b85ea00ba5e8c6ad05512f366808d2f059a2f525e3d3dd06752eee5e68bbb191e0b1c5e34bbb859a0b045dd4bcd99f6325c1618bcc80174fe45e8800a98ff134405e4bd1855633fc69582cf059a0ad46a78bd11812330a63dcd2f0582327a63bc43918e131d65f0827c989705b4a014c47877e426a61bc25d02e608125d7cbaf18bd0a9e32b82a7005d30b619c8c298d520aa2613c2a906712c0e035806706712bde318863317ce189e57b8627160530966128cfb191e0abc65c4c25984a322c1608cbe984b0ad41568c9698131aa45f4c06b05512efe36882ee975f315c15a8c6696572cac65c8bc70562323a595cb2b055a0adc5dd4b2b977e0b0c6454ae18296034e02e808e80172cac9fc800b01d2034c570831704fe18343079343175e3502595d3f901a6113c6364ae195c20bd406993f900160d945958be9191e340462593f697d310ec1b28c09089e2fa2604c62f0c66327c9fb8877112e44d41a38c230292055c0a3806717a92fa62298c53064e0c8419493f7181e315c6048c8296572b849fc80d3060e3504194844f18be31fc3968c8295d31e3c8f04ae1965618c43198ae115d21084570c0d327f21834307934316562b825d7c6310c662b842108ae988462ba2595c41305ea4fe4069827f08a62ebc5958c9a975f18bc319832305ba05b49fe4b2b86ca002c9fb8877112e21ec45993f901a6114c13f80e9063e0bd4306860f268610ec5958325175e0b945f4913519f6342c68394070c6609640bc872f1a09305e0a4825897d3305c613873118592ebe1b293f710ee225c43e882f107200ec16c8c2517d2305c5d78157068d2fa63198be904b1309616c85d50b8608140d881b704661e841ca4be9818e03a4317814902fa0d1c07c8bc709ee01740488bb3893e15f2595c2df194e0cf2069d3f9001603a459580d3062e2ecc1798be697672cac9fc800b01d20d9418b8be906520c9c6ab8c9b183e2ecc9fb8c09a19a2c825f4d3f91a810bb61768cfe81a72c9c5f48b2b27f2002c07483650c660c5c17982f501a6500c604825a846709c415082332799302613885d50b8602c410282dd031e06dc15083630467198401740d38c5e18cc6298c5f27ee21dc44b83470292055c06993fd04653016a018c7098071afc5f8c2a305bd2fa69fc800b01d22cac18f8bdb07292f9e20e86310c66105420d8afe97c34ab407a4bdb8c621f844084bb78c1e18343188633264610e2595cb2b04fe0a2413593f9001603a4307860d17b60fdc1c2835318da183c30585d50c66170c12d825d176e08140b680e7139200ba5edc2f316552ede2ea86330b86096c12e809904092dbe0118666965709fc58d93f90c6218cc21c8d40963718c43198b1b0c6218cc5b78ae3084a2caa5b7c6310c66105c20c8ae895ef109c2118af6938b017c94b462788422dba119c633029209745db40d38c6605240a6825d181d034636893e4818b033c177400ba7f22714119836519fe002c062803504ea21d487f80d101a60c7c6048ca70c4e3012069c233138a33fc00580c506ca00d413a887521fe21dc44b80d1061a034a34dc60d0c62180434d40d38c1a18c430080d3068e10ec34dd4011021034e0a88c1f0656355a068c07b04c60c6418b80d31aae329c170869b0dae329c31786310e4e1a4c06889190e76332c2908c5702ee15fa34dcca700f618bc2e885c30d3628a4085816902d6137463b93df16691a6e0a4815d0c6618bc06a814700b61b5c31887270d260a7c66585212705034e34d8d56818b002c67f89c504660d940628319062e355c0698ca71a9d034e5e8862f0c661a6c5f08bdb01aa034a5f0c62f0a4205d42bf4bdb8e7633a4612888b19951a6e36b862f0c621ab439340c5801627141b280c5061a30246538c050cde09dc43a90ff0c4f189c1928bf08c4f1a6c14f806306562fa2062c00b018a33fa068cccf1802309a062c62f0c62354c6ab87370dc61c9c3518d4e8017271467f8bfd00160c3406280d10e5a189c5f04bb399860c846a040d181a21cb45f040d182ea0342313c62f0e5a1cc4068858109a235f2176c43d1a55031618680c501a31ccc3968d76818b0d9401a827510fa20bc86880d9061a031424f80d105da05240b580910e5a017461442ed8c5e15fa068c0350c5e18cc27b810b0a360344048872d00b6017417640d1806a18bc319815101a209640f080930e5a016c176c1471851034663f8c750cea1192062c62f05da042c2c0400b86ca271467f8bfd180608cc18c8bb310ea21f487f90e721a220bc0058d450cf6010c06280d10c4e12946a5852105d9189e317863308ca13dc1768627029205440ae8c2501aa051c02d8071252e332a313c0910e66001c67483cd8da60bba176c62f0af9034603d862f0ba2170c24f84d70a42) (q (ReplayFast.packedGroup 6 0x4e369c6861ca8972e948d38b6a8f0b1a1c23d47738f0a1dcc3335441a1e2510423f538d8f8a4e341fa86e78dce13d2a24c5670a0d511e90a84aca88b159c2a0544385160c62a20c6870631111e4628446a87f0a0418d4cff835233faa1ec4e3129150ee2218dd1118617f48c554398af24282a1bc49b00f150d61738316921f23d4487543389c623bc48485b7248d50c604681eca85f013c9f6542d9eee401c1b68eac917b22f48a9542b8d5e0aa2a04c649281133ee330865d08be33eaa14c46316c1509e05b82e2a5b3015c96c530b88fa11ec878804b2615243646e890ca84b014c14a52738af249caa11c27f07394f3e9e78394a843063c1b0541f9222028c172541d828601e2a0dc26b04de0c5aa0cc421084e2deaa0bc2a30ccd505613f83168e8b1d144b2541386920f6aa08c27f063d494e2619252a81f1a1c36d8704a81b1a2414a540b8dba1c12a04c6530e09501e24b80a309b5501603380b8a0930c4c3854defa0923dfc1658deea09b3f9482487312099500e0289116a803072c99353fb8c9a196c38251058c5a44129fcc49709b94fce17992b4a7e30be41fa53ed8d1a0a52845c86d21154f3624d855ea78f0bcc19b52c3828600ba488c2e5258602ea1f7c39307de0c623d6c7ad12214ede03580bca76b156c2af84930b054e86342935ba7ba4d6c38253558c3a1b7c9aa538d8c621f1486083f4a6ab1c9427a5257a2f6179c92b534f84d60e4a9a1c743128a231a57fc41d082a2bfa8f2d1e508894a6694c8540a6470d04589531b883e37442fe9130a397085420b91caa61f4c043e952f59a1235ec3988d84a5bb0c043258296a55b11742c585dca5030404083802ea47f17ac0d9923ea4ef0d4c9314e3d8b82173c1004e199c7a165470c526383aa0652914c5c725e947b615382a8a3c3076403c51998d02445a8abc5710aca29224d4c96f23720f5a4a4c58711cd025e4d489ab005d02564a48742800302540008096a20b085498d50d3873a0e4c3a78362a19b04f4855507b88624e3a83cc5792501403e09c87250ab93e362b287409eeb1964136826f0cbe1c9c19b4eaba17e3aaa481c1cf12053a3e2f0934e9b7f074493b4dbd8bc2434a47ec5e111f90a9e13682a69b13011c9e34d8383b64fca274c37727e1116622c84e89a8318c46a04c0f8d16303a6bec1d71ee909e603493ec822b036408a426384c609e248dc03d1235359e0eb8d669aef0d548c14d718e2e4ed43fa4cb987ae22ec8dc887112de32e26b6c55d0ab6126c9d04745928a1d126b3c2512331154e243853e81c3187407085529ac701b425c849c9297138c4a54d579c0617f48864d4f843618cc3df86230c39352e10d82449a8b093c0eb8207229646f26a0c58b08ba17c4697c7950bb934ae829843d205d345e2af857c9a17178c4fd4d078852114a680c0b10d9533fe3b1910499f71f2c30e4cf583e61772676d0791ff61cb483d4ce99d0e3ae41b38e8e99cb36f46df4ccba71a42c265cc215193f10943f98c9b8b7a08c21f5c3eb0c39320e1098c0498f717a42d44c7783ae453a631c27f05c9316e0d68bd898af405c81a83671f19312e1ff8c3784fe0e52611d2290b31307e2b89262981f169424043d587fe0bcc145831687a70f542fe83d298131afc96e4c058bc6455a5f6c11b261d2f9e05b86c905c9034e0a880d297ab1e841724b478fc21c1a176c2ed00162d22241c0510d0e120a557c2990d35180604d933085db18041768c6c915b09c413783f68d371e3c45642ed8876180455785c30ba61e9c34d8ca71aae0bb465c81771a961ccc67f4601968e18025e6c6e90ccd246613289188e1b1c341a84601887618c431984390c012abe5ed869a8cd3013c807460199960bb421d836517ce2fb40f08bcd07160e3c0dd8c9b193e18046028669029231c40b9816917aa308c01a8aae8cd319a433d86790cea35c46c480510905301663d8d0097db10ec319825b17d92ff6341804f05252fb65f3843b0c6218cc63b4bcd8baa18cc2e18c37040522c60b9825c8c0310ec60242ed8c020bb44588c0f17da31c46368bcd065a2eba5e6cc6706ca0c9c199832d18b6320c62b86d327ca223486b93f718a60e841bf8c6295d743a49fb48b198120bb4300843b11622ff461148b1887622c45fe8d00916310ec31988b102da0972458c43b0016175431985c31162096c102838b15d522c621d85d50c66170c458800b179a2c4c1c582dd1d5e0cc43f38d670e5a358a604c2ed0c0210ec60f8c4b18123504307860d19d20e146724ce99896002c575cbbb16260cb416e42ed85da002c5758b47887618c4200881095d718c43198aeb15e2105c5a34aeb883e10645754ccb8876332a672c6310c6610e419383f699bf1d241a84ccf858a2c4a665caf71a81330e02e808f197f20b44464cb98876500a557caaf04f5317e1c687a697f327244e391bc8c0310ec62f860117fa2fe2657c7a107312ffe3418bfe993718cc318843b08712ff63188633195e20425fccc5f17fa2fe4344843b2806002c3198c9b197e012465c8292997f174c2e18c0907221e9a64dcd2b17f21a24135843b00162f6c5ff8c09070a47b468b82d70742330a604c5d50c66170c4584bfd98be34ac08c8bfd018e10eca01814900160d943178633193633fc01d82c116264fdc43e883901f213dc12d80b102fa) (ReplayFast.packedGroup 6 0x428e21890a299570bcc6555589863a0e2c18d55878786068cac2c78f083a5292ac1c7b32af956061e0885e917b1ebc45e557f8f5e0d2c45e557d877a368299ad335101155ee4108890a303460442e525b9bd6496aabcc105021a00ba8cac247232a09328aad1551e4544ee89d891c8e1b18dc320870d04f92f362c5858d0c22184c5e655779cf63cbc1bb8f12aa37546c40455758d021202062c6d10189207e2ca881f162131be6388c6f0bb93bd679183cb1de9515e44690d7113e515aa01c681280555ce36882f0aae31aa4ab746cf8d9e1d9aab7c815055201d42ee556d8852514aab5c30717fd55a676c8efb055a3ba2ab3c14f1c4555960c381aeaac719e41bc803f04f5558600a82f505250a7e14f800705dd557e9e093bf09ad55761de91aaaab7107c493516d877a45b29eac42727a955660eb82071a8a05bcaabc2170489555673c916f1e154b4647790c5041a4b42aa9c1d9049e04bc1224bfd861e2ff2aa8c49509b50e261c48a2aaa9f13c42af52bd8aca4af2aa6c18d044154c62149530aa9709ac13682dcaa77446c14a868309b554e612a80b303fd5036a9c953aa7cf19b4254800127ce1192147d40d063a0a3aaa4c5f12a8f081c1018067008e4f5aa30c26b28c20a52aa2c0492a871a0c14a55418b1e16240e2536b83ae09449b5553f8e9e0d72a9ec21503a2108411b5425872250929c6c05d0066052c04849198cda246423288d11105443e21a821b0f8a18c49c650198bd6443a7c7d0191f1e0d9c81b552998f61e2a96ec37f06060f8ca948361004a4b727becf5b1efa0ae47a4553b9da63b5c1678ede9d133a241b88f82aa7354e416282c11e3554e678182c91df154de357931c87631e3c1d855358346249aa99c403270954c61fe8452a5f716c429f51f38c524bea421c84323e554be0c681beaa5b16242c6878aaa5704d4126817d212a077494045398b6e14e4473531389c6159c08d80f1041a08bca3d886b10de23ac4239312aa53005c00a83e306060c0432d8360926719cc2818932aa4f15cc5be552588360744a91c20d22bd548646591aaa3d347a410b8d44aa3f0694493551d8286538221fc3b5087d546e36186bd2309546647790c50b7511d63be85e908e92bfe20d8afea81f1444a0753498bc24d226c1c2171b052dbe1368b6ea5c715b4971400f84d2003a499c03d126508ce0c7823297f302c45fc53a383b64e8a87ac1cf21e94c5e3159316927b24f48bc551789da1ba2a8ac77922f1544e1c395118e9e1e2a95dc4850b724aec2af4c9f842a451c86287b3193d1fde20f87170fed53760e894dca8f7046ca3d8542aa1f1e54a81550d8f2a542e3929502aa130ed42215507876a4c6aa82c6bd092a1352a81c433260d326e6e884430bfa257e4af88c28fef43148a387f50fee17f464d55018fea53fe38894cca9fb1a343c554fb8f5653e61da8da0a9ef0c74a068316a9eb02ec17154f3890214baa78c2a305c553be342878aa9db1bac9c254eb8f8e1f2460490b90f2e1e9a730c7ab0fa5384e70981571cc153a62c7858d06bd539e39294cca9cb1fdc2dc8d70a9c70bf407354e189d64f32a6fcc0905c9536604394d8a9bb1e3c84b54db8bd245f2a6cc3bf03d9521e2bc9486a9af13bc073533b8b164ceaa6ac1f705c5534e299852f09d61602a68c68b0a654d3e138934ea99f028485954cd827215dca65c4eb0ab5532638187eca57f14bc29885a5257d531e2c7858d06c5478615091e0a98b02dc85951d58c5e4752a61c4770b51530624c86b2a58704f496152c98bae01e22ddc11b259216ec2a254bf8686022c6f044b1811612c2a5ec4eb0aea4c128d1c6672172468a968c4e302364b428cfc5cf03b2467aa5dc2990e220ce2a5cc4990bb94af638b92bd248d52de1a483b2a5ab171c96a528da1924a3401754b58e2e2b1aa59c1a50b3152c600c802b037d52be2049422a95b065c11154ab89f625222d7d17b0b5e179c87854a98d0e445aa53c0350cea09eaa52d1312947525422154a1831e527e02981c4a93b4a040bd4c0f80aa303a92dc5a924b645eaa4dc62302161c0ca2e532b88264caa93bc1b124ed52661798334846b074420d8234a92f47148bd54959186377c8fd54938e663c62a48c289062d523e15b89c4a91b0d045545169a35a06948b4548b816a0602a44c8051e61521e249900ea90b09c413783f0a4a3188492851d98f0e4762257c4870ac612baa41c33b290301c4154547f8d0e1a148b8547d809a0702a3dc8f910e608baa3cc2f523b951de13f947585e60ffc18c51cfa39e1f4a883c577220d51ce9408316a21301cc884522ba4560f62526c067005d291e22291c9044d290e5268a4308c6291a93bc21d24ed51c60179281025a05ea978d2f10a5951be11291c9088951b605581b703fd4bde28d92f6a8d7011c0e0546984fe02c416e546786920f5aa32c099250205faa31c43312095186327802e920b0ffc482545f8eea1d5aa2ec4eb0aee14c2a2dc66f04f951662199452a8af0d4431c827ca8ab421c27a545387fe4dfa8afd15f04614c3e37980f10ae2089c431886711da25a4987510189d615dc88087d6a8a31ebc8f287d0904b20942a2454b8a961772a27d1cf044d5136179831a919344542ee4825904a2322951c0f125464d8a482c2f3275521262cc816110922412a22c4e32889))) (q (ReplayFast.packedGroup 6 0x1ebc704916b0fa600e406590f381f243cc5df437b86f6270c4d98661079200b49668ae92b4a37541b1886b141a27641dd8ddf2246202c4e489d1141209fc8b59153032e563a1bdc41506f545863e7896e86f70dec4cb8d41141a42244bb88cb23de2724b179161130558be127962ead2b1cb43e95693883226d24d5c96122d50dee1bd89aaa62b073c98a9088941f09fc4e449b58f661c5c3fa49abad26283c4da89b9211226ac4ba4a0fad26593cac18a0188b628049558a0ead23116cb485693ab162832b15d62b10c15a4650492ab13f526d622d801b005a00a40118097255626d24d5c865225e26ca1bdc37b039e0ef4b2689b286f70dec4d58213077a10548d588c1118622d46ef9123101627fc3d795951c12466c8a983d912271f4c1a780cb0da219c43b389131299497e1e2885e86f7116c95585e924be16b44d987590f0228243d7837b03462762b47c34b082a402292fc197077a26cc8b591c923550dee1de89d906f6229492f568d8f0206fab45c75922a55a263df933a99ff178c67f5687834a45b26a0c1d71a813e0e3c08f82acd717ac2d4533b8c66086c99d5411880a50427c1c5eb2cd533a67438ce906d20db47c1554585b65512701c5e11c055a16309860d0bb95a0e3109170ad0305dc08947658e9222844a88cdf0eca0f243e6840cacff121c231894aaa271a34a89567d8a360442b3dc4050639363e0a68d8eacf30ab44455393871a4fb28e6c1bb239924ae132869f12554dbe9c982949e97371415b8f4aa49710b41298633026a579c9bb936f2496185410c85c90bb655bc32986ad06020cea925c253026a579c9bb8335067a0864925562f83ae58bab3bc62323a926a63d989a8915f108c3c788af2111471e8e39088aceb0abc7f1567383964c6ab38d1dd2c0d453617383da915f22bc8a6566f887620429d2d1dd274945360e7834b229959b64068b48acd706ec2d656698376581ab33c1d7049e461ab32c41d23660ef48c454e5a28e23bc38b856d29c9598e2b883451e0159864748508acbf25749b2565d83ae04d4122565b81c24c1a702c5e51c094d5e9dc9356acb3161c2df553798122c4a905d0f92a6d48261068c049f57084c905492f841a489c4978230916f1e3c3d99209116e1fe27d0cfab1e920dbc7d043898e9e0e22b2bc6070dd13bb677682c91da13e9eb2b8fe11f4e0ab47bd5657acae3d7c15a8f4cacaf0abc1608f9cacab1d8c1db8faaa2cf459c0f44dc39bae37341568dc2aca70f0c73c529d808e4a72b28c0d52101593e1de81cf2c9b44bc8b391acac97008c01681df255959267d482c51f31591e2bd8530a9b3073ca6c564590e24b32b21d209042622ec43292009b7b02340d28dbcac8303c45a75151882a4542b1fc345149558f628d9252a56f1a0495b47698f9a1da2b1dc267019e0174409563987920d8a588c5eb22e121460208b108d9f1b3c4284cdf830e337ab1bc59511aa246ab1ac04b263d58ce3c9835e8e171f9c3854a8b8a06165454540bb893e02ea1f3c3e706fe1d541b05631871a4d5ab17c0b1213147fe19f91feac5b110c462962ba32245b2b14d2ed1241589e86d85acac4b19ec233871f8e3e098ab11c5b303d95886130825d03ae4a2a84dc41b077a426ab0fc1a5082e249ab0ed26d0bb9586e10a915eac3302c40bd5617890e15ac2a24cb799f233dc1d08cb6ac2b1cb439b8d7e8fe708348af84450b7a230446191471bbe47ec3f94597834a165ab09c2532bcd4e76008883f0241073602e81cd03d137ae09a9221273a37ac0bd561184a6114ab07c34904fe0e62b06c21b0c39582e13f933cac1323fc2fe925eac0f1e04a6d5605880a114a111c1a50445580e3ca9102a89303c4a245601a3ba45eaaffc6210c39352e0eb824f1a9557f60eb8431251557ee3bd95a0abf317c48f455f781560812afac781203157ce2f88d44abe31bac8e755efa6a21b2aaf6c363073157ae0588204abd301a4036911eabcf04d483d4447a322111a918c5ed246157960ea914eabc711bc05484d6a5d7188c38192eaabc3146c9e054258d1a50941f893ab070e1d3c88d9528abbf1a34a1255dd870a45baaedc5dd097e081a863c21b0f8a10d41fa429f8d3e1b4c14f491da1fe439c863863d1239210e27188430a81576633e8704abaf10dc0a288090c2e186c2af85d904995756a748a2b0eaa1872ae9c0b7216157460ea81b1229d573e8c88902ab9b15fc8bc8580ab97035c08855c986ce409aae3c27104de0fe2ae2c58d06c1570e0eb8244ab831cb43eb55bf900a0ce2aded3231691388e711814b1b5d56ee87080fcab7307644b65455a8aa1872adbc6d127ea233263ac67518e956d625e806d093956ce136826f0671467e0ea919ea6ab18c43fe9354ab6317948b655af90ce16faad6c6a526a2131cad5c5e9090156a60ea8362ab4f0864122532180864c842325037a06e3ab2916d22d06d60dd47b3522d9eee0dbc8035037a45a40daad2c3b51ba9568e127921eab43188c38192e8ab3f1c5c2b687ab183e24fc4779147248e56762dc87f0ab371e2c3d35599a16a4d92a1ac2131c120f640749434aa9355241254cb98f6608542128cb8ab2f1ecc21189a9869626a484455958f5e0822ac9c44d1fb9428e10d90a2ab23454c0cb83492b1f1d641cc558d84fe302416f558b8f5655f293cd2790ccd) (q (ReplayFast.packedGroup 6 0x339c2c480f501fe031c06685030c8e3054942c171149549a630885890c064bc423e4ce1874a3382908c36506ce53a466c4a4d808a162c2c780d5149947860fb81c0a39f16242c7947ca36331040f28bd2a28730fc0f28bcea26730e40f28bc4a1fb0dd4ae44c238bc6308a84ec6852a59410e2808d6aa06f13a41ef87f897172e2c2b88a408aa318bc2e585510c393b06308855689d340dc2748e8b06ea3b024e2c49f263d0fb636989c521fa0bba1f5c3ed07d53f0e40887a10fd93ede0c781c09c33386471c4edb9db63b4c21e8ed698eb00ec63a4919806e24627d4c03727cd399e0218e6695c300cc5704f9f813e47827ccc0432c493e5612a96188b2f178c2cb4b3f8cea2cfa234c67b08d13df6183913299bf0dc466f4f6182d65782428c5e329651b9e33b88508cd30c4c33440e581ca1b9a23ac61f08e93d7e31092be9e9f18a4a194f4d8026507a67dc58b19f53d261c58053037d11a6021846892cb1fc48d896168e971d2c96645098a1217ec2fc91cf26c514260788509254623b42fe89650fa53d1620b961a9d8b075c8219220925f07444974e678cf64e1c1314ded80a2120c293939f263d370e15b82b51b85378630f94c29ba7374c6f08f5f05723e526f0c2b3055a3fea6e9cfb71f3a0b147a6481f8cee207a6e6cde11b9a427416782cd1ba537366f08dcd1f320b447d44de19bc2399c15b82b91bd9399e6f08dd7057e3f8a6f0c2b5057a0aec6f04e4f8f420b261648e4f1efa0ad415e8f608593399cb2482c105923e7a733cf491e8a0b3c7a74e4f855a0accb3a4e218c6618742e782469be3407c7638369208d36a66f88da906d2379a70ec2850731386e70e8e2106d6386a6e4cdc91c9e1cb43988f3a9c9f3c143948f029c3f0db4b4f4635a10618d46004d71907a20ca6a7c49f0939342e39295d6948f02c496d49f3a6ca563a4e4c4370e4a0514aeb87fb266925e639281d7086e0514aeb824d0bae49a208fc0c7023e42da45bc5f104a24b4a42bc1c5005e0764496478d84fe0b7222ac71726710fbe0eb88b686f71884b44411d86f627843c68a0d08660dec3c68a0d101a27a41f789c313e6215c4d9811d2b4a276208ec9e1023a0ffc4e8411d93c220344f489c3136625e422d8455139218244e882f308362f6473390511f86065c020811f023a4d1c63d888d27fe27ea4e4c7c50c62117c2c5861d28c6274242bc78d141a0dec4f08795260e20344f483ef138600a40118147066226cc20d81d1041a548cad28dd1068227641de89c913a251a44cb478d87de270c4d9820d231a215c3c689e890af26cc1f789c310ae27ca507c4871ae1215e20f92110f1e21cc4bb937c87df0dec4f9801b08be162c014936d07de27844c18857132e3504506841d1366283c5048d4f13de04442b380f1086215fc7274a0f8f56450ca7d8da112de27641dd912313923984375947713a1215e9b6837b13c20fbc21d81e104c2215cac58a471419215e4d981e11306006c22f858b005a00a4b488a090b2206946a781c113de04449ba465d8bc6195e1de885722d90fbe4f489d113660dec4f0880d141a359c4cb936d130627cc00d845f0cba162c01686570e4e15b438b83ef1c3e03c44f78d4f1d0e28244fd81c11a161eac0d28ea102ae073c4ab928503d10fbe1fe89b3101a28346b389971306006c22f858b005a00a40888d4f1d0e28244fd81c11a161eac0d2910d1d8a276428f85211d424cec1f78343141d387e4c189f30ada26cc4cb801b005a39442bf8e8713f607040d28e1ea6db0dec9b689e12c2627a29b6d36d06f654ca9b6c9f326da093c4cb89b30f1e10741de81cf2c0a562cb485605a35a214c8a3937caa67579c4f0536d86f628344f08a478436291c4e85309816642ca916d62120f547ce2f684da97db08345f64d71883a35c28dfc6b9232d40f60858e8987fe582a743c45b003600b42f4861f22e25a3430f8c7a948f0bcc21987c50c62117c330858b005a18744828a4699d3042c381953298ef0d14a924a4786be0fe24d5c1970eb225f24bdc24f03ae25ea4c2c24f03ae46fa4bfc415148d25f68b5886712d2454a4bdc43726d922de127936c8a731ebc8f9437bad320dec4f485390f1b203c5044539941a14e445b837b13d22834211842d0f1a10144e8478d93e6197432b87270e2e416229cc78d132e27cc29c89c2916f1e34506899713b222a44d947f999d23a1c1b5836f1d1114e63c781cb084a08543d98629257244a4435887313b2377c4bb87f90a7222dc685965913f522de22d85e90f0226ac4d9478d93e618a422d85f12d3a5a8481e8633101a09440eb92ad0f1a31dc4bd898504261ecc211922d0ff222dc4b7897d1f06292c2c388e709c625fc22d801b08be1974327842d048e092cb0286092612203c3838532a45b20344c2871713e531deb50903d04a231dc0cb880d13e628344d987b30846084c844937329ca25bc4ec885d12ba46e44078a0907b21f4c11489d105ce1bac074967aa07b270cb4c92cd10e625dcb4d4fb59f6a0e8481e4f8fa45a3e3ab50c37b13d15a7e1b98f0aad3b5a74b4c8a0cad3b5a744ae837b13d21ecc4d982132112108c9b9896f13b246e44078a0926ca1f4c1ec89d113de1bac173810b2cf55a768a396992d374224506569986f620344f451f3a3e6597a6bec42d1af95a5e89183d92b1f) (ReplayFast.packedGroup 6 0x39a5fec26b01a635525f9cb7f14d20b6c01e80c9019609ac069867708ae1a0c1338c3f1aaa0e143698d1505de1d2444690df124a11943498bc1893e1b2a5bfca6901922dfc6948c3f070a34545fa83a119812dfe6a885950196246c4678b31a1ce2efa534c2db17fe118407486110b12180c1c5837f062210142998bf514d2343c6908c3b197633dc2818595056a2cc2534cbf514d2165461e83a1186529a6074860308c2184429982db0192032c2c48a6916622dfc1488341187129a627f85031aea34dc2688a6914f30e846684a6985b6235634191a0852319dc89588cf11aa439c5df8d36819316240648c8d19ba0a445348bff2a8a4f641878311071a0e2c1bf8ce317e633bc6798cdb186a336433b963694d303246468cdd0dce4bc2509c5cd0f4d1b9e2c685890d1a0e343f1878a8523336c5e08cdd019232342e785c117fa30d410281e5052233ac5098a6917e6013c1878c590dce58c453c837719e529a6509829119d603246468cdd19ae29a49248311257d29a666b8bc102ae284c1488ceb0192323466e8bfd186a07942e085cf040a0b342e58ce309b63ea4254850314f233bc1bb909d19e5284e14880c9191a33742e082978b9a317a148cbc10192323466e8bfd186a07942e085cf040a335c166826b0c2216342c585890c061a0c14b8a1305ae1aa4535866705220e34679859519c64b6487690db09861bec298429197e633740648c8d0c22180c148911b0622338c2998cef0a0629a25fec5890b1e014c1c581c49427338465a4297819232343418cdd009e0c3c5fe829705ae0dfc5098cb499cf05b4a024ccf8b12163c2e785c1038a081262cc5890b96170426d84dd0a364b6260ac5890b1e527a5d6c49f21d9284e1d08cd894231a343d34951809652a248cc1750635213e33e86ca81a71a8c06946e78b121b9a323c5950a062d32233c4a91231032666d80c919b9034e2c6858b0cfa4cb2064cc5919ae0324069817319c232d4022806b05821624323846719d60b649ec8b13017a338c18a84d11cce33bc27e8ce688cf119c39d8ce68c8f338465a806b008a05cc24f80bd05b233ac94f8ce30946339c233c647257d034e0648cd70b122f040698ceb08ce1b9e24f84a90956338c97b8ce688cf00d490882c104ea21f44178ce1196a1cc40f18cf106623052069cbc1006a0b049088ce1196a09b42c5858f04ea21f4868882f01a6078c60a807101aa00bc0268c3508ce079499a44678b16163c136807101aa00bc0268c350d52191c67786751ec20cc46718bcd08ce19fc2ca8cf283c701740a8809081a72f0401a9211058209d443e882f19c232d42c4849f03c630d48e7804d03c255d467184a519ce191c677872d19e20cc40698c1483c72f0401a9211058209d443e882f19c232d4942826d0b9e17040cb81e5040a4d1c67184a519ce078c0a88c15066233c4323872d19dd191e18a85212d01078e2528ce702ee162c2c4858f011e292c508805d08c6101460a8a1304ae043497640c999ae0b049088ce1196a16245f9803b04ea21f443b8839105e225c3738ccf1782055c7cc849f0192338c340957508f6015427b8c3501f20794003808e819300ec908827510fa20bc41c887b12a2213c942867b019207940478007001203e423181ae819312945d68585186a191c1c7838119e633643a487670942129c23180f9000e0324047822503c60e8cad74f9982ae00041de8346999f1aa45f982730b120b649ec8b1319c60c6c33e86cb093e134473384ff19cd1b9e5f9803b2422335c160827510fa20bc868883919c232d413686110c0633ac7cc8451199e478461a930b19c61b9c9ba912b1cce33cc25187e319ce05e412e937d0a66160a9bec6130c2216342c585cb0b9a1a142c088110e32157c1218808a6eb13dc27f8ce702f2160a373cce319d600ec13a887d21a2127c3988e670dce33c427b850319e633bc9b6c7eb0d0a4f72985cce1196a01ac13686150c22162c2c7804b005e4c2c073529f809616242408687257d333e6758cd717e600ec139858917820b940ab8ccf011e000418d8007093e12a407c8ce309ee1e127cccceb19ae4a142e685c11f322f040f28c35071e1e9a7ccc1e117e6338465a826d0c2a18442c585890b1e01ac9ba8f9919c6012c01780e702da4a7c52584c502b6339a7cccbf30582338465a85891f32128c6738179149605349b65375a3c230d401d9211058209d443e883919c232d40d2883526db3054985c731066233c2942d2851782338465a8bf519ae33ac978909d257f1cdc6775285a50a30d49088ce1196a09b42c6858b0b12173c2e0807b058e07941028a6514f64afc67995630b2a21f4671882f25e21aa43408cd7268e199c9b68bf302ae0004537849f0df64c2a9b6c273063629ba9a3c58900a255d4b1e849f266b339c0ae8000a5e317342e087a6a57f48442e092850b9e01ec1028c3503ca0b1c532803f19c232d4139909d19de529c43e882f257e305402e808f02a2335a95fc07b04da184c30883310dd216342c594dea50b48442c481c303c2173c2e0858f038a011c1038bc1058e0154671867b25462fcc01d827b10fa20bc41c8ae1182a162466b8157011e000400384a501f2339c2319284a5470134aa0509d8fd64272670cce1074233642c6858f06c60f7c66e51e18b12163c02391e08c8f))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02d806b065e31045e991b10072061c1668ae11052439c32188128cef05341e583c9019616246268d651b1600e43a4884f05de2234448894f107203e427b92d91ade19dc2ca8766909f1b446c28311089a44da3b2c69304f600141e5876506620cb46b24765879630ac1978c2084f7024c34983a104d617342e08cd304f61d643b282f119a11d9617385890e721cdc6648ccd0522331c26190ec8d27024c00283cb01960d941e6888d111e213434983a1186609ec6608cc50072315422587650e5a33423b2c31116920ef43f387652aca1d7c5ab470d85161c4413582e70b961734359869506222f32349c0cb079a2244388800507961a4c1458289109e1aa4386484f84d6032c173826701d21854308858d0b1616242c78667179a1bec18894a9187e34fc6a18039030e115c410805b186a00ba349c84f01960f34448888d0da60b9c58990db059e0b343498bff179e2f5c1c6876917c91a4e0658267188a35346b48039030e0e343498d80909f0b5c386d2f1071a1a563988d4c8127032c1338093192a191436983cd111a224461e8d290072061c1c68d3b0d2a0b5c3988d348d2b1a4c69890db06221cb469b46938e92115c33b8821124a1a4c491466b9a7e0cbc6aa4645800a0f2c696832f1a71190e32182ee8c831cc46524093992a00141e583c904d6032c2e685c11a5232f4696838d01262efc1e68d371a720bc606987a6812734a4065888d112222144208c650896024c21c88051a72523c5e587310e5a34d469b831117fd024e1168243183605340318120800b032c00282f1192a30f4694838d012634ea178c00501960d9401d82f1030e30f2178c70d28ae0bc2007c26d0c2a18442c5858f0d5a0cc415480e7259d001606582e704ce03a41b286150c22162c2c780050cd621d431c86950072061c0078cdf06a2191432083a1073e0bc4446801100b609ec13686ad06620aa4073832f005e0a1464e4695800a0e841cf8c33065e3102335d0e705d5001600280cb06ca31346aa81870cd632b431c887521ce2274178864106a119ae065838d1b16024e66f800f9142223c175400581960b9c07483650c22162430183cd111a439c86b8895000a003c0498c3f0c7230c41c68c4f05220e846218c3325b243b49ec84c305ae2dfc298463980760b0413a4093913e435c065826706ca00e40c38cdf06a20e841cf86390c8a09f4008805b01260aac614827b998233541c68c88812744d44278c1119120cb464e400f81960f34398888d113e435c1b2800f188a35346c08039030e0e341a88ca50c720b04841400f99be1cc4622400581960f34446889f21ae224c36982e706ca09ec61f8005188a0b3c34a93f718620e34627866b0e92003a002c82d113e0d241b285890f42313c1cc82910e92310c1a890ed27b20eec1de80050012127c0498bb084f7032c1e6888d113e435c1a4826706ca00e40c38cdf06a20e841dd86390c8a09ec008805b0e6224ac6578ca49257213c6a6838d1b01213e42782d704fe0a14660963119a9213e5898c29051233049c98cd48ed30a443b482d719fa0dfc65b476985221da4341884f12560a4c02985c10b9e08142c48cf9187244cc86c492b862233f2427c769052203a430184610c2214cc2c485cf0b82213c1028c3919f234248998a8a909f1da4148884f01d25622427c6830b9e17041498053040a0e2c61c864781d2180c23086110a6616242ca8a73169a07942818d36871703a430184610c2214cc2c48bdf0c8e2ec2148c76908c203a434186110b12180c4278533071624ac5ef850305220a4c5a680530b2a2ec2148cbdf0a0603a406480cb063a56241bf8bb105222f22495c0e9019216242e785c102ae24ac18e958906fe08145da82cd14d231242ca81e514d529a601e80cb14d12ed60658d37187a343c28182918b2a0a42495c0e90c06118430885330b120a4c5898053059a30f43238d368717213c0648769007a032c341827f1256055c1c58d3714d3140c879438b8d061da4427827f125616242e785c10716065c2ca81e5040a29ca1c5c0c90d060b5c13f892b055619dc01e845704d616342c5838b0d46199c3668a691866449c6604a6982ae032c02f93e521f6223441683bd011d24ae074860308c21844299858917be140c5a685951762449c5e7484f81921da433b8457019609ac2c485cf0b82034c42782ab05ae09fc534838b032e16541028a7303ca2ed41de807c87170b5c15580c9019624ac1c58c4d17620fb4619492b85ae0aac06480cb1aaa1b4c1e6889317e62ec45de838512561d245e44bf381960fb46604a69979634e41f68cbc909f09ac06980c90ed229a45bf8d290ed209ac06980c914d22dfc5f98bcf02ae00f40658d55079a0fb44468cc1105a1aa4491884f093e02425f9c2cd179d2dfe1c58311187a2ec41668b1294d300f422b80cb0b12173c2e081970b2a0814534837f062229cc5898b7f059a0f1403e8bb496ff099c5e58d0f1a7201fc0c3957b079929a60cb85c10b9e08142c48d29179e450c1668a6a8ed319dc06480cb06ca09ac16d8a6916fe034c5f9859517fa13dc27f8d551a920f34268884f111a50244a7876897fb032c89588cf21ce0f346aa4bf396fe29a433b845717e613fc16d80c90196099c5fe86d3079a223461f8d49070a134468a884f0e921a4c4924c35865a) (ReplayFast.packedGroup 6 0x32ec5968d1e86ff0e841cf832919890cbe60c83a118250bc600283250191034662485031885024e00280c90dc609bc06882eb01260e62175c3e3298d0a463f5927a81a3001406486e304de0e74049c325001e016e2c6858b2665003e16f82c9162500261ff8b48800b0014004800f00b617041c185cd04e20bc202dc365000a024c007837f05ce03a418d84fb00b610f42c280d10c723142068c0cb10ea439c5df8c7c80b7032c64e8d61052218e2007c0e9012600241738365001e0e7418b8c990c7221d487380d11aa21b5c3428b46801f00141c3800f05ce17342e08d5905d6016c6a142eb8b124b648768519098606be6a887371a99024e00280931a520dfc64a40939a52024c01d800501960d941c18d3b0cf209f443a887d21ce20e4632845116920d1407c8bbf09ee1c2c69b409384e60014138800905ce03a42e685c1062e0c6c1c182f0801f00140048365001e0dfc1c182eb079e0cbc1e880931a661ce469b4093819618e4160887510fa439c41c882f177e032c2c48c491aea056c07c81af0ade4f640498bde865f0cbc6bd87391ae50cbe17380e9063609c4065858d0b163aac167832f16261a4416f86ad0cce1b341e893f528b50f46654873919450f3e01d803918610cbe13882e701d21854308858b0b1e0b3c58982df05ca01ac025802f0662039a175c005001e0e0c13880090b9a1704178400f801e095e6a487391aa106be27f9042801f3524002800904e2034c39d8d4c800b00240028c3b1a2a00e406582e7001e3244175887d107206bc41a80fd01ea306427b814902b64e0c68e41af80720b9c065800f19220bac43e88390b12172c2e081af04ae34740ad80f909ee140469094a90f0a006402580d309b90bae1b286391a1d095e0d78c6105ce032c007836504ae0bac36b868727ba102438442eb992256dc6904291966221d212bcc910072032c17380e909ee146418d8d21119a21f4228883916920d1407c41af85ce032c0078c9100720d9468d867b04fa21d443e883921a220bc0d78d251a1e0b0412b8e6701f2127c0a4815b029a347460c854d0b01095e27b850326da34820d7c45718c200e42c48595225603c427f8a4b1a3a05e40b88bc918320b0cb1d819915c1003e2e685c1071a343c692800f1a36016e3b487a6801f00e42c492d921da13dc24f800f01f220dc416805b17920b34049c1e50001016e2c493d9098a347c39d8d1c801f056c0ab8d1d098a2f22004c00501960d942c485cf001e016c049837f071a348c61d8cbb1a1e349436983cd00721a7c15a888d07da44ec442884d179230641d292971a320024630844b02da090c12b81e1035e165468d90ed27b253143868b128127001468a805b001e0e1c06582e70b1233046aa8d591a520ad404983ed1a9a2f3c14893d91a85099e69d85951a61016e007800506ca0bac1338c99001e0d9400282eb04ce016c1568cc080b70d94065858d0b1e4fdc02d887485d7032c6918cbb19220f341568aea84cf0d942c6858f04ce325464483a507a23272133c03b04ce21d431c83cf04e9099e065858d0b1e016e873963905d5003e00280cb06ca003c61f8c3b189a30f41bf83cd065e30c2007c00500b6032c1b2800f04ce18dc1c18d8b1a7617fc6584637819635546948c990bff0f34197d0e90c71099e1c3837f1ab1003e002805b04da0b9c2c6858b0b12099c007837f1a9a1aa416b868305222f343338d4325b21bec86d400f800a099c3ac803900b6032c1b2839d065e0f3444690d70bfe003c64a45ff89f60d942c6858f0c72314464e843d0b0a0ffc1b1458588a22d2227dc58d0b1e0f461ef8362865f09b4065858d0b1634e46568d7f0c721aa443a90e705de1b3436886670cfa3612133c7590b9a170492e40938e62355202dc0cb05ce0d946918d15079a223486b8d0f0c72324402d87311a3d016e1c68d2504da1aa416b868305222f3468d831121b5003e33c827c800b001400782730692032c1b28c3d073218e443a90e7079a31341d08c3304da1ab413d8bbf18910016007803b0196099c1b28187012600141e6888d1122435c13a827d05560b14156863b1042016c65e8c291a690016049800f000a13ec69c83cb065e34b41998c1a865f0cbc1e7c2ad19790cbe1e783d101960d942c293f7111621d443b8bab21ce225c19782ee89f7024c322432f8daa44d4a9085fe8127003c01d8273000a0f2c1a480cb06ca16342c582c10c720e4c1cc887510fa21fc8738839117e0f34049826d177e0bbc36686370c7a13ec1978c811b0a112c34287eb0cce1aa46bf86bb0e76127c3828d7909ee03e40a4937d04b913ee1368d651ac21ab413dc58d0b164cba049c0cb079a2efc1d08cd3198a334434287eb012605341998c128127032c07c84f727b9003e049800f04f60e84644427b801e30c401c809306920e6400283cb193a032c1b28589065e32b41e6888d112220b4426883904f62ee40ab82cd03ca000407c9565093e13dc2319311194109ee01c80cb079a224441c8c5104da1d641e58c9d175232641e783d105ce03a430a86110b1616142c4858f00d60cb40738c11005e053441a804b01f2328427b850309f613fc654890b19461fac4b381790faa292c5218c05015a285a007c00507961a4c13d866b01261a4c13d800507960d941c687650cee032c173826701d2)) (q (ReplayFast.packedGroup 6 0x84c3899152848f091c22583b508361f1420987b90876102c2c284fb0bbe181c30d824d03ae42549d685d9076a1f143e0835d0f7210ec20587c30c2e1ff42af8fa5023a09b417883b5200e09a40cb85a5069a115c81645df8f8a1f041ae85de89f70ed43e287c106ba1ee421d840b09f6177e14c85de89f70ed422582470b0a17fc11f87b90f8a10ec20587c10f86186c30b86130c0e18c43fd88f7255a3e9413686af102a13ec33345ff8f8a1ee421d840b1e25177e80383ab1f491616123844b076a106c3e287b90876102c4df89bd1e261e543e287c106ba1ee420587c30c36185c30986070c62096c80383ab1f4a0bc40f888f70d5e20548c284fb8efa3d02178cc7b22f650b434594172235091e20d87c515f6104c30d82f1048e075c3e284fb16ed0bc61da82f10f8a1ea42c2876309f6093c51a858b92be46ba2c2c7c516ed13ee0e183b505e21ee43e2843b0816205c52a81ad1d59112e30d8413089610ec2e485f12329112e3e282f1083617a42ef87a91536443457c43e98f52181c6ef9123044a25ac3e8438b8ffe0ed481542f185e21ffcad2838a87c3446c346952887a31ffc79143cf80a6550a1c5c7b907161f1457e843b08161f041ae9150873f4d4424e438d85060c5c18c870102210e2e21b87c50f820d743dc843b081645443e287b916f10d361da8e65200e3ab41a681bf006201340238e431bd2031c0a5805d27390bc63e287b90876102c3e08ac106ba10541a5901105e210dc54f437f916a2302178c7b90f8a2b041a584150f5208541eb8291ac8a22ea13ec58f2b8909ee379874526c9099e1a28efa81a30d2c803405b88624bba007c24302e20972002c05b052209f4007800501920f84133858d0b1e09ec06892f484f709f4007805b000a03241f082670b1a163cb0a80d18f4257b2007c29100b60bc4007805b05220d940688267079e09ec13a8877112e0dfc21e858d0b1e0d1c0ab839f074a0d8c5e48d2119762fd4b0a437f9a6e1cb469c400f80b609f4133800501920f8c1ff83fb1692173430988090c2a173c1cc800f0f420c8c126837f08361074578437f9aca1cc46ae42f19ac21cb46b2429184fa034400280c90b9a170436e87e706162c4c1488f410e0d09f617880d104ce0014064858f04fa0a8c86982f316250bc6178805b0b961734359827d84ce09f400280c90dba09bc2c5858d0cce1a141ce42f184ce1e841ce42eb898a49fa13dc26700b632b4320826704f6016c1bf427b84ce00140648c990cfa1b74185881c84cf09ec133805b0d2a355214bcc491b0e16546b5427b8b820a5c133c0d100b6001406480e90c2216342e786030b8209ec197853305d60c0c96e838d17fe08141788b1305ae099c3968c4c84cf099c68d8d310742331a133c5890a062d34538859504ce07945f242f18b82173c10280e9065e16246248bdf1ad634846c38d370b2a079453582d714f10bae13d827d80b635443968d5484f700140648dcb09ee3df417886a92ad6034402d85890fce1f846608bcf187e35546ac81570066523c02f8883110e2344417912b04f5034600280c90556034415a82b705d60e2c183827c8717034415682b519290bae06882ad00b60dfc06882b9056e0ad400280c9179634a41818bff1a6909f69e28bca81a3034413e8cd100b61cb4669427d84fa0344155800501921b741838689052600541808f7d0802330213ec0d119120b0465e40d180b6001406480d104fa1aa4175838b05862fd45f1872d17bd0e2e35482eb06ff32b43968ca885d709bc2c6858b05d509f6068805b04fa0b041628d3484fb190465640d1855609f45f48005019209f417882ab06fe03445e78be50606436c1c58bd681a30dfc00280c904fa0bc406882ab0b9e17041668d290606436c69d82050c8e34c21bfc38d179e0b34694432f8c22162430192d921da130c29842f184de16342c586dd0d12199a13ec6a904fa0b341688d3484fb1aa413e8bdd059e2f2a13ec64905560014064826f0b16163c024806b19160a4a068c365000a032413e805b055603445d882cd1879034613780e90c2a184c308858b0b1e17342e78603009201ac017832306420bf417a95611012093462090db0d1203442998b4315da10945a8427d84de16342c58589079e30c416282c3188a2ec419186a927b2302c62180c7029a19ec13e887d107203e406882eb8dba47f202dc00501920cac02d409385722cb202dc093079e016c00280c906ca0bac19782f084cb018c13290ff102618fc600432f992a306c69482ad018e0534031830b04ea34dc43a887718ea20f444b81211baa44d2178c05b000a0bc406442eb80b6001406482eb05e30c9465e42eb8126016c00280c9053234a4175800f995e003a13dc091175a350a049c0050192016c2c680931a5a34a496e83251a1e0eac65e4093800a0ca4064405b80b60014064809306060c94194827b198a10f45a4845118a909ee00280c90dc6016c04983030b1a0e342e6826f0b16170415a8b13050e199c35187a6812700140648325000a032419482f080b70014064826f01d2163c049805b073a0c7c13d86ad21a60e4c00280c907d20bc666083a51a7d016e049858d0b1e0ffcaf680050192024c18586e304de0d941c1805b05e20b241978ca90e6e3292197c0c904de1b8c02d832b0c7221d487f832f06fe) (q (ReplayFast.packedGroup 6 0x8a45cb889d18691a8630b861926d117ce2f284870e2e1e3c2f9422984522ddc56b86a1101e359c38acb0b174620344a18ba48d431c545488ad704522ddc35081c316ce068c73d83fd16a91a861148b770e2a1a8421583fb08a51c565488ad704522ddc22886a10e2a070c5b381a318651c564fd89f716aa10ac10d82f32ada2ee45ef835325da2f2c97746b78e5e3fc2350c80d174a2b5c585820d101e46345d145b7872e47ac18e4459a6e62d9a114c22915ae2d542028b6726e630d214dc44f1fd508a65aa8ad7186a084c4fc89f509ee18ac3d990890f1e4dcc211896f12e62d9c6ef91b92246203c5d1959522a61f4c1ec8349069e1d6437786ed072a0e5c3b3827f032e253459b8229122a032c38a829b0d6e1a842db848b08b2239a61ac80d174930ce1dc8eac986304dc08e4c2b900a3cb2610c5f50f6e49540e9848d120d27fe30386170a5927f64fe89ff2bf1306e0598d009833055c77c4c13a8ce0e5a608c3492b29302e08184ef043e04b4a714c0181560b724b5c40312d528463418a1097ff1c449e34bfd8abe04725f9c2b328ee516438086fb267d2f9627587252582540a5f1c6670e02510a5efc10d29212f7637d82f706392f5e3ca880897a7040c9024bcd85e64a2c5e5c33b066a07745e84bc982160f546039384977b17649454bb987f610aca42821b2ada0bcc13f8353062e0434082926d00b52ed628d831e97630ffc17990c69353109410a89a8975b0a6419a4bab886a1f1410d85d90bae172cb2d928a97531ebca1a48db8f5e0dfa220d141077a11022f9d2b30be6236a4dac42513691c7e2f2808d237d11a638f8468945b09bc1388a2c96ff18cc1af835b29d21d54b064b51809e550a31dc3c3285913ee31d84fb14ad2d360c0804502fd299e1da83b914cd2d1e5e8833496871efc1fb4b3d8c0a18240734b3185ae1aa4a404b2d88ba117c2ab811c963f506457d8423161d2c66314943c95f33f6c74d83691f9d2bce1bb8ee280571624aff4019803200ac0e24af18e221c5ca668b6483f707ecaa08cf495db007c00981c495d74bb426f4ac9809a013c3fc4abd94f25532556c42d11092a865508e931f820dc47de4aa195423a541b48fbe95430ddc1b58e90953f406c81d836b20ed2a6e0c9822091f7489c47d885c95171abc9a882c894f300547524a7186d63242535c1f7008e06fa534d52f0c39299610a922b259929567ee8ff906d63f423cdc15d02a2384a159c7210f36540a157c2af1dda3b9a157c2b31e360abc76f42b385660af476b4a439b560acc6d64a178406075486940b9803e005c05c49bf804a4f4a4decf131e1a0d9c1b583691e5e3b64aef8e7a931f0fc49bc83f4931b3c4c76c83731cf525ae3df895f8c4653224a7cedd1e320d9c787492ba0563e14495837506e6416c86e8eba925740ac7c2836720210a464268291163122264448c1e9247095405281fe92170764a6748d38f7e100494648d186aa1d5a466c61f0bd245c245dc57b0e0614ba450c7030c46534a44fc173229d2276acc9088911f4584844488b8826071a442c25103ae5524920484d909a2b9243fc4132afd0dfe20a914906fe542243ac349109f46e4aca484d909e2134406820d231a2cea427c84d15420854406918d155921365548b1d164e20763d7820d0842424c43591b907b2448c6ef93652a4a0d14ac7429195562c7c57382910f662cf440695a51651204e8fd87d28fff4b6c0ff81d704b91fee94988890e791fae3e283f880ff08ac11281e700660844107808700fe42da37ac6730e92234c37a47d5876a5a3a22bc457162d1e260e18fb707291e169d88efa8dfb1bf4299476b8ed61e147ec83671ec51e161ba836b1eb11dae7f48f5b06de3f323b4c5cd0dbe463a3b2c38727d91d26339803d08c91d163a2815502ba36623a2cdaf02a6394a389cf011b6e055c715466f8cde0b2c841470d8ed61d5a385c6230a611c261ab87568da7187c8ea46cd8bd2177234fc5ed09ad1a563448311224d1a4e109930e8cef1e248bd466ba75a070a323d02b08a23c52322c213289e454a321c4e928423e3a320cef51e1918fe136826f066d18f6009929a8c6f042c2984247901a034631b82470f821ee43e2861b08161e54068863d0ffa1ffc1a5835d202e4d744f489e51602490412789c914762e0c2b690130b02546c80a87311f9d0f86aef83e081a318dc31e87c50f820d743dc840b048e0344543463d848e2d7a31dc1ad03462a1231cc015250d18de40682470f8a2db2068c3b901a117fead686ca89f706a4564438b86962af2148c42105224522123c7b9048e2da427d838b0c361ffc920824f048e1f143dc843b081617fc5198415068a3faa2ffc2470f8a2d6a2efc197219d13ee3e2824709f61ffc3e282470f7210ec20587fd20b2177c57a87a92a4a424c43591232d29177e1238ab687a31cac39991e50fa50e2e3e282470f7210ec20587c10f8616142ef83bb077a29944c6898f18120f443fe825b086e0e2a2efc24714fa1f14123861b16b610ec0e78da7156e2bd4b268213086e46545b391ab0b920fa44614585882a2d6a27dc41508362bca1c5d05920aa1cc47f542478f721f1421d840b048e0e2a22bc34b1639071e8b581c72b29112e8de8200869b06a452d42f18d561272123c4130f721f1421d840b0f820d748a8824684d3) (ReplayFast.packedGroup 6 0x1a6420d883192f60d044058ae50f2a540c392811d08661f1421d859110621e8442f483192f6202c3ca883090bf02c49dd82e325fe0a84192951307f20fc48648281082120c6586834115ca440c57a8d570bc22c1234cc97b0be21d046ea86988e831e54a818725023a1c6c15991591aee1e9c8ad8c09142219f4a3a8b128d3309c4a2c89ba8caf1ad49a141098212195c34c87408f5b1e542f6951b0f4d1d0650a8c7714c51a6632b81090d3110fe90091c9087d1a6634c8a83082a28541a2843b04c210dc77e4699887609843ca843522fe4e3c19884350876098450a83451dca3bf41d28ef88caf042432b909b10161a6232bd64f0e821f1432b4741887609840d285910e82195e0d285e3146a0d1432b475b96e215a45ba47418f2a10dc4048d0b023a086c847938f2b8e172419590c70fd61d040e18e7d1cea10f473c47418e361c843ca915907fe0d541c0915b1cea3d04991470f8776217a23cc4151915073694083d482130734387810908f2202c54a447995061e546858a8f0b0e084c29c8a8d08f21ebc20a814914ea1d0453691ef1182230c45a8ddf2d2d1d060d68a7d0f2a342c5478437026a2a0c4c9899704fe18043ad87410b92092c92687a505c91d6e3ca877f0ede456c404833d054646123a0c1ad14fa065c10987952c060e643d3934d15120d2435a8569090e565434bc8bd11721654a2344798f5e1054109837f22d629f442e8ddf10ce22d4461896907b247bc3e982e714da29d4375827f051b042c18d4109839a1c3c4058a950f2a45fc3888435043626544c8843b0b22342c8ca8a8f0392173c0848625151a443c379856508f20a340d68a7d07fe29d223cd67f09c6159437986290b0e2174431886711de23b44a289690a7e14143a0873d22e61f4c2d8848b0cda0d0434b875b0f590a3627191fb0fa6257453a88ef07fe14fc53e85b11aad042621a843b043646540ee85cf0f2a342c54795e722fe1c6c159880b152a1c443e28993132e317c605934d151249b46ab8569090e042453e915911a2456c23c828d13e620c40cb8059014e05e45368bd1252219f46e949f38f8a18c442e88ef0a7e138453a94630c3920c68fd82250bf614fc47891230fa61bac4188a748e1f1c3c4f9880b2c9e2de24f9cbc902921e5468581a50bc6073c1de916d13e6593442988552322276c4ef8b7511de377c85788c5044a08ac2cb84490bf6083c108803d01f21cb439c853f0a8620dc03280108e1f2fcc3ca917f0e2210d43e2821b2b8e202c0d285e308761c3c5cc8a0922da214c42a88ef1bbe342c62f8b9f172215a424390d48e1f2fcc3874afd826e441a387c7950f8a10d4405917f15fa173c2f187110436571c0d281491a16047464c8c0b24da00c408483bd22da27cc648920310a621548c886eb0dde15843ac88ef1bbe42bc46282250456165c22485fb042203e42308341106e437c2328c9d0aa61c3a64ec71b0f8a1e54468915b051a0f54a9b86909933178c6ab85910c4a2d8c88783ff169d32460d285e322da27cc42a86eb215e14bc230859697e71e548bf8711101610d410d81a50bc62f240e783bd22da214c45388ef16ae04d468582f3173e1fac19a856509c614fc1a482990b720eba5e4c6f313e52bf610d843b232927ce0d285e322da2154409cddf2246204a3afc28529bd1c7e2b4871e81c3189407041cd901607343af8a6313e62a06ad28a7c94ff0ffc5e449f3952a265c4c98a8d2a4a0d0440e8a7514da2fcc54148bf93e60f623afd09b0d33178c3af83650d3120c61ff93848d3306942f181cf077a45b4b26885515f6377c34c475f961a355c57a470f973e355c5b241cd9016073227cc3bd2c59073627c81cd161a298c0d285e31aae58ac34cc22504161a6235dd2b10fa51a663e28af515de10cc65541cd89f207341069181240210ec12d8a7514fa10cc1ff9154839b08340d281cd044a06942f18861232223fc8fc885126920f143ac8b392c062e420e6c1cb034a178c106862d02921e542c3951f24120894209875f10ba21844319307218a464447f89450e2249c48fc81e90b2e4d240e683c5087a00dc0488831117e1a5c379873e8d2f1aec34b8699120d13e627c8a630bc60694b1581a50bc644bc57e86f323f61f4c4b3870f22d913e68c08c9109f22a5410682250aca326227ccc91041a161c54a8227193a140427c8ca1150215bca438a7e99431ebc882895d0fa532766488a95041a089464cd093191a21aa648c20d0bc60694b0f8225180a21843ac919111fe47e49a483c5163a580c5b84c8da24623ac37991730b2a4832645d5952b2245aa644c12f00f125fe109897e99030bcc93b83ff122931d621a922c98c30ef46ea4c5f8af6086c8ca8c0b0b921764af1926c9227084c3d7841523560dfc46088c3116a377c891959507b23824489915298b3562c5d24c518e8224fc4a088ef224647442a148e58e3e023442dc85b11c913c627886e8989b10a49f14c4584fe5044621d3bd063131060ec8206987706dc491484f909e25ba61ac80b174930ce059927297973c0479a87371e652ee607884e325a259820afc86f108e057a5d6c049062d08a61148ad68ecf4ed42bf471585e60d4c48a4229901e2e8c3b3871504522e5c10d93771496142637985710a1125361a48bad075d245613f860128e51d9e4078b771746)))) (q (q (ReplayFast.packedGroup 6 0x10c48ca4a89a9324c8a4f9c76324cd27c61dd8dd493bf09fc43580eb9bbe46e407543d5a12621ac6ef83d493b71c0460349d78b8e176caf543d58f8a10cc15983ff28b20bcca42835507ea082c11380e907aa0c5c084827f13a7520c9e349c7890e158c47e49bb836e57da4cac8c30416470232ec1a50cb926468489476930310ecade8efa917f46b47038596917b10dc45e9389023a2baa45ec4371a1605142ed824a917339ec79285951e5d1d063a0917e90970ffc8634813886e20223d6c43706791d9621b833a8e8310d42ed928a8e7f10d410d83f88acf159c5dc46978a1e147c30e4659803e075498e4657863250bc18e45df876a29f208fc3bb14d90426392811d22b503ae8918c8a81a3047c08480eb01a116166a48d4d0e6a3542068c0d10b0a202c23c83452a4a06aa2c2c80b08f216145b48c5b161916161a295250d2d11e65128c5b14650346405843b01a2102c23c858487a30eec1e84585949e2de45b48345087f084c20a843e88f310dc1cf83451fb63fac1da8584874f401c7d283ab20550e7e51a88db146503463ca843b01a210dc404872112f235044058631043648b4ae3832b218e0fe4208816306620cac10d871103ae17c42c894e90bba038488a839f03ae17c42c88479040a063c0e28389074e014c3d38a4f16722e7c25d84ad8ada3e9a23cc5f1015a12fcada92ed0f4e0d643c587650e020b2475583d1876a2c5a1d3c591032e063c0e293c30712014c18d87a70dd61ad439f88131281058e19881d70be253a42ee816322290e7e1a2885f149e28cc6ab85e11482058e364942681d710ec08f810901d60974405816310be0e7c1d38b79161a2ce420b874121250e9e42683bb1df1058e08f810901d6202c0b183a710160f445bc8b0d04261eda1e8d52515f610542228aef1182230c13f88b51bbe448c23c43a7868a293c51a881d1449058e21d825d0866058c1cfd5250959058e1a2915507fe28ba075c43712f2202c32c8d4103ae17c43ca86310bbe202430987a90c361f0c3e09685049a01cc08c80eb10be205445c839f0426105422288c11186231c45a8ddf108e0f5c8b58fb5032e4b6c03d81630ada0f445cf439f8f2a2024b4287a90c2618c44ee8b79163a0eec2c587590f4e1eb41cf40eb8cae22e41d384451182230c45a8ddf224603ac13589dd08f22812075c2ab18121e9c3ac91590d5e12542c084451182230c46388b511de448c42387d116f22e7c5c8821312fe0f642b6961701d63ecc1f68162874f12142c3841513ba2de45ba8c090c521e9c3ac91590fa2162c24a912307520e9c5b885e1109522e651a84151171195e1a2863f145e3024ac687a7054645622efc9791a82075c40585f10f2a1c44390871b0bbe195c20a885f117210542f8859112fe111407480f11186231c6ef9123128a45ac0cb92db117a1e9c3ac915922a6281245ec6b527b21d0c39f85610ada1bac2978b9491731a64527485f868a0d045144657946a27745ba8b1d068a45642b6870f0cae1e9a2efc71b0e421c4421b89791a82075c40587950c62177c20a885f068a22e450289f128a215b43ac91030b023fda45cc5f122b21e9c8818c09088a163446185dd1bbe12748b5819725f9217e38d8721086e25e46a081d70be21e543188981149245643d3910318121604520858d230615a42ee9053093a0e0497e45df8be228d44ee8b75068a45642b687a722061ad46048b710e861634243893f128217744778ddf093a14fc2ef92fc8cb310d43e2821b2b8e49dc21d922d0f2a45fc6a081d7101617c44bc82b30e364bbc1959159036e431c6bb87a725b60ffc60480ad0096011499191750b0214bc70c9641145d0abe2f8962f049e35048f489850ca21964136826b138e1b2c1574741a18a0eec8c4411f823e0424a9287408f6f106c0e8915e8e83202c4bd8149161a1a5c57d84150d331ebc10984451182230c45a8ddf224622fa34bc4ad15ea06b41da87630892499c46144ad8f2a540c3928b090e361c4415989c3138217c48ac8d770f4e456c35a86c318122c14572856926861c3a08fc1090d32202c4bd811f0356316c5b483b3903a2d6a0d5cb0d15f6236c57a411f8212202c34c8741068225ec34b820d248621ac436886f1bbe485445588f5044e047c0cfc84d1671047e07491b917b206ac0cb820d0d32202c0a485f12bd6075408f8b7916ae09fc97f87a107320d241b183d707a61edc17380cb05de0c6c44893fb107243ba08fcbd9032e02c496f91230356067c0e88699029220745a2827f0f1a4bfc14c86b50f421b241cc8349076616e408f94e7201e2dcc2b08c8c823f2dc42f089db13be1d6c5ba84ad023e1654ae046978e821a5a418c84d15cd1a5e405834112f61e544e08aef161a270c5728afb04fe02c416e92ff05461ad43d086c90d8a2c148c2869710120c844188b0726ca25744b388b510ca56548b58349242520c63d7810b06361bac37d87d329be25748c188b518211a5e2f0821313862704392915b1612460c24385690692565434b81c68e8325ec20d841515f51a661a086990e821e54a818725023a1c4421987c51016052421d8591106208349218bd918b621ac437819f03562c5c5b289d713a62da46ef88f5044e047c5b086c910be440a08fd67f090e15a408f85448e8317c43a0827128b2273234cc341087a) (q (ReplayFast.packedGroup 6 0x1f0c466826f03ba456c2ee945f00da0e041c2817d0a320c7a31fd4e7023a10dc3ca8135087646540ee8af1101218fc19d824705ea59c2578c437087646540ee81350c3e17a42c4810b212a539c08e86330ffa187427787c311e7102c9d6941b22b91f0ea73811d2c0e1c1c13791dc8c7700645d18b77060300641de891284932d54124861f0bd210ec2068135086e4254a73811d0f2a186c10c88090e360c0431d87078bd2162421b94e70f2a04d4b038781037a45e419a8293823a18cc136926d2415092630f84750b1210ec2068135086e4254a73811d0f2a18cc8ca82490e0e077447988090c2e1f0c3e082472c0e06f431f833d17a6199c3548531054605e414993231eba3fc46ec82cb162523ce30f85e90b121ff430e88f30c770d6c9d6935722ba52c431d89d491e713bcb0389cd23b91d0600c87408e0f4444383475f821604ac27782f921591d0621d881108762b9c2ec8afd023a076c0ee81c90862302c09a821b0f8a0acc3a095c70e221c6c62f802f08ee2e3c5488b9d077a15a42f2848711ca2cdc9ca88f321ea2d9c8ac8d770ebd23ce21d85fb0a7e2d5447981cd2322240c5b3447788ee45744664a618b7a381252fc3ff125128c608e93969313065c5ec4981997a0e52494c131272e4a04144933c8e2b562c586465d811a079a247c7ab1941074e008892503a6123c46e41cd8862514c1ff82710399115651993731469111e6a58c312bf110fe3c7933887df429c5cd426782164baa068c6ab2179006e605802e80330064068826700360fbc1a28cad14610fbe1a28b7b087e2daa00dc2670036006464580d107de111c1a295251771111eafe8145068a1074648844516ca539446043ef99922982133c2671916006406883ef088e10243bd8345083a111446088c3228e377c8a090890bfa1ea49b1895f16e5111e0688c8b0032099c1f78345083a1114460914721122d121f7cb590ef60d142048b7b042625fc20a80f1088a2e6c46088c30c461c0c45a8ddf0fda45ac3d481971825099e00d8c8b0032262421d814904ba1004133401b80320d1400d83ef088e03445318bf3198a29f2223c3ef003203441a2844717e50fbe0688c8b0032006c38a8149087609841a29187086207242c881c307de2a5c6488a7c87df06942f18929179239f200dc0d10032006c1a28bf3088e5494531401b991600640a4843b04c2006c38a42ff86420b7200dc40120f6461c10d90a3086205142e485db023a0bfc4c040198cba034422a83ef003228d4519964314a10066578859103ae093c09a8245042e093c0eb85f10032080c00d81c494632d6c6488b7a945329445058a0d1a8a2c3a1f7cc8b0cba115406883ee93af06dc52f43ef87de1dec4eb8ae92a4a2f641a08197163a52bc5a249d787de1deca928bd90682065c59d94af16b10fbe1f7877b15f62c3c3d990891b4225bc1dd8ddf15ca45ac0cb94af15dd0fbe3bd83ef146a29443d990891b4225bc1dd8ddf1452275c8b543ef83ae17c41f7824f026a452c20992d3229e57441228bf9032e082c1a0946e88f3076404c820688ab0344645865d1462115423c80d115e329845dc841f041a316c0e891b30f1e54946ea909711d24ce41e885f90e2e2bc4396873316ca2d8c91c94290a092ee66488af494c32c3c62d8b6a88ab0344645865d14621dec22a8a252a4a2f6442f89d7832e52bc5174455991619740688a3101a229843bd89d719d2115409c84011772106c10681d123661e3ca928bd911d2425c99c83410e5a1ccc0cb85f90e2252bca1c8b33234a2cba5dcc9c1138632045dc49d78ef6034453084550f7e275a603c7bf0f260d5438649d782722bbc2f8878f2a4a2f6499c9323032e1c444e689d10162275c96f88d10f4e553c60444558802047493b845505e629bc5dc878f2a4a4ce41a0871716692ee6572834107763f6a22acaef16a61e3c22a4a6f8162552c48a4a61980e2c3a518d667214626245198c9114612626afe8145023a04fc3df84310436571c0eb840124ee1dec46981b7073a012496d465d8cba322c38ac0d10e2a262252fc40905120e724c5c409186d26265418a9721121ecc9b9896f1b4229f46ef811f0ef645ac0cb94af14e9261e31191768e2b03440e783bd1772593420e8b7a8cbb322c0688ccd0e2a10ec4c3825b0cba100c77d4987a146197632e8a748e2b1c544c38a15034a556c5124987a14628ba38ac341131632ec6488a7d08021dec38a8dd517b2065c53a94af023d1c564c3898914be298438a8c4a931710ec10d90a308622b9c99185c90bb632ec4c58c9114de0bfe3df95c708021dec46883f50f4e0bfc6044ccd99922fce5f98b0e9993428c5ac4cc7867e471a236c9db0a5e14c4236928e998b107c0d687f2997b47c41c94c8da31e1e9a223c41d191a0ef42234cbb883a2ee265bc105021a49b49774cb5828a532a602cc052c1221424f9c1ad13e532be1a28cad883a471a655c21b08624d02654c1452bf932964a18a248033075c2f8914f003255649034ca18776368264ed37316d132667009348992306b463b4c8d8bc65a1a645c0d12cdd0736179821b026a599c2188ae7212a0cd41fa833b03ba073435690b898ef0ed4ac24c11a28e377c8fd9140980f282c506952506822cec6408b5897e7106ca8f8a96979310745b54bb9834a178c27c4ae78436) (ReplayFast.packedGroup 6 0x2e542b68f0081db10d4847821b0f8a571c3ca917f1d0e03b20b0c79522fe10d410d87c52b8e10ec63a85e90b1218cc0b081d71a8217743559115148a067630f893c82c310ec1308435211e086c3e295c70f2a45fc522898301db187c71084ef08ee49b2066cc35174a2e8c3ca80ed0f2a45fc388843b18ea0464525834513ea27e42b68c510dde1bb45aa8bb116ce0ed48d788c11186231c4778ddf108e150c2a281610bf617e4066848b091a03bc112858b033a1d7492a40ed9a162e7203fc07f003203b40e682490b7242341a8841d0f1e065c2de962f07a252922deca8326e629f22dcc3510a69169e4608c11118514d68d3908d032e1de454187b3042610743c794a52112047c4b791b907ae0d244c58a7486a310ec1248351211a4aac02a821b0f7e0dec0eb962f049e554c0d9914b005e22b420185a686a3092484692ab00aa1de42f4843b0c420dec3df821b026a10c457390952b8e077446993ac839b006403f81cd06a1123e0da827f122a1804a3c44478c12082ca4b435181da0d448468197075b1074157c3bd055d0d46ac5958316f109263f7966e81e70dec20080f2839b006403f81cd049203b2157d4a3033109263c7841d077a562ca528197034642345b441cd8032073403f40f38f02086c2c486330f7e03cc31092ab224a427a0e6c0ed08761e3c20e83bd2b165294b488197211a07345ab4199a262110c2de85b323ed03b60cc80ed13f627dc5488b772bf21ecc578419981da560c5bb40ed81da0924851966714e503b62dc82490f7e086c20088ad088e03b48518a7281db09243bd82af172e0ef420e89f513f227ec0e7878f0f7e086c20088ad06ca0f24abe8443294a17f43d888c11186065c0d08199114e377c1d6822706920d445aa80ed073649645a188a305120be429a88208493092410d8699091e18ec549448f891e53ec58a962f14f5092634c824913fa2a4a124c7ef04911a66ac58ba2855f0abc10d85b9152218ee127965c8b73561c5b342af855e2e8c3bd95a116a90abe3f7824929f62d9a124c9f713f657e462c8a9081cb1624a3f911280ff092400c807f055e0392079c7bf0436100445680f2855f1f345008ba514164234955819700aa0abc0eb962f049e512c0d98b3b22963b141e0802f0826554c4ca8442855f42340cb8a97055e2dec8b58ddf11865572157d08d0ef218842f48a0b08761d04079c6330c42086c2c4908d255601543bc85e9180e4ba498f911128fe463c33386bd0f4d0396b37807f901601fa06dc609275901fe03f824901ca03cc21d840b0f2a04d44bd84371a1642541ad80db1506454453e40db81b61e5412388090876102c1578b7922a22da2157c711023a17a41de863b22ba2584461885511e246ac5ad8b751206138c2b292fa81e71e54685843712f61e042f4814901e61e545418a95151a2a3c10984150de614e434c8d5f06824d6c7a08a6c81e71e54685843701b61e042f48795055e2de45018a07173e084c20a83bd0c52138c2b284431182230c4778ddf11d638248b580ed01e6065c0cc917b0b5a181c23088090a0a1c4437892471e9e16c42dc848b0f6a3082157c7810bd21bcc4b088c3077a0abc3ad49619bbe23ac891895b26ca15945ba475b8e1e46ac58e42af8f2a3d04881935b0afa40ec82284150eb5036e5b98301173101fe0728249055e01fc06d495b8de625843e940dbab4610ec3ca917f0f8a086c21a95c70bd21624319813515ce342c15980db0e3604744ad915d2ade1e9caec83d1152a2a343798a891fc9236e2ac811c80ff16242f4807f0f2a45fc38884352b4618cc21d813515ce342c15980db12b655bca4c88da92b71f1410d84352b8e1e548bf8d0b023a45740ee8135212a256c19290c70e7e10441af928127f62cf418d828124d9256e09a90950bd20cd417982fd272a49b416e924912b501fe5b181a3076a27ac4f6843b01b627245999581118623146ef919100fd272621d95a315ce077421a8135212a27bc3e2821b2b8e2d3c17992810e7e2cf41af926d27f650fa4b0d20d23f611844b042afab461e046bb879522fe1c443e2821b086a571c2f48bb11a1604245a78f4111b62a5408f82ae91b70ef45ab82af8de64c8c22488c7128a3e345a940e58492006407282af16ce2e8c46d8b76855f039400c8ba316ee0abc1808a9081cb28a4312843b01b71e548bf87c5086a568c10d8633026a27243908ae7212a17242e7861d26aa443c07280db08221cfc1af93e1066a4fecab7831b05ae1e9a514c43b0f2a45fc21a821b0f8a571c312933b2b4618cc09a89c90e422b9c38d85c90b9e07748ac861d1aee039408487a71e8230a419a49ab910226ac8bc47c384da09bc19a4249803209243e1897b174a42340d98149045a17c45144af186fe2d9a3e1c43b12f62042124c01904921f0c4058ba5211a545454b819716f62e4c2f288f3882a13e23e1c6230c6610ec405821b0f7e2e942c48779211a4aac2f4912525d21d069d6818b15cd1c1e0cb875929b518fe2bd95048c770064502891313b909263a08249152e1d04124863a84d32dec5d3826916d518ee5bd8301174d092600c8249152218fc53a42498032092431d863f8c3e17a40858135086e4254a73811d0f2a10ec31f861b043220244798795086e202423a85e90b12042ca73811d026a18ccb0387810e0e))) (q (ReplayFast.packedGroup 6 0x2cdc5aa89910f2e0a8c35f94c08357021c6d840cd80fe0ecc1808019019a11040d58477060201fc1d98019019a11040d581e12b4a28cc1cf848a835717c421d825d144a2bd44e08b0d07a206ac1da85090f2a091c8d78b071182230c23a88ef1bbe07341bf84478eda11621bfc61f144a16248bc8447160a47542b995cd2912540a0e6cddf0a122c1c30f87950c62270c4e0841310121c44392915d161245e4223856d160a07342a940cd88820dfc06686ba8c7717c43c081bb2cd23e0c0ff92290c751ba637495170c0a45948bd46f185e6274a2b1c5631261047e1de811e8d9f06e46f0469987e24dec1fa43b380fe0c041d983d108ef1b3cad283d592862daa1e8caf5161a53ec58743b380fe0f54180869908ee0f4418086cf2b4a0eca367d5a516d10f46ad2839f8f2a540c392811d0e3617a44ea915d1baa2f641e8819716821e9c88194db0b5a0bcc95b95d9073d11de0d58b0d138627043ca86310bd2162415995030e4a457458486cf15ca55bc38788c31bbe23ac891844708ee47ec0cb94db160e15944ad44779382270c3ca950322ba10cc2f487d315de1bcc1798b070fd60cd423b917d031e4e5a367c7952a061c9458489c11386457438882b3086618c42f4858922061e9c58286590d6a121c2b486ef15de0bcc36746ef8e7a49bc4a085f923151b3e4e189c10dd61bcc583810b08ee0c6c9cb82d706691a6621d869910211aee5318715161d1a6603f830107aa03341bfcc611501033657a8a6303462c344e0879506fe2bec06685b98eda1df422c40cd95ea298c0d1837f15f61e542f48699160e1bcc06685b12a061c443928b090aca491c2dc88f08d3327043ca85e908ea187c9d7918308b116e66ef88eb2246256a180c3d500fe10ec18085b910221e0480c86072cd23e0c0dd85e908761e542a187a703aa1a0434c86bb0d9e27c459c46cf93e2213235dc79522064a8495b90f11c3a30041ce8363081a4fec18d832126891a6630486070866571c23945b9887620442dc869918c22a5234cc81d1baa0ef454145fd9e8211ca2dcc7950f0217a43d385a70f2a1e042f484730d0226242d645a798c2264a180c3d508760c0440887811f0601fcb348b0703762c344e085e900321e543d3868108e62bec20a9365122625741dd8aef116a16e441844739aee11660849502860301fc531843b04b62c3418083bd15f63c4c1ff8aee87ab00641ea807f08832c2cad28b6687ab01fc00c83d517462c2c40e8b7687ab10ec4088b5507aa2c2a157c41d088109263ca8d0a81e710c40a28bbd0ab103360d190f522da17f435d407f80fe006406680f30492169c1578459211a065c1a2847288b311645bb45a788aa0abe2d382af234e32bc5bb42af883a1a648468535032e0aba34ccb772b062a422d3ca4b146a469c3d9957d1429123664e8b7889172da42458b5a86f717a43c0960081e7006412480f303ae1efc246837b211a06cc0dc80ec88e710742d3844481e710ec246837b211a4aac07994b10c720154239448da1462d52124c24901990e7e878831a81db086c218848c819b01fc00c80cd01da30d4405839f16f6512c846819706ff10541bf94952a110e7e4058b7b152e2944109908d032e23ccaae85e511862e4c6ef951526c62e6a076c0cd01da0e7cb3745b9ac1e56522c5c8790dbd15568c18108873f0e7c03f80190aaa1e540eb85431a8210ec4bc84370b162de45028b9f082a15b42dc45438bd21e040dd85431f0518ee78387a68b731e54205824720a620248ae95cc8b1707842c5848b882a122a2c5c43712f235043ca843b13ba2dd4284856d16e659a4205824716b620241da915d2b9a40ba2aac07f087609841cf8795086e342c08e855516f228145cf8415117a15b47918013002a3cc49d2840a8aab0e7c28487951a1610dc03f843b04c20e7c2aa84151e46102c3c095cd1e6215b41808a8e8aab1e54685811d086e17a44ee8b73117a004c00a84771bc220248ee8246873f01fc527879500fe28d42f48301073e28543c081bb1f06075c2a1d6691e7903b6066801916ee03b400c807f1496078420a80191746122e3d7837f068a51444bf844501de230446188b51bbe448caca916b0fa60d3cab286ef0d9d03b600c8a9100320c045d140cd80fe0064066848b01d91236ae392ee8917423424581b303ae4aac02a837b1016086c505805a89174aac846805501e60dec21d94b10c7211ce9368ae687d3162423a861f075742e493c4163836606e497640ed803201fc06680ed02c629442848ba682c71e5421d807f18ea04648bf87c50bd2162431983ab03ae1774242855506561cfc0b183450ae214244218b9e82c717a42c4863303ae17742aa84850e2204645278a4922ae1bcc4a58c5108c2217c7c18162875701fc27b843b18ea1e548bf938304c2598c21d8261086a4e2427b8c7522fe4e0c1988a4f0de628bc1d58d0b22ad0eaea448f271dd63cd41ff83ab27f60d7c78740ed819a10ec0768810839b16242fd84e107d218720cec769217a1aac2ee4161a3aa1f2485c918f297103b62f48589043618cc21d879518ea10d43e2917f0232571c388816101da075c6a085dd090a15543559115065606745ca856d0a8a23e44658b4f235e212c1da8b6281db05843ca917f087631d413080ed270607321a8c4730b5907363ca83451a16) (q (ReplayFast.packedGroup 6 0xfbe21f88d10d350f566528a4e87570ff454b8c4d075608a40e8820d14a2480442e90c5045e4c9c08c8ba1101e2e9c701930f07de2e4a1d5c3fd189a203c5d38a0d14160ff4106822d14a24c3c5cd842911a50a4e1ea8b6884d3432401790b927e10846789844f2055058e041801902c62d7c5c281ad0421058e0b1908d032e0064108c8fb1711058e00c8b8712862e22077c42729b902e61a18fda8107020c40781630107020c40880ef01722bd2107d0b9106102e65b58b69041e10b4b08826916d2083c5a08b6b085a584451981e10c6627544ec821b017214245b186a119560bcc30386130f921f1c1f8898f004a005c0ed9095071a1aac08c81450f1653ac5b2819d0bda08445b040b99466078458b83bf010e37a417980b9131d083e5b58b4113aa27641fe8b5b084610b41078b1704d2094c9109389026a004c053949c84d32d6c844896f2246365c3ac8ddf042611548b59363033a2d8a107c3bf0c8d06760cb81a529b608a2077c083102203bc5ab8b0d174e068c149848c81df020c40880ef15de2c3c3d58cff045217a40d181e126e60ee457d83fd1d5a54c41fe844f05e64eac1f88389275d03be134819d01de28bc12995e70b7903be4e789cb0a1203bc1078b4f1696206c5a9419d84d2068c0ce8293075511062169610875711543d58cff045210b4129938903c20eac0df804d008e49921d5c2530bd24ddc304844108b631ea149c21b08560ff41dc83aa833b09a424785bf091e1eac67f822903460ee4789845711e605240f08ead1fb6124400b802d03b6085c6c18145033a1e7c3ce90312b9a1cec817419d9fb617a42c486330bba0a4c364910320621df42d18731033a40d2149c63d0c724a74149849d0d4e0b8a22bc1a307723ab47ed916f08ae401a2dfc7ab19fe068c22885bf05560ee40f08e79089a4e242848f49037e3b5c02a84691e2d16fe0d183b91df2555422bc34308ad12467568fdb037e29ac0268de902ae390a247c3fd034610ac1dc821b07574fcc756426996b209a4528961316f61ebc67f82290bd2094c506842d26ee18242204269834614245cd88a304520eac5bd826922d626ac3ac88611726233490a91910bca02242b98461250638121d5c63307fa086c5068a0b03460ee440b82290b1217a423a861f092245e423587590eda499c1d588550d7a123caa84491829207845c980891bd24a7475644898ad217ca108c5730f561c5c962896510a62982107c78f0f5615b438b8957091225c42d895ce81df1e3c0e7862b0346179470290f510a6215441385f7041e08448a38ddf24ce16fc94980ef045512263d592b30fe217ec922896e81df1a74244875d0ec203bc24848a38bc6355a041c083101e228a2dec5bd16b1228e041816380322d24580801916be2e2485181628fff153c2ee40838032020c5a48b5914ea2bbc6b385bd968a084c451408381061ffc2de88f91bfe35f49b588b7028a04fc4798047023a4f5a47ccaf5161e4dcc57d48f393ba282c9b989d48fff00645af8b8902c74dcc5b6408382c610a41fe8a2d0ffe298c57a8b0d13862c3c3d5878f189a28942848b0711a62c2c04189f30bc225bc58287f112ae1c44a5e8b0891a70bcc36788d303aa0764864898e91a71b3c2f882f307e253a49d58c8f11a64ad451590c90f26177403980770669234e23a85f129d245ec9f0801f004a064c0b0819d028e42923ffc2f308520ff41f894e92756323c51686a10436359c6558b7f2baa265c54a8a7d0f921f1c0ed86ab04524c64a89878b0d0a0c62355c5e9275e1df48d1918f0d5e17741f4c6ab278d058e00c8b8716be2c045438b8919521eac5c18163170a27cc4b7895682c757f409f8119003232a45c1966714762e1c5c487ab0be2075c10d84310c6627a44f282f302c6234c1f487fe91a70064474895d1b2e1d642d694db08c251245c043e98b122e0c3c785f113d2279447791470fe21c4419b942b0d5e02dc5be920b07661e4c1f48b8091a30a645ff45bd8b7a2a5a45dc41b1ba122b60ed82172329228e5a09597168903ae075896e910337640a58e5a80b7086c02d4879a63e0c7a426c27f05bd212e0d28c98908751940c04831a58e0fd2410c6a3278d207e028967c903b010440f47f3965a35b23dac77f1e811ec63188baa8dfb188c37e475b821622ea39fc7c50e7d19be01a866e8e93140c3a447418f8e2342386c7930e191b3e2f586ce8e7b0144b1e47158bde576a387c6492b591aeea42928c8b77552ca6f45a78baa467a2b1c7952a35154e8f18e2302a2363a29ac881071e45e2247c07b03cd122ea2983ff05e60d4c494833a81db49b4076447787fe32aa225c35324b1110609a87c31bd510060de8de087e70fcc4da40958e2e025486143d190d623c42dd43b389c6158a1d6c1d7049e452c225437fa30a2022180c45d08be2ff20e6d0c907d1047e085817c819b40fc7bc836f201101fe26385fe803301fc0668019023e0c04405908d032e07341bf439f95d22d6a1bfcaf518ee2c3a180c11f088107364c4908c823f1f34b48880b039a0c0420d908d032e469c1bf87f3068a0eb41cf811f1ba90eb61d68a14873f469c2d3908d18c229d429a8401091d0dfe6308a968603469c8468197161e0eb453141cd90161f34b488b0b13ee106c5d28ae9236610fc5bb88c10e221c5c60391ef173a) (ReplayFast.packedGroup 6 0x47c5c3835116022a1c59383bf159629ec5c283a916021084966892710d6065c891960726ca2e021a8c351075300245b6435187922a1c08f8b27077e073c4f28acb081a084c1d483d7147609840438ac3243a2e140cb878106a222f21ebc3a915962a1c59383bf039e27a43ca8437115a04d41eb964d17090f5e2f685890f02247c5aa845687532a1c59383bf039e1e545be85e51a1623945c143a3877e29ea1c0d52b04c22a0208fc80d150e2b2c08f8b0107020e8c3ac878124122e121d1c20d039e1e548818b7d0bca0e8c5c28587034a212c53d951f23ce16cc5c083a910ba04648db8be517050e8e6bb879513ca17a43da845887032b2c5c38b6d081a4b3421089de823f2e1c5658795150e279408f87590ede1dfc3c08b8510a223fc4b1915308b22db208fc5fd07022e143ca910316fa2b2c5438b8716da103410981a5039e2bac64c83a300f602245c08b83147604dc2bb811e8747084c3d781a50b0e17940e7964d22d6217445a91b707460ea41eb4381970e1e548818b7d0bd21ed43d386b513d2279435f91850f2a279421b8d0b10122e0c38881090ad2121c3ab86ef0702581c2df45fd88661f143ca821b15ce571c2e485fc96c32e1c5adc01915b52d560de83518bce0d42349ca2f0d262d12425c20d109516ce10685b2968f0efca18419988321ecc1e181a903312d060e8950690b71ecca7c44af8bca216c2574b2d8f561ecc56049cf8b2200640d289ce963307dc92d4b1580320d1a2ccc8e1215e166257fc0890bca47d48d7462795fe189a585c20d03962baa57ec72327512bd60d8926295e3178c0d281e895d7178c8f381a522cd115e3e18457005d28e69cb8842944714ac18a852c873f0e7c53b4a199446006450c4a1d9472006450e4491842a1242567c62b26290ee61dc8ab491c71ae4471871e9587178c0d2916722d52aee77e8e2902ae36d2549cdb118323892548c1191b7d2a2652b8acf156a22bc55d4a5d915e2972540d38915d529ee0e5820d22d123962b488e487e70fcc95c484f9c663ee442780fa83570f140d54a778de63982539c4330fd529860aa815b1b1928ce0ac8e0c9453072c20f8445118a4644b11931a9417282c70a81591cdd282e0a9814b1ca127ee116825a8947128c4fd4027a122009a503c5210b05236e46d89ae940700645134a01a69e45624fec19106b5209e4138b0093f741946fb84a920b9262690c87572121236e00c89e488bf076caab445d88ba117c46d493d802e0d6a37bc4cb00961b2c93493db0e1d00160028cfc85a70ad415c90308227173c1024027804e1bdc08942b1856224f47cd42d185a23fc47ed82d31bb10b161628f5d1bb20b2c7f84917922e26246ec49f985ae134402493b693ef2bb497e49f584ba3caa4abc25b1e5522064ab888093e3176c96449ef82e64e020f5c0d9060a07aa4c4c9891fdd252e4a58efa93db127c2c1496d80d225b24f5c04927d927766238a94856324f41588f5c91a3012447d84d10b0202f446894e093b317a42f690ec93ab181c89049d38c0e4a9a4e7c4fb14ed272e30492f29393075c12649ab8a2642124cbc68321ed26568a18d28895715cc5c544a38946417c2558df4894b032c46944a3894612946fc499393263d9c1b48e8a93270d9c1b98ea68d9b162436649918926557a158c2b11bb122064408e349313054c72d498383fa07d42ee497f970e2d7c40b8b8492cb18ccb0e4961a4da093248bc9171bee05546ce494b92963952227c44f05c903fe02780570a6503ee07d800301fd01be0a3806f2239256e0198090800b00145fd495792ae364c0a68d9c92af05440ab8e0e818302f406085f12b7101be037814692a7057479342438486097a4a6cd591a86165461f429fa1ce0a7a4a5c1511b650b461688df9059a40c2168c2d1059e37a2162c2c51b8a0b447c442c5858a0b0c6fc493d9e960b0c1568dce9263127c23f4929893e129495b9060922f05740a88e68922705dc795491183aa50aa16ac06b05aa2f42468c06711a1240e26891a091f7134445348f9898643c2479c04502ea31fa469c03d2b7611923a4c03d0a061d2487080fe91a305bc05e48a78d460b6c91240f7894613fc33680f6909f213c41948a3818e052c07a45df877a177a427d0e7122d20c6418834506862c9a418c85f1475209e20d84271711206e02294048fe317b448f47b7a96a2b3a20ec7b7082a107456147b79576108c567476194b622bc55b475da7be2e342b78b948dcb15bc52246ab842a1eda34ecadd153a2ba455f4647957e2ba456e45fb8b7e2e1a2dec5bd16ad17ce56d86f315a516fe3798b808b7b1bcc5a7453f8dca1f2a246c4e30e2e159424644918f662c644b789b4891f4224211884e81d7422421180ea891b18ac47388f112de567429f444f808a24421cfd0b524d50a4e0c793c282c7551c125408381060a4c0b18b59091a2d020b1c0830922123c1cf808302c6113c24845b392a649c2248cb6b091f020c1498163041a466c42e90c524e2046445395350826072ca0c83b921ea0ff42d982f3129a0fc2246c1a311f50a4e0b1829316b2020c22ac9430757203c5ab42938526058c041880f08aa0eaa22bc2f5168e0cea22ac94309190eae1d5880f174d0eae5b5912916f50a4e0b180830756203c14943ab82c6020c1d5844f87fa10a417983f10692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b434e4b19914657ba57fce4f07291f263e4908895d70d0c77d4adf86863be2561c5c50bb2081a49ec93d26dd2ae657d894316f5297656f8a5d157129ee211821094ef1864304852d062614aa532c2f30de24f1ca04865d054d288ea74833b066a1ab45e8956f003e58ca4f4c5191769212e10f80251095278e0e88427249e46721f0cb3b15ca2aa44a18b3886db3e141b6901081cb17ac64782f327560fc44f183890e9e4f841f086570b52087418b852701c9278e9d585eb162245ec88d8055256a0c5c4f183188efb0ff42148a2d2a62323c179825927560fc42f493af0eda1df43ce89e906be1a64b25819121725a141f4c2a307d127a617993ab0cae0f8499e810b02d22f1a481c1bb0bd61e044818981298a176c8814981873a26041cb49e788522414afa49e38a4e572a4efc7751aed26061c296268c7f3b541b48ed688db11ac8bc863f0af61db42364859863e0c74145885892f300245f1496380120c6418e8385020a242c0174813850a204c0558bd492b35a14404495580120e744aa8318928f0964a984909828624224a2c049008e0e72492c3751ce124366b88122902706dc409490989363e7a481c1bb0f023e0cb3490f1073923fe190831891cb16243bc92ab098e1e9a463c27104d60e52451c79f2259223e621831e910b10b4540487980925182436c7291ffd215e30c86092b9619a429548518f2e48ea425c2f9131d1b4e2c486d2903743c443c407f8d0201fa3ddd12322a61d641cb42878ef61eec3de870d18120a1c6464813850a0e723dac7590f691f264b78ddf2372448c1ec47b586920e5a1bfc2a3064a0dfa3c8c5eb16311da616c89028e1b00249e746f58012495a376c45d2745045e00481168957052425546e98012020a355c03311451a4e00494228ce30024a0a463f8bda18fa32ec00917bd19660b3881a8c5b00248ec439b80120e6a1cbc009072d0e76004839c872b00241ca439380120e4a207c009081d104600484108817002420545fd8f761c322dbc009213916ce00492a28b2700249a741618c5e05822c5c857037d158e0048c448a7b00248ef45358c961ba2239c09b249902562b28094889b00244c044458b1e19620fdc04703f510ee2e98768882f09f42c544158a061bd2206c2991b8510260a2811d25d9101e0048289073a013418b44058f924ca21ecc7ab0012084c1ec959487ff00240cb81a5073a0fee3c0822887b3365c73083d906921d6437582e70b6d0f4e229800980120f4c2048ab287a70024203801908122d221d4c4eb0aee51749c58bd287332ba458641878bc2061a0b1c1d702c649021c7c9b3003227a21a7c4250f56061e0e8878f0b0e18ac1a79260801300240c38b6083db2e9c21181ed161a084c3d994dc83db28245028aac830f00240c3408da59a2c3a004c009011a07b45c4838380322b720f6c08d001210145ac408d83da02321c0cb0100322a721a7c1d10b0e08542f0848711ba2434436853d2a7907b60f6840515661014178c94315dd07b600481ed10210a3630491d283db07b4202842d26d6051408e89cd110907b60f6828d1596562c52d428d83da00641d481ed00322a1c9b882130032377c891916b23ce29dc0cb8b852c0e2e020f6c40507f62d1420283fb14ea2acc08f81ed0d262d3c0ce888e83db094c20289d1139a1134910924b050a03aa0e9c11f0339061e2028b56823f1d643c08c83045102364088009811a2d6c004408d801200640468abf07fe2aca046c08d0792002421d840d023e006455483410d562a7208fc019153a09fc0e884170f5e00647a292cd14ca0d1443582e7143e448c9b28ad30216256418d408d811a002400c8a5b082a047c55483bb136626bcafc8a1f0f2a342c21b838315aa15b481c411f8f2a17c43da8019136626bcafc8a1f068a1054a2884450eb2231c88187a7128a2b4435a86bf0ae61d0c8c28711102502361e48009087610343d78019023e2aa41e2925f11862314891919126ca2b4c0c38ad70fa61bac2f183c5003226cc4d781e10876073ca6c81ed143e01ec046810b15a215ec29789cb08de10dc1c04187ac0e14d40cb865d15a1047e00c8795082a047c56b85e304fe1ebc00c81cf077a13e422181971182230c45a912322a64d943e9875915a61bac881839915a20d2457f83d3143e0b9c146411f80321e543c0910315a2179400c83bd09f2110c0cb88c32c0e448c9b28ad2801320340048b871596047c1788b6d16021084966886b237256541a7820d1bbe08940c387af14ca38240658039224621b431689e313ce454c3e985bf0ce21bb4b348b850b0e164c177888d124a1e440e943518f2a11643b7847285e30ea408f897b12f210dc0eb87950be20bc44f28b83147620c42b68351070725ec4bc84371a821e542f881d70b02158c3d3838f07064b6c92c890b015a58a22b1c7950c624d4c2b186c307af163408443519fc23fdc1d2894685e3047c4bd8979086e35040eb87950a862e142c383c9081a17c4318827f0f6a26ec5c389e515962e0c51d87af042618a429c8b8117ce2df42c084810bc20d4407483d70dd61f4c4ae896712122194270916b1446065c301860725fa1774178880886a3121c2b682130f2a1914113875910ba218443187a711de48544a286b50d7e465c8c2835087af1604a79435190121c44971411f901a) (ReplayFast.packedGroup 6 0x194487b95b287ff506ca7b82f5064e0ca418091bc87f712ac3728a40871b1afc17142698d7e53c2016c80f0059083e309860d26a248620f6c08314b5069e2f5911b27724fb458840b98ec606a46114011834e066c008402d805a101410780b9080e07b44068ba704fe2a541ff8a4f039e2de48448971232238145c886c918c63d3403d838d15e20fea107c1ed0172101c004802d041e10ac10d9485141209a2107c94703db00b4202820f16f220340f64405805a2b6a134c477120a4dfca3b8e89080a1f1c1a98268841f101c10780b8884f29745604407805a20341f4c08315b50bfe13f8789080e011c17f42918e6a3fc20e3cf8f22de13a2079c0a327f103ae04f8c40805b00b405c80f3084e09fc0e3880d07d20a446318f4d071a1d643c08229180a2a5c0758a82871b02e413f839d072a2514944838d1f6d0a461f4827f0d921e841ce8197089a1ebc14895f122d5113651a8b7b15062dc4284862b0f561e3c0e780890bca12247028b7312022dd442984eb0bee05148a392bb120d071e213880d005a03cc05c8b1f04fe071c55c40f3884e0ff405c9531085228b4350937f28ee3a24482835506a6083c12c93b3080a03ca107c3fd08524dfc1aa8a2d2a62002c2f88813089a4bf4349879d0f421dfc631884d03ea0a8c107444daa62204c2f883fd08524dfc1aa8a2d04fe002c0fb81f10f1a318c99882a30d8a1e7c107d2ad2192083a213c80d010600b2148c7af042609fc0049411063203a417386451c121d6442e8395116a504a0e3c1c7032e0a420e3c1c712fa0d243ac839485231ebc109827f07260e741a4875922a619144ae80e9116a4534338402d901a0a44216802d0172109c13f83d304a2287c56e8abf14b61e3c2119089039e25bc4b890af232222ac22787a10f020b7c11482990bc652dc226444f839e0e741ca870d032e1d4c702910315a1109e4068291005a0fa41f7cadd0ec22afa1f4c42d04a22d6a1c6c0b904fe1c348bc93fb0ac50a6e1ce818f07290a46406802d0d39067654e8add157e26a455b402d81720ff42148a2d0d420bcc9bf93ab033a086c6b38cab080a1f1c01694771d120d4c079c2690c9e0474382852101e509a613f958d181232dc2dd82a3089e1c149c09159254a4f2c1ce402d99561f1c309821b080a0bcc9d58c8f1096263c00f8017005a076c1c691a318120a8c1ea94f4833b54c412c83fd08524dfc1a482f3145a02e450f880d033a0d94a3b8e8904fe2f9c5038ad1153a2b742b984270d361eac7fb8fcb1f2259e46df419da6fe0bcca74884b04d2263c1af861b0caa198414886bb033a0c6418b810d27f50a4632d865512120a8439393c684d300b4647937f05e6005c10e81d5031e0d641c6840525b6083c8c783e913050676a428283050209a208fd337045102e605c8b3908a2078405c829104b20a6c4068b3b0dd21eac21683ef163a020c44e9089023e2ccc4b7819d0f9d0fbe59d863303c24ecc1798bcd19564eac11f81450c262cd41f7848907aa2cba228c0b90522191c05c84508c8f09445364451901a0f8214dc0b9155104fe406808281730a4422880b881cb1ed48a940b98c8e0394148880d027e09444cf83bf0172294453d8a34827f10b440682510c664ecc65582f3179a181c30987a9047e051409f83ef07aa0a6c5d38a95173e12245c8429b99561ea4406825105362b7c1a18a151492122452043efa17a1bc214dccab0f52184c2168251276610149bf8a2d101a18cc14d83ef0c96021c1df8dd6827f04fc32c93ee8c9704741798083151e0d4cacf805b0cba2a321f7ca1514920efc38b84891fce290439383d58bda214214dc11d05e62a5c528808317420efc1a9856d00b63f8432e857e81cb2034072829b054f0e645d3429b8c8e0a44072880d07aa0a9c4a18afb0686108c14d42a7961e2b7ca0c829a81cb191c1488259101a10a4516937f069203941538ba707de2c32153c3d50be2020c93b82a70de21c4441089c3161e192c1a1878f160e2224949482192862b7c42b42a785e61e5c15394250f4e1aa441042a785e60c6418b9409020a043453282a70d460b2242bc1d1141a08349bf835505e61bc4388864b173603c42b886f32626307c5d089410e3a377c47591230cce475c980828b032e2552325d37f06aa49dc179865d13b625e45ee89630632192c202871d0b02120442b43d587aa2942323c80d0522191c12c842d143e2b7452d8087077e0d0c6eb8fdd08462afc1798bcd19ce196632c8bac8c8f0a44128842f953a20343238adb08520bcc1f88349101a2b7455787ab15220cd2072c9e701c90a46148880d155229f45568aa914fa10ac1f04291916e54c44068291133e0efc2174adf8686294253ec6e908a5267e54b8a951506123c9b9821321120d2453e896f133b377c89191530eb247141cb48b78522296c1df8adf143d10be3748f12852310bc575800907fa0a446ff880d032e22dc58e8b3b1f562c5a45bc009052237fc45b8047133a267c4424aeb885e114ca988aad885a067a217c42f140a28244068ba72a622ab41ccc39916f110be5aa842f101a1ba2217cb552a62114c216842f0106114c2098aeb15f61f245874aeb92862bac5284b55aa6220345aa8009143e2b7455f8ab7076e108c1a1959296b737fc45b936b2712011c0a28f7508112d56406953108a6)) (q (ReplayFast.packedGroup 6 0x2d24178c45515dd09662f492ab04b22d6417e87810b5a06f45ab8ab305e227344e88ab3003222145a44259956600645a4825904a64aac13c8b5684b30bf4481825916b22acc3c08019169227442f491710c0e16b40da81bd032e231c00492ab16ae0d3c4b78ddf22d62d142158300869f2744303926b2112104c5a2830181da4eaa17ec08315650a9e21683d284f32bbc4a18b5884ab232ca84424b84c2092a076c2fd01d908de1148b4900322ac20cfc19f03a5088e5c0801915a5085613792c68423040c277870a83db07b47fd90010e56400a0f6c1ed0e6a1cbc80241ed90da3ff20e9cced0e661ce483f419f8e621cec83e419d924a39e208fc36f1dad04761928dcc817305e40b6845d272902360c3833a805b17945a3400b901e002a014c21f05f22d0a011c10b0c3e11b2005c80d005a00a4129800b15b610b453e400b901a002c3748029101a002c1fe8009005a2b7455f8ab7135e26cc457908914b625bc0119123023d00a6406800b07fa0024374819c801700b4220800a804737fc0d995f2802342bc6ef82232956165a005c00b00222c345bc880d15d22e9a008c00b004610bc406808300222c7c23b401196f600444ae90c5011900465cd936516f5002e217802d101a002c5028b0d14122e9c05c842909161c4421f400b901a10bc016801104aa00a400589c1161e270c21482f326fe0d24041848b06a61c4452f8915039e1e3c19a83e125260a641df897111560eba005c42f128610bc05c842926fe0d4c4828a2d05e6002c008802d04aa00a4406802317362834379848b14be245419a83e1102a1ab45e883bf17d2004c03a83a3045217a43c086cd0dea45c43cf8385288211c49ee8dee817304fc21740658ade1ae46de4029901a02e2011c02d00220954032880d00462c345bc8ba7152a4ae4439897716f22e9c3d98b0d084a26d43fa94ff173d008e016801104aa00a40118065101a2c7c55c80b903a6047205cca6312862a5a011c029005a004412a8a5b15b62a740118abf0f5e203456e92b9084a0fcc4398ad512ee5402032c029004700b4085941b207a10a46059385267a4dfc144835506a629940c3949917a21ab40118a7e805300b4085801104aa20340148083080a07b455b83e9157e2b7454e8229197210941f98c9f0c3e084456a895d06d64402014c13f101a00b4085801104aa2adc56e8a5b15b600a43be822880531eaca7680b8802300b4229801100520194214819f04fe180410a810b0202553411b81b50f02231c3868661250108de13f800b0c4a0bfca3e87a10efe163c16f911311fd085613f941b0ce20bd4190832706520b7c18087a123ba0bfa0cfc453085201940148011032e104c406819f042a0a9c08ec477023908565698add073e2b6a0cfc02d08a610a40cf8065001600a4008810b17ba506c10a85890bd206d40de87811d0e11d40c3918f02f61e9c13c8b18842b114c21480650052104c4068229042a113c23b89dd16190856114802d0216114c21480290826203422641678f02233208eca97124e2c3a032c453101a10a4041819c805300444068d07005206ec0d981b9010601944d089b7134a26a44cc4065805a17c423c880d030e019494089b9134e266c4d489a280cb00b42298f9507fe05ea014cd07005a203403280832ba200a4138826d04d609bc3328aff14de067a014c02d101a341c0328083187657440058011030e059c014811d08ba55342bb862519f5059e01695d11876061c00585f108f24a040178f9502f60bd413c83172b120a2c1c8816728124f74613416785ea2f74277918f01ce1e9c30a8b1880cb08a468385f1005a11e40088197101a059cae88c3b136626bc940939700ca3e540bd8ad1069e067c03d86b91d1e2b4a0c3c1391461019661980b3023a51c2008c453082620340088d0700ca020cb038781072e0d241538ab92b2a11dc45a965f173501960328d07002220340b38781072e0e741a4827f033e2b7452d8adb153a0efc4f141679a0e20340ce40659a0e004431d8166802300b42298413101a08a46838407030e11441cc858702922b744d689b114b62b6c54e8ad3157e18ac59681cf0bc62b3c10a926b092225bc4ba8ad5215e2524438813909c2139411b907900ca2b440919349002220fa228c187080e341c114802d08a6104c406810b089a0e662278477073111362c38add14b62b6c54e8abf0c562cb40e785e3159e0854935896f12ea25244388237023214ec226444f84522a5ca8f8b0e889b11340bf4187880e164c6838229005a114c209880d0be25744a9c8c3b25ca453c0ff8a1708f2067c2ec807b030e11442278477161a2de45c88b990f66178423186b90ade44e446f84b288ef1f2455c445195ba2b6c4d98ad30be62b448de8a390f1e15bc35c857d0ff61c448664187805a20346838453080e4b940cf85f108f2285c61d95392ba2164c1148413069e11445868b7917222e9c50487b3030e28e42bb8b9e88a307fc97285930b0e113c3e48b710bc2278457d8b71262e28e4243857716e9113e5068b93237a4e5c35c82f51e52265c616434f95ba2b6c54e89b3157e2b4451c85e1069e11362bb8ad4880f341c114880d02ce10161f4808303da2afc8dd8ab682cf00b422985f125ca248c0ff820308f2067c05981d507fe04040ba816710f247b422e88430592) (q (ReplayFast.packedGroup 6 0xbc4540466585e228e222bc2f108ad19861788988804f0bc4013465985e22802327c2f112c9192e1788960839b0bc40e643ad85e20eb2323c2f12939191617896288c7f0bc44ed460d85e232da1bdc2f106f5058617881608c030bc48c7443b85e210ea2fdc2f125dd016e178805a8b170bc42c545c785e24e522dec2f122b916ee17887728b4f0bc493645a385e2169a2cbc2f12b19164e17886ba8ac70bc4a75453d85e24a0229dc2f118111436178929489cb0bc49eb44df85e24322259c2f109bd12b617886c689570bc438c44a585e224b2248c2f12431122e178915888f30bc46f2447785e24772239c2f10a7911c617891b488db0bc48c2445d85e242e222dc2f11241115617890ba889b0bc4848442f85e2199a017c2f1005d10ae0ea85dc88531a041a94425837e070c02a9682882317642e49232863f0c7c03e42f385e601f218ac36501050c2e1db8a6684a316f42f9800b003217ea05ccb7d0ad22e0a00dc0b900360a9c40882a708161db434283a304a106763ca93068173006c21582a708220c44205903729b617a42d686870851006e21582a708220c2c20580090746100422686310172006c21a921f0e7e568c0eb842f245a08143ca87a722fe034c45191151305006e17880b9080218c42268009048e10ac153841106220c5420583a3084a0f7c1f2842f0f2a1e9c404867d0d46034c36b93dd0cce44941ac801b04ba01660ce805906e62bca02ccf2106f23b5a00dc2f10d4619f460d820500b2076400d442585e202e42008631089a10ac153841106220c2c205800907461fe42db94ef0caa1e4c229825d084a1fac105821f043a1e848de82e5040a55bc0e482c9088e2a8c22088bb1531114e22a8e1f0c7d02e621582a708220c4400480b904b6114c22a84fb1c3e177c76b44559cee39e41b38e7088a71044188840b00120f7c217845081731134200842b054e1044188830b0816002439f842f0172114c2ef8f211dae0de40ce445389f6067205cc2a708220c2c205873f0012091c188831507460984318879522fe0bc436b821b0f4e19f435195d901a6199c892875f06b202e4365891f005e02a402c40b985e202e402c926d00b51136178840108560a9c208831108160e8c2e485f10f461e9481b844d05ca11448d4847304c1114612d819d09f63b6c1bc83731e4106760ce8e84889b0a9c2058411062210ac3d187f907ca10042e38009048e40dc40487a50be2172422682c90662093412d940c889b0a9c2f88447154e2aac40b8a52885f1a14a88442b801210bc0e185f1054e4abc1788009085e2bb421582a708220c44185840b0746100412387a70d0a544422688090fd6432402382e517a20b24227c44715511136219840a888f0064593442f8bd210ac153840b074620443ca87a70d0a111a215c2a710220bc421586a300120e8c33e86d70cce1e649ee84f7054e102c85c8ca701a61044188830b062a1e848c183e5224a2334a85842f0a3a1434aea442f831e00240e2804714f2070c57687a50d4610bc365849d05ba177419881d703e22d342a98a4b1432287450f8019041a380c51e442f85e2102c1f283df082200241d1849f22062f44511842f2a56113400c8b27170612b451d444d88822b2c42f8f5b1f723f7c7f48e330cf21292217c40b0792051c0a4842f0882213ca468aca88830ed41db8aa2885f00645938b85170e10bc1db87631fd110be5938b85170e1034b2a442daa4e28ea215c7a108560a9c20588110f8e1e648c183df101110ae17882a70822102c1d1842b13b60acc408442b8cfa0a9c212842990221e549ad4425854e102c207c4330801101e2028c951a760dbc6874405880a29c4658440586ce0dd46924401854e20421ffc5f10f4d0ff61fe8e4506de38fa1fec36706ea39021f9c3f31f820d9c7df43f386ea0dbc7de43e187c20fcc8068371209d0fce1f0837706d2409a1f4c32302f50f867678ea906d63ad21e9c5a30c490ebe005880f081d0eae7b68f9706d63dea1d4d157075215b452243a9a2ae2e521d1c2a711b50e7ea0d807c86330c6403e415f8236057ca00439992d601f21c7c6df0a690d4e303939083130bc41378188869f4374a1087550fd90c765af830180322ada17ec8110f3a542a178c38f054f002c03e4279863a01f212ccf1306d63cba129c41b193509463ca8458846f0d44076c77f14220e7203ecab300322d2412c880f16ae09e411b8a2f04b22acc04186e9139a094422d80191692094c5a28d6714ea01f42f4878101da2c4c86d8981077e021c14d80551e2637a46c4806900b503b612c8ab30106094c5a280191692359c03e87810bd208dc517821b08561ba44e6825108b614245a784752c0e1004a7581b501da0fd2129cab304b2020c5ac82132112123c4b78349133908de559801916920eac1298b4504b22acc041825108b62734afc8a7504b22d643d58ab301062734128846108b6422444e896f169e42bc89185971cc208dc375861f2c0e11ac0da8b4b075212245a94253956600645a4825304b20d3a03ecab3003201f4559825916b200645a482a705f90946128825995660064b364251956600645a4825916b20c0403e825105e10c0612c8237156600645a48b5905fa1ba44078b5706022d141a7c42b14f90c06844896f1e4a377c891916b0b2a454a17ecab30032) (ReplayFast.packedGroup 6 0x22be709815d146522a65f09082885b10b408d838091472a6408d8aa284bf04fc12f8058914309f4203411f9e42047c78540fd807a0a9c895859511b220ec07e80191709152e317854a910b3ce478c83751db9147628e90e4901b00241f2819306b51d0e3a18e8d1f2e0ddc7bd47438e863b1c1ba8eb28e870dcc1bc90468e3f1164205471b8d461aa419b46d39ba605bc67246a18fce006e00d813e8ccb3c04715814d1cad0fbe1c6813f07de006454388a917110fbe00483ee8c6f216c56e45f38c2653a41fc45df95ca046c59345c7970615b451d45998eda45e21c1c3830aca0f5205cc0b902360f542b48b0487ab2c2408d8b8287072c1c08d8b8084a7289451d811b82360e0a11ac1b3005d046e09f83b503a2106c00c880b15b650ec2f98019027e106c1da81d110162b6c6e882530ec62b5c2c48759088623048628235023223148c8820b0012091c31883a30c3e536c8bc88cd0da618740cb8ad100aa2b54289850b2b62046c52d8a1f03661994535817c87070e0c3c78b41027d0ee63c79672827f002418e8009027e2ada1d7c80b075b0ebc20543a78f36384c0a58e3a871b2db4188c019157d0a162d38c89005d099e2ef83b914ad08461088267020610dc09a90950e4209ac140828304fe11b440b835b0aaa1e84142832505ea171c1714285910a4e6401742678206202c0818437026a084438d872112f609ac31982670d123df431f8471218e0cd42c6956f17d21e942f482d114da2cdc5548b272c9e2c72133c10b020610dc09a8211212a1c6c390897b04d61e6413c832505ea0a1414486a10916192c8c186090c325774b2382672c0e43b2142c35b074e177c1858b5e84cf040c21b813504d603fc295853302ee12ca108c1030e4200240818437026a25ec135810b06060c4419a88850422182430c80ff0a66169c22d93992235084609a826b0c66465432585c90b9e176c140956e82070a9c10888110206015c027898700a6005c13583ad04ce00240418acb101a296c14083d484cf09ac081801700a60eb4108881100ae4aac0278987071a00645c28a8716fa2e0c9a681a5050a2c9c38f85990eb2099a142c019050a0c545af438d871a2b2a1d6c5f107590e36408810300ae4aac029838d04222b5c56886b9155258bc1428a5b069a2adc1e18eac871b20440818057009e261c1088637071a1d0c565880d86820a0455447439022261c0e987428c6f0e3449f88ef228e2b2c56e8ad5141e2b421eac38d15aa2b4455481d311c50e3656a856915a10846408810300ae1d6a0e9cadd0e2e2b52081c811020615ec311826b0c661c0c3ad880d0c6e0844347861109da169c30083d5098e1c9c0cf410383a609ac31986230e06042c40681030a6614bc4e986110c3213b427785a711421fb49f687a308f21abc1c685c702f205bc22f48a18806020c565826b026a020c2d3864b048a104c12788a11182451c55f8add2d262b52450c5df0885040e31180090ef61fb490b835313a605ac0bb8103113b169c122462d80320ef452d450d8b82163436341d383a6040c09581ed84320bd4a6b41d3a1da204413585a703a614344ec87790c3e1c0c08581ed13aa18b488d450d8ef2276430f868f04d614640f6911b001218b43c9820f0f4d07b600f827f2c5e4eb20e9c26b21da20443bc94db13b2187c2c4868f0c660dec0178295042e063c2fe850d0d8d067e0f6819f0e6e074a286c65309da1432447c6010d992226194864a910b040c10c94d68d671acc217487980322e1a439c3912a264962438c2f501cd21b615d8f9a8f271e4c3cb8491089a1fb203ed2cb07fd002e005807c90b357ec03e4029805201f231bc63700f9085610a807c8047008c03e42ff85fe01f242bca7700f9214e9bf807c8d371a6c03e4851911e01f2427c9e900f9206e40d807c87b30f6403e445788ae01f2330c66100f91a4e349807c909b526403e484ba89a01f2323c64700f919c6338807c8c7f18fc03e460d8c1a01f2133c26700f9210e4eb807c9043262c03e4817995601f232bc65700f9204e5ee807c8cbb197403e480da93601f23adc75b00f91fee450807c8feb246403e478d8f1a01f23e4d2eb00f91f1e5d4807c8b2f165c03e47b5ab1201f23d4d3c700f91e669c2807c8efb518c03e453d8a7a01f23b9cbb700f91d865b7807c8ebf429403e444d889a01f237dc6fb00f91be637c807c86230c4403e4313862601f2140c28100f90a26144807c861f0c3c03e4403880601f2182c30500f90c26184807c861b0c3403e410d821a01f2183c30700f90c0e181807c85ef0bdc03e42fb85f601f217ac2f500f90416082807c84ff09fc03e431b863601f2380c70100f91bfe37f807c85070a0c03e428b851601f218bc31700f90406080807c820f041c03e42f985f201f2072c8d7193e32e40cb895d01c91d4e4af807c8e071c0c03e46658cca01f2085c10b00f91a86350807c8e5f428c03e4719a7c20d7c32686550f261b2c1ff46f583ae26ec10180eb03621024378d5a7005d1b9609d80e68d8f14ec35dc6010f4d111e1a58abe869b0d3455b43f387e63d4c7ab836b1ea90a7e87f829e8017002c22346ad8c7a4f42178c6e3085d083e178820e842b0bc410a402385e2008a350c2f110b11a7617892c28d370bc4abc437f85e20dfa143c2f1050d058e17881628ccf)))) (q (q (ReplayFast.packedGroup 6 0x501c3f0802f05ea09e2142c2292a8a4bc2114c2a704521a8409f8c15050a38f42e085cb09b6013c24f86c9061638f45498464845317042e584db0f4230541428e3d04510a162e085cb09b61e8460a85cf21660a14114c589129a265411442858b82172c26d84d7182a013c15386a106060a1409f849f0b9e42cc1308149061611962c48c3d17ee34dc69884fb00321d22142c2a704d61854308858f0b96173c14082d72166096c130828502e2039a14bcbeb18fa31cc28185b2809f4a8c153804f0b96170414b84db0d9254ea14bd34b0b961704aa284d502ea0a5c05b826118fa317439b8c78852f172c2e0954509aa05d41878cfd26960c3ca178d4d08ca50bc9a5858929d21cdc42f8d2118920a5c1b88b5c88cb1cdc6c341eb83d63054308860308ca14cc38185890b1a07aca7786e5060e032427b85b38b122fac6398c85185e032c07e41eb8dca184430184650a6609ac2c6863f060e0a9c2d9857b093e172c2e785c10cba19648a786bd03d6136a32cc5890b1e17342e785c103820e44103865907fd1b96308860308ca14cc135858d0c7e0a9c2d9857b0b96170437288bb0d7a136a372c5b30af60a9c12e86110c061194299858d060e1a8438186130b12163c37294ef10620c0440b8361187e35641b88d14919f2b2c1a28a1e906300645c38b5f26322e12372c2a704ba098413586150c22163c32e890b0dca00ba232c5b30af609ac2c785cf0d36119405090b3061e16242c793c304fe0a9c4188cfc88cb0c3c15385b30af6098463541eb84c231cc27b826b0b12163c0248659038231e4617866d0082119446790e712060c4c0f58a4d18fa03240628c0c9207184430185330d4231aa2d9c6110c0614ac189852c845308a4542801914b10ff62d983fd1c5d23be7b28c930005238e4fe85dc91bb063c01748db943e15b456a48d98b1e063489248d18ac20ea485083fa8287126c0a185588def173c2e5858f0ded23163cf957086030c0455a48af864a0c6220fc41f236623048ff487d8656067241acad115ae494456d474195ae423456d45638746158a331c6630e81071e14d81c68a1b0e8c28643b9877a0ee235dc3a30d75190e1b28642851f0a3c18b402d839e00b23b9c2a70ee501c61368070822309bc0884029880600a2138c2710e9e10ba330c6ff0cc1196616d88d08bef002432c45f583a2178441a85f70bea03ba41ac62b0f1e237484547f5821a1f7a37bc079005d1996033818882a719940a98e0b02b6394a0a9c1552acd053e3a28f011cae05446db400d82a6003437b814e8e83122c3a0414f829e366a3efc281063d0bc60a982e9029e0bc46cd415382a622ba3cdc7030a5d01c606a8071005d0fde26f83f68def0bc43cd800c87e709a423c41138b82044a178c79b14c1044635182f080171dec1ce400380063e3c3fc86a11ee204442d983090ed60fcc39c83ab0dee1cdc7b7873d1ed6370401b82cd0e5a3dcc1538ed502ee09840f0800b0662396406281511985002e15382dd10be002c55146f7854e1fd437b41119f1e1a84074811106351bde45d8ed48b171a0437b44058dbe10ba088cf8f0ed6000c3508f710e5a3dcc19483251ed20e947a340039f1e0dd41b386a121fa19d400185b3007604447df876b05821cb49f5902910fa21dc1958839112e398c41a83f9803244d2088cf8f0d420b9c18d40039f1e1a8487e836706ea000c7c787f9054e102c3b58ac906120d941d187390e5a204480f90290f8a1cfc40287df07f204040bb818d0b15000e1ba83671f1e1a8487e876b00062b242028739203e1f743f49087022205dc78840039f1e1a8487e830907e61b443b582c10cea0a9c27b88c508161f340018b3e918b3e3c1ba8367054e042c3ef830908061cfc40847df84ba3c4238fc71f06ea0d9c693471f99660dac64945b387fa23121c4cd3d06de325a001c935126e439c86b908300060bba17ec00911b216cc17e93e1071257922d9c8ef054e1f8c4088acb08161d641d18381150e48242dc8b8485fb1e8446c86a1054e0bf418182810b6617c40758dc9054e1c7c3ef47eb8806204238fc3a31016102c40284df0fd516ce34683a30b661f7c3ca88db211a1db438f48db827e23bc27d87fb9d023a0c39b8e748fbf1f8c40845b380120e8c2d981c285fb23641d182a705fa238c2d9c77911b6102a17ec13f11b2114c3d0800907460a9c2f880eb0ff64bfc216894f0b06160417e862f09d616cc34d851f031a187412387df10211feeae980b703aa208c66542fd91b204fc22986a1054e303c3fd852f08160bf42c048ff8216212a477c01902362a72471c13f0012070c22948df91be238c7f28fd506d23a7a471c8e311d60da475087291d3923ae7f187291fcd238e7eb87291fa5237e46f872d0e6e3b2c81183692095237e82688df06d23b243988ecc91bf4084398902491b31f8c15383a30816236446dc8110b731e542dc48d9854e102c179825d04b602c400483a313ee236496d8389080229cc3d084df00a60b9246cc2a708160bcc12e825b0d4200241d181d50a7a4f84425828109be29cc40848d7948e0972465c13f15b653ec56e48c78bd62c448b1917a817f127c05f48c59c5a0dac71848bb83ee098245bc46d1011228e451892f00322b8a3eac01d00ee193a1d3ca370faa28fa0a7c155029e36420a9c153074d) (q (ReplayFast.packedGroup 6 0x445411e8334852f14d427884450389097eaa0952f071e070a064c0090746014caa192f90a761b2420182d70d420c0caa2813f0872189c54f8a550e5a1ce4064838920e9032618186a100a6100c21c862704be04fc54f8a550e720024aa0830f0dc203248768abd0a661b7c317857d1ab50326201862708721a840d988c70e16032412e81710669032620183a3027e081c0758abb0baa00bc01580dd0c8e03241d3425f80125504a9781c304b614d463886de80730c3c3508303027e0dac1d687cd0fc6097c1f08aa101960a5c00c908d06e22efc446889121ce20b441c803906d10dc609f830f04be1a841f083031542032c368840d08a20dc4280c6c921d9103601e840c88a304fc35083e106062a84368830f04be032c004911b2a8600c41b8840d8ce6140c49c4371a0823ac41b8900a87130e8c364853b2a2e13c42be429786d60eb400482a710160a5a1b5c3c90f420c3c35083030012551409f825f07c22a8406586d12ae62234448889321ce437c4168839127600e41b48da51d723a640198157223203e475884f70a0223e47594369827e1a841f0830315421b44187825f01960024aa285c106d20dac6d182cd0066055c1c443699b5200cc0ab80f909ee14042818df111f23b0a01cc13f06062a84187825f01961a841f080092a8a24cc01c840d0b820ddc1b48de7203a0b340ab81e52236023c16b805f1f45103609f830f04be00e435083e106062a8436880cb001255142068da91fd241040ab80f909ee140447c8df0881b00e406580092a8a04fc1b88fcd2016378c88d815705560e2607a801921f5097e2db8e1a83f71c7c1c4411f823e184c77183670e3e000a02cc13f04b60162060c2a7027e19fc34180090c9a0304515867d0c921e943cf86c50d86097c0fd840d089d0e261c48d10881b101c3b582ad1f422fd41d0cbbb2ae107ee09f876b04be101c0048c971efe55bc7d0844f081a4f6c4b686ad03f6127439687391f02152c7d3425f880e184c38f80032ade0d9c1d08f50849710e431380cc81831934341867f0dca002409f87f906ba53a41af80c10cfa0f8c18d81910d021e943cf90eb0496227c102424b827e1fe41f1831b001253a42018017004a0e8c09f82a70216114440886250f62193a060c683027e19fc3fc8191002e0a9c20188110c6206743d2879f0d8a1b0c06082050bba097c88a824a8dcb04fc004903706ba1fe207ec50301f9197608387de8cb3236c00c85c68c270dd41b588ee8b8317041bb83691fb11706751836b1d2d16de2db8e4106d239122dbc37706e238fa2d9c3df0339037e06f80d50635038e07190c08b0b032451044fd8c2254b42db94d0869f427c1a744ad84d609bc18c4465958a159456343f3854e09721f6c69d279a00ba1e6c69d21550e4634e87f286c31f643e5432f9406286a15fc2bf1da10a5e0418aca850b4b6c2ed83fe84af1814b2b4229a0da119c83041eb932650b20d7cdd910da3f6a08ac6e30dae0c62079c067005d03263f786e9143d031604f802e809f292c1a28b848083163c2c4804f0012010402b81c525b20c3c30886030d4214c426285cf25b603140278041061e1a8419786110b124b643019647054e098463c873718f903162c78589009e00240208057018a07142c6840306c204fc61c8cf706e21f8c68640c5808216240278009061e1a84197868f0b1a17342e0959a809f013c3d0804f0082162496c826b0c22163c2e080c501921c0c385869b01e61deca1740c98082162406280c909061612064c04f00821a3c2c685890f160e4400240c5809e1624020868f0b1a0314064878a818b0314064c3910082162496c851b000903162c4804125b2131428d826b2236204c1f9404f8b82013c50983070192162402092d904d6163431f86fb09064f6406984ad0d52045488d404f808217342e0804f0b12010496c851b04ae33f2027c32f0f4d0106027800919fa013c0048d2900820b3c16682b51a9a33045fa8bce80830104062804f04fe0a9c0f581af0de62c8a0d7c04103d6013c13f80c500321bcc5524041809e0024020827f035e34a41538229165200645554229859a2f3c8f08c6a835f184c027804100120e4430187ed04d6163422686bd25e103160278009035e032406283131aa106be0278009060e3542062c04f001234a4135804f00820e440d7800905ce1ed424f85cd0b8203143d3826b01a62cc45fa8d4317f62f3c6aa8c1d007a032c16683cd197e078a0d7c5cd0b821e9c17387b501a60454268800919fa35543998d48822b002467e8bfb19822f3c6aa80cb056e0fb2020c041018b0a5c0274041809e002424f826b050a04540648229149a0c4c0d784d1187e350c60e8d511a92010433980c509fa4c9444641af862606ba08ac04f022a0012142c2850b82172c3d084da850b013c1428297801233f2142c229009e00244a68285052e05dc635429784d6163c2e585c1052e135a142c5891496013c2c482a704fe0a1208ac1eb02290a5e04e853c850b0d0c1a28b248453013c002c0090009013e135804f045201242e585c12a8a135414283030b66032435086e7054e305430a86110b1e173c23280a1005e039c14b800f0c8a097214bc6a1052d16ce30a86110b1e02740b780e7005d11961538261052d0a1611495450092013c135858f0b820a14346952d13d6) (ReplayFast.packedGroup 6 0x30c064853d013601d416e40c9827e097406640c3827e042c34b825d085a2212037c19103ba542c2d983df07ca0e8c425860d0eba030a02cc00300721b243cf87a50f4200c415380c1074601bc2058eaf10220f7c2d98059251644542ee858d08b1016620585b30d920164064840b0c060164070840b07c6006c004831b0526432c30f80de81c3542c90540df827e0b740fb80b1019b10b42c1888481930f7c1f283e30d920024a7495d50bba153c88a920b066901be00180390f3e1e943d08031054e00243f487dd1016100c037916f00b101be201800922de100c18186330bba1b2435f83a300de4bf4102962f093a02ac0648193043200ba064c13f0c3a59dc2a383fb0e8501be20183ee80b3016446b914e800700e43cf87a50f4200c415380c101be01bc3f387e90fba202c00483a300de17f429d813f080e07ec2ee87f90d921afc20180e70106107400180cd05ee0c6c564825f0192038438e823d01d61272001c13f03f6111c00140e783f610e40e9406f827e07ec20387f90d921afc1d1840b1022006c2b1806f23061cfc29d80e704b607dc16e920b095613c206fc7a1027e00c43fc80390d7e1e9415380c1001203f406f86070fd24be42058811042a1cfa07ec7a1027e00c43fc82a701ce07c412d40e7823e04fa01cc7a50f4200c4153813f001200e41d687e9101606a407385d50316037c33580fd06b6074e12586270c26000c1b38f9281cf00c43d08039060606a41d682a70f3e1e94060813f0012039c0e981fb04ae09f458c85dd0d9642c424984b7097609743ad813f0ed6113c09f83830a520b0c1d541d381ce00c43d08039060606a40cb83ad0fba1fa415386a10f4a0304004818f284219ac32a81d3052e0c2460d8bba861304fc12e8c8718a60dd463342979636228a0e9d4210caa1b2c32d879f0f4a2c6447284c726a629e455e8293052d039e01887a100720c0c0d480c1054e1e943cf83ad0fd21f7440580e70d4204fc00486330106095c13e86cb11ca261453c858516321c5491884c726a61964294830928420a4c32d82970476074c50543098d420e8c97c842f061e0c24a8b9080861f04fc1fe81570ed50c0e09f8009114109f609f80090caa4d44a10840684af10940e180170b1e4aac47285fe8353030415380310f421e943cf8039075a1fa43ee880b01ce04fc004908d0ff209f412b83030c66020c58c9351040a1b2c91884c726a61d0c46d875b14b62b5c0e981a91d6e0f0c2324303854e00c43d0803904ae002409f87f904fa0eb484687a5018201648a7820504ba4f640b98b1902f24c243cd862f0eba1d0a12bc13f0ff2084600489fc81cf04fc00486a301ce1fe413e8211060627f412b4303827e1fe4004865b06b9084609f880d0ff1039e87b86a3075a002407086150c1e0634335880d01ce03f44728715047a2af207ec1d70871039e09f80e703e2047a073c18d0c1e18541d6813f00122394263935324621c5455e93c30f36093c04183a9083a110481c40e1801245bc1d1813f080e4be40fd840480730a9c01c87ea81bf076c0eb866a80731e7ca81880b054e1e7c3d287a100620304402803921ee086c00486a300de17cc3f8801b01be158439f83a30636038429e869b245a26441d440e187460d6422c40df843600242f9873f0c6204fc18d80c3031e06449a9874281870e8c09f853d0d3648b49c196510e8501be10a83e3230500e640280c11016006c3cf87a50f4200c487b80090c620e8c42582f30212542c2aa8a230b1a0d6406f80c30a7a01ba018c2a700125514181803901ce446caa1801700a60f9c01887a10f4a43ac089820503fe17540eb880d127a097420183df0e32204420885b301c2288a018c36b054e00c412d87a10012039c88d954300a643ac3cf801500720a9c40694e9127a100c1ef8811260e0844312935480631e8400480e72236550c02990eb06d60524018830f0606551415386a1027e0dc473c8ef31c4a3c7478b8f21019603f21b8c3711d0a36ec78484fb059a079400c8a5286e30ddc70b8e731d0639fc06586d10a0603e441b883b21be24ec88c436b8012039caa18053223600e418786a10606551415380c1027e09841b587a1101643ac20585b321ee127c1858a931de6389478e8f171e42292c368876308290dae00480e700720a9c408840312790a5e297869f0ba2124c9af40e78d92002401c94e9101a039c14082d70606551415383a30f4a1e7c35f88110fd21f7420195dd06ba27f41ad92db0cb6007c0128257052e12742ee864f15ee10e412d8c6e852f18bc2ee85510671095e393862f0ffe1872073c28105ae00e418783030012551415380c10746095c3518801100a1e9440586c908160f9414b94e906d60d641b8854b0a9a1524073802f03b2192c12d817b0aa6094a1b8c3a30b02061c19a436ba9d218c41d184ab06be007c0c8931c852f18c41b5819107460a5c2048334852f0e8c14b8187085a09747808f310e263c6421e8a3a86d70024a7485dd222a4a2c14bc17d001a094a12bc0390b660eba064c257052e097a01cc2a7001200e402995430192102c06087a10f4a1e7c40883a30ac61d5c22c43698066023a064c0090072014caa182d72a82030435083032a8a0a9c1d187e30fd21f743d2879f25f2202c35f86c90a760324319825f25a6075c2ee82970dbe))) (q (ReplayFast.packedGroup 6 0x31c0c281e585b600fa0dfc003006a0124388800100ce00fc16d8c7e8373000c8198111074a2c8482b83271cd906160018111006a0004513801901ea03ec01e84f727d24182088c0031fe604446fd9033059e0ad48368bf51f6104460018ff3059a40ca01ac003006a0c640888fb1064e415c1d290328223000c01a83230631023e0018318806b000c7f98185000639b47f981111bf605447c582c3006a01740f881bf03c2023c4158877037106fe0018001054e098479541b9800619bc131906d0e7a4182088c0031fe604440c2c73320cd044600181f1008a0c6406c84ad022201ac01782a700060004190909513e904460018111055607c47368f8b1f62018c94b888310ee000c000826320c2146c26285828223000c0f8831901b23fcc7368f8b000204447d88063055a4a5c441887704c6207c8304111800607c4022831901b212b40008d511aa601ac9db9235005e133c4884091893e303a000c003000241c47f98091063e1ccc48990668123000c1488ff3000202447d8833902220ad4819411180060a4473680631fe600048388b21110e20bc420873320ce0c1413e80031bf60a4473681491c9605ec0638ae1054e04840f089fa8123000c000803f000635446a982d70d061aa436585ed1189000600180011f62024408882d7132e000c2f68d511aa62312088c00320da3fcc0008fb104ae0c9417e82788123000c00088af1f61000600180011e5500ce0c8818b072d0006001800102ee392c0bc8dfb00663fcc15b82911cda031c13c831f04a6018c0a4809103c6023c24f81e1132e09fc32e903303ca3afc0888347112a09940c281be8223000c1814091905620bc40c889b162a1aaa000c00304a61a8c25682911aa2354c000817d063e09e40249545114e1a0c3718365093e02cc04e84bf09a6132c088860109161d1c2ee81b905ea169c9ac40018006419c12982911cda3fcc0a481731bf60adc085830901223e2c1828fc9123a20a444a8001068e0ef48194091856e018c01a8091105220ac87f88770c690c260018928852f22cc1e3425380063cac001906d04a637ec7f98179052d0c0e21e832920ad094e0018ff3052239b40498887108220bc15c806302923cac1818e4b018e2b8409081e1045a094a181c00305fb05dc14bc73b20cd0a460018291052d0ace83387331fe50a5e001825702d209e48338ff306561ccc838429182e23caa13ec1791e55097e001817527d20c7a12bc0031e55094e00182a712ad092e1538a3a846b000c25140b98b9a02e2112c0031a9108560018f28842307644b6820483f7233484085ac83e3000c18f41d3800609e20dcc0031d7e41cc40e906083534494a5440f3808a0354079413f8b4a070a01dc03b1151040e12d810304c1049e12d898c824b195432684910ea5046e7f786b71fe903f6328865f0e0a12b2073c6c50d2103861b1835f05f20a2401740df8c525114271890e819b25b401740c9883a00645c484230719001e0928007024d030e3b88783085d01ce0398739052101ce83287371fdd00fe7f9906d0e6241c2011c3852941002602c85eb01d5000e153802300e6096c0048003027e1a8406187fb007e0324784403f807e0ddc066403f9e7e1cdc7a140098012008c01f818f1e9100fe01f80c381be01cc17e403f81be0024141869501860e8c0018dc90aaa2042004c03f0d42008c06183ad0012204201fc0c3075a0bcc07086a101be01cc09f803f1d060de417e8f42807f030c1d683c901ce000c33a87371d023bdc368803e81cf04fc73a83731df100fe06f82ab007e2fbc84140e18d42000c7698edf0e6e3b82004c009009a212a004c00905e6212ca9790cb14e5037e35080e1004601cc12d800301bd0386011830b027d037e77c80cd9e361cdc78e40c986ee3be205cc5cb0b1a1aca039c0c31022002400180730b92076c1d687950f4e4f84179873e80e7030c0118ae70759008e06180090746000c09f80cd00320eb4011863303ae21e404191a92b4610d451d8c75023217c40ce87950a121c441118073170a06b46ab876313e616c42f088f116fa02e491893a70c06293427e81f7189d02e65c185c70a8901ce3ca85890d9a1b3c05c849500e616640e640b990022322011c0c310220334011825301860eb400c813f0f2a2e1c1c08509041a0744111950b2a06171c5c1871128f654641e885f910ba25744f987d1044a1c1c5c240238186008c43c80cc8047033407080c3075a000c40887950046542c1ea40238f2a03242ef820d003204fc004853700462df405c8e0301be2e12011c019027e1e5406485df076e08343508023170a06b4900876310c2219c452896906fa1f5c13988ff0b7d008e2ef80090746008c1c180de81c3033400c8b0081bf1e5431885890be20e8c21982b30b7255bc42686d3026204b488d805921d50336565811b153a030c1d684312bfa04646548ad50be20bccb33821b03ae18cc565813f0012232c2f982470f2a20241da88cf0bba1c4432c8449090a2092064c2fd07fd030e40580c310160064201813f0c6e0c42061c6e9101e2b2a060c32b111101be190909480b306e411a403981624e02018c5012235006e0c693c28007000c02c801b0806084200dc00300b2064401c86c90f3e1e943d08031054e0304205801b1022158c1f183e500de17542e783a30636) (q (ReplayFast.packedGroup 6 0x1c1e15389ce8dd30a9c4bf46e7854e22b2372c2a715cd13a615384e885db0a9c17646e3854e2f6a370c2a71d5d1b7e15389e484b70a9c12d46d3854e2e02368c2a717051b2e1538b848d6f0a9c54346b3854e2db2356c2a7159510e61538b5e87ef0a9c21c435599ca0b8422742cb86aa0fda15fcdb905960afa01fc2a7007d1a860d9861f00b21a6c871469f895a149c1cf46998bda56aa34ac589008243b22a4c2a705621524b1f8b5c8d230bd40e94673854e2e22337c0b30c190aee15d82cd1f3908d611a84d989b21832335c0b70c19109629c85650849198e275865da60a183232cc2c9089d195e14481f08ca310dc3e18795067a1d945eb837f048e1f04141877f0e19191e0e981e50d121c12321c27f0ce209a41ce82f70bed190637980008c6f21f42664635868a0ac2314c2a7245d189e1e280871451184e31f89d28c1f09fc172460d854e2df400c8ad084c30a9c1304441854e1102227c2a7089d17fe022804903e1110e15388791599109e15388b0883b0a9c5448427083a099c22188c32246398456e45fd85ea07922f9c325011d08de3ca823684470a9c11145df83b243e22e7c1d50362081220cc419198d173629d860107fd049629d82690c02198a001c0030249046e001811a80e7000c03941278006049a07ec00301f917260018784895b000c25641af800606ba1a7c003069d045600181148b8f000c3fa45c18006245a0e3c003038d0fde00183f68b7f000c40b45b780061e4a2d9c0030f9116c600187528b33000c6154259800609621cfc003073d1656001864285ff000c17f45938006214a2c2c0032ad1160e00188508afb000c42745638006206a169c00305a50b4600182d0858b000c1624551800622022a7c0031295153600189528a93000c45c4547800625322a2c003242d14d600186988a53000c32b450f80062d0a284c0031025140e0018af88a03000c49544fd80061e2227dc00313790a3e001828e89e3000c7c744e980063f0a269c0030c81133600190c6898f000cabb44a380061f1a24ec0030b25119600184e888b3000c84f445580063d7a228c0030f311126001915483d7000c0f544478006315a222c0031a5510d60018772885b000c22a44258006351a20ac0031c9110460018d4c881b000c7d7440b80063e22204c00320d5101e0019054880b000c82d4403800640b21fec00320a10fd60018fec87e3000c79243ef8006417a1f3c00320b90f960018d4287c7000c3f643e1800639a21efc00320c50f560018d5487a3000c83443c780063fd21e1c0031bf90ef6001906e876f000c72643af80063e121d6c0031db10eae0018dc48753000c7bb43a78006344a1d2c00320250e3e0018cfc8713000c82943838006401a1bec00320210de60018ebc86ef000c634437580062f3a1b9c0031a510dc60018c6c86db000c1fa436b800637ca1b3c0031bf10cbe0018ff0863f000c818431980063e6a18bc0031eb90c460018fee861f000c7d6430b8006391a184c0031b250c0e0018e2685fb000c7c342d580063ba2159c0031f490ac60018efa855b000c6d94297800640ba148c0031c6909f60018dd884f3000c735425d80060fc212bc0031f89094e0018fc68497000c7dd424380063952114c0031fb507f60018de883cb000c18b41bf800641920dcc1d5005d06160018f268283000c18b8521063104a624c8afc82234e241368071096503ce001836d1d75033e0018f12818b000c6354093828212aca70406380061c0c18c405fa7b2581c783404f80060ac2021c4350c9500d693b80c480030a9c01a8001007f28ec00c8a1e806b000c01a9071000235442568ff3054e00fc02f8e6d02a205346fd8f2b1c96010c47d906d00c6146c28f906104c2097445d903303ea07f4b358ebf059e013c2ca834520e62c9c34680b7013e160434d854b042e10ea031c00300be39b47f9814d1c96010c1828fc9019e00fc0a88dfb006a41c447d906d1e560a9c000857f0a6e0b547d880630126221c4208129045a0972021c0031fe6017c736814d1c960c6406c8f8b02a237ec000938100063fcc02f8e6d029a392c0a88dfb1e5600fc15380010a36418413088bb008640cc0f08ebf06e60b0413a8345052e21ea02fc003006a41c41958003007e000401a9071270609e428d83311f6203547f983330a9a160427b82a7095a017c8368229057237ec07993fd068a076c10b9195016e2c9a02fc003007e000401a90712706143c28f854d0b020a9c6a88d530d4612ec2668f2b04ba08ec11f88f7217900fe0018ff320ce05547368f2b054e000412e81450cb100d600182b3000600d402f803f1f620b5c83687311fe500fe00181851bf63fcc01f81511cda095c088800f854e003a088c0031fe606146fd82990e2200d401f81571c960c1419b405f80be000c7f98345007d017e1538111164d00fe153811100020cbc000824b000640cc12b82a7030a37ec7f98111006a1c4400c843d20ae00fc16b8fb1291e017c4418887103220bc0dc8e4b060a003c19c41b98006000435583691cda07841214185854e000c01a871103ca000c0dc8067030a09e438888f3007d06e60018185006a3fcc00094bb1f6227e4398906c830b000c0dc81851f6106e600180350e2200044fc803e830b000c01a83051c963fcc38881b9110620640df8e6d029a) (ReplayFast.packedGroup 6 0x125e25a860c816b02d430640af815e183224ac6c10c1911fe35e860c88b312fc30644538d861832221c4bb0c19108e265860c880b134430643fb898218321e9c4cf0c190ec6264860c813b027430640a181421832056c0ad0c190ebe2f3860c8737125c3064385892a18321bfc5ed0c190df61d1842e850f1efc143436f84da0dfa1b1c5df10990bae2e7802e85d31b2430640b1816200fa15ec6230e061bc20a5c14b057a05440ab8e10857b36540a68d9e8553124422683e280e701cc00040cda5b21de4066805705524a8488d42a9a5b2015c347810f0b5e0334878826b070a0aa41f185b70d7a1982154d0f1019a1a3c13582bc819b4b6487885e700ae1a3c087826b0199069e82688eb0e5a1cdc825400d801a05f60be803e819b1de42db87a6816f074c0c4817a8167012c06680b30d1e4b64878810f234e02dc0d340b3809602cc14e868b211a445a12fc2f32a7d02ce066804b04be469c23e89510165097e0668f0704be1be437f89510bd60d8a12fc0cd0096097c059c0b30b05097e12f82a907460334783927f0c4216ac3c881f300b20024252806b089e0fec96b425f80961314175847f0c42193422c859506390336783804b05d20dbc066847d04be0aa617a808e84bf160c12f89ef03e1097e05a837c819b0ba4783825f019a0aa40b9837da81a113a154c2e906de07c2066c25f019a48f431e908c84bf0dbc174804b0b060dbc783804b016a158c12f817305522f2a066c36f05d2012c066858286df58d44a88f070bce1bfc1b742e99e0e1a3c96c90f10bce0ba41b7c6f906c71de435d42e9a1e2012c347810f25b23c1c3bc85e707c61ef435d42d38fb62752165c05709be06a2026c4df22220132161d5bf07ed08f61918354847308e411e42bd8d7a124211ec23b047a116a15cc26b04de018a154c60d0ade088a139cadb0032110a0dac4370c6e57f20c3c405075e0dbc1be402785ee009a093c2b9057a0b4c19741158bde1832046c49b283901d6359867308460ec2026c42f08ba0b2a013c1e5022a009c026839b00ea1d94046817502ee1d0c3d081ff024e047e1ce831c811b045403a8339004e194c32f865b011e079431f86db24ea02340b98bf50aca0d8a046c075004e060408a808f0db649d41cd876506760ce4329865f0cb6079408081070c7e18c402688030aca096c17485f1011a00bc15085df089e340c1618ca2811b007c0ea8a47055101d61cd81e5004e023c3a486d9022a2f5c19681e505ba09ca026c65f0cb6023c329844d0802023c36c811517ae009c329865f0cb6023c0f2804d031a163c36c86310a2a113436d861d00ea05a40464075886e023c0f2804d031a1b642c786db0c62187401386530cbe196c28a844d022a0ce403a8177011b063c31283d3036a047c18e40758ca6007c154818d0db2163c36d86310c3a062c01281150cbe156c03a86310f2a189412d85e92916482a03ac0590c49013632f865b022a07940268027030e0ce41cd808d086614f4581807700ea0a8422786310f2a1b349e182c50f421c321cdc08f0cb6197c329844d08010d8e78087531e6d07ee3d08742804f023c37d808f03ca197c32d8653004e1b6408a89bf08022f5c21b843307e60d8c3ad80d50e9259449e0832d06aa114c3d287a103f60e6c2a4475b811e079432f865b0ca6009c20086d9022a2f5c21b83f3007e1b6c19c876711a2053c7808f3717ea1d4e3988f328e931bec9df474785ee023a3a1c2e5058a113a39ac6a70d46157232cc7a1053503360f8810b02ea023c06c89ef030a023c0f880d9021627bc08384ad05da19647828c7d0e76033479d465985da1cd439c8c5d1e0603363d0879f0f4a0a6c06642df85be1962020c5cb0082345a26dd1f30c1900d60558034878f0f1c000437f86420dfa233c42f08da1db497c42d587e2085423382d487ab44f4200422589b61832069c38f044a034c39983d48acb088c2b2873f8da2006456a44118922188c1f143e586ea0f9425484108e57055c18146f18f720f8a1efc73700010f1e1ef83c70e6e0ef2184c2ad042a12a41f8415d84fa1bc41974159861205741888159052105760ae815706150c2613e82e902b60c220a5cddb1c6e052c72e471d83e21a1433d455382fe054c01f43e9864e07921d4d39b007d05ee0bd83a887570fa419183a98aa600fa18bc79508010b1e16387390e560f1a163c3a9062109ce18b873f02e6113c13982c7000205dc1d581af0e721c721d5c3170e7e05cc22782d10f4a1e7c46a8b5105da0104ab843a98e5a0f4218bc73f089e05cc16042c78cd20b061d482c104fa0b1c18b42c1859a0b041d543a983fa0ea416182288e7f113c158873f0cd21d0c1d6473f8562000439f82ad02ea1ce40c247438582033a39fc2b1089e1c7e16680ce89ff075c27f42d385a6103218cc5a709fd0af616782bd06310ae618f822905720aca38ec2970576371a378c4a907e90f7e3968729065d0f0e1e183df09520ef227fc45f0de10ede1ef84ff076d19ee0f8940b03c9028e051860c8927124c306465da46218321fcc5610ade1972131c32b03c900ee0a682630cf621dc01d889707f11c669078970854f0cac0e940c9854e0322081c2a702050c76153831c824f0a9c0934715854e209a180c2a706010e36153838c87030a9c1c04267854e099a389c2a70f6d))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc4b786cb1bbe52b484640118206042c2d9857d0a91002e00c803707021cbc04186df04fe002c3bd80030e19002e00c803707021cbc1c6808304fe19cc061800b211225bc3d9862b0426088c00886cb037a4aac950860e8187055400c803707021cbc1c6808304fe009c33987b30c56054c09a82130dbe02d404d80a702e605e411c867103e20b9c17a80c10e060324111848921121b444b7855d237200442eb849907ba1b2c06183490cc1055600c803707021cbc1c6808304fe19cc0a981cf211225c48c8815500f602d42f281e9032e002a0aac037070200640a9813508be1b7c0a7817b020e042c08085630b4e00bc150808d1765054e00c8037070207840c180e1089e0554041815304fe01ec04482e90e85055636f88bd04921b442b6818507e61c0c2e3415383c2060c070844f003200dc1c0872f071a084c36f8673010609fc0e7908912de25c46ef919115e21b2c3c385e900160a1c0cb85b123ae088a07cc3bf0e324222042c565030901862b98184806f00dc03d81e1045a096c0e5820d01c2113c03080b50bca24040f0822d04b6038400c82b100c20d1c44c90d7089e06840d1843904ea09fc1d6406183c208b412d82b1003200dc03d8b0b0d96072c1068061030a054c0aa815b00ce08bc181886b008a4efc6ef80bb0c3e08ac1d7846b255101860f0822d04b6038422782b1003200dc03d8b0b0d96018418180f1029a1b4c121861f00ce0214140827f017612f41d784c10b5218e40a3408581c20eb42be846907e101862b08019006e01ec10680e902be1b44113885d218a49c490d81190ca500de0f0822d04b6072c10682ad056200dc0a8815710d100de0f0822d04b6072c32f81e1045a096c15681cb0032038401b808505620d1c44b8819041a158403080e9021605ac113885d218a486c3298bb280c30c0c0bd8119027208bc368886f090e23d41d9854109ce03e201bc01905620d1c44c882d055a08342bf86d30cbe158425c86d109c600dc181938d12b608bc0309298806f1584074816b044e090c43181e311da00dc283465f841a00fc9b381808aff12ec2bf4653882608b438a84210e4a1d7c1c641538032054c2b886d282a70784116825b0e8a15840a980450032194c2b686d08ca717bc275814301751936028849c8c7b1464498462785621cac156458b8d462f022c2c0b5007d134e174844e88b3023c29381e48667162c02f42b5889e0386158871f01c2085415582ad08b20ccc04781d30d060ad40ba88f30c7a0d0c0348c5d16310ad626983330c4e3bbc78282b51e39134e31382b10e723bac15a8f1886670aac19986690b0911663138bae86670ac410a82ad01c20794aa282ed00920e7c33e862705560d0c326865311f61a8c36b863d0aa62f04300806708b213442ee865f0666134a32fc191005e04ac0ef46538c4e0d0c329865f056a3bc43998eea8cbf524c78f4653855a0384313816f067119363268c54866723ec1998552859f2c0c05f40e1859e03842c2c6270b09036606c8bc281c3189c31e80e118aa3174326c2b518c918f63d2821481c3085415580492a8a1a0c176863d0c9a080c5e086550d4a4d444b681f301c2194a326c215055657a405f463d842a5514176830500921a0c20285530cca19340c5863c8c9b0854aa28049060a10142a986650c9a0644329c7a1072d193610a954505da1a0c31ec21505562c62101c1b103aa080a31bc96d017d189e10a8bf5059f189c15842c1842a0aac3548be90581053e0a78180842b0ac406782cf0429189e38f82ac89a7134c12e838c8c4b07c433e8bc08aaf124c25c84c2898b131405984c8895712ac2ab460d8152027422d45ef89d6128a2f6c25b0309179e085879a8b9b421c5e1436f88e20dba2d7c3850bb916ae23592aa8b0725b42ee80bd096916063ca913f08b2260a2bfc10b007d100e20181fd063e12a4112457b8216127a2bcc39b0bb915de0589098867f0cfc3134575892615722b1c5a7005e0e6c973454982fa00fc09a825a8a7b133c09c817c8a2b0ba426ec37f0926132226bc4c92332130a251c4930ab10526966842110d609fc6ef91b9094502ee0a480ba817b052405e44d5829227b2265c14909950fce0a4857e828f05240a3426182920fca0c1c14904c100fe0c1803e82ff05fc01f4181830200fa25dc4bb007d12e625c803e815302a401f40b5816a00fa04ec09d007d1346337803e8217042c01f44cf8aee00fa0b5c16b007d05c60b8803e82ef05dc01f416982d200fa0b7c16f007d05e60bc803e82eb05d401f40a7814e00fa09cc139007d04d609a803e8137026c01f412f825e00fa098c131007d04ce099803e826f04dc01f412b825600fa080c101007d041e083803e82e705cc01f4099813200fa127c24f007d0296052803e825b04b401f416d82da00fa020c611008108de1d1823681c309bc07040d18ba2034215fc07b057d030613780c081270e8c2e640218042024a021c21b00850d36383834c88231c0c20843618e9a0d8222ac70308a9127e381870a817b127c05e44cb893e160223dc49f08f5120624f848088fb127c23e44c989ba1832262c4d50c19130e26b860c898315d430644bf8986183225ec4c50c1911ae235860c88df11bc30644bb8af6183225cc5790c1902a6054860c896f12f430644b589721832252c4b70c19) (ReplayFast.packedGroup 6 0x9cc6ab8439003e06dc14481fb0739007e00585f1003200dc2f0808304e6355c21c85cf003a02ac22781110dbe00bc0a982f5020204b40f2828b003e0b44046c6a91781007e6e6858b06710076055844f0222006401b85e1010609cc6ab843905da007400585f1006e16440fb806b024e4f64af487a10a8d007600581d90156113c0888019006e178404182731aae10e417685f1003a01dc00f824f0702250c33987950bba0e3c1b982cd06e9007e227808b05a20dd4462401d8016006401b85e1010609cc6ab843903b24b6c0cb801f002602ac227811105da1b7c2f8808d1b9a1b4435a8487138e1b4c00e82610ad612c402d88e10f9e0e3200ec01d002604c408589f10dee4d443128a11178102ae0888019006e178404182731aae10e400580ab02a2027c150878c8157002c2f881b7137602ac0eb8261020e190a0a8c111003200dc2f0808304e6355c21c815102a60bd4080867082a7009400580190dbe020c139826103ae04ec02d86450432037c1c684130ce642244b78ddf2372448c1ec41518222002c00c80370bc2020c1398d5708721b7c2f8802f0b1e49dc0d885cf071a02c413092590692123c33982490f2a193c6a7827f180504460058019006e178404182731aae10e436f85f12ba20444070844f28da03ac0174149aa3a050e39284008223044400e80150286113c05e808b0559050e0888019006e178404182731aae10e436f800b0be21bd41c08019010609cc17a827f0ce2023c08286eb1286052436985670ce60e34a8686d08223002c00c80370bc2020c1398d5708721b7c08880f9028602c415a4143825a04040bd411183b2026484c40f9aba200bc0db80a503fd03beae8802f0bfa23ec145950f05ea1da4161845681bf075c93e40839016020c00580370b0e006436f86730c5617c43bd884301be0e040eb872f071a084c3d9908912de25cc6ef88e7108e138407886d3091a03bc36886090c2a086410b8545005e0fb437f81430b6e152a078c77b000616c438687bd0516083c35d40ef8016075c01b85870032123436881452b86093c2b891d701e2065c34992db2446113a06fc00b0ef6210c2f880190dbe00dc1068ae901de46cc21f838d0bf223a4388871724ee216460386d10da61a741c8856101be036c2af84850bea124a06fc6eb0df21bfc22685050d76118c23f40db8c0a185c1f140438fc2074a005c00b00321ada01bc00b00321adc00c86cb006e202c021408983b215e2021c0370086091c00c84390c6217ac2c4827300ca1b3c3ca808929b606cc06d8433093a44241b140db803210e4123827308ea0224a6d81970dbe0e348b7834b0aaa222c5eb408980321b7c3ac85b90b7a0e345eb821310fd019600c827304a200049fd86d30f2a091c032838d08660bcc29a4065803210e412383c904260d2c3d7936506ba25741d388b50a72082499586d0808700dc8d381bb008659a4128800127f61e543c085432b520e5a021c1bb006e17ac00c86df0866277c0ce81090efa19da01bc083234e1002016c72f0719002e0f0802d0086060c0058065089d002e0f080430306002c139802d006e0e0400c862705620ddc156854f0a9a02240a881451ec20dfc17486d1044a176424286e5071a084c3d780df04460b54086832d0221010e0168037070218cc021844f077e030e168822903fa0dcc3d2879f056e55c41594043801609cc0218281020e07c40f286eb05ce0bcc1c682130f5e1f4c4ae8967116a21941ed916b23b60d240cb807587260c72021c0370702002c01680750186006409a86df03c203e437485e90106169c21b80430ca2093437385bd01b501d609a8101043201d207cc019026a1b7c13f860f266219640178239020201d2061c019026a1b7c0bd8107010f22f42004065810e0ab2016c07b001609cc01b83810032019422780c3026a03e40b9817902aa073c1df802d02a606940d186cb063a17a4b0387810b5a088c8bd84610c0a181c2df838d0426055c25a8559084a1b420abc07b03c202fc25781430da100b61398049015217fc0f2802d0dd60bcc42a838d22464d820aac0370702030c09a806500f6065c0238153889e00dc1c081e1077e079c42a8ddf22d60e34372843103ba076c22b40f980ca0ad2061c065089e078403cc18301c1019601b838100320784032818300f2051436880c3015e15ac26581848187019c0c180190dbe199c45e80bb065a020c174827f05bd01e600c86df20f60e341588243029a0c0c704804510ba22f48a390890ce5019603d80370702006436f8135014e02d404d85e500ca05cc080831880cb006401b8381039e002c13986df00ca08e403a864b086e10c4339838d0106123c109890104fe0d240cb839280eb0bd485694d703a61b6c323406580321b7c22f88bd005e020c008c2f50ce1002e4058019006e0e04397838d0ce6002c227801100f603e400c8197034a423436540118016113c0708019010619cc0a981e10ef600441118065019a01d2032c019006e0e04397838d0f66084c95586cb0b0e0194246837f0aae1b4203ac4610186079417a815303c2006401b83810016113c397838d0106118406185490ce604d436f81cf077e422445f89710d9646444558621005a01d41bd84970532077403c40c38016113c00c803707021cbc1c68673042603a40e783bf2112)) (q (ReplayFast.packedGroup 6 0x13c20aac063021a550402180291016188c38187790fb21e8c3ce87a10386006c0ad91d502aa14ac30580d18bba03440cf41558a26024430e866b0ba21322031c0290e060e8c22a879b093e29e40e18aed00aa184430584ed01b617c401784790f3a02440ea85ae8087001418080291016188c38183a3089e010c0aa84550f360b4c91b8a7915da446c02a84e9005e018c0c781a1000105560028043060200a4311870302aa16c41a78353223613c20aac00500860434aa0844f0602202c31187030ef21f643d0942f0526006c000806323aa0682021c005089e0c040148703008605543cd849f2236055c06d415580521c0c0a8942f22360d4c2d84151800a0c04014870300c611943d0819f023b0c9416f40438086042c1a18502808700a43cd911b03d500a6002870302aa00a40a883010086113c0af95df13d61e8408e88de82bf00140af8043089e0c040a8802902aa202c1a187030f4200040d084c10d720cba0d0c1a1088e0c9416441a1800a1c4c39483c1063d057e381810b03e1010e00281510ef2010c18081550c461f643d081eb0386057c085810d0036550417291d5099619aa0afc70303e1010e002830102a200a40aa86230e060e8c182868d02be0a0402184bb03421de42408533261a182c27687a30f4211e41718325054a1abc46f818b005d068602180b102f202de00281a0808700a418286230e0602dc29984eb0086132c33581a280871c0c01483050c4602dc29984ed02a20e8c0b581b5022a010c23c41b58e0600a41828623016e14cc27584ca816f0a04014830502a21a3438181b5016e423424040b787f612f40b580b725c2098205bd3030402075405b41b58a1600a4182815f02a2188c2d280911046070c25e818b031a1f6430e863304c242620d6c1150bd612020d2cd4f0bb905460148151034a0c1488d85b2834b00140aa84f10601054600283a3000600a40aa830102a213c425d85b10f7a0c1414185b3012612f40b5c1830c4d054638185b10f7a0e8c0018151021616cc0f885c70d1e1a643634151800a0c040aa84f10c460a0c1d18003055216c43de81a481ff0d2c1c140298c460e8c031802902d6000c2d887bd01fe0a0c0a883a30552069626585b70a7604a207fc6230e06018c0b580db01fe00a414a954322361bf4085844f0d720d0c197416b8e0614a400287a300c61a340b58029050212040a881550c461c0c1d187d90f421e7426584eb0a660c040d189f70b461a6c2c791d50a96006c46f41a3800a060c0d0c267019d05ae2f4816a833b060c067416b8e061de4b41851b03a50546381810b03a500a62d5802880870e1424a822480530dfc03181550c461c0c1d180430f7e0e64014850f0c32087407f802f27da0e6c05181d30a3608940a884e88087202c021415b83160712021c15b00c613040b595df033a188c38183a309d2068423c95170086146c9e181c3182a063433580d1044906860ad8063098205acaef819d0c461c0c274838503a6146c112866b038506763de87b906c105ae03187030746000c15e85b101b61ef40b587bd07460a0c363416b8c461c0c03180ff052a550c3248727078d056e00284bb02aa0c0428183450d59055e12f806282ab055c0aa870302b5058e130817a82bf188c38186110d2a14ca0abc1550fb2057c25d816302ae1a5c2c793e082bf05540af816383264f820afc15502be1efca9f415fa9d2055438196770996042c0adc25f03a5055e319826106e105561d1800307320d720a8c4330b25049e09884de822354341c6400b815a002a076c5d903ea1322072c601011102ae13f80270d261dbc2fb853b17e1020e163800080cb041c32b404da5b211f408381f0808b10cc1c64037826a05fa00fc38d0e5e09ca00cc5a7212a116c0518562801702840174005806e00643398005010609cc4a18380800b00dc022800b003e0e8c002801903ae19cc96d80ad00ca0e34225804c80cb007c022808304e6123c84483490f7625ba01bc00b003e01140028083006e1644055843700c902ae00f800b000a04540228237071a0e0400f8045010609cc3a592cd08421d644358875072d01961d181150f2a03b417681d702c64b6c056866b01421914227858f16321604a1588730591007e00c801f0871016e17483fe803f00dc0d6801e808b065c002808304e6002c00c86df003e06dc0d88045071a01341c089430ce60d443bf8453227d01360eb805a808b007c17680190dbe002c002811522d621748629147259a42241c0867303ae10dc2fd87950c8a1854044401f800a020c139800b006e006421c87631aae27cc18a897d0b6a21ac3ca8065071a06d4a8583810da208341178bed0232134425d810b02f900761248400800b002c088801f03ee07d400e80ab089e006401b85e1010609cc6ab843905da1b7c2f8800505120a2c05e816d02e601140a8815303a6039493b804d167a00ba072c083001617c400c80370bc209cc6ab843905da02ac2278111003e07d400e86df000a0a2405e816d02e601140a8824f07020a2c1c680e50ce61e545e085dd102a049a0a9c2f505ee00bc245842f06ae0e5a0a8d3510d5e049a022c58f0c221854438802e800b07dc0fa844f05da17c41ce8393004e1dfc1388a8b0b1e001401780bd05ea04040f2400583ee0114002401f8016006401b85e10106) (q (ReplayFast.packedGroup 6 0x11ac33582e929fa13243a685d115864b7c0e2818d135653540cf83310019040e3cf91090b8103b6021853109da0df2060c05f22361a3c02b89310cd64b6404e8273035a1a5413580c105d203943ac829d0b3e4b6c97e81c90baa176c0eb81d501da00bc200826102ee091c07181d30dd6444c9ad87d70416104c4ae90c504620e02072d13f0801030602f911b0d1e015c498866b05d24b541ff829d03fd027600180cc80ff017c18e815b076a033a02fc05f25b21e0403f95f50c7606ec347805712620ebc135809d04c2134496d85cf050a076423f802f02a604040968b3c813b017c96c807f0f021a3c02b8931075e0334176869503ae0c5c034407f82b609fc227807904fe113c036805f019a1a3c02b92d9126201fc47c840100be4b643c0868f00ae24c41d7913c80ff09fc22783410c520bb413581570f2a0c442b28493026e1bb43664037806e04d4080845f03020274017406d84b6038202fc05f00da030412d813513b2017c06081030f2a017c060825b00da042c0f680570d2a017c13f82ed01ca18dc060825b089e09ac2d3864f025608e403b807f1b9904ae02b805f0182096c13585a724fa040a072c27f00da030402f825b02061e5409580570d1e1a6425d810b05da05f404e80e503b6090422b412b80ae1a3c34c82ed0d2a09ac097812b047e00bc044806881cb015c34a85dd0c6e12d203fc0570d2a01fa060c27f05690226aef838724b101b613f82b500be060a034c7a7094a177202fc27f05da015c347869504d606b4060805f00d212f426880a1011207dc0d881f300da1a6c2c184ef0a621bec300408984d6015c060805f00d2028421184d1097a1a3c0d6827f05da1a5404483130d36067c0ea8583229e049c21d408984d6015c060805f00d2028426884bd0d1e06b413f82ed0d2a02240eb8583229e180411c86fb09da275430e408980be01a4268826100be01a4268827f089e0d0c25e806d01ca0c4202fc08900d21a3c02b81ad04fe09ac02f95df0e9a173c0ff820503b2075c34d826109762754076847f0c7d017e044861b0c2e01a4060805f04d604f42ed81d903aa1a6c347826b02c60b4c25f83fe82c710041ff847f08d904f63478057035a1a5409e80d1094a0f5209ec68f00ae06b413580f081131a3c02b81ad04fe09ac044810b0a36173c106869a811301a4060868f00ae06b413f82ed0d2a04f40ec8089040a577c2d88316827b0bb413585cf005e13bc30e80dd0432058c25d817c80d31a3c02b8068824f08e413040c18a46149434880c081cb15b439f813d0bdd0306060868f00ae187c24084d10c4606b4176869504d6173c07240c18d1e015c30f84810c4606b4176869504d603040d880e5805e0c5c04440c18d1e015c30f85230a2e18240d6806d04c2075c10293d901ca03040cf40e58a4614940e9406d8d1e015c0d6820303f501a6b34848080bf01b4135805724ee1a5417681e703fa00bc13f868f035a01a402f820905f607d409380e483eb09ac02b802f0d1e06b4176869503e9017e227834324ee07ec1358057005e146c10681f70016017c103420d8d1e015c0d682ed0d2a049c044839b0f3e1322104c27f089e01b4135805724ee1a5417681e703fa00bc34781ad00d2074c37d851904120034300910884130d0c176800b0666081e2b982018d723fea0fec21f020a0be489281d283f71a3c02b81ad04d600bc0ec82070016473424041f58c0225b20c4c079089d049e2278343011609f2036c27f00d2079c2df8c17089e0d0c1584069824e042c0f3827f05da015c347869504d601a425d85170a1601b4240861d0436137c0c4825b0751062602b868f035a07648544069821601a40be412780ae09ac0fa812703ce49dc02b810b05da1a5489281d3026206220fac27f089e07d40b880e083eb01a408581fd0436096c01f406d82f20ad2034c27f089e01a40bc80e080d307d417680570d1e09ac0fe84df00d201b40fd41fd82160bb434a81e7224a11420fdc10b04d6272c37d888e83eb042c0f382ed00ae1a3c34a826b09020274165845083d315b439f41e78f7e1f1420041e38ea214fa0eec36b09520ff2002c005083906f6002838a836f001413341b5800a11020d1c0050d55068600288d281ef001407b4097800a025a07ac00501e903ee00280fa8333001456b415f800a296a0adc0050d5905660028ad882af001456e4155823606fc39883d082a30fcc001831681a310041bf88f680c705641f9800300c610043fe832b0a3a074a031c15907e6000c18b83a307e6132c001837f08022f5cb4287c1092e0e14309406185e205f2021c0830d4601ca014c2610309000e014880b0e061f340218061211a000c3bb806301a2054408580b503e2040c2bf4151800a0c040c186ad0e82296c1a6965281a3024c38185e70b8e1202049c57300fb060c0c24063808601840018777211a00a440586230e060e8c4fb85f100c6184430586170c3213ac27684ef09d218040a886230e060a0401781d501a1018e84686230e06127c295810d0d3612040ea866b25b5000e00283010052202c38187cd0746000c1cc85b101b60e343de857b0a76018c03e809280c700140c181850ae620d43568add0332296a030c00500860c0401486230e060e8c031810b02aa000c2d8834f0f7a024c0e1818300c216aa049c0930506) (ReplayFast.packedGroup 6 0xb640cf8527061a4efc19d40378062009c13682a3085e163415081f103ca0bd417980192a9a08cc01b8501063900de17684730351006602f827101e601d2002c0c9002a033c0188027089e0a8c1508019065a0c8421b8431011e047c0f284590dd601444988575000a040401b832d0642079402880cf08b224c42ba811f04da0a8c217858d0c66013404e403784da0a8c2488704800b01444988031004e09b4217858d0c6600545e1802f09ea00dc10b824f0122038c2d084770c3a124400240e392620ebc92c917b06ae043c00240918b4a1dd40814019802a033c018802704da0a8c217813701c61d3c00c8051009604ea00cc2a104da00c4017812724b2024400c40e3826e0a8c00a80cf0062009c136842f01da16fc07180ff009608cc02f40ff80620054067802704da0a8c21780ed01c604dc15080ff0032049c028813b83ca0c8c0a5817c824f09b43338239024d04de09d82f50675049e136864b026a0c8c5e181e4803309b4018845908de0bd4191801881ff16fc00a80cf0062017c02a823312620bd422c40ed80621d543a680e3830e0e5418e40c984da00540678031004e104c071844f0546035c064845d0b7d038e07182a3089d038e209826d002a033c0188027085e035c22782a1163e0bcc12e845d06b219340f240d788e222da067c6870d02067a05bc1eb063902760288bc301ae5152026c59f0b42017a00ac015097e12f401880b7047a00c405b82f7009a005425f84bd013a0b8406780e30d0e03b2071c26f06dd033e05b8015097a12fc018809d05c20c84179804d01da0324186814a816f013400a84bf097a00c405b80e307e618bc391809d2776023c0f2811f0d0e033c0288589021e03fa04ec09d089d047e047848303c9038e01880b7009a005424b81e500a2038c5e190ab07e5038e01880e281ff12442e640e39ec20792067c68727b902de28c851b063502760188015097a12fc162409386e21772026c09d002a12f425f804d0062024c2278db9057e290a04ec093089e013401882c08127005425e8031097e0b9203bc3ab03c90136018817703e2005425d80930fc21a1c37c84bf07f61aea00ac031002a01dc2be817703e2033c02a804c80ef00c42be84d480bf119408f40158062005402f805103c9017e067808e809b07c4343805f211a11ea00ac015002e033c018857d03e203b4929809c802b00540258051006215f40bd84d502722eca00ac26f002a038c01880cf005e15f405b81f1009a24c49298f6102ea17a4345835522f601dc19286050abe2eca00ac015019e00c407f810103e103fe06780ec81c7015406780e301db00c42be80b681c700c4071873d02ea1d0a071c055019e034601881f0819f1a1c31e40b783e2023c02880d8813b05d41aa83251b91024e0bb81f10d0e19ea02fc93100a219ea02bc4df0859010e0aa811b0e761ccc1de403180be027420080b701a2010c02f80310f42033c0db8eab06260c1c0b5803f099a096a018c0570d1e1a6402f911b0f2a091c31880b700861e9c95082e90062187ca6d8093275a4ebc08588d9230603b2067c05f008654fc1c6831d036e03fa05bc04300be038c09f805f008602dc02f911b0086034407187a1019e060c0bb817105c6040c02f809d2236015c13582a1005e0bd4856940f03a5040e10b81db032a4254218953e819f06dc06740e38086017c0db831d00ae038c12d8259098e451478540e380ae1a3c34c804300be027488d86950c66100412387950f4e4a8417485170a1629a402b868f126245f424040d180be010c88d805704d60b6c06893e90a32146c0e981b701c6033e12d80ce81c706740bc816f09660ca40d340d180be010c06881b7052d034602f8043036e010c0ce868f00be446c16d809d00ae09ac05a8931090210042b490bf0d321e543d3873f0a221db425584990c7d03062ee861d07d6201c0f1407f82720032021c05f013a446c02b868f0d2a09ac06080430a32146c28b810300fe034425d80b1090202440e9876d25fa4b6c2ea81d5005e038c17c82470a7d034688d850b0a2e146c28c868f00ae06b404e869504c2075c09380911046125c0c680d0824f09840eb826b25fa4b6c09382390cd6091c3a681d30996058429f412784c218cc11c861c8207017c88d80c10086142c28b851b0a32027434a826b01ca00c4aa281d329b606cc20086e1048e038c30e800900b6093c179822080b7098411d85508087010c3478057035a017c88d81030cd60ba402d85d70991040e02f911b0182049c021868f00ae06b404e869504d6120430f91c30d42027c075812b026e196c076810b0206039209bc68f0d2a09ac3009109026d049e02180c100be1a3c02b81ad013a446c34a826b06261bec2918511024e12048e1860101ca55143708401001a442412384e50c39049e300805a80871a3c02b81ad00be027488d869504d6010c1898127090200c44fb94fd0cd613243a6800d0ba24b7c27281a8824f030402185110a461bec347805700be027488d869504d616943b692fd06fa100437182470c3a09a4058812700fd04de006812f8b82042a095c6330c16098408585308087017c06080432236015c347826b02561204048861f0eda4bf4076837d02161a6c0ea95e525b6098416d863324b2067c0e684168257017c88d80c10d1e015c0d6809d0d2a)))) (q (q (ReplayFast.packedGroup 6 0x1e94466815b00660c74aa2817b04b600dc134853b0a1a27dc3ab8d4f11c500de22781b5018500ce08581f1073e003413f8065089e01b41a081af02f2026407740118f9a1002007c7cd080219f40858509073e003425d86312a1e1e8400786bf0a76143406b846d2306147421b8193153600441ad400f8cfa02345e08655001e1654386831c801f113c183871b067210dc0078131025a05bc03680f9079e07fa00bc06d04b61614227400d801a13dc085804d0a121c0c3808043002e0e340198031060e08d40248401100a1c8401b83e7037e095c1c4830b0cda0f2c06580fb03420e9441b86b904e2437c22788cd081244ac0588fb706f100de0ad8037065e101c21e831e806f1cec1fa82910496032c07b4033808604740f2401782160bcc0f2810b009a0c1c018885713fe1c0c207836c8027045426884c2801b042c0068013002e152405380130216003400b8549013601340f286bf073e1bec17a867d0e0600bc019817f04b6425421b84008067098c19380d70801005e058803705b9004e085800d03ca0bd41cf804d0cfa1bec300844f002e00cc2f8801309a202645e0802f0d4e1aa4612858f085500ce00b844f021600340f282f5073e013433e854900da04d42d3803b006601ac037802e807704d4194858b0c1900ce227806d026a01343818032802f113c006804d021619f438180170a9201b405481351782162c35480338f5a100200bc0a5002700dc027400d8216013433e8031060e00340198013002e014c02482890a9217c4614803b0b16015201dc5490be20cdc01d8bc100ab4b7c261403b863a06d4227865506be10d4061403382160134183803110ae00ec006867d00660dfc2f8858b059e152201dc12d29ad00ce085839f0cfa1bec3008307051e0bb40188055007627fc42b802f0066113c1c3808915ea01b202ac6030c2214b2019c10b051e0bb401d8032801b042c1cf804d0cfa1bec300870305020b6c17486bf0a76003429e85490b1a04c409685f1005e353c0ea86e10bb900ce1cf828f005e1c2431f803326a1014627e805e809b042c068852e809707bc3518bc10f42026c46e8554807725b4884817c8057031c01d4025893604cc2ac40198446198c39f4005802a00c40028019004a012c0268ce4804b005400c819f00aa00ac3708005003200c416480150032067c02a802b019e1a6400282ab0062009c1368601004a015c32a805108b21c12028c2ab0d320144035942b0062009c136860105ea1d8432781d500d9015e00282ab17d20152012c5d90b961ac401240558032001401882c480a300c42c785890ec2047a015c703016500962ee8583096a358c4988139299500660188005002a033c00c80250056013c00a80cf000a0064012802b0062009c34f860108b20bd434c82ab08464f642c48051085e309431b896d03721c3a028c655178100ae01880270d3e180422c82f50d320aac00a86a906420c8c217858d005601ac21193d9005e02fc0d9876d22f900ae030810b00f2015c33387d504722722012c019002a033c34c80050062009c78391170b1200941368601055600c41d04025803200540678931222e16247838699000a00c4595879f0f420e8c7d3806900be062c1c88564803300c402a87a100bd0016018800500320cdc19e87a9089e021416e804b0cca1e8414d81c7063900660128005002a00c4227801900e200ac22c810b064e1702015c01900e2014401892a106a9006600a80cf0062009c02580750b1200ac00c8931073e07941d784b505ea1804327402b8b12012c3198015019e00c401384590d3e32d417a85a7010a00ac9a88d63111d021600a804280eb012c3198015019e00c4013811f27b2120488b826f05ea067c05c83b1096a028c29185110e06169c0178217018100960028015019e00c4012811f064e113c03a804b27b2120488b819f0cd602d42938c170aa501d6018811f064e00541aa8071025e500a038c015006207c403881e4804b001400a8031089e009403a8459064e04bc03040758062009400a807500e2020a03ac1e50672014406a8bc302d204e40424071861a0c9c0304025802a033c018802500e202cc33d4071806200940f282f305ea0e7c0f88015019e009c021802b00e255341fb85890c6211c44b6912508ee091a038c02b0c3e012c2c4917b07ee18c4238896d005e01c41c980b680e306449a88270804b00540678031004e006422c85270a260bcc193819f0ab60094015c59b0b3a017a012c46b0d3e012c2c483f7021618c4238896d0d3602ec0ea9351034900660258015019e24c49df80b501b20ce2002c015019e00c4013826d000a013400c8321023e079422c858912620ebc0158b03096a113c33580b5182e2f0c012860103be024a015c031002a013400c8005089e0cb400a8031009a0c8401382a30542005401881e50056040402bc261029d00ae067826d085e11644988575023e0794047802f09ea01c46f685d100560d6402b402b87ee00ac0c98466805711b4015870480e31164950404d80a2012c01bc1e50646018200cc005019209b400a80cf0062009c22782a3054210bc2c680ed006e013403882f505e60c3401780190316063403a89ab0a4a170c2e985d1025631ba03ad1170a0211dc18e4071823e116419d80d500e22f0c0b48139247e15942f6404d802a) (q (ReplayFast.packedGroup 6 0x1f40148d051a0617c40eb8fe1076a0c7405581bb032e01c40cc40218c6a00742b883a3068a09840c1863303ae00840018fe1076a0c74055827f03ee1d0a037c00300dd01c635a88fd090a447a010c5f105d219ac96d806f099213642eb85cb004201a2037c067002a124c26d400380061352035c0031765019e00183f280cb000c26240638006135a030c0030199017600180b280b7000c38e40418006010202cc0030ac900e6001803880af000c07e4055800627ba029c0032741013e00195d8809b000ca04404b80064d6a01ac0032091009600193dc8043000c14e401f80061c1200ec0030445006e3d987ab003d006630c8024802f134400b400d80062712004c8050801000e0ad8009001a0d141888003001a002427b856d0ae610040f48725003100460c181ab02bd002e1a2831080071c0c00480730006002c351877b0e06188c15c800907c610a4208400b80121c0c04140098012002c22740098096005400d8167074623343b684750bd200d4008801d020a00340d98059001229ac130805309960084200404b8022005400d81670b1200d400e810d001a060ca97801106e2015a00dc03500220434006801b02b60d1402681c3279207041b2827f009600340088261021a005405d86590611013600680110036098401a801d0a3e043408285f101d601342c781d50362063484c866b099601548ea401b82b618cc01a8011003a043402795410036015e34b8055848e1002027c3a30022043408285a704fe00341a2803501d200542b08199009e00bc0e0809f0be2014c48484ca80a70ba41cd8224809f065c0d882170536060c0af82450eb2178c08c8848806b004400e82730a3e03a40868105002a1584006804f03060984b3581d707464b6c97e807b0cd600bc11c84cb0b1e47540ad834502ca2114891819900a61a4cb45803480a70c7412387631b2e055a027c00d05620d140ad404d874600ba025c0110a42005400684f703063b4c7828eff0cea4c8200ec0110a42000c13f87470572007432a82a30b2d00d601a838c809304941c6403b879206f201bd50b071900ce654838c8047143c1c6401d800609fc0088521002a16ec07384108017002c00e802300060bb4006801100f21484256810d068600cc04584cb178a17c43cf85cf0d361a740ec85df286d00ce005801d0046004429084ad00061dec23f84530821008e001800d00f2005401186b9022a08942eb877b07fd008e006801100f21484256810d020a0054a5f8115044a0e6c175401d80160034008807905561484256810d020a007401185f108021e7431887432bbe50bc089821105d5008e00e800d01ca01e200ec00d002201e42f883430a4212b4086851f04fa022c229844308fe100423685a3071e0072005c011001609cc29084ad021a041400680790046169c39780030be203c2011c42701c1002e0088521095a041400687cd001600443e682ab021a003405e800d0292132a005c3d3096e01e4005858f03aa100400ec6311a5d004600e80110e020a9c38081f10d060f1a00ec0110e0207c400e801500221c04146800d0306098406f8022803b0044141844f0d060852008c015002200cc0068037002a008c00e803b0066003431384cb080900ee284839f00660034392862701c2113c16d83e90d7e035a00ec033001a007431380e1089e00ec0338371018a100402481470e4a1722024c2f501ba19c40e982470a3900ee019800d006f090c158814d060500761cf8033001a00dc01d801d0996021c05680af031100de019839f01c2113c1408086806700340c1826103ae18cc00a8023086e0924265811500660e8c123815117ae04242c685dd096e0984319818303ae092421b805b00c61542019c00d0306098400a80230492132c08a843703ae18cc405879500660e8c072816308862f5c1eb85dc806700340c1801500461e5413082490996045421b81d70ede0e7c2848109085e0e144ac402380221002007d3511781003600680330046003c01b85c8807701dc1aa40378802008c3888599005711240ad4023804600ac00684bb00761ae4227827f00061002011c04b0056003425d803b0d72113c0bb839f099e003c0bc8171002a0a0413f8049060e18c412383e5006e147401188050e420cd415082391a9e096c2f88403087a056a025c00d0976003c0bc801502b901261ef815c807700ac006801502ee05c40bc800f0976158427b815d06ce105413c83ef094e128407d80c700ba20dc419883921be20b4873883d113600ec0e982530dd6442c09182ef0daa49ba01dc83d00ba00f40638307078e0004192891b081a0adc1328369068e04840cd841b09f100ae006801502e205e40bb800f09760d540a08325006e0574162841504f2102c01583ee806f057439883c2804720140ee8406801f00dc0858509073e003426784bb04e6003c351802303e20504312867d05ea0c943d082dd00be029c0254023806e09cc007871102161ad400684cf0976158401181d30dd61cfc24386ee8047003401b8273001e12ec341858b04fe23ec267810b0a1207bc1cf801505e60ca419587a10f4a05ec466855513fa008c1ad82050dce096a01bc00d0067005408580118b661dec001400f821614241cf800d002a133c25d800f13a607c40e9868305e600443188471101210dc19083270f42) (ReplayFast.packedGroup 5 0x16c05a8514801300742b781850002007402d800b020208b42b785ed0072552c08382730c5e05a40068017060a09fc018831d199e08d440587a525561e844fb8545005e00240c781d5032e008c038803b1972056200bc74305ba1e84000827301b617cc2ad400d8002007401c954b04e615bc31783130dfe1be400687db0fc21f943a182dd1622168c02f8735032e07e428686010a7601c433085df012e0d5c149400b80b608b400b813903e205fc0be825b03ee002c02f40178002005c0308272802f007402d822d003e00a400b803e803f016c116825b003e124c009401f845a096c02d801f0066113c0588234806700740ad856f0682080200fc22d04b6016c341801f02da02c4012c7351781007e02d807e80130a0401781d525b500162e58ec08003056c00e801f0f9a1bcc000804d00660d141a08057001219f402780d3004a1b740138005006a10043cf87a5006e2cc40208733076d01061e8825707ce0c2c18780cb007a0a7c41980f48013056c01987cd003e010c0048401088a1c9402c40338066007c3e683110236050c02c4033803a007c37980010f9a19f402780250db60c441fc8058803f056c001801d02b6010401986b50de600043e68047003e1b742b0804d004e014c2248035080201140bd827b02720d0403584d280a705d420281e505b62f02020c01d00661bcc00087cd008e007c36e8025009a05dc0b881e5080201043ca87a5006f18c419c82d72add00ce00e86f300021f34023801f0dba014c0bb817903ca1004168801d02b61bcc000803308261f3401b825b089e039413f8759063a45cc12a896880a700743e686f30002011c01285c8808f007437980010d0a1f3433e83d50bd20dfc0728689002a00dc02f825b00a2011c18440378f9a1004033815b0f9a000c3ca8437026a11240198053006e4254127867d0f4e017c3a185e928d5019e320801c80b7000c0ad404b89a24b4a01bc689009500ce3ca880b009500a62b781848043045433584c9002a0892008c7970d7e04a2005c7e100b5000e1a2801d0ae20084227800302be01f41e2806700660e04124815700360aba001c029002200841d1800b00ce000c03784b7015a028403a802f079a0044005806f000602b41d180a1004200a40338037089e0e04392841f02ad01d6ae895e5031e13ec18e4037828a13fa019c01d0ae201f4033815f0042113c1a281cb067e472c088815680230084227801d0ae20d14014818500ce000c20280112132075c96a81c907020eec8e5841f006e055a014c00b004209840c1844f00ce0924019841902ad002e00e85710015008600e857107460d1401082e90006))) (q (ReplayFast.packedGroup 4 0x202c000402f818e068c07a803d1bb900060008272805318b40ad40258772056a011d66502b5007e42d815a803b025400e4019a7aa007200bc2af02b5004e8f7815a80231fdc0ad400fa57a0072006d31b02b5002e231801c80130d040ad40078836056a002c3b502b5000e0ad800300020074007800b001a15bc09c8273001214dc0028033089e004c13580730df2001c0088478802700340028033089e003c005824f000209cc172805d02e6029c95581f10fc20142002c001003a00342b7813904e6004c2278005004a19f434185f31f4d004e00e800f001600342b78139001214dc3d080078556093c14b840907c2001c41f90d7036e0d9413f82fd0cf209da007c01d0052003609c800f001a05fa007c001001604e42518611092609cc007839f02fa02a4376837f0cba1e7c032400f801604e425184f30c22124c083805509ba0dfc3cf83a30c9d002e0048380800b156c2ae80050c5e0094005867f01b500360048381020e040422f83a3005e006444e400b8bb2171433e800e8013000400e815b0012113c1a0805b0016041c0808273045a18bc03685f1001a15bc0198d030f421e7c1d18fe10782038418e81730b9e045c01785df057500362f8862f09261344009806500c61a0423f85890c421de41d184910b6e168c03440098012) (q (ReplayFast.packedGroup 3 0x43bd8693030a00ac00a92ab05fd002600480050062055c011801700360e02001c56100060162003c1e1000b057c002805b000e0e0412781d700161cfc000805b0aee113c00486b9003a0032005c05b049e075c00180150002016c2bb92ab089e0664004800b07e9001e02d8381022a093c0254005800a057c39f8001000e00364058156800f001c00c80110f1e23040078013090a113c1748020800b057c0008003002a016c25c92ab0a6e06640058139000a113c00480e11cbe05dc0bc8e391bba00bc06380811219001602d803102ae02c4013831d03a21e3c002800c804f0e8c13f860f004e1b1457480488063) (ReplayFast.packedGroup 1 0x1000a00c40ab8003063a007c01680250701000e00280070002073c014803102ae002422780030ef6002c410825b0692464c016400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37620 : (runProg 6 (evenMask 217) (s37620,get4 s37620 0) p37620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h48 h56 h64 h78 h87 h88 h91 h92 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3242 128),(R Z7678 u88 88),(R u1 Z3 1)⟩,⟨Z613,Z4692,Z613,Z613⟩,⟨Z1552,Z6076,Z1552,Z1552⟩,⟨(R u109 Z2313 109),Z6863,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z151,Z3498,Z151,Z151⟩,⟨Z921,Z5005,Z921,Z921⟩,⟨Z1781,(R Z6282 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z7183 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3712,Z276,Z276⟩,⟨Z1093,(R (R Z5272 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1959,(R Z6464 u88 88),Z1959,Z1959⟩,⟨Z2779,(R (R Z7337 u16 16) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4030 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1339,(R (R Z5763 u48 48) u112 112),Z1339,Z1339⟩,⟨(R (R Z2100 u112 112) u120 120),Z6682,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u124 Z2988 124),(R Z7450 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,Z7723,(R u65 Z26 65)⟩,⟨(R Z665 u78 78),(R Z4767 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1584 27),Z6138,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2361 109),Z6915,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z176,Z3559,Z176,Z176⟩,⟨(R u87 Z968 87),(R Z5077 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,Z6322,Z1841,Z1841⟩,⟨Z2600,(R Z7235 u88 88),Z2600,Z2600⟩⟩,⟨⟨(R Z321 u23 23),Z3765,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1185 87),Z5372,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1985,Z6518,Z1985,Z1985⟩,⟨(R u87 Z2831 87),(R (R Z7360 u16 16) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z470,(R Z4138 u78 78),Z470,Z470⟩,⟨(R u27 Z1362 27),(R (R Z5846 u48 48) u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2199,Z6742,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7512 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R Z7752 u92 92),(R u1 Z44 1)⟩,⟨Z756,(R (R Z4871 u48 48) u112 112),Z756,Z756⟩,⟨(R (R Z1647 u30 30) u64 64),Z6202,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2499 49),Z6990,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z192,Z3614,Z192,Z192⟩,⟨Z1000,(R Z5146 u78 78),Z1000,Z1000⟩,⟨Z1874,(R Z6366 u30 30),Z1874,Z1874⟩,⟨Z2664,(R Z7263 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z344,Z3827,Z344,Z344⟩,⟨(R u56 Z1219 56),(R (R (R Z5438 u22 22) u48 48) u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2018,(R Z6572 u30 30),Z2018,Z2018⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7392 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4234 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,⟨(R u107 Z2226 107),Z6782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7595 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R Z7778 u30 30),(R u1 Z92 1)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4922 u22 22),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1731,(R Z6250 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z7112 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3653,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z5197,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,Z6418,Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z7303 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1305,(R (R Z5620 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2049,Z6614,Z2049,Z2049⟩,⟨Z2964,(R Z7429 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z565,(R (R Z4536 u48 48) u112 112),Z565,Z565⟩,⟨Z1494,Z6016,Z1494,Z1494⟩,⟨(R u43 Z2244 43),(R Z6824 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3195 128),(R (R Z7646 u88 88) u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3263,(R Z7689 u92 92),(R u1 Z9 1)⟩,⟨(R Z617 u92 92),(R (R Z4704 u48 48) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1563,Z6092,Z1563,Z1563⟩,⟨(R u109 Z2317 109),Z6872,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z159,Z3517,Z159,Z159⟩,⟨Z926,(R (R Z5024 u48 48) u112 112),Z926,Z926⟩,⟨(R u43 Z1793 43),Z6294,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),(R Z7192 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3718,Z286,Z286⟩,⟨Z1129,(R (R Z5293 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z1967 u46 46),(R Z6478 u88 88),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R Z2783 u120 120),(R (R Z7341 u16 16) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z429,Z4056,Z429,Z429⟩,⟨Z1343,(R (R Z5782 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6696,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,(R Z7456 u30 30),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7730,(R u65 Z30 65)⟩,⟨(R (R Z696 u30 30) u46 46),(R (R Z4794 u48 48) u112 112),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u87 Z1600 87),Z6156,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6924 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z180,Z3574,Z180,Z180⟩,⟨(R Z986 u91 91),(R (R (R Z5083 u48 48) u78 78) u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1853,Z6334,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3773,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1189 87),Z5380,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,(R (R Z6534 u30 30) u92 92),Z1989,Z1989⟩,⟨(R u56 Z2841 56),(R (R Z7365 u16 16) u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z475,(R Z4166 u78 78),Z475,Z475⟩,⟨(R u27 Z1367 27),Z5895,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2203,Z6762,Z2203,Z2203⟩,⟨Z3105,(R Z7526 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R Z7759 u92 92),(R u65 Z64 65)⟩,⟨Z774,(R (R Z4884 u48 48) u112 112),Z774,Z774⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6218,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7004 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3618,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1004,(R Z5151 u78 78),Z1004,Z1004⟩,⟨Z1878,Z6378,Z1878,Z1878⟩,⟨(R u124 Z2674 124),Z7283,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1254,(R (R (R Z5468 u22 22) u48 48) u112 112),Z1254,Z1254⟩,⟨Z2025,(R Z6578 u30 30),Z2025,Z2025⟩,⟨(R u49 Z2902 49),(R Z7401 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R (R Z4296 u48 48) u112 112),Z512,Z512⟩,⟨Z1466,Z5986,Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R Z7601 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7784 u30 30),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4944,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z6257 u16 16) u30 30),Z1756,Z1756⟩,⟨Z2522,(R Z7139 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨Z1062,Z5207,Z1062,Z1062⟩,⟨Z1913,Z6428,Z1913,Z1913⟩,⟨Z2731,(R (R Z7311 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨Z381,Z3879,Z381,Z381⟩,⟨Z1310,(R (R Z5645 u48 48) u112 112),Z1310,Z1310⟩,⟨(R u56 Z2055 56),Z6634,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2972 u60 60),Z7436,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4572 u48 48) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,Z6032,Z1503,Z1503⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6839 u30 30) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 Z3200 128),(R (R Z7650 u88 88) u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z7697 u30 30),(R u1 Z18 1)⟩,⟨(R u45 Z627 45),(R Z4736 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1571 u78 78),Z6110,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2322 109),Z6893,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z164,Z3524,Z164,Z164⟩,⟨Z931,(R (R Z5042 u48 48) u112 112),Z931,Z931⟩,⟨Z1807,Z6306,Z1807,Z1807⟩,⟨Z2574,Z7216,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1139,(R Z5321 u22 22),Z1139,Z1139⟩,⟨Z1975,(R Z6496 u92 92),Z1975,Z1975⟩,⟨Z2787,(R Z7351 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4101 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5809 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2155,(R Z6719 u88 88),Z2155,Z2155⟩,⟨(R u43 (R u27 Z3019 27) 43),Z7462,(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R Z7736 u30 30) u92 92),Z35⟩,⟨(R Z747 u16 16),(R Z4812 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),Z6174,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6944,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3583,Z184,Z184⟩,⟨Z992,(R (R Z5096 u22 22) u78 78),Z992,Z992⟩,⟨Z1862,Z6342,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z7250 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),Z5391,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,(R Z6542 u92 92),Z1993,Z1993⟩,⟨(R u56 Z2847 56),(R Z7371 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z488,(R (R (R Z4171 u48 48) u78 78) u112 112),Z488,Z488⟩,⟨(R u27 Z1385 27),Z5962,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2212 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3117 45),(R Z7535 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R Z7769 u30 30),(R u65 Z68 65)⟩,⟨Z809,(R (R Z4897 u48 48) u112 112),Z809,Z809⟩,⟨(R u128 Z1667 128),(R Z6234 u16 16),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2510 113),Z7024,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3633,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1008,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1008,Z1008⟩,⟨Z1882,Z6386,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7293 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z3847,Z359,Z359⟩,⟨Z1279,(R Z5487 u22 22),Z1279,Z1279⟩,⟨Z2035,(R Z6586 u30 30),Z2035,Z2035⟩,⟨(R u113 Z2930 113),Z7409,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4352 u22 22) u48 48) u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1484,(R Z5996 u30 30),Z1484,Z1484⟩,⟨(R u107 Z2235 107),Z6800,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7635 u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7791 u30 30),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z6264 u16 16),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R Z7173 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z3682,Z262,Z262⟩,⟨(R Z1067 u22 22),(R Z5221 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1930 109),Z6438,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2746 56),(R Z7317 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z388,Z3883,Z388,Z388⟩,⟨Z1317,(R (R Z5720 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u56 Z2065 56),Z6648,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2978,Z7440,Z2978,Z2978⟩⟩,⟨⟨Z592,(R (R Z4654 u48 48) u112 112),Z592,Z592⟩,⟨Z1513,Z6048,Z1513,Z1513⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6846 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3232 u64 64),(R (R Z7655 u30 30) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7703 u30 30),(R u65 Z22 65)⟩,⟨(R u109 Z659 109),(R Z4751 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z6126,Z1576,Z1576⟩,⟨(R u109 Z2326 109),(R Z6905 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3547,Z172,Z172⟩,⟨Z936,(R Z5057 u78 78),Z936,Z936⟩,⟨(R u107 Z1827 107),(R Z6314 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨(R Z1143 u88 88),Z5350,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z6502,Z1981,Z1981⟩,⟨Z2827,(R (R Z7356 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z460,(R Z4122 u78 78),Z460,Z460⟩,⟨(R Z1357 u92 92),(R (R Z5830 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2178 u46 46),(R Z6732 u16 16),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u107 Z3037 107),(R (R Z7502 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7742 u92 92),(R u1 Z40 1)⟩,⟨Z751,Z4859,Z751,Z751⟩,⟨(R Z1621 u91 91),(R Z6186 u88 88),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2492 49),(R Z6975 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3593,Z188,Z188⟩,⟨Z996,(R Z5125 u78 78),Z996,Z996⟩,⟨Z1867,(R Z6356 u88 88),Z1867,Z1867⟩,⟨(R u56 Z2647 56),(R Z7255 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u87 Z336 87),Z3816,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5410 u48 48) u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2008,(R Z6558 u92 92),Z2008,Z2008⟩,⟨(R u56 Z2856 56),(R Z7386 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z500,(R Z4188 u78 78),Z500,Z500⟩,⟨(R u27 Z1416 27),Z5970,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2222 43),(R Z6774 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),(R (R Z7568 u88 88) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z87,Z3437,(R Z7773 u30 30),Z87⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4915 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6242 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2514 113),Z7071,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R Z5182 u78 78),Z1025,Z1025⟩,⟨Z1886,Z6406,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨Z1299,(R (R (R Z5502 u22 22) u48 48) u112 112),Z1299,Z1299⟩,⟨Z2044,(R Z6594 u30 30),Z2044,Z2044⟩,⟨Z2946,(R Z7423 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4452 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),Z6006,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z6820 u30 30) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3185 128),(R Z7641 u88 88),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z7833,Z139⟩,⟨(R Z906 u22 22),Z4982,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1776,(R Z6274 u16 16),Z1776,Z1776⟩,⟨(R u49 Z2531 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3688,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z1947,(R (R Z6454 u88 88) u92 92),Z1947,Z1947⟩,⟨Z2769,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z397,(R (R Z3954 u48 48) u112 112),Z397,Z397⟩,⟨Z1327,(R (R Z5745 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2082,Z6662,Z2082,Z2082⟩,⟨(R u124 Z2984 124),(R Z7445 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z604,(R (R Z4675 u48 48) u112 112),Z604,Z604⟩,⟨Z1518,(R Z6064 u92 92),Z1518,Z1518⟩,⟨(R u45 Z2309 45),(R Z6851 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3237,(R Z7665 u88 88),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3244 128),(R Z7679 u88 88),(R u1 Z4 1)⟩,⟨(R Z614 u92 92),(R (R Z4701 u48 48) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1554,Z6080,Z1554,Z1554⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z152,Z3500,Z152,Z152⟩,⟨Z922,(R (R Z5007 u48 48) u112 112),Z922,Z922⟩,⟨Z1782,(R Z6284 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7184 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨Z1126,Z5276,Z1126,Z1126⟩,⟨Z1962,(R Z6470 u88 88),Z1962,Z1962⟩,⟨Z2780,(R (R Z7338 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4032 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1340,(R (R Z5769 u48 48) u112 112),Z1340,Z1340⟩,⟨(R (R Z2101 u112 112) u120 120),Z6684,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2989,(R Z7451 u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,Z7724,(R u65 Z27 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4774,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u27 Z1585 27),Z6140,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2363 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z177,Z3560,Z177,Z177⟩,⟨(R u87 Z969 87),(R Z5078 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1849,Z6326,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R Z7236 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3767,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),Z5374,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,Z6522,Z1986,Z1986⟩,⟨(R u87 Z2832 87),(R (R Z7362 u16 16) u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z471,(R Z4140 u78 78),Z471,Z471⟩,⟨(R u27 Z1364 27),(R (R Z5855 u48 48) u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2200,Z6753,Z2200,Z2200⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7520,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R Z7754 u92 92),(R u1 Z45 1)⟩,⟨Z758,Z4874,Z758,Z758⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6206,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2500 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z193,Z3615,Z193,Z193⟩,⟨Z1001,(R Z5147 u78 78),Z1001,Z1001⟩,⟨Z1875,(R Z6368 u30 30),Z1875,Z1875⟩,⟨(R u124 Z2668 124),Z7276,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3828,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u56 Z1220 56),(R Z5456 u22 22),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2020,(R Z6574 u30 30),Z2020,Z2020⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7393 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4236 u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1425,Z5980,Z1425,Z1425⟩,⟨(R u107 Z2227 107),(R Z6783 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7597 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R Z7779 u30 30),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4932 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R Z6252 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z7126,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5198,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z6422,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R Z7305 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3876,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1306 u91 91),(R (R Z5627 u48 48) u112 112),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2050,Z6616,Z2050,Z2050⟩,⟨Z2965,(R Z7432 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z573,(R (R Z4569 u48 48) u112 112),Z573,Z573⟩,⟨Z1497,Z6018,Z1497,Z1497⟩,⟨(R u43 Z2246 43),(R Z6829 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3197 128),(R (R Z7647 u88 88) u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u124 Z3291 124) 128),(R Z7690 u92 92),(R u1 Z12 1)⟩,⟨Z618,(R (R Z4706 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1568 u78 78),Z6102,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2319 109),(R Z6885 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z160,Z3519,Z160,Z160⟩,⟨Z927,Z5030,Z927,Z927⟩,⟨(R u43 Z1801 43),Z6296,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z7193 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1130,(R (R Z5298 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1970,(R Z6484 u88 88),Z1970,Z1970⟩,⟨(R Z2784 u120 120),(R (R Z7343 u16 16) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4064 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z5791 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6702,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2997,(R Z7457 u30 30),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7733 u30 30) u92 92),(R u65 Z31 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z4800 u22 22),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1601,Z6158,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z181,Z3575,Z181,Z181⟩,⟨Z989,(R Z5086 u78 78),Z989,Z989⟩,⟨Z1856,Z6336,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7246,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3774,Z328,Z328⟩,⟨(R u87 Z1190 87),Z5381,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,(R (R Z6536 u30 30) u92 92),Z1990,Z1990⟩,⟨(R u56 Z2843 56),(R (R Z7366 u16 16) u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z477,(R Z4168 u78 78),Z477,Z477⟩,⟨(R u27 Z1371 27),Z5899,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2204,(R Z6764 u16 16),Z2204,Z2204⟩,⟨(R u45 Z3108 45),(R Z7529 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3403,(R Z7760 u92 92),(R u65 Z65 65)⟩,⟨Z775,(R (R Z4889 u48 48) u112 112),Z775,Z775⟩,⟨Z1654,Z6220,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R Z7005 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1005,Z1005⟩,⟨Z1879,Z6380,Z1879,Z1879⟩,⟨(R Z2677 u120 120),Z7284,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,Z3840,Z354,Z354⟩,⟨(R u27 Z1255 27),(R (R (R Z5476 u22 22) u48 48) u112 112),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2028,(R Z6580 u30 30),Z2028,Z2028⟩,⟨Z2916,(R Z7402 u30 30),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4349 u22 22) u48 48) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1477,(R Z5990 u92 92),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z6794 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3153,Z7606,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7785 u30 30),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4946,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R (R Z6258 u16 16) u30 30),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z7140 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,Z3672,Z249,Z249⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5211 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),Z6430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7314 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨Z1311,(R (R Z5646 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2056,Z6638,Z2056,Z2056⟩,⟨(R u124 Z2973 124),Z7437,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4629 u48 48) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,(R Z6038 u16 16),Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z6842 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3202,(R (R Z7652 u30 30) u88 88),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7699 u30 30),(R u65 Z19 65)⟩,⟨(R u45 Z628 45),Z4743,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,Z6114,Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z6895,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z165,Z3525,Z165,Z165⟩,⟨Z932,Z5045,Z932,Z932⟩,⟨(R u107 Z1815 107),Z6308,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z7217 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3735,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1140,(R (R (R Z5322 u22 22) u48 48) u112 112),Z1140,Z1140⟩,⟨Z1976,(R Z6497 u30 30),Z1976,Z1976⟩,⟨(R u56 Z2789 56),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4102 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u92 92),(R (R Z5810 u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2171,(R Z6722 u30 30),Z2171,Z2171⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7466,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7737 u30 30) u92 92),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R Z4833 u48 48) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),Z6178,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6972 u88 88) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3585,Z185,Z185⟩,⟨Z993,(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),Z993,Z993⟩,⟨Z1863,Z6344,Z1863,Z1863⟩,⟨Z2626,(R Z7251 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z333,Z3800,Z333,Z333⟩,⟨(R u87 Z1194 87),(R (R Z5392 u48 48) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,(R Z6546 u92 92),Z1994,Z1994⟩,⟨(R u56 Z2850 56),(R Z7383 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z489,(R (R (R Z4172 u48 48) u78 78) u112 112),Z489,Z489⟩,⟨(R u27 Z1386 27),Z5964,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2213 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),Z7540,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R Z7770 u30 30),(R u65 Z69 65)⟩,⟨Z811,(R Z4905 u78 78),Z811,Z811⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z6236 u16 16),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1009,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1009,Z1009⟩,⟨Z1883,Z6390,Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z3849,Z360,Z360⟩,⟨Z1286,(R (R (R Z5489 u22 22) u48 48) u112 112),Z1286,Z1286⟩,⟨Z2038,(R Z6588 u30 30),Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z7412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4449 u48 48) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1487 u30 30),Z5998,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7638 u88 88),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7792 u30 30),(R u65 Z127 65)⟩,⟨Z883,(R Z4960 u22 22),Z883,Z883⟩,⟨Z1772,(R Z6266 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z7175 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3683,Z265,Z265⟩,⟨(R u87 Z1070 87),Z5236,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1931 109),Z6442,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2748 56),(R (R Z7322 u16 16) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨Z1321,(R (R Z5727 u48 48) u112 112),Z1321,Z1321⟩,⟨(R u56 Z2068 56),Z6654,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2979,Z7441,Z2979,Z2979⟩⟩,⟨⟨Z593,(R (R Z4656 u48 48) u112 112),Z593,Z593⟩,⟨Z1514,Z6050,Z1514,Z1514⟩,⟨(R u45 Z2306 45),(R Z6848 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u64 64),(R (R Z7656 u30 30) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7708,(R u65 Z23 65)⟩,⟨(R u109 Z660 109),(R Z4752 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u27 Z1578 27),(R Z6130 u92 92),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2327 109),Z6906,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z173,Z3550,Z173,Z173⟩,⟨(R u27 Z945 27),(R Z5062 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u107 Z1828 107),(R Z6316 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z7229 u30 30) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3741,Z309,Z309⟩,⟨(R Z1144 u88 88),Z5363,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,Z6506,Z1982,Z1982⟩,⟨(R u87 Z2828 87),(R (R Z7357 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z463,(R Z4124 u78 78),Z463,Z463⟩,⟨Z1358,(R (R Z5831 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2195,(R Z6736 u88 88),Z2195,Z2195⟩,⟨(R u107 Z3042 107),(R (R Z7503 u30 30) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7744 u92 92),(R u1 Z41 1)⟩,⟨Z752,(R (R Z4863 u48 48) u112 112),Z752,Z752⟩,⟨Z1625,Z6190,Z1625,Z1625⟩,⟨(R u49 Z2493 49),(R Z6976 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z189,Z3595,Z189,Z189⟩,⟨Z997,(R Z5138 u78 78),Z997,Z997⟩,⟨Z1869,Z6358,Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R Z7257 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3817,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5411 u48 48) u112 112),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2009,(R Z6562 u92 92),Z2009,Z2009⟩,⟨(R u56 Z2859 56),(R Z7388 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z501,(R Z4194 u22 22),Z501,Z501⟩,⟨(R u27 Z1418 27),Z5972,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2223 43),(R Z6777 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R (R Z7569 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z88,Z3439,(R Z7774 u30 30),Z88⟩,⟨(R (R Z826 u78 78) u112 112),(R (R (R Z4916 u48 48) u78 78) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6244 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1031,Z1031⟩,⟨Z1887,(R Z6410 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7299 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨(R Z1301 u91 91),(R (R Z5603 u48 48) u112 112),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2046,Z6608,Z2046,Z2046⟩,⟨Z2952,(R (R Z7424 u88 88) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4533 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1491 u30 30),Z6008,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6821 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3186 128),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z7834,Z141⟩,⟨Z907,Z4985,Z907,Z907⟩,⟨Z1778,(R Z6276 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3707,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1077,(R (R Z5263 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1950,(R (R Z6456 u88 88) u92 92),Z1950,Z1950⟩,⟨Z2770,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z400 u88 88),(R Z3980 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1330 u30 30),(R (R Z5746 u48 48) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2088,Z6674,Z2088,Z2088⟩,⟨(R u124 Z2985 124),(R Z7447 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z606,(R (R Z4676 u48 48) u112 112),Z606,Z606⟩,⟨Z1546,(R Z6066 u30 30),Z1546,Z1546⟩,⟨(R u45 Z2310 45),(R Z6852 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3238 128),(R Z7673 u88 88),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3246 128),(R Z7682 u88 88),(R u1 Z5 1)⟩,⟨(R Z615 u92 92),(R (R Z4702 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1556,Z6084,Z1556,Z1556⟩,⟨(R u109 Z2315 109),Z6870,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z156,Z3501,Z156,Z156⟩,⟨Z923,Z5015,Z923,Z923⟩,⟨Z1784,(R Z6286 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z7186 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3715,Z283,Z283⟩,⟨Z1127,(R (R Z5280 u48 48) u112 112),Z1127,Z1127⟩,⟨(R Z1964 u46 46),(R Z6472 u88 88),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R Z2781 u120 120),(R (R Z7339 u16 16) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,⟨Z1341,(R (R Z5774 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2102,Z6690,Z2102,Z2102⟩,⟨Z2990,(R Z7453 u30 30),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,Z7727,(R u65 Z28 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z4779 u48 48) u112 112),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1588,Z6148,Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6922 u16 16) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z178,Z3566,Z178,Z178⟩,⟨Z972,(R Z5080 u78 78),Z972,Z972⟩,⟨Z1850,Z6330,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z7238 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3769,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1187 87),Z5376,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1987,Z6526,Z1987,Z1987⟩,⟨(R u87 Z2833 87),(R (R Z7363 u16 16) u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,(R Z4146 u78 78),Z472,Z472⟩,⟨(R u27 Z1365 27),(R (R Z5856 u48 48) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2201,(R Z6754 u92 92),Z2201,Z2201⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7522 u30 30) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,(R Z7755 u92 92),(R u65 Z62 65)⟩,⟨Z772,(R (R Z4878 u48 48) u112 112),Z772,Z772⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6214,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2502 49),(R Z6999 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z194,Z3616,Z194,Z194⟩,⟨Z1002,(R Z5149 u78 78),Z1002,Z1002⟩,⟨Z1876,Z6370,Z1876,Z1876⟩,⟨(R u124 Z2669 124),Z7280,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3829,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u56 Z1221 56),(R (R (R Z5459 u22 22) u48 48) u112 112),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2021,(R Z6576 u30 30),Z2021,Z2021⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7399 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4284,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1430,(R Z5982 u88 88),Z1430,Z1430⟩,⟨(R u107 Z2228 107),(R Z6784 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R Z7599 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R Z7782 u30 30),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4939,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z6254 u16 16) u92 92),Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3660,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5203 u48 48) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z1899 45),Z6424,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3877,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1307,(R (R Z5633 u48 48) u112 112),Z1307,Z1307⟩,⟨(R u56 Z2052 56),Z6618,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2968 u60 60),(R Z7434 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4570 u48 48) u112 112),Z579,Z579⟩,⟨Z1498,Z6022,Z1498,Z1498⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3198 128),(R (R Z7648 u88 88) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u124 Z3297 124) 128),(R Z7693 u92 92),(R u1 Z14 1)⟩,⟨(R u45 Z622 45),(R (R Z4708 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1569 u78 78),(R Z6106 u16 16),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2320 109),(R Z6889 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z929,(R (R Z5031 u48 48) u112 112),Z929,Z929⟩,⟨(R u43 Z1802 43),Z6298,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z7196,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3722,Z292,Z292⟩,⟨Z1131,(R (R Z5305 u48 48) u112 112),Z1131,Z1131⟩,⟨Z1972,(R Z6486 u88 88),Z1972,Z1972⟩,⟨Z2785,(R (R Z7344 u16 16) u30 30),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R (R Z5797 u48 48) u112 112),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6713,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7458 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R Z7734 u30 30) u92 92),(R u65 Z32 65)⟩,⟨Z724,(R Z4805 u22 22),Z724,Z724⟩,⟨(R u87 Z1606 87),Z6160,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6935,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z182,Z3578,Z182,Z182⟩,⟨Z990,(R Z5087 u78 78),Z990,Z990⟩,⟨Z1858,Z6338,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3789,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),Z5382,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,(R Z6538 u92 92),Z1991,Z1991⟩,⟨(R u56 Z2844 56),(R (R Z7367 u16 16) u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z478,(R (R (R Z4169 u48 48) u78 78) u112 112),Z478,Z478⟩,⟨(R u27 Z1383 27),Z5903,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2205,(R Z6765 u16 16),Z2205,Z2205⟩,⟨(R u45 Z3113 45),(R Z7533 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,(R Z7763 u92 92),(R u65 Z66 65)⟩,⟨Z776,Z4892,Z776,Z776⟩,⟨(R u128 Z1655 128),Z6222,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2508 113),(R Z7006 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1006,(R Z5155 u78 78),Z1006,Z1006⟩,⟨Z1880,Z6382,Z1880,Z1880⟩,⟨Z2681,Z7287,Z2681,Z2681⟩⟩,⟨⟨Z356,Z3842,Z356,Z356⟩,⟨(R u27 Z1257 27),(R Z5482 u22 22),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2032,(R Z6582 u30 30),Z2032,Z2032⟩,⟨(R u113 Z2924 113),Z7405,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1481,(R Z5992 u92 92),Z1481,Z1481⟩,⟨(R u107 Z2233 107),(R Z6796 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R (R Z7633 u88 88) u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7787 u30 30),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4947 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R (R Z6260 u16 16) u30 30),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z7141 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5214 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),Z6432,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2736 56),(R Z7315 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1315,(R (R Z5712 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u56 Z2059 56),Z6640,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 Z2975 124),Z7438,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4631 u48 48) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R Z6040 u16 16),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6843 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3209,(R (R Z7653 u30 30) u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7700 u30 30),(R u65 Z20 65)⟩,⟨(R u45 Z634 45),(R (R Z4746 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u27 Z1573 27),Z6118,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2324 109),Z6898,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3545,Z166,Z166⟩,⟨Z933,(R (R Z5049 u48 48) u112 112),Z933,Z933⟩,⟨(R u107 Z1818 107),(R Z6310 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z7225,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3737,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1141,Z5346,Z1141,Z1141⟩,⟨Z1979,(R Z6498 u30 30),Z1979,Z1979⟩,⟨(R u56 Z2792 56),(R (R Z7354 u16 16) u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z455,(R (R Z4103 u48 48) u112 112),Z455,Z455⟩,⟨(R Z1355 u92 92),(R (R Z5818 u48 48) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2175,Z6723,Z2175,Z2175⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7474,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R (R Z7738 u30 30) u92 92),(R u1 Z38 1)⟩,⟨(R Z749 u16 16),(R (R Z4854 u48 48) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,Z6182,Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3589,Z186,Z186⟩,⟨Z994,(R Z5117 u78 78),Z994,Z994⟩,⟨Z1864,Z6350,Z1864,Z1864⟩,⟨Z2628,(R Z7253 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z334 87),Z3810,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5398 u48 48) u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1995,(R Z6550 u92 92),Z1995,Z1995⟩,⟨(R u56 Z2852 56),(R Z7384 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z495,(R Z4184 u78 78),Z495,Z495⟩,⟨(R u27 Z1414 27),(R Z5966 u16 16),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2214 43),(R Z6771 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3124 45),Z7543,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R Z7771 u30 30),(R u65 Z70 65)⟩,⟨Z820,(R Z4910 u78 78),Z820,Z820⟩,⟨Z1678,(R Z6238 u16 16),Z1678,Z1678⟩,⟨(R u113 Z2512 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1018,Z1018⟩,⟨Z1884,Z6394,Z1884,Z1884⟩,⟨(R u49 Z2700 49),(R Z7296 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z363,Z3854,Z363,Z363⟩,⟨Z1287,(R (R (R Z5494 u22 22) u48 48) u112 112),Z1287,Z1287⟩,⟨Z2041,(R Z6590 u30 30),Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R Z7413 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4450 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1488 u30 30),Z6000,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2237 107),Z6812,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7639 u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7805,(R u65 Z128 65)⟩,⟨(R Z904 u22 22),(R (R (R Z4961 u22 22) u48 48) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1774,(R Z6268 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3684,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1071 87),(R (R Z5242 u48 48) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1939,Z6444,Z1939,Z1939⟩,⟨(R Z2759 u22 22),(R (R Z7323 u16 16) u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨Z1322,(R (R Z5733 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2076,Z6658,Z2076,Z2076⟩,⟨Z2982,Z7442,Z2982,Z2982⟩⟩,⟨⟨Z596,(R (R Z4673 u48 48) u112 112),Z596,Z596⟩,⟨Z1516,(R Z6056 u88 88),Z1516,Z1516⟩,⟨(R u45 Z2307 45),(R Z6849 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3235 u64 64),(R (R Z7657 u30 30) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7716,(R u65 Z24 65)⟩,⟨(R u109 Z663 109),(R Z4759 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u27 Z1579 27),(R Z6134 u30 30),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2328 109),(R Z6907 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,Z3553,Z174,Z174⟩,⟨(R u27 Z956 27),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1833,Z6318,Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z7233 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨(R Z1145 u88 88),(R (R Z5368 u48 48) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,Z6510,Z1983,Z1983⟩,⟨(R u87 Z2829 87),(R (R Z7358 u16 16) u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z465,(R Z4126 u78 78),Z465,Z465⟩,⟨(R Z1359 u92 92),(R (R Z5838 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2196,(R Z6739 u30 30),Z2196,Z2196⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7506 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7745 u92 92),(R u1 Z42 1)⟩,⟨Z753,Z4866,Z753,Z753⟩,⟨Z1630,(R Z6194 u92 92),Z1630,Z1630⟩,⟨(R u49 Z2495 49),(R Z6980 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3596,Z190,Z190⟩,⟨Z998,(R Z5142 u78 78),Z998,Z998⟩,⟨Z1870,(R Z6362 u92 92),Z1870,Z1870⟩,⟨(R u124 Z2662 124),(R Z7259 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3823,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5417,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2012,(R Z6564 u92 92),Z2012,Z2012⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7389 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z505,Z4210,Z505,Z505⟩,⟨(R u27 Z1419 27),Z5974,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2224 43),Z6779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3139 109),(R Z7578 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R Z7776 u30 30),(R u1 Z89 1)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4919 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6246 u16 16) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7110 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3649,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5186 u48 48) u78 78) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1888,(R Z6414 u30 30),Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R Z7301 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z372,Z3873,Z372,Z372⟩,⟨(R Z1302 u91 91),Z5611,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2047,Z6610,Z2047,Z2047⟩,⟨Z2953,(R (R Z7425 u30 30) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4534 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1492,Z6010,Z1492,Z1492⟩,⟨(R u107 Z2241 107),(R Z6822 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3188 128),(R (R Z7644 u88 88) u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨Z146,Z3495,Z7837,Z146⟩,⟨(R Z908 u22 22),(R (R Z4986 u48 48) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1779,(R Z6278 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7180 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3708,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1082 87),Z5266,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,(R (R Z6458 u30 30) u88 88),Z1955,Z1955⟩,⟨Z2777,(R (R Z7335 u16 16) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z402 u88 88),Z4000,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1333 u30 30),(R (R Z5756 u48 48) u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6676,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u124 Z2986 124),(R Z7448 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z609,Z4686,Z609,Z609⟩,⟨Z1547,(R Z6068 u30 30),Z1547,Z1547⟩,⟨(R u45 Z2311 45),(R Z6853 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3239 128),(R Z7674 u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3250,(R (R Z7688 u30 30) u92 92),(R u1 Z8 1)⟩,⟨(R Z616 u92 92),(R (R Z4703 u48 48) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1558,Z6088,Z1558,Z1558⟩,⟨(R u109 Z2316 109),Z6871,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z158,Z3505,Z158,Z158⟩,⟨Z924,(R (R Z5016 u48 48) u112 112),Z924,Z924⟩,⟨(R u43 Z1789 43),(R Z6288 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z7191,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨Z1128,(R (R Z5287 u48 48) u112 112),Z1128,Z1128⟩,⟨(R Z1965 u46 46),(R Z6476 u88 88),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R Z2782 u120 120),(R (R Z7340 u16 16) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R Z5781 u48 48) u112 112),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6694,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,(R Z7455 u30 30),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,Z7728,(R u65 Z29 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4789,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u27 Z1591 27),Z6152,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2382,(R (R Z6923 u16 16) u30 30),Z2382,Z2382⟩⟩,⟨⟨Z179,Z3572,Z179,Z179⟩,⟨(R u87 Z981 87),(R Z5082 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,Z6332,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z7239 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3771,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1188 87),(R (R Z5377 u48 48) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,Z6528,Z1988,Z1988⟩,⟨(R Z2834 u120 120),(R (R Z7364 u16 16) u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z474,(R Z4148 u78 78),Z474,Z474⟩,⟨(R u27 Z1366 27),(R (R Z5868 u48 48) u112 112),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2202,Z6758,Z2202,Z2202⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7525 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R Z7757 u92 92),(R u65 Z63 65)⟩,⟨Z773,Z4881,Z773,Z773⟩,⟨(R (R Z1650 u16 16) u64 64),Z6216,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7003 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1003,(R Z5150 u78 78),Z1003,Z1003⟩,⟨Z1877,Z6374,Z1877,Z1877⟩,⟨Z2670,Z7281,Z2670,Z2670⟩⟩,⟨⟨Z348,Z3830,Z348,Z348⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5463 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2023,(R Z6577 u30 30),Z2023,Z2023⟩,⟨Z2893,Z7400,Z2893,Z2893⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4294 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1439 u60 60),(R Z5984 u88 88),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2229 107),Z6787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7600 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7783 u30 30),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z6256 u16 16) u92 92),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z7137 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨Z1042,Z5206,Z1042,Z1042⟩,⟨(R u45 Z1905 45),Z6426,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨Z1309,(R (R Z5638 u48 48) u112 112),Z1309,Z1309⟩,⟨Z2053,Z6620,Z2053,Z2053⟩,⟨(R Z2970 u60 60),(R Z7435 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4571 u48 48) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1499,Z6024,Z1499,Z1499⟩,⟨(R u107 Z2270 107),Z6837,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3199 128),(R (R Z7649 u88 88) u92 92),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u124 Z3303 124) 128),(R Z7695 u92 92),(R u1 Z16 1)⟩,⟨(R u45 Z625 45),Z4732,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1570 u78 78),(R Z6108 u16 16),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2321 109),(R Z6892 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z162,Z3522,Z162,Z162⟩,⟨Z930,(R (R Z5037 u48 48) u112 112),Z930,Z930⟩,⟨(R u43 Z1804 43),(R Z6304 u88 88),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2558 113),Z7200,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3724,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1138,(R (R Z5306 u48 48) u112 112),Z1138,Z1138⟩,⟨Z1973,(R Z6494 u92 92),Z1973,Z1973⟩,⟨(R Z2786 u120 120),(R Z7347 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R (R Z5802 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7459 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R Z7735 u30 30) u92 92),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4808 u22 22) u48 48) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),(R Z6170 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6936 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z183,Z3579,Z183,Z183⟩,⟨Z991,(R (R Z5094 u22 22) u78 78),Z991,Z991⟩,⟨Z1859,Z6340,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7249 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨(R u87 Z1192 87),(R (R Z5385 u48 48) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,(R Z6540 u92 92),Z1992,Z1992⟩,⟨(R u56 Z2846 56),(R (R Z7368 u16 16) u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z483,(R (R (R Z4170 u48 48) u78 78) u112 112),Z483,Z483⟩,⟨(R u27 Z1384 27),Z5960,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2206,(R (R Z6767 u16 16) u88 88),Z2206,Z2206⟩,⟨(R u45 Z3115 45),(R Z7534 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R Z7764 u92 92),(R u65 Z67 65)⟩,⟨Z808,(R (R Z4896 u48 48) u112 112),Z808,Z808⟩,⟨(R u128 Z1661 128),Z6226,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2509 113),Z7010,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1007,(R Z5156 u78 78),Z1007,Z1007⟩,⟨Z1881,Z6384,Z1881,Z1881⟩,⟨(R u49 Z2682 49),Z7288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z3845,Z357,Z357⟩,⟨(R u27 Z1267 27),(R (R (R Z5483 u22 22) u48 48) u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2034,(R Z6584 u30 30),Z2034,Z2034⟩,⟨(R u113 Z2928 113),Z7406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z4351 u22 22) u48 48) u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1483,(R Z5994 u30 30),Z1483,Z1483⟩,⟨(R u107 Z2234 107),(R Z6797 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7634 u30 30) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7788 u30 30),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4953 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z6262 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z7160,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3680,Z258,Z258⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5217 u22 22) u48 48) u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),Z6434,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2745 56),(R Z7316 u16 16),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨Z1316,Z5716,Z1316,Z1316⟩,⟨(R u56 Z2061 56),Z6642,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u124 Z2976 124),Z7439,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4632 u48 48) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1510,Z6044,Z1510,Z1510⟩,⟨(R u107 Z2277 107),(R Z6844 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3211,(R (R Z7654 u30 30) u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7702 u30 30),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),Z4749,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z6124 u88 88),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R Z6901 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z167,Z3546,Z167,Z167⟩,⟨Z934,(R (R Z5050 u48 48) u112 112),Z934,Z934⟩,⟨(R u107 Z1819 107),(R Z6312 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2577 49),(R Z7227 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3738,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1142 u88 88),(R (R Z5347 u48 48) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1980,(R Z6500 u30 30),Z1980,Z1980⟩,⟨(R u56 Z2795 56),(R (R Z7355 u16 16) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z459,(R (R Z4104 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1356 u92 92),(R (R Z5823 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2177 u46 46),Z6725,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7477,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R Z7739 u30 30) u92 92),(R u1 Z39 1)⟩,⟨Z750,Z4858,Z750,Z750⟩,⟨(R u87 Z1618 87),Z6184,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2491 49),(R Z6974 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z995,(R (R (R Z5122 u48 48) u78 78) u112 112),Z995,Z995⟩,⟨Z1866,(R Z6354 u88 88),Z1866,Z1866⟩,⟨(R u56 Z2635 56),(R Z7254 u92 92),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5403 u48 48) u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1996,(R Z6554 u92 92),Z1996,Z1996⟩,⟨(R u56 Z2853 56),(R Z7385 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z499,(R Z4186 u78 78),Z499,Z499⟩,⟨(R u27 Z1415 27),(R Z5968 u16 16),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2216 43),(R Z6773 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),Z7552,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R Z7772 u30 30),(R u65 Z71 65)⟩,⟨(R Z824 u78 78),(R Z4911 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6240 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7062 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1019,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1019,Z1019⟩,⟨Z1885,(R Z6402 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨Z1290,(R (R (R Z5501 u22 22) u48 48) u112 112),Z1290,Z1290⟩,⟨Z2043,(R Z6592 u30 30),Z2043,Z2043⟩,⟨Z2942,Z7421,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4451 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),Z6002,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2238 107),(R (R Z6819 u88 88) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7640 u88 88),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7813,(R u65 Z130 65)⟩,⟨(R Z905 u22 22),Z4981,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1775,(R Z6272 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z7177 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z269,Z3686,Z269,Z269⟩,⟨(R u87 Z1072 87),Z5258,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1943,(R Z6450 u88 88),Z1943,Z1943⟩,⟨Z2768,(R Z7327 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z394,Z3886,Z394,Z394⟩,⟨Z1323,(R (R Z5738 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2079,Z6660,Z2079,Z2079⟩,⟨(R u124 Z2983 124),(R (R Z7444 u30 30) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z602,(R (R Z4674 u48 48) u112 112),Z602,Z602⟩,⟨Z1517,(R Z6062 u92 92),Z1517,Z1517⟩,⟨(R u45 Z2308 45),(R Z6850 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3236 u64 64),(R Z7661 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,Z7721,(R u65 Z25 65)⟩,⟨(R u109 Z664 109),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1582,(R Z6136 u30 30),Z1582,Z1582⟩,⟨(R u109 Z2360 109),Z6914,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z175,Z3557,Z175,Z175⟩,⟨(R Z959 u23 23),(R Z5071 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,Z6320,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7234 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z318,Z3763,Z318,Z318⟩,⟨(R Z1147 u88 88),Z5371,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,Z6514,Z1984,Z1984⟩,⟨Z2830,(R (R Z7359 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z466,(R Z4128 u78 78),Z466,Z466⟩,⟨(R u27 Z1361 27),(R (R Z5845 u48 48) u112 112),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7507 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R Z7746 u92 92),(R u1 Z43 1)⟩,⟨Z755,Z4867,Z755,Z755⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6198 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2497 49),(R Z6982 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z191,Z3613,Z191,Z191⟩,⟨Z999,(R (R (R Z5143 u48 48) u78 78) u112 112),Z999,Z999⟩,⟨Z1873,(R Z6364 u92 92),Z1873,Z1873⟩,⟨(R u124 Z2663 124),(R Z7261 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3826,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(R Z5433 u22 22),Z1218,Z1218⟩,⟨Z2017,(R Z6570 u30 30),Z2017,Z2017⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7390 u16 16),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4212,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1421 27),Z5976,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2225 43),(R Z6781 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3141 109),Z7586,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R Z7777 u30 30),(R u1 Z91 1)⟩,⟨(R Z828 u112 112),Z4921,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6248 u16 16) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7111 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5192 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1889,(R Z6416 u30 30),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R Z7302 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3874,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1304 u91 91),(R (R Z5612 u48 48) u112 112),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2048,Z6613,Z2048,Z2048⟩,⟨Z2963,(R Z7428 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4535 u48 48) u112 112),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1493,Z6014,Z1493,Z1493⟩,⟨Z2242,(R Z6823 u88 88),Z2242,Z2242⟩,⟨Z3191,(R (R Z7645 u88 88) u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z149,Z3496,Z7843,Z149⟩,⟨Z920,Z5003,Z920,Z920⟩,⟨Z1780,(R Z6280 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7181 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3710,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1083 87),Z5267,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,(R (R Z6460 u30 30) u88 88),Z1956,Z1956⟩,⟨Z2778,(R (R Z7336 u16 16) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z403 u88 88),Z4020,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1338,Z5762,Z1338,Z1338⟩,⟨(R (R Z2099 u112 112) u120 120),Z6678,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7449 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z612 u92 92),Z4688,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1550,Z6072,Z1550,Z1550⟩,⟨(R (R u45 Z2312 45) u46 46),Z6857,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u128 Z3241 128),(R Z7675 u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37620 ok37620)
