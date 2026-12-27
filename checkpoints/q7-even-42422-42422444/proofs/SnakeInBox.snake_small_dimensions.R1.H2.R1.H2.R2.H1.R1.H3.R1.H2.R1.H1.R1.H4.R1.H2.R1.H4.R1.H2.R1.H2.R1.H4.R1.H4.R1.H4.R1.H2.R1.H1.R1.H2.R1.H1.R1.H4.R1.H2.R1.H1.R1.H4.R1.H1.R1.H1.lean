import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s42573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 882787997719232534) (lf 57349)) (node (lf 7315234853) (lf 1135006073083625524) (lf 7315234853) (lf 7315234853)) (node (lf 99135164195684672269221896) (lf 927853678659469342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1157559255659610148) (lf 16443547813) (lf 16443547813))) (node (node (lf 1207006483456327684) (lf 3539285) (lf 9224119724561060380708) (lf 1207006483456327684)) (node (lf 1089973376486105250) (lf 1117012565295038554) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114363102478478) (lf 9371927868729675431980) (lf 114363102478478) (lf 114363102478478)) (node (lf 13577380161132323242064) (lf 141303619682374) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10256777044238889312262) (lf 89619861585936) (lf 8707746006181656166450) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 9371927853336512643088) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 9372026965513663807564) (lf 14564384919) (lf 14564384919)) (node (lf 16712114393) (lf 7231871349203642138632) (lf 16712114393) (lf 16712114393))) (node (node (lf 1466531) (lf 116559171977246) (lf 1126034055449444462) (lf 1466531)) (node (lf 516145) (lf 7896026204447548293148) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1125988427059118094) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 7453286324582622838798) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 9224434968838395494422) (lf 11074084997)) (node (lf 4228243495) (lf 927848738104918074) (lf 4228243495) (lf 4228243495)) (node (lf 129206509478091) (lf 9371783751342576058408) (lf 129206509478091) (lf 129206509478091)) (node (lf 136354744303784) (lf 141298385141798) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 113809185431691) (lf 3424615) (lf 1098968476817080356) (lf 113809185431691)) (node (lf 16443154611) (lf 6420151563962208682000) (lf 16443154611) (lf 16443154611)) (node (lf 14027448521) (lf 8043618184630142189620) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 115459526344786) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393353) (lf 1134996725959720976) (lf 1062947375977168946) (lf 12416393353)) (node (lf 138001528610995) (lf 6641602569237720039448) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 909801896486158344) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8412526040113556504708) (lf 918826693899681832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548465) (lf 8043699236229295472668) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 1125988427595989014) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 8707773007988211138574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 747682207921127450) (lf 13745036271623)) (node (lf 3288719405) (lf 1135017068199903304) (lf 3288719405) (lf 3288719405)) (node (lf 7315497035) (lf 8043591158634331406380) (lf 7315497035) (lf 7315497035)) (node (lf 139104396091627) (lf 97865192816690) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114910844559497) (lf 3277173) (lf 7453286337776762372134) (lf 114910844559497)) (node (lf 101717107859607) (lf 810727101253795856) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605361361107) (lf 9372062982216054931510) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 5534662808028219293704) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102265051635850) (lf 1116982327987077144) (lf 9003074065242245660740) (lf 102265051635850)) (node (lf 8389107765) (lf 756690501989810204) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195859) (lf 141296371548168) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732084845) (lf 6124994650483552600078) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 22542605918217) (lf 927836092177694764) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734143692805) (lf 783720896249823262) (lf 46734143692805) (lf 46734143692805)) (node (lf 729121) (lf 909811795781828634) (lf 729121) (lf 729121)) (node (lf 3490065) (lf 7748326147769501958166) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900803498022609028) (lf 3293515) (lf 1125984577425817626) (lf 900803498022609028)) (node (lf 16174686381) (lf 1117005968225271886) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 7600977387255553949740) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855504637150434525356) (lf 1157559257807093828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 98966516727940) (lf 3375485) (lf 8707773021182350671910) (lf 98966516727940)) (node (lf 3825655833) (lf 8043555114444149587984) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 9371927876426256826426) (lf 14564368595) (lf 14564368595)) (node (lf 16711868599) (lf 675614715594063880) (lf 16711868599) (lf 16711868599))) (node (node (lf 52231030431771) (lf 1116982328255512604) (lf 134148204118086) (lf 52231030431771)) (node (lf 4228341791) (lf 8043537106642709839900) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 747675612126429198) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243663423) (lf 6567779558648170446862) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11342749833) (lf 981880387217866798) (lf 11342749833) (lf 11342749833)) (node (lf 8412670170696942895236) (lf 837768490630152222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 882795691481792545) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 7453232285785140805654) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1062931982679851030) (lf 1597573)) (node (lf 130304007577765) (lf 918834390481076278) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 981902372551442462) (lf 114912455598217) (lf 114912455598217)) (node (lf 581671) (lf 1157522971909570598) (lf 581671) (lf 581671))) (node (node (lf 17043571204103) (lf 3391835) (lf 7748434241857140441124) (lf 17043571204103)) (node (lf 33538661834789) (lf 1117024659922944112) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 7600896323561772761134) (lf 1712209) (lf 1712209)) (node (lf 13577380161132188794928) (lf 141304022384710) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12215058583) (lf 783715955024183312) (lf 945853783786176562) (lf 12215058583)) (node (lf 4228341811) (lf 702645106767003672) (lf 4228341811) (lf 4228341811)) (node (lf 14967038103) (lf 9371927887421373104206) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 747672312316477448) (lf 2056315) (lf 2056315))) (node (node (lf 10773132750418941878276) (lf 119859854393374) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 499745) (lf 7527109337371195686940) (lf 499745) (lf 499745)) (node (lf 1826911) (lf 882787998994300950) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 882783596988366862) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 6567779565245240213530) (lf 13221798021)) (node (lf 7449468943) (lf 981891933633462330) (lf 7449468943) (lf 7449468943)) (node (lf 129206375243915) (lf 6641611587432091074604) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906726091) (lf 1157562554328760358) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837190414786698) (lf 3342701) (lf 909817292064899108) (lf 927837190414786698)) (node (lf 16443154597) (lf 7895891089861657165840) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 9371873829932193398836) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 1157562557281550418) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 756694357796782104) (lf 1125997771565678642) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 7600842268271616311320) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 88521021857818) (lf 14564384921) (lf 14564384921)) (node (lf 140204578791643) (lf 1098953083654291464) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 2751782919) (lf 981877088682983464) (lf 2751782919) (lf 2751782919)) (node (lf 1515681) (lf 9298113862040845713436) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 747686059164614682) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 945833994456023054) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 801725400765317146) (lf 40133852274697)) (node (lf 3288703017) (lf 954875284275494988) (lf 3288703017) (lf 3288703017)) (node (lf 7315497029) (lf 9371765739143089799212) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639725) (lf 1157562555134066738) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 9224173768856100552742) (lf 7674638256168252850312)) (node (lf 12819292339) (lf 954842291477135376) (lf 12819292339) (lf 12819292339)) (node (lf 1089990970819895490) (lf 8855355991966666555450) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664330421) (lf 6567680476157833232392) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119859250946186) (lf 756694358065217564) (lf 945866977925742662) (lf 119859250946186)) (node (lf 12685107373) (lf 837755296490438684) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 1157554855733985288) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 7453160223793056235534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318121824421) (lf 1080958479508570156) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463588810756) (lf 918828887084204062) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827033) (lf 1062938033081122842) (lf 1827033) (lf 1827033)) (node (lf 3375385) (lf 9224065673668950442006) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10403045515) (lf 3490125) (lf 9224317877447106904090) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 981901277938794580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534031) (lf 9298077842039919706156) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523751535) (lf 111061479538758) (lf 8523751535) (lf 8523751535))) (node (node (lf 116560313417860) (lf 3473789) (lf 8707809049979369701414) (lf 116560313417860)) (node (lf 8120639541) (lf 7600842263873569800208) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 9298276008120105762874) (lf 14564368581) (lf 14564368581)) (node (lf 139654621708502) (lf 7231817306008113594376) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 86441664369572614550798350) (lf 94568939094046) (lf 9224317903835385970762) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 7600833263271384809500) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 882794047180668942) (lf 138003407790235) (lf 138003407790235)) (node (lf 14093889002892771967038) (lf 8707601871202370748430) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 3959808045) (lf 1135002774548742190) (lf 3959808045) (lf 3959808045)) (node (lf 43435608825863) (lf 981884780365135902) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990851) (lf 909817289648668705) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 9002758787979561713686) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 7748542320551616135190) (lf 1089541)) (node (lf 129754184655012) (lf 1080963977066709046) (lf 129754184655012) (lf 129754184655012)) (node (lf 14564270217) (lf 1144034160575987742) (lf 14564270217) (lf 14564270217)) (node (lf 15369576617) (lf 141298384814118) (lf 15369576617) (lf 15369576617))) (node (node (lf 43432789811215) (lf 3342687) (lf 882795691616272420) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 1135043456478969976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465169) (lf 9371783754641110941742) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597390000) (lf 111058056986657) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14362787991) (lf 900809545336029200) (lf 1125997771565350962) (lf 14362787991)) (node (lf 8254873651) (lf 7895909108658213191704) (lf 8254873651) (lf 8254873651)) (node (lf 5973401673) (lf 9372081009808703979598) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 801715505160667144) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1315079681447600132) (lf 138549404860446) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1056817) (lf 8043618171436002656284) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 945844442500841494) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 9224254820455253835790) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 8707601877799440515098) (lf 4764803079)) (node (lf 105015105872015) (lf 1144016570873266234) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634058124478226456770) (lf 8855220876281263800364) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930637) (lf 97867339972658) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973577) (lf 3375473) (lf 1062939679395774500) (lf 1140973577)) (node (lf 31339772796951) (lf 6862891436130552741904) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 9297996782744185028662) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 1157562559026380908) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270046982769180699) (lf 819744752580083736) (lf 107759522070596) (lf 1270046982769180699)) (node (lf 1126004372998078618) (lf 7896044216647034552344) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885001) (lf 738678858701897736) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 9224317867551502254088) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10846928735012546469894) (lf 1144006675268616232) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 2105505) (lf 9298140883638609985564) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 882794047985975322) (lf 778329) (lf 778329)) (node (lf 3326221) (lf 1098956382189502478) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 882790194058133530) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 1117004868713644108) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 7822257251347178405932) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 909834887673495620) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295474329) (lf 3506553) (lf 882796793812254758) (lf 14295474329)) (node (lf 105015642742935) (lf 1134986279256309776) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995625029) (lf 9298086856935755857978) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150688575524852891828) (lf 7748272096877392019464) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478164998020239958042) (lf 837759151358033948) (lf 1126010965704917062) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 954848888546902044) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961290) (lf 1125988426656464904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180221) (lf 6125012664882062114830) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121824393) (lf 819750800632234030) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 1080958476085461022) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 1098966830100152346) (lf 1777873) (lf 1777873)) (node (lf 3490073) (lf 7453223278585886048278) (lf 3490073) (lf 3490073)))) (node (node (node (lf 3020136465) (lf 3227987) (lf 1098962979259269146) (lf 3020136465)) (node (lf 168228903354419) (lf 1144030864524427348) (lf 168228903354419) (lf 168228903354419)) (node (lf 100949364644900102929465414) (lf 9371873825534146887724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 129753177489478) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 3383707) (lf 9003074048749571244070) (lf 47830836387863)) (node (lf 12416639157) (lf 7527109330774125920272) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9372062992111659581512) (lf 1761367) (lf 1761367)) (node (lf 139654218825910) (lf 9224065665972369047560) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 270365) (lf 100066497314846) (lf 1126010965705211978) (lf 270365)) (node (lf 12819325103) (lf 9371720694350722990108) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 1062938032275816462) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153061709118423230) (lf 747675608167006222) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 19998916652) (lf 900818892459933748) (lf 19998916652) (lf 19998916652)) (node (lf 47834057990151) (lf 954865381221548062) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 945846092506480676) (lf 1941733) (lf 1941733)) (node (lf 3522847) (lf 7453286328980669349910) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 303109) (lf 3162419) (lf 8707809041183276679190) (lf 303109)) (node (lf 1433647) (lf 1144021519950659638) (lf 1433647) (lf 1433647)) (node (lf 181424653697099) (lf 1144052852273938462) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711753897) (lf 1062940782329954342) (lf 16711753897) (lf 16711753897))) (node (node (lf 9961448981879765196806) (lf 3473761) (lf 909817289648947236) (lf 9961448981879765196806)) (node (lf 103915996995749) (lf 1144052856904466556) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 9371927869829187059758) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 1157559258209747018) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028833030774792) (lf 963859940119330832) (lf 9224281861844227407922) (lf 10330573028833030774792)) (node (lf 103916399648923) (lf 837753097467183128) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901717) (lf 9298239996915272777818) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 7453367386077380771848) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6641602578041397330052) (lf 810740302842593320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564849) (lf 9371783744745506291740) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 141297311399958) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 78072708120590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 7231871359099246788634) (lf 2617434119)) (node (lf 104465417232526) (lf 954873083104755784) (lf 104465417232526) (lf 104465417232526)) (node (lf 8634058124478159274122) (lf 7527082324569524437036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868428) (lf 1157540564901183538) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 5435957257) (lf 3482023) (lf 1125990074984284196) (lf 5435957257)) (node (lf 11437260579666835947542) (lf 9371648630159615164432) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 185823237144659) (lf 9371900852629469298742) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576213) (lf 137449758998638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102814874558603) (lf 918823944382414872) (lf 9224281871739832057924) (lf 102814874558603)) (node (lf 4094124061) (lf 9298140881439586730008) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278171) (lf 882794046778015752) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034554964132026) (lf 1125974681821495304) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100066833784994) (lf 819749701120606252) (lf 100066833784994) (lf 100066833784994)) (node (lf 1728707) (lf 9372080982320913285148) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 84671052955674) (lf 761937) (lf 761937)) (node (lf 3293455) (lf 6567734527049943171094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187435657) (lf 3539273) (lf 945840589646643226) (lf 110511187435657)) (node (lf 11879702673) (lf 963883580894396494) (lf 11879702673) (lf 11879702673)) (node (lf 129756332400842) (lf 9297996777246626889772) (lf 129756332400842) (lf 129756332400842)) (node (lf 139104127590573) (lf 1157554859760517188) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147990661) (lf 3244411) (lf 91266847653926) (lf 12147990661)) (node (lf 7010591510958326464662) (lf 6862963493724590800912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 9371900854828492554298) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712098007) (lf 5682272789415183171592) (lf 16712098007) (lf 16712098007))) (node (node (lf 34636696870935) (lf 927831143905607708) (lf 1126015363751493702) (lf 34636696870935)) (node (lf 16980091037) (lf 1116978477548159004) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 738668406630522894) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606910140) (lf 7748326143371455447054) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 97318121808009) (lf 927837191689322542) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377182341) (lf 918829986595848222) (lf 125908377182341) (lf 125908377182341)) (node (lf 1712289) (lf 747687708901818404) (lf 1712289) (lf 1712289)) (node (lf 3293467) (lf 9224110709665224228886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 5167620101) (lf 3391829) (lf 7453232293481722200100) (lf 5167620101)) (node (lf 133602945179827) (lf 1135024764781297750) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 9371900847131911159852) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 17247879238) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371463) (lf 3506559) (lf 9224471006431507546150) (lf 47830836371463)) (node (lf 12416622745) (lf 7600977371862391160848) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897094) (lf 9371900864724097204300) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13872528070710125068344) (lf 738665110377365512) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1319065) (lf 109964249595934) (lf 1126015363751723090) (lf 1319065)) (node (lf 17114325167) (lf 8043564128240474112028) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 141296774529038) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 747675610851360782) (lf 1056889) (lf 1056889))) (node (node (lf 401453) (lf 963869287243235380) (lf 401453) (lf 401453)) (node (lf 1646665) (lf 1116994970222805022) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 90167335747617) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 882787995034877974) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 17314136068) (lf 3457321) (lf 9224254824853300346902) (lf 17314136068)) (node (lf 499757) (lf 1144013272338382900) (lf 499757) (lf 499757)) (node (lf 12101460473106039095304) (lf 981896874993221662) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15369543845) (lf 1125990077601628196) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006484530069508) (lf 3359063) (lf 7231925407792333471780) (lf 1207006484530069508)) (node (lf 1089973376620322978) (lf 1135026963804553306) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999913480378728590) (lf 9298239971626505338924) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13577380161132323242032) (lf 137447141326881) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84023517546408279848181766) (lf 107212047630352) (lf 882803390882021426) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 9372026932528314974224) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 9372062994310682837068) (lf 14967038163) (lf 14967038163)) (node (lf 2040025) (lf 747672309632122888) (lf 2040025) (lf 2040025))) (node (node (lf 1351717) (lf 116561319460894) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 8043600157037493141532) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 738672804677034006) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 8707664921597154050062) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 1098960780236013590) (lf 13221568645)) (node (lf 3154436111) (lf 954865386523361338) (lf 3154436111) (lf 3154436111)) (node (lf 113813212455051) (lf 9372026945722454507560) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549610152) (lf 1098969579348983846) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 113811198713999) (lf 3178861) (lf 1125990074983956516) (lf 113811198713999)) (node (lf 12416622757) (lf 6862873421732043227152) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 9297996781644673400884) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 141301337931858) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563877001) (lf 1144003925214478352) (lf 9003074055346641010738) (lf 14563877001)) (node (lf 138001528610971) (lf 6862963498122637312024) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 9372081028500401651824) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 945830694041993224) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1368103) (lf 927833893154439208) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 9298077833243826683932) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 738675003700289562) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 909805197436993550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 9002758790178584969242) (lf 40133315338247)) (node (lf 3288719401) (lf 1144024267454660680) (lf 3288719401) (lf 3288719401)) (node (lf 5436448837) (lf 8855247897879028072492) (lf 5436448837) (lf 5436448837)) (node (lf 132507057873101) (lf 141299190448178) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 792721505079378056) (lf 3309941) (lf 7748434242956652068902) (lf 792721505079378056)) (node (lf 12416639143) (lf 837748699420672016) (lf 12416639143) (lf 12416639143)) (node (lf 133605361377491) (lf 9372080996614564446262) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 5682236760618164142088) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119857237680266) (lf 1144003925751349272) (lf 9224434994127162933316) (lf 119857237680266)) (node (lf 8389107757) (lf 774704900767727644) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 909815644542287880) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084797) (lf 6567716508253387145230) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 89462576903014139050622984) (lf 954857689941966892) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 46734412128261) (lf 810742494416699422) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056849) (lf 945844442769276954) (lf 1056849) (lf 1056849)) (node (lf 3522833) (lf 8707556839604143472662) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812294115631236) (lf 3342667) (lf 909811794506760218) (lf 900812294115631236)) (node (lf 11879653521) (lf 1135020366734786638) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534087) (lf 8043699245025388494892) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007368015970476) (lf 1126007669787672644) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116558702772356) (lf 3391869) (lf 909818391576526886) (lf 116558702772356)) (node (lf 8120639543) (lf 9297933711458680799248) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 9150666026733141884986) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114751191) (lf 7453160220494521352200) (lf 17114751191) (lf 17114751191))) (node (node (lf 86440483642843358226989070) (lf 1134996726765027356) (lf 137447141654598) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 6641602571436743295004) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 801729253887852558) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002893577404478) (lf 738668408912248846) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 11879653513) (lf 981891932828155950) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172895966150788) (lf 927840484519739422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 882795697723179044) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 7748380190965030502422) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 82470754631702) (lf 1335435)) (node (lf 130304812884133) (lf 927841589735833654) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270277) (lf 1080983764853276702) (lf 14564270277) (lf 14564270277)) (node (lf 196819963920422) (lf 882796790993436705) (lf 196819963920422) (lf 196819963920422))) (node (node (lf 25839664226311) (lf 3440987) (lf 8707664933691781955620) (lf 25839664226311)) (node (lf 64325524299827) (lf 1135039058432458864) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465229) (lf 8043618181331607306286) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 945866983227408458) (lf 16175177937) (lf 16175177937))) (node (node (lf 14362542231) (lf 810737552788455440) (lf 1062947375842639922) (lf 14362542231)) (node (lf 4228341787) (lf 6346382606463792283672) (lf 4228341787) (lf 4228341787)) (node (lf 999917878962176150) (lf 9298239990318203011150) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827377979483) (lf 9002758780282980319240) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447624741) (lf 131952334995486) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 7600896313666168111132) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 88520752939030) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 7453367389375915655182) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 738675005982015514) (lf 1006706695)) (node (lf 61026049777679) (lf 1080966176089964602) (lf 61026049777679) (lf 61026049777679)) (node (lf 129207314800843) (lf 6862972516317008347180) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 882803394304573490) (lf 16846250187) (lf 16846250187))) (node (node (lf 113261375783055) (lf 3285391) (lf 9224281854147646013476) (lf 113261375783055)) (node (lf 9002857885867424759972) (lf 702640708720492560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 9372026952319524274228) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 141303082762348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 774708756306296856) (lf 909834881834991684) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 9371765728147973521432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 141303619682337) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791611) (lf 1125974681821167624) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 3691372583) (lf 1080956280485314600) (lf 3691372583) (lf 3691372583)) (node (lf 2105529) (lf 8043744272225569259548) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 801729254693158938) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 9224317870850037137422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 7453286331179692605466) (lf 40134926016521)) (node (lf 3288702993) (lf 963882481382768716) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 7379535393577343860780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 107762944622660) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936845490254913672) (lf 3424633) (lf 882796791127900198) (lf 936845490254913672)) (node (lf 100617327796375) (lf 963849490866094096) (lf 100617327796375) (lf 100617327796375)) (node (lf 1089990970954113218) (lf 9298077849736501100602) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513108) (lf 7231763262812585050120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 774708756574732316) (lf 1062960569982206022) (lf 1286173)) (node (lf 12685107357) (lf 900805692213149724) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 88519813742600) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 675618016813301774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335525) (lf 1135001675037114412) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463857246212) (lf 927836086473162782) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827025) (lf 1157554856941944858) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 6125057705276382412822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624270987) (lf 3359055) (lf 1062934181837635610) (lf 13624270987)) (node (lf 1466419) (lf 1080980469741125716) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 9371864818334892130348) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211023) (lf 111059332055110) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 3506557) (lf 945847188595556390) (lf 1237015)) (node (lf 3825541145) (lf 6862999522521609830416) (lf 3825541145) (lf 3825541145)) (node (lf 16443449557) (lf 9372062984415078187066) (lf 16443449557) (lf 16443449557)) (node (lf 139654621708470) (lf 693629114103578632) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 86441664369572614550765582) (lf 107213926793246) (lf 1062960570116702282) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 7895981168451274506268) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868874) (lf 88520216068110) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114816735) (lf 738668411596603406) (lf 17114816735) (lf 17114816735))) (node (node (lf 163831125229612) (lf 1144009973803499566) (lf 163831125229612) (lf 163831125229612)) (node (lf 5839069255) (lf 900822184887795742) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 909817295487451172) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 9224119716864478986262) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 73733) (lf 3326251) (lf 909809595483504662) (lf 73733)) (node (lf 129754989985965) (lf 1116992774085738550) (lf 129754989985965) (lf 129754989985965)) (node (lf 972891882211803272) (lf 1135039055815114782) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712081609) (lf 909818394999078950) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863553039) (lf 3375457) (lf 7748515306650433257508) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 1144050655733727352) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 9371864819434403758126) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 111061479833674) (lf 2007283) (lf 2007283))) (node (node (lf 1253401) (lf 918823943845543952) (lf 7748542335944778924082) (lf 1253401)) (node (lf 67623924949019) (lf 8043483061248158040088) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 9372026969911710318676) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104186) (lf 801715507845021704) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 99517413531813) (lf 139648916504606) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 8855274910680699322396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 1062931982679547926) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 909805195021041678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 738675008666370074) (lf 1543626759)) (node (lf 855780697969049742) (lf 918844286085726280) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043708269824413548682) (lf 9371729710346070769708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930605) (lf 97865192489010) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3288473615) (lf 3408241) (lf 9003074047650059616292) (lf 3288473615)) (node (lf 34638307680295) (lf 7600761199080276983824) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855378520966094717072) (lf 9371783759039157452854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768820) (lf 134148204118049) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1270064574955225115) (lf 837759151089598488) (lf 1098986069003124804) (lf 1270064574955225115)) (node (lf 1548349) (lf 8043618169236979400728) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 747686057956655112) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 1062924286232985608) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 100617059377319) (lf 783720904101576748) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 9371927859933582409756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 1157532866709061658) (lf 778321) (lf 778321)) (node (lf 3211535) (lf 1125977980356378638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 84122371432581) (lf 3424585) (lf 882790196742488090) (lf 84122371432581)) (node (lf 7583703057) (lf 1135019267223158860) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323589) (lf 8043618180232095678508) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 945863684692525124) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147957893) (lf 3539321) (lf 909818389160575014) (lf 12147957893)) (node (lf 12819292327) (lf 1143993478645268496) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 9371873833230728282170) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 639585921259388936) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12684861595) (lf 878304192388087836) (lf 1062964968028782662) (lf 12684861595)) (node (lf 16980091061) (lf 963856087935860764) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 725164211931660302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 6567734522651896659982) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11879653543) (lf 837765199141748782) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 1135001672419213342) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 1157559254988521498) (lf 2105561) (lf 2105561)) (node (lf 3522841) (lf 7748371183765775745046) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5167620113) (lf 3277139) (lf 1125984577426145306) (lf 5167620113)) (node (lf 168229171789875) (lf 981902377450422358) (lf 168229171789875) (lf 168229171789875)) (node (lf 100948774286038799349235726) (lf 8855392013067104190508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 141303082745926) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830433718279) (lf 3408255) (lf 9224434977634488516646) (lf 47830433718279)) (node (lf 12416639145) (lf 8043618164838932889616) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587159) (lf 8855365009061525962828) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 6125057697579801018376) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 102265520603166) (lf 1062964968163213394) (lf 270361)) (node (lf 17114325179) (lf 6862972507520915324956) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 78072707817486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105473) (lf 7453232281387094294542) (lf 2105473) (lf 2105473))) (node (node (lf 19998916654) (lf 918833290969448500) (lf 19998916654) (lf 19998916654)) (node (lf 5302181895) (lf 963872580610506782) (lf 5302181895) (lf 5302181895)) (node (lf 2007269) (lf 1157540563961659428) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 8707664925995200561174) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 565253) (lf 3227955) (lf 9224317875248083648534) (lf 565253)) (node (lf 3288719399) (lf 900822190994817082) (lf 3288719399) (lf 3288719399)) (node (lf 181425459003467) (lf 6641602578033813061672) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549839560) (lf 1157554857747251238) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 9961593105863934074886) (lf 3490145) (lf 945846087204782116) (lf 9961593105863934074886)) (node (lf 12685058227) (lf 5756068777307456864272) (lf 12685058227) (lf 12685058227)) (node (lf 5436416017) (lf 9298239972726016966702) (lf 5436416017) (lf 5436416017)) (node (lf 2056435) (lf 1126010968322555978) (lf 2056435) (lf 2056435))) (node (node (lf 10268893321) (lf 981874338628845584) (lf 8707809056576439468082) (lf 10268893321)) (node (lf 138001394393267) (lf 900803493189894168) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 9372026973210245202010) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 7748515291257270468616) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8412526040113757855906) (lf 819747502097350696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564833) (lf 8043681221830785957916) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 1098960780235382806) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1098956382189174798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 747682205236772890) (lf 4764917767)) (node (lf 855780697969049742) (lf 963880282359513160) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 7600869300864496861228) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 1062947379399721010) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 9224471005331995918372) (lf 82209907429036952849072136)) (node (lf 11437260579666835849238) (lf 756683904920043536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 185823505580115) (lf 9298140897932261146678) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576181) (lf 141304022384750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120407060603019) (lf 927831143637172248) (lf 945863681269973060) (lf 120407060603019)) (node (lf 8389107771) (lf 9372026936926361485336) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 74771488579592) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 9224470989938833129480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100067236438178) (lf 837764099630121004) (lf 100067236438178) (lf 100067236438178)) (node (lf 1613893) (lf 774711497837576222) (lf 1613893) (lf 1613893)) (node (lf 761889) (lf 141297579507738) (lf 761889) (lf 761889)) (node (lf 3375377) (lf 7231817313704694988822) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 1062934181703106586) (lf 110512261177481)) (node (lf 16174686383) (lf 981897979403911246) (lf 16174686383) (lf 16174686383)) (node (lf 129756131049668) (lf 9371783753541599313964) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104127393965) (lf 107762944950340) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295474309) (lf 3277179) (lf 1098969576328708134) (lf 14295474309)) (node (lf 1515577) (lf 7527046280379342618640) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 8855419042361449857082) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712097975) (lf 6124994647185017716744) (lf 16712097975) (lf 16712097975))) (node (node (lf 52228882915351) (lf 963859940924637212) (lf 129749754937414) (lf 52228882915351)) (node (lf 1564735) (lf 1134992876326076444) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 738678859104550926) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609204256956) (lf 693632415322816526) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 11879653541) (lf 927848737299611694) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172896167502018) (lf 954858784151683102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153043564894748832) (lf 1157516374705487908) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3375389) (lf 6567788570245471715350) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5167751173) (lf 3424597) (lf 7748380198661611896868) (lf 5167751173)) (node (lf 133603213615283) (lf 1144031964036055126) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439694991) (lf 9298122878036193493036) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826438094895) (lf 134148203790369) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 3539327) (lf 882803388197666866) (lf 47832447049751)) (node (lf 16711622837) (lf 7896125277042280857616) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656897046) (lf 8855419052257054507084) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1693423836756377656) (lf 738665113061720072) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1319057) (lf 112161125400606) (lf 9224471030620763357266) (lf 1319057)) (node (lf 1144019321196298414) (lf 6862999529118679597084) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869853) (lf 1098966829294845966) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 9002758783581515202574) (lf 1056881) (lf 1056881))) (node (node (lf 7315267629) (lf 981883685752750132) (lf 7315267629) (lf 7315267629)) (node (lf 48933166964805) (lf 1135009369000722462) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 90168611422244) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 7453367393773962166294) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1138821) (lf 3506473) (lf 909809593067552790) (lf 1138821)) (node (lf 892973) (lf 837769597188259894) (lf 892973) (lf 892973)) (node (lf 12101460473106039078920) (lf 1080976068271767582) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 909383) (lf 1157562554194542628) (lf 909383) (lf 909383))) (node (node (lf 1207006484530167812) (lf 3424599) (lf 801730898323456036) (lf 1207006484530167812)) (node (lf 1482805) (lf 1144034163059310682) (lf 1482805) (lf 1482805)) (node (lf 122059751022734) (lf 9372026947921477763116) (lf 122059751022734) (lf 122059751022734)) (node (lf 111225898279995991998988336) (lf 137449758998598) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256777044239291965446) (lf 756694357259911184) (lf 9224254840246463135794) (lf 10256777044239291965446)) (node (lf 4094124059) (lf 9372062961325334003728) (lf 4094124059) (lf 4094124059)) (node (lf 122609976631447) (lf 9372081008709192351820) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039993) (lf 7748380183268449107976) (lf 2039993) (lf 2039993))) (node (node (lf 29140078370853) (lf 117658683621406) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 9371765730346996776988) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 747680010172940310) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 801718806379905038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3424565) (lf 1125982378402889750) (lf 1351813)) (node (lf 7449468967) (lf 963872585778118714) (lf 7449468967) (lf 7449468967)) (node (lf 129207314784459) (lf 9372062974519473537064) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664285675688) (lf 1157559255793827878) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 95667176464522) (lf 3244397) (lf 7748542328248197529636) (lf 95667176464522)) (node (lf 12685058213) (lf 7526956208386795044880) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 9371783757939645825076) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 1157559258746617938) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822190145161576584) (lf 89620398456856) (lf 9224434984231558283314) (lf 7969822190145161576584)) (node (lf 138001260109979) (lf 7527046284777389129752) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384969) (lf 9372081032898448162936) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163867) (lf 1062924286098456584) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 30239724216359) (lf 954855490918711336) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9371864809538799108124) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 738678859909857306) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 9224281842053018107918) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 9224119719063502241818) (lf 13745036271621)) (node (lf 3288719377) (lf 927853684363739212) (lf 3288719377) (lf 3288719377)) (node (lf 59929625468997) (lf 9150395803058917769260) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1157559256599134258) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936836693155233928) (lf 3342709) (lf 8707664934791293583398) (lf 936836693155233928)) (node (lf 12416639127) (lf 900799095143383056) (lf 12416639127) (lf 12416639127)) (node (lf 981902380739748034) (lf 8043681238323460374586) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664461525) (lf 6051171642093026263048) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119859250954395) (lf 89620666892316) (lf 1098986069003452484) (lf 119859250954395)) (node (lf 8389107741) (lf 783712100156686364) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 945844441561317384) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727329366077) (lf 7231799294908138962958) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10920724719606218145800) (lf 963864889196724268) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953868503918762827780) (lf 837764092583575582) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 663585) (lf 1157540563290570778) (lf 663585) (lf 663585)) (node (lf 3227927) (lf 693636813369327638) (lf 3227927) (lf 3227927)))) (node (node (node (lf 900812294652502148) (lf 3391821) (lf 9224281848650087874586) (lf 900812294652502148)) (node (lf 16174686377) (lf 1144027565989544014) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 8855355984270085161004) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 1157562556342026308) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313417880) (lf 3416479) (lf 9002920926362240368678) (lf 116560313417880)) (node (lf 3825639465) (lf 9371720687753653223440) (lf 3825639465) (lf 3825639465)) (node (lf 14295916741) (lf 9298239979323086733370) (lf 14295916741) (lf 14295916741)) (node (lf 16309215415) (lf 675614718278418440) (lf 16309215415) (lf 16309215415))) (node (node (lf 86441664234464075638292494) (lf 1144003926019784732) (lf 1126034055449444422) (lf 86441664234464075638292494)) (node (lf 4228309039) (lf 6862963500321660567580) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 801718807654973454) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889002893577273406) (lf 7453223274187839537166) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12416524425) (lf 1080959579020197934) (lf 12416524425) (lf 12416524425)) (node (lf 47834058006599) (lf 981883680853491742) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 90170758578212) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8707610882799672016918) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 1098960780235685910) (lf 1597579)) (node (lf 103365905588388) (lf 954863187500105782) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490495625) (lf 1117012562409111582) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 91270270205990) (lf 16711983305) (lf 16711983305))) (node (node (lf 43431850270727) (lf 3490139) (lf 801730901007810596) (lf 43431850270727)) (node (lf 64324987412517) (lf 1144046257687216240) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 8855274920576303972398) (lf 5436465225) (lf 5436465225)) (node (lf 132507057660081) (lf 1157540566511796298) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117659959230615) (lf 819744752043212816) (lf 97863917420594) (lf 117659959230615)) (node (lf 8254906427) (lf 6862891440528599253016) (lf 8254906427) (lf 8254906427)) (node (lf 1777753) (lf 9372026966613175435342) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 9224119709167897591816) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315075283132653572) (lf 131954482479134) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 466977) (lf 7822257242551085383708) (lf 466977) (lf 466977)) (node (lf 6376087631) (lf 82472029700118) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 8707745986390446866446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 7453223280784909303834) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 1116994973108994106) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410416439435) (lf 7527055302971760164908) (lf 120410416439435) (lf 120410416439435)) (node (lf 137454793089226) (lf 1157532868319674418) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 113261375774858) (lf 3309935) (lf 945846089083928612) (lf 113261375774858)) (node (lf 1499191) (lf 6346382602065745772560) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 9372062981116543303732) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 1157559260491448428) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 783715955561054232) (lf 945863679390826564) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 7527109335172172431384) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 137449759055994) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 8707773004689676255240) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3154436103) (lf 1116985077504344104) (lf 3154436103) (lf 3154436103)) (node (lf 1450145) (lf 8855419025868775440412) (lf 1450145) (lf 1450145)) (node (lf 1144036915530088654) (lf 1157522971104264218) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260685) (lf 1062927584767868942) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 8707664928194223816730) (lf 40134926082057)) (node (lf 7583703085) (lf 981896879892283468) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 7527109346167288709164) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 141300398080068) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537345157) (lf 3449251) (lf 7453367402570055188518) (lf 10537345157)) (node (lf 12282388647) (lf 981863889644011536) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 8043708259921224646714) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 639585918575034376) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 4093878299) (lf 783715955829489692) (lf 111058056986694) (lf 4093878299)) (node (lf 16980091067) (lf 918820090991067164) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 141296371875848) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 9224047654872394416142) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 92919941079177) (lf 1144008874291871788) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 954857684640038942) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 88521021702170) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 6567779563046216957974) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624369291) (lf 3457359) (lf 9003074042152501477402) (lf 13624369291)) (node (lf 32439284441139) (lf 1117009266760155220) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330887) (lf 8855364991469339918380) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584210991) (lf 141300800766022) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044108140551) (lf 3539325) (lf 9224317884044176670758) (lf 17044108140551)) (node (lf 8120639529) (lf 7896026197850478526480) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 9371873840927309676616) (lf 16443416773) (lf 16443416773)) (node (lf 136355683942582) (lf 7748326140072920563720) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 1318945) (lf 95668450738206) (lf 9003074068540780544074) (lf 1318945)) (node (lf 8523341855) (lf 8043555121041219354652) (lf 8523341855) (lf 8523341855)) (node (lf 999919527894007962) (lf 909815644944941070) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114816703) (lf 6567788565847425204238) (lf 17114816703) (lf 17114816703))) (node (node (lf 163831125229612) (lf 819754099167117364) (lf 163831125229612) (lf 163831125229612)) (node (lf 4899528711) (lf 918836583665713182) (lf 4899528711) (lf 4899528711)) (node (lf 1597603) (lf 1157536165915082788) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 7231925400095752077334) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483101701) (lf 3359023) (lf 9002920917566147346454) (lf 2483101701)) (node (lf 129754989961380) (lf 1135007172595253302) (lf 129754989961380) (lf 129754989961380)) (node (lf 1663051) (lf 1144046255204073502) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 945847192018108454) (lf 16712081577) (lf 16712081577))) (node (node (lf 43432789794823) (lf 3408225) (lf 8707745998485074772004) (lf 43432789794823)) (node (lf 101716973740197) (lf 1144050657881211000) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 9298086850338686091310) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 141300801060938) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774806) (lf 927831143100301328) (lf 8707773027779420438578) (lf 10330573028833030774806)) (node (lf 8254873627) (lf 774702701744472088) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 13946306041455445753914) (lf 9002812823478508863496) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 99517145063557) (lf 783718705078321192) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564861) (lf 9150422815860589019164) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1062938032812687382) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 945833992576876558) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9224110711864247484442) (lf 2617368583)) (node (lf 104465417232550) (lf 918844288233209928) (lf 104465417232550) (lf 104465417232550)) (node (lf 8634004080183119200394) (lf 6862999537914772619308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 141299190120498) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957263) (lf 3441009) (lf 9224434976534976888868) (lf 5435957263)) (node (lf 30239992635415) (lf 7895909104260166680592) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 9371846809433940754486) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 134149076582510) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064576834273307) (lf 878304192119652376) (lf 1126007667170000964) (lf 1270064576834273307)) (node (lf 4094124085) (lf 9297996766251510611992) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1157516372826439688) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 9003074032256896827400) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 819750800968704162) (lf 810742501865848876) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1614019) (lf 9372026939125384740892) (lf 1614019) (lf 1614019)) (node (lf 778273) (lf 84667093229594) (lf 778273) (lf 778273)) (node (lf 3244303) (lf 9224470993237368012814) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 9224254827052323602458) (lf 92918464454789)) (node (lf 11879702701) (lf 1144026466477916236) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697860) (lf 8855274919476792344620) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057627309) (lf 1157540566109143108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441541) (lf 3187075) (lf 945847186716409894) (lf 14295441541)) (node (lf 12819292311) (lf 6420241635954756255760) (lf 12819292311) (lf 12819292311)) (node (lf 64327403610181) (lf 8043735281518988918842) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040562678857908) (lf 9002650693891923230728) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103364831715482) (lf 900809546141335580) (lf 115456103563334) (lf 103364831715482)) (node (lf 12684992669) (lf 981870486713778204) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 693632416597884942) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975724) (lf 693632412638461966) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416524455) (lf 900815593925050414) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289221) (lf 1144008871808172062) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 1125988427864424474) (lf 1777825) (lf 1777825)) (node (lf 3244315) (lf 8707601875600417259542) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5167751185) (lf 3293523) (lf 7231871364596804927524) (lf 5167751185)) (node (lf 168229171806259) (lf 1080981569252753494) (lf 168229171806259) (lf 168229171806259)) (node (lf 100949364644900102929465358) (lf 9150539918246993887276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 7382548513) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447000599) (lf 3441023) (lf 1098969576329035814) (lf 47832447000599)) (node (lf 12416639129) (lf 9297996761853464100880) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 9298086866831360507980) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693423836756607064) (lf 6567779555349635563528) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 270353) (lf 107214866432030) (lf 9224435001823744327762) (lf 270353)) (node (lf 12819292335) (lf 7527055294175667142684) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 88520216395790) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 7748380186566983991310) (lf 1056895) (lf 1056895))) (node (node (lf 1417261) (lf 927840490224205876) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 981886979388424222) (lf 5839052807) (lf 5839052807)) (node (lf 1876165) (lf 1062939682818326564) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 801723204426416150) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 4630814725) (lf 3277107) (lf 1062931982814380054) (lf 4630814725)) (node (lf 3288719375) (lf 918836589504331834) (lf 3288719375) (lf 3288719375)) (node (lf 181425459019851) (lf 9371765736944066543656) (lf 181425459019851) (lf 181425459019851)) (node (lf 136355549839528) (lf 91266847391777) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 1062939679261245476) (lf 9961593105864873598982)) (node (lf 12148170917) (lf 684626310210977808) (lf 12148170917) (lf 12148170917)) (node (lf 7583965201) (lf 9372080992216517935150) (lf 7583965201) (lf 7583965201)) (node (lf 1990867) (lf 1062964971585765458) (lf 1990867) (lf 1990867))) (node (node (lf 14563877015) (lf 1080953530431176720) (lf 945853785665323058) (lf 14563877015)) (node (lf 138001394393243) (lf 927825091356770328) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 9372063002007264231514) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 882780301137838088) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8412490009117514285188) (lf 837761900606865448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2105535) (lf 7600977378459460927516) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 1098966829831716886) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 1125977980356050958) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 7453232287984164061210) (lf 4765048839)) (node (lf 104465350049934) (lf 1080973872671359048) (lf 104465350049934) (lf 104465350049934)) (node (lf 59928551710789) (lf 7822230229749414133804) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 1157554858552557618) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 97316511015049) (lf 3539313) (lf 7231925408891845099558) (lf 97316511015049)) (node (lf 101717107957927) (lf 774698303697960976) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505596499) (lf 9371927874227233570870) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028069) (lf 1126034058066739316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 120409073885339) (lf 954852741401444376) (lf 9224317900536851087428) (lf 120409073885339)) (node (lf 4094074925) (lf 9372062965723380514840) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 88519813414920) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372076526007534436538) (lf 5682272792713718054926) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1384489) (lf 900814494413422636) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 837761893560287262) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 909811792090505242) (lf 729169) (lf 729169)) (node (lf 3440913) (lf 693636810684973078) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 84669777887258) (lf 110512261243017)) (node (lf 11879686313) (lf 981897981551394894) (lf 11879686313) (lf 11879686313)) (node (lf 129756332400836) (lf 8043681230626878980140) (lf 129756332400836) (lf 129756332400836)) (node (lf 9298240007368016167116) (lf 141300398407748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295670941) (lf 3309947) (lf 1125991174495584294) (lf 14295670941)) (node (lf 3825655861) (lf 7600833256674315042832) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 9150566947541339553850) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 17114800343) (lf 6567716504954852261896) (lf 17114800343) (lf 17114800343))) (node (node (lf 34636696870927) (lf 981874339434151964) (lf 1099008059235991622) (lf 34636696870927)) (node (lf 4228341815) (lf 1144000075715035164) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 738668412871671822) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 9224065669270903930894) (lf 2089087) (lf 2089087))) (node (node (lf 101716168319113) (lf 954858789453594670) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 981880382318559262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 801730904430362660) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 7231871356900223533078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5167751197) (lf 3473749) (lf 8707610890496253411364) (lf 5167751197)) (node (lf 837769598330101922) (lf 1080983768276009050) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 122059751022794) (lf 8855419034664868462636) (lf 122059751022794) (lf 122059751022794)) (node (lf 13503584177088541343790) (lf 134151224066118) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 47832446984199) (lf 734170311808974864) (lf 7453367409167124955186) (lf 47832446984199)) (node (lf 12416524441) (lf 9371864802941729341456) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656798742) (lf 9298140910026889052236) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 13872528070710125068344) (lf 9002749773083725561864) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1351843) (lf 112163272884254) (lf 1126029657402884204) (lf 1351843)) (node (lf 516157) (lf 8043591149838238384156) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1098956383061966862) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 9224119712466432475150) (lf 2105599) (lf 2105599))) (node (node (lf 4094009381) (lf 1080962877555081268) (lf 4094009381) (lf 4094009381)) (node (lf 40136939708425) (lf 1144016568389681182) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 141298250924068) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 7748515298953851863062) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1335429) (lf 3522857) (lf 945838390623387670) (lf 1335429)) (node (lf 7315234853) (lf 900819991971561526) (lf 7315234853) (lf 7315234853)) (node (lf 14027399365) (lf 981901273039798302) (lf 14027399365) (lf 14027399365)) (node (lf 909351) (lf 801732003941990438) (lf 909351) (lf 909351))) (node (node (lf 1171471) (lf 3359067) (lf 7453286336677250744356) (lf 1171471)) (node (lf 31339638579237) (lf 1144034165206794330) (lf 31339638579237) (lf 31339638579237)) (node (lf 122059683872910) (lf 9372080991117006307372) (lf 122059683872910) (lf 122059683872910)) (node (lf 13577380161132323012656) (lf 137447611514950) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 118209782161559) (lf 774708755769425936) (lf 909824986230341682) (lf 118209782161559)) (node (lf 67624059232283) (lf 9372080975723843518480) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430134423) (lf 9298140911126400680014) (lf 14430134423) (lf 14430134423)) (node (lf 16712114393) (lf 8707610875103090622472) (lf 16712114393) (lf 16712114393))) (node (node (lf 29139809902597) (lf 119857706909726) (lf 29139809902597) (lf 29139809902597)) (node (lf 499761) (lf 7379535384781250838556) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 882787994900373526) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 9002812826777043746830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 3473717) (lf 6125057707475405668378) (lf 1613957)) (node (lf 7449600047) (lf 981886984287633466) (lf 7449600047) (lf 7449600047)) (node (lf 120410282221707) (lf 9372080988917983051816) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 1125991177113255974) (lf 16846266603) (lf 16846266603))) (node (node (lf 113259362508938) (lf 3309933) (lf 8707773020082839044132) (lf 113259362508938)) (node (lf 16443220149) (lf 7600743184681767469072) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 9371864822732938641460) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1126015366369067090) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 107212584501272) (lf 1098976173398802482) (lf 1269787)) (node (lf 855787295844221082) (lf 8043555118842196099096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885015) (lf 88520216551438) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 74774173237256) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3154452519) (lf 963862690173468712) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 8043735265026314502172) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 1157515274522755098) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 8707809036785230168078) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 7231925402294775332890) (lf 22541666230281)) (node (lf 7583703087) (lf 954875282128011340) (lf 7583703087) (lf 7583703087)) (node (lf 6241755205) (lf 9371756731943835041836) (lf 6241755205) (lf 6241755205)) (node (lf 139104127639757) (lf 1125997774183022642) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845490254913678) (lf 3252619) (lf 801732000519438374) (lf 936845490254913678)) (node (lf 105015642841255) (lf 918813493921300496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1089988771796639938) (lf 8043699252721969889338) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664461493) (lf 6124958618387998687240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981886983818403978) (lf 107212852936732) (lf 1126007667170328644) (lf 981886983818403978)) (node (lf 12685107381) (lf 810733698323562524) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 1062938031873163272) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 675618014128947214) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920724719606218129416) (lf 981879287706239020) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1459208065542299652) (lf 900814488306286622) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 106390194915959185433296928) (lf 1062934181702803482) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 9002704744784033169430) (lf 3277079) (lf 3277079)))) (node (node (node (lf 900812294652559497) (lf 3440973) (lf 945840591525789722) (lf 900812294652559497)) (node (lf 16174686353) (lf 963886879429279828) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9150503889449974857772) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007367613317292) (lf 111055641034785) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313385092) (lf 3441021) (lf 9224281855247157641254) (lf 116560313385092)) (node (lf 3825639449) (lf 7527055287578597376016) (lf 3825639449) (lf 3825639449)) (node (lf 16443416787) (lf 9372026955618059157562) (lf 16443416787) (lf 16443416787)) (node (lf 17114521783) (lf 9224047651573859532808) (lf 17114521783) (lf 17114521783))) (node (node (lf 86441664369572614550798358) (lf 92369915805726) (lf 945866979804856394) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 7527046286976412385308) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 882783596853862414) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 7748371179367729233934) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6789194545579406164104) (lf 1116988376039227438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302198343) (lf 837769590141796382) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 141298250596388) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 747680008897871894) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 106663500660868) (lf 3260715) (lf 1125982378402562070) (lf 106663500660868)) (node (lf 1062952877965025444) (lf 963870386754863158) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 1135026961187029022) (lf 14027399305) (lf 14027399305)) (node (lf 16711983273) (lf 91268122722342) (lf 16711983273) (lf 16711983273))) (node (node (lf 25840603766799) (lf 3318163) (lf 9224173767756588924964) (lf 25840603766799)) (node (lf 64325524299813) (lf 1144046259834699888) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 9297996778346138517550) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 1062960573539254346) (lf 16174948529) (lf 16174948529))) (node (node (lf 117659959230615) (lf 837759150552727568) (lf 1098976173398474802) (lf 117659959230615)) (node (lf 3959840795) (lf 7526974227183351070744) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 9372062995410194464846) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 7231925392399170682888) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681179164676) (lf 136350381572126) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 401441) (lf 7896044218846057807900) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 909809593067249686) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 882783599672721422) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 7748371185964799000602) (lf 2617319431)) (node (lf 97318524477583) (lf 1135009371618508858) (lf 97318524477583) (lf 97318524477583)) (node (lf 129207314768011) (lf 7600842279266732589100) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 97861232902177) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3342703) (lf 9224317882944665042980) (lf 1187857)) (node (lf 31339772796967) (lf 6420169578360718196752) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 8043618185729653817398) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1126029660020228204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 810737553325326360) (lf 1062957271447289924) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 7822257240352062128152) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564368537) (lf 725164211529007112) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 909801898902110216) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3691307015) (lf 1134999476013858856) (lf 3691307015) (lf 3691307015)) (node (lf 2105521) (lf 9150566931048665137180) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 882790193923629082) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 9003074035555431710734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 801725403449671706) (lf 79791760605864921497911300)) (node (lf 3288670225) (lf 1080976071694614604) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323595) (lf 7600896322462261133356) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 909834881834975265) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147990681) (lf 3473785) (lf 7748515307749944885286) (lf 12147990681)) (node (lf 12282388631) (lf 1080943082922557456) (lf 12282388631) (lf 12282388631)) (node (lf 48933972369477) (lf 8855364999165921312826) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618382004) (lf 7453124191697502322696) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 6241361947) (lf 810737553593761820) (lf 1098989367538040902) (lf 6241361947)) (node (lf 12685058221) (lf 927827290380025884) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1157559253780561928) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 6051225688587089690638) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11342766245) (lf 810743601377476654) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 981879282806915102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 141297579835418) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 738672806958759958) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1946296325) (lf 3162451) (lf 9224434971037418749978) (lf 1946296325)) (node (lf 1378133375436881971) (lf 1135023665269669972) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028197523471) (lf 9298086849239174463532) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 115459526115398) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 3359103) (lf 1062940778907402278) (lf 30238650343447)) (node (lf 8120639513) (lf 9371765723749927010320) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070630109380) (lf 9372026963314640552008) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139654621479094) (lf 693629116787933192) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 270367) (lf 98966985670686) (lf 1098989367538335818) (lf 270367)) (node (lf 12819325111) (lf 9297933718055750565916) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868826) (lf 945844441963970574) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114587327) (lf 7231871352502177021966) (lf 17114587327) (lf 17114587327))) (node (node (lf 19998818348) (lf 837768497676632116) (lf 19998818348) (lf 19998818348)) (node (lf 5839118407) (lf 927843783054671902) (lf 5839118407) (lf 5839118407)) (node (lf 1089999767986520226) (lf 945846087204503585) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3490079) (lf 801723201742061590) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630585349) (lf 3457327) (lf 9224281846451064619030) (lf 4630585349)) (node (lf 1062952877965025444) (lf 1144014371850010678) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 50033081294923) (lf 1144050653250650142) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174882985) (lf 1157540564095877158) (lf 16174882985) (lf 16174882985))) (node (node (lf 43433863667727) (lf 3440993) (lf 882795694300626980) (lf 43433863667727)) (node (lf 12416622771) (lf 1144052854756982908) (lf 12416622771) (lf 12416622771)) (node (lf 5436448785) (lf 9298140893534214635566) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 1098989370558283850) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 954852740864573456) (lf 909824988646293554) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 783709901133430808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 9372062999808240975958) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 882780298453483528) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125906229502117) (lf 878297596123529256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 88520753266710) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1062927584633339918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 6567788572444494970906) (lf 4764852231)) (node (lf 96768768655502) (lf 927851485340483656) (lf 96768768655502) (lf 96768768655502)) (node (lf 8634058123378647646346) (lf 7379508371979579588652) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792233005) (lf 909824992068845618) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473609) (lf 3457393) (lf 1098968476817408036) (lf 3288473609)) (node (lf 11437260579666835947558) (lf 8043483056850111528976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 50033618231379) (lf 9371864823832450269238) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 141303619682414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834289691) (lf 900809545872900120) (lf 909834884250943556) (lf 1270064576834289691)) (node (lf 4094124077) (lf 9371783742546483036184) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 801729253485199368) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 1098953083654619144) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 95668787273890) (lf 878300894926897196) (lf 95668787273890) (lf 95668787273890)) (node (lf 1663171) (lf 9372062967922403770396) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 88521021374490) (lf 761945) (lf 761945)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687)))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 909811792090808346) (lf 92919001391241)) (node (lf 11879702697) (lf 954876381639639118) (lf 11879702697) (lf 11879702697)) (node (lf 114362968260804) (lf 9150422824656682041388) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104127590605) (lf 1062957275004371012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295670937) (lf 3219847) (lf 1062940778772873254) (lf 14295670937)) (node (lf 12282290327) (lf 6641602564839673528336) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045637) (lf 9298113878533520130106) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114800371) (lf 9224011622776840503304) (lf 17114800371) (lf 17114800371))) (node (node (lf 17044242358287) (lf 918823944650850332) (lf 1098993765584617542) (lf 17044242358287)) (node (lf 16980091053) (lf 1080949679992324124) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 1157509776159227918) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606975676) (lf 7453178238191565750286) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11342766217) (lf 918829992434565166) (lf 11342766217) (lf 11342766217)) (node (lf 125907840311429) (lf 900815587817930782) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105553) (lf 1157562553523453978) (lf 2105553) (lf 2105553)) (node (lf 3277083) (lf 738672809643114518) (lf 3277083) (lf 3277083)))) (node (node (node (lf 3020136453) (lf 3342675) (lf 747687702794911780) (lf 3020136453)) (node (lf 102816619602099) (lf 1117010366271782998) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 9298113870836938735660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 10805428294) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650327047) (lf 3473791) (lf 1125991174495911974) (lf 30238650327047)) (node (lf 12416622761) (lf 9371783738148436525072) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 9298113888429124780108) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756607032) (lf 7231862342004387381256) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1319069) (lf 109962102112286) (lf 1098993765584846930) (lf 1319069)) (node (lf 17114325175) (lf 7600842270470639566876) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 78073983516686) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 8707610878401625505806) (lf 1056893) (lf 1056893))) (node (node (lf 3288703013) (lf 954862087988478004) (lf 3288703013) (lf 3288703013)) (node (lf 12027664488512367419398) (lf 1080966172666970142) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1876133) (lf 1157554857613033508) (lf 1876133) (lf 1876133)) (node (lf 3260709) (lf 9224173760060007530518) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1122437) (lf 3309875) (lf 9003074039953478221846) (lf 1122437)) (node (lf 7449485359) (lf 927843788759089210) (lf 7449485359) (lf 7449485359)) (node (lf 120410416455883) (lf 8043618178033072422952) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956697792680) (lf 91270270533670) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 96216999387275) (lf 3539297) (lf 90167336026148) (lf 96216999387275)) (node (lf 134702322573477) (lf 6346364587667236257808) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 9371765743541136310324) (lf 14027448525) (lf 14027448525)) (node (lf 1990835) (lf 1157554860700041298) (lf 1990835) (lf 1990835))) (node (node (lf 119307280507017) (lf 1116982327450206224) (lf 9224317890641246437426) (lf 119307280507017)) (node (lf 105015911276699) (lf 981868287690522648) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 9372081016405773746266) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 9224254817156718952456) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8412526037914533249156) (lf 900812295390167080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548473) (lf 7822338307344378200092) (lf 1548473) (lf 1548473)) (node (lf 105785658223678075989245982) (lf 1157559254720086038) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3514795) (lf 7748542316153569624078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3506497) (lf 7748380193164053757978) (lf 1122313)) (node (lf 1450033) (lf 1117002669690388552) (lf 1450033) (lf 1450033)) (node (lf 5167996997) (lf 7896017206044386557996) (lf 5167996997) (lf 5167996997)) (node (lf 1639378441399271468) (lf 97863917256737) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059465) (lf 3178869) (lf 801731997835083814) (lf 114908697059465)) (node (lf 12416639155) (lf 783705503086919696) (lf 12416639155) (lf 12416639155)) (node (lf 120410953392339) (lf 9372026953419035902006) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1157562559563251828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073868939) (lf 963859940656201752) (lf 1062957271581818948) (lf 120409073868939)) (node (lf 4094074909) (lf 9372080980121890029592) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 74775448305672) (lf 52232909905995) (lf 52232909905995)) (node (lf 2072701) (lf 6051207674188580175886) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 918828892922937388) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336097181701) (lf 981877083783626782) (lf 42336097181701) (lf 42336097181701)) (node (lf 1056857) (lf 909815645750247450) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 7453178242589612261398) (lf 3457297) (lf 3457297)))) (node (node (node (lf 756688309946753156) (lf 3260747) (lf 1098962979258941466) (lf 756688309946753156)) (node (lf 11879686289) (lf 1080977171206242382) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9298059827641410191404) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 1098986072023400516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295670917) (lf 3342715) (lf 7748542329347709157414) (lf 14295670917)) (node (lf 3825655849) (lf 7895981161854204739600) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 9298140900131284402234) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800311) (lf 7231799291609604079624) (lf 17114800311) (lf 17114800311))) (node (node (lf 52228882915343) (lf 981891931620196380) (lf 1126029657402867782) (lf 52228882915343)) (node (lf 4228341807) (lf 6862945485923151052828) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 747686058359308302) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243663455) (lf 6125057700878335901710) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12416524453) (lf 963865988708352046) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 1080959575597105182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1157522971775352868) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 747680006213517334) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1206988891270283268) (lf 3490133) (lf 747687705479266340) (lf 1206988891270283268)) (node (lf 1089971177462849698) (lf 1080983770423492698) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 999913480378728590) (lf 9298140892434703007788) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 134149076582470) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856673923078) (lf 734172510832263184) (lf 7748515314347014651954) (lf 10256632915856673923078)) (node (lf 16711622825) (lf 9298140877041540218896) (lf 16711622825) (lf 16711622825)) (node (lf 14564384979) (lf 9371927886321861476428) (lf 14564384979) (lf 14564384979)) (node (lf 2040053) (lf 6567788562548890320904) (lf 2040053) (lf 2040053))) (node (node (lf 1368227) (lf 113260637044766) (lf 9224471044914414518380) (lf 1368227)) (node (lf 516153) (lf 6863008536317934354460) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1157559254183215118) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 801718803695550478) (lf 2105597) (lf 2105597))) (node (node (lf 368677) (lf 1116991674574110772) (lf 368677) (lf 368677)) (node (lf 12101460473106039095364) (lf 981894675969933342) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547845) (lf 1098968479837356068) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8707745990788493377558) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p42573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146428e8521197232d459583cd09de035c5c2c6930d9922ce95987830efe32cc32e862f0efa1e046608cc30ee6174c2e688b30d4e1aa43558cb9193e13bc06b80dd08a22cac5c281730b0e0d1496887990fba238c0a88749024e15b465e854d0a9e3a32968c77d0f0233041778773259b232437d48b38c5e1df43c08cc10f0632fc3bf8cc30ee6175c1d883af259a2e142c3834525961d2c1c582ed05de238c60e8b2b0f3222cc3448499093a32d4577805d01954b363c1862f0efa1e046608cbf0ee64b3437e88c9119623443cc879b0f3e238c45a87d125a22cac0b98119007e4b1457792d384a6127434452d18efe1df4661877301a2033c65c8c9f0afe4b3e1a0874aa59b0bbc1748b2b019e327a965c3450b0e1bf43a592c991924b1e47288e2a58b175c1d883af01954b0e26d924d11914ace95992c0a57f007495f83caa5831e043c1861ca57f21343fd8190a57b1fe4425c88f10954ace3c1877f1966197c3be87811982330c50b8a1907560e941ce92bd0bde1a94350922b193e1aac95892b2a57b1a5c2f752bb919a239a95ac7a10fa53806128868899671774317877d0f0233043bf8cc3142e1dcc7008183004a32cc64f81a10d560d04174864b052632dc41285830f36239c3a54cb39c024ad431386290bba1df43c08cc10f061dfc66185d7074a0e7414e832919664ac43548cb9256e2ca433392b98326187295bc7810f06186a95ac5e50bba1e043bf82a90d994ace1948cb29c03177470052b19d7e0c447224e018efa1e04660877f19861e0c2eb83af074a083432f86670bca18a430d8457079a1b2c65c86a91c014abe0ff8df69c031df41d783a51c0208340ff8c48a55b0604351832505054aae2f185df05054aa674484651d754686300869923414a9e18891b8a54b01a40a452a386520522950c4bd10e7000c43988ab0f1d4a7e1928140a53b12f40f9929ba32221c23d2c00300a21e1446a87a4a53339cc3048e1aa52f01a400752958a9212ea949c77d0b56176a09dc13b02a94a461b282dd07254a3e947833b066e2dba947cb6506862e5a946d253107549b6253926ca517173424252898272003a943c5f507c54a1609d800ea4f3171c93c8896a49f171c92784dca4ff171c93f8764a50719bc940c5c7240249fe4778892a4d705dc935482390460a4a93bc37524ed49f61ba86f0a4f70e4c41d92798f36232c37d527784ae06cc11d527582ee0d2c1b783b2a4e70dd492f9254a4e317dc0cf526f8126024458b526d879a104a935c5a30bb549961da84a10b4649942ed841f0a560f8a934c5cd0b9e0eca594c3cd08ad2c7658e808f1651499e41c8392a4cb128423f5263876a0f82924d249072549860be817f03cd497e34f8280a4bb1a6c374525b8eea1de459e5259862209d292bc7a1113d49560d982d8984b1dd43bc8c24a4a71e6c465525182ee0552927c895249b239443c489b8f3e226c2e34869913a21a2098c1e90261492e1c99201249320dc477c8f111dd491e29580e6a48b079c0ddc17f037542ae857854b2155490e4728822a48304dc43887d5918e1f5291fc5f507c148f62fe8212a477146426e52398c4e199291bc4ed05550b1e19082c70d460a0a91ac25d069e064c10652339c0638141d9523182f248342e983b2a45f2334412522d8d3617ba915c19324530d3c155522785ee0382912c6270be217ba911c6270bdd488611490c6a43f0dbc193521d884217ba90dc17d0546072c0cf51f7876a47da901c18124054866455880ea42f14bc9065215853a0382909c419233f467c0f852118bf617ba907c6a30bdd04960bc8533024948360bc8124a41712ec904c41b240f21744385205826e1c5c3ec888f11b9480e1db800e8f6b231c3da483191e220c23b4c7750b321da2900c7750ed147fe47287dca3fb1dec34391fb872622dc45c883ca3f31ddc3bd863aa3ef139426451f590e2236646388d8a3e7171c44388f1112547c630085eea3df1a7c2f751ed91e2220a8f5c8b110d723c4435487589761e4e43a86b70f26230a451c8d5114547962fb91e4a3d307bc3c3c8090f0e228c31f51e78f0e228c31c51e5855206823e3c8ab0f8d478e3c1877f0efa34443388d0aa3c30ebc1ce8234a3bf175c1d883af018d46d634e91b4a34b469420e51dda3b207ca3c5c78b0005476e11181f28f2f1e5c40951d990221e4600187930f21475e20e91d5a33e07ca3d9c8d70f65474e012800e90bb231c42e51d18d361cca8e7c01d0321203600e878d901a06343c687f48ff71e5c3fd51bd8f061dfc8de51cd8fe620228e5c84510dd465600191950321472606f800ea38f1aac35491c584e6470e8db84baa383223c43a51bf915621ca8dec4510cb946ee15686eaa37312f413a91b790ea223c40f51b58f021df41d5839d0dd21bac28382d8a367009407451b190321fce46a87f2a35f0a3413947a991aa1ea28d6c02709ca03a28d5c7810efe139c36551a9915620728d3c41b234b000c42e88c70f15468e00e818ca3431e043bf829f0d99467e4088861911e21828cec43d0835466e42d884591aa21128ccc3cd08a9465e00191958fe623543c25193840237f2427c8d7109d4646463880ca31f1ba4167850aa31b18d431b8d18a31718243038e788ffb235c3fe5189844a07ca8c3c30304dd461675182251c2d460e24c82510d0d) (ReplayFast.packedGroup 6 0xebc075811b020e032c3128c17160a0d9c09592db84a61a240b392d791624aee47887e689b31e043be83850f0634846768451004e0eec1da857f0ee6175c2e692d725b6136496f85c689b333b41da83bb004e11441c292d709b21e043be8a930bae173460b859b1a1e4a5c23f44d98afe1e043be87730b9a4b8468e856d0ae212d438484d90e924aec43d52e18f021df42c88c16a5bf123c23e8d0ea5b715fc3c0877d0ee6174c2e68893112a225c3d187990f361f9c3ee887911c61f3426e84d90e921abc25a8709195a15ac68e854d096e15040a88d17176e142c0678c1701d62cf40b3837f02294b5e3c0877d15260e941a2833b176e33ac9449250870b0eec2bf87730d52146426e887910f61e643cd88c911ce1d2c1c286fc99db133467692c5876a4a62676c5f111961dfc3c186630cce1e043be865d0c5233b435486af195a1e0c3c092350c3933b62eb85cd08fa1df42e98e811cc23adc74c83bd08ca33b420992a795fa182471252998bf63072943c027250d232e2f988cb25bd46de3c0877f0efa1a4c37486eb0d9a13c415682851cab12e48db82709b6717cc6354d018f021dfc1548cc38c021b32465c4e7099a327c66186670f061e043bf877d25c60fe42f98afd18d61a4c37486eb0d9a340430e84f1055a0a1415481bd1b66232c65a92989b671e0c3bf85cd074a0e74331865d0c4e18a40fa83290ad605146d94c9f876a327a661c5d30bae104c9714cb58f061dfc3be8cb51986348a716c4490ccd31ae3c0877f18d5377e154820c9b6736cc6ef92c51c5936ce6d992c51c0a37b46f98549254d36ce72a8db31cca4b562a692a6a58b00740c492bda57a0f2291bc0cb16053a360be8601033d340e3c0877f01a2033c3674d018f021dfc3668cf981ba1b2a661c635190d33063bf877d0bae0ec41d783a50196085c5838cbf80ea321a65ac7830efa32d265cc7830f02188a65ac6310c6e3212653c7830f02175c2e984130c35327e27692d499270eac1d2923698d71a6415086cc989310341ef4ba587964af40c74afd8f061e040eb861c8f871e843e14667875e2bf43be86670efe34143c18d01074a085c6358633255d2cae2eb83b1075e016c0654afd8cce1e043be8d030efe34143c18d011656329c6248c9303262bf46358ba50c663ab406e86a919f1324e2fb92c098931df459582a9194d2bf63be8b2b194e175c1d883af0326078463580cb00e22bf25c2c5f70f061e040e7861c96571e043bf82850bee2e143be877f1a0a1e0468186ab0bee1e0c3c0861d039e38943038eb68ccf199c3bf87830cc61e0450c8193032e1872333c6670efe1df452a87811a0634146538b2b0d5628642fe819f039e3adc3be83af073a08d47128225192528663bf87831432198a595c7830f021dfc2fc86cd0bca1972577c7dd11ca1f2a45bc79d116d199e3bf878315de198e33385dd0cc52bbe0128a19875e0e9410648cb875e0e941074855919e1b5645c88548d9f1b542ef86ce91671a7c375482390a6233445a46258f061e043bf877d0ee6330c65f8cc1119632d424c851d10462cac0b982ef0c4a312412686330d1222d43cd87cd14320462312c77d0f02330446588b30efe330c1d783a515de1aac64f820f0f061e040cb81930c4932de3d0880695df1df43c08cc110462cac1778cb90f0632fc4658cb50a3a1264459877f19861dcc2eb8ead0dfa18c44678cb70f3a215450c92db080928663be88231656232c65a803f00924b14577482394321df43c08cc1119632d428e88b30efe330c3b983af074a4b5c74680d7193e0d0417486fd1192085c3cc818310453a3650c877d0f0233043bf8e8d19854b5e65c8a190efa1e0c65f8781198222cc3bf8cc3189218cc7568e8d8d56035c64f4cb98f061e0446592e094331df44658a191972009c91f4cb98efe1df46618cb90f0632fc4658cb51166175c96b8e8ca5c71e0c3c092e18be6186a96bc631077a396296ac5ff183b009c1f148cb8efa307465b88cb007e175c1d883af01964b5c5774c1d9166175c96c877d0f02330496a8c1d05da22cc3bf8cc30ee6175c65c86a90a3215fc37e88c90f3221e426e92db8776117296ad2d511664b6c75685d70c224b6496fc7810efe4b7634986caa5b722cc3be878119821dfc66185d70d5232e496cc3cd08b94b5645985d708ba1df43bf8cc325aa1e04660877307760f3465c86a90a3215fc37e88c90f3221e426e52d78efa22cc1d783a500ea084c62452b382aa32ce036800e919722cc3be8783197e1dfc66185d7119618c465b92b31966117296ac77d0f0632fc3bf8cc30c663124459878119820ebc1d282ed05d2307464f92d18326085a959c77d0f02330465c877f19861aa43c18cbf119618cc62488b3075e0e949598d4f0be61b5495cd2b9042d4ace3be877f19861e0c65f88cb0c6232dc45985d71a93103422e4cbd8a321bf2465c77d0f0233044598d4925a210343c18cbf197a4acc45a879b100239cc46585211656017460e860903894b4617682ef183a017459548cb91663524206877d0f0632fc65e92b3116a1e6c465878119821dcc37d52b391661df43c18cbf0ee6175c34484951d1b117465b4cbd84a2094c60e805b15dd32ce459877d0f0632fc3bf8cc3079a32dc318840d1a9122ce2f88cb30efa1e0466087830efe174c32e92b31166)) (q (ReplayFast.packedGroup 6 0x15bc37287090bde286435386ab09de32ac3018277192528661a285870e8e4b2437c48e38efe1df43c18d23068a161c0b887811a421dcc2eb83b1075e1aa428c874711c6239c3cc879b0f96225443d85c709ba110c333841f1a1a12442468b0319de032c5958059007e308c59d82ed023121e61d283af041a1e0c3bf86670cc632d495746fd874a0e74315832c81bf0d142c387730b9a1a9c2ff92cf19e102ce3be8783075e0e9437e80b3041a3212059c77f0efa1e0c691858701661e643b987811a42238c50c862f070a32ac1a2874b0d52344c06f8879151a2a3c2eb83b1075e07d40388b03018e003c94683d30845286650c877d0f060e941d786fd042e08146424a198efa1e0c1d283af0dfa085c9578c8490f31bf43c1877d075e0e943338879042e01f4642487994321bf6059879911c61f743bf877d0f06348c1a285870f0234843b988790c5e17f41c2874919561bf432e86290e121dfc3be87831a460d142c381710b9a0e941ce829d02a20ca40938ce70ae2488a37ec7830efa1dfc69187811a420d14059879911c6161c3b988790c5e1d2c3548d1319721bf40108a8d151e0f3496e4879997202cc3cc88790efe1df43c18d230b0e1e0469085d725ca11741dd83cd1a261aa491d52e58cce1e0c3be83af074a01f41098c84a5c7180c1f052df8c5e175c1d783a500da084c96dc459196a199a946c77f0efa1e0c69183450b0e1dcc2eb85cd074a0e74034806b08b218bc32f87490c4e15c4196928c99731bf40f08cb89b3f1aac17482928dfb1dfc3be87831a461e0469085d707620ebc0658b0325b61aac6558071190a064c65c877d0f0602cc3cc8d9f0dfa344a96dc7830efa02cc3cc8d9f1a26238c3ee877f1a460d142c387730e8e1d2c31787090efa1e0c2eb83af0762032c581877f1a460d142c381710b9a054403981270cce117427684e50ade3a942a68d1a9b3f1df43c185d7075e0ec40658b0311c621e43bf8d23068a161c3c08d210ee61aa428c874b0c5e137403983bb08ba199a37ec77d0f06175c1d783b101962c0c37e83cd197b01cc33346fd8bee1df43c185d7075e0ec40658b0301661e64471877f1a46161c3c08d210ee618740388073190a199c0c9845d195618bc1c240b38efa1e0c0b887811a421f2c0598b3b0a420bbc08a40b38efa1e0c0598cab11921e0469083af07560e941ce86fd2462345c06b8d9f1a26146496d82ed1846017497146fd8efa1e043c185d707620ebc37e8b030196015c02c86228dfb1df43c087831a4232f468a8513112a1fa43bf8d230b0e05c43b986fd06fe30542cb85c7016a05aa37ec8c90efa1e0c3c08d21197a345428986fca5b71df43c087831a421bf63b98d170df932f63be8783016632ac46487811a421dcc083862505c6345c06b8cbd1a2502ce41c87e90f961dfc3be87831a460d140b887811a421dcc2eb83b1075e1aac17492db16764b7c2d885130a32345468992e5020e30543128367072605ac04380c701662c0a972c7830efa2a345478d9f01aa232c970c4ed25b902ce3c1877d070202cc0b58c14a5bf1df43c187811a420ba43bf8d230d5623243b986fca5bb108c00752db85d205c4290811491671e043be82cd1165200e45c8802a59f1e043bf84e30d2e1b2a3e6c8cd0f994ace41d8392a54f1e6446486fca51b339c911c70f1a3546ae94683929aaf1f3446687bc9a57344c06e8caa9a3b175c46591ab0bf217fc22a487f8f3e21fa68bc77f0efa1e0c69187811a421aa43558d1301ae32aa687c2291c4120ae478882a99e315bc384874688471e0c3be85d707620ebc1d28457084e01ac03684231a36031c0aa8d0d16062ed460a80910256355a676c62f08b932b617786f90232305e4688bb7913a1f4259ec2470d112c16035800e8987041c90643858d564b3a09fc13f09860e1435484cd0f021dfc2f892dd0be24a9c74047e78f061e043bf85f90d96179432f4385827e0e143f34a95a576224a3f3cced0986007c3be8781152a2a4c26685d708ae1efe1d883a52566038a3cec5c70b7b1f344668896898717c465343858f021df454a8a93027e33b42618bb7070a1abc65680d3001e305c3c0877d0bae0ec41d7845700da16f4211806b1aae343c0638091160913663ce87be870b1e043be8ced027e130c5db8345070a2a54549857f099a1dcc2eb874b11d61e7c3f1815108ae1364069800f0b7b1e043be84271a3a04ac60b44d98f021dfc3be85d70ba61b3c7308e8101d2007c2098d4f07fa33c2261c7810efa2a5454985d707620e94066800f08ae01b40aa43858f021df40b88173176e2cf468180cf1a561abc656413f899a1e043be85d707620ebc1da80270bf60f841c2813f02e605d459e8b0500b2032a09fc7810efa0e145498027076a13342fd83e119da11442bf85d70ba617341d883ab074a13642d885bd0a1e146c68b8b3d0986049c911850b241a1a7402c84c9001e2c1409d813f00d2305c5db8ceb08fe0d841a281511a1e1f6c04887a30fce05a2911c77d0f021e0c69087730bae0ec41d780eb0236041c0658625182e2c141b392da89871df41c2878109b2143c68b851b167a16f42d88a93076a13342fd8ced08a217341d883a502aa2edc96f856d0ae2130c91152df8f021df42e985cd1a3a4b7c285869d09914b7e3be87810f0634843b985d70762) (q (ReplayFast.packedGroup 6 0x220c3c087830ba6104c3e885fd0c35220e3be877f0ee6009c41c8069074a0ec40aa8bb90bae0ebc3c0878311c6032c5838071190e01cc68285f50ba6220c30e926d246a03a2471c5f5081a186a441c5f5256d0f861ee83e10bf61162403c8f1110613f2176c2ed038d1dce1d7839d0efa1dfc2eb83b10ee6032458385cd090a08e458147d18bae1dfc3be8ca70be211746608d048f83210c42c47738efe1df43c08d2516e2238c5b88c15081a308c3be877f23be2c1c0ba803f167622743e080bb0ee622f442188070fa21e046928c93184e017459f852102311dce059877f0efa1dcc2eb86870d122ed43178a8f1c99324e0de87830f021dfc3be85d7075e0e940e381830c3a17c422e8217190b32fc6824b3b8efa1dfc8ef8b0716e2305401f87811a4a201459d81a303ae309c17681c498471dfc3be80b30762175c1d7849d018e2c1a60ac0b30efe1df41288253184e016c5834bb58efe1df42eb85cd08de2ed25b8c77d0efe2dc459f87810f06188c0eb8057160e2cee2eb85cd075e0e7459d4b7182262dc25dac4851a212dc600f91df00c12cee242823b16071dfc3be8d1101663274339877f0efa344464e80931af12bbe45d8ae5913a1f0255cc7810efa1ba2547c44908ba3412471c2ed05de309c02e8b3e81a7034c00748cb8d2621ee2f985ee90731dfc3be8a971532003a412c17d23a51fc62c383450e96054447587e3913a1f8a3f3c6930bdd1efe96388388f470f5422e442388462ecc5cc812f16b9108e2118bfd025633823d0c69903020a84140479b8f360c541878e488f3f1e843f8479b9bae0c446d6472fa3f61a22211c12d0252304209fc31503e102e605c8ab900fa2b9205cc07300ea2dc2059c3a507621df43c180b3176a1cbc46580b9003e0554546877f1a462a3c2eb800f25be01b4211845909da04fc689472f874a0ec43be878301662ed405c801f0e5e0554546877f1a462a3c007928925be04ec6738ead1a361c3c75f86270e7102e63cd80b90efa1e0c0598bb5151a1dfc54787810f3e1e8c97086ce8f471df43c180b3176a0e943cf8d0301722a3454785d7075e037415487bf08b208343f3479f8f021dfc06c80db0d9d1e6e3be87830bae0ebc1d880cb16061cbc1d280b3176a05542e98d4f016235fc034879b16760124677879f004e104a3cfc77d0f060ec41d280b3176a05540348cb48f371df43c180b3176a2a34547879a81731df43c185d7075e0ec40658b030e5e0e940598bb502aa2a3454788cb1a9e02c46bf80b900d2308c0238b3b0f370334007472f8efa1e0c0598bb50efe348c3c08d210d521aac69540b98efa1e0c2eb83af0762032c58180b9074a02cc5da88cb02aa2a343bf8d23151e1e04690923519561aac6a780b11afe01a40078025041902e633387830efa01d464240b38efa1e0c2eb83b1075e1e6c0658b03197a1df43c087831a420ebc1ce83a5075602cc075879b24622cec17785210bae0ec40658b0301721dfc69183450b0e1e7c3548d130e5e2ca467780490dc91e7e2eb80b908b218bc3be87810f0634841d7839d074a0eac05980eb0f3648c459d82ef0a421dfc691877325951e6e3be8783007e21ec689879b16761dfc6918587068a1cbc3c08d210a421e8a372c1710dc91e6e39780b90efe1df43c18d23068a161c0b887811a421dcc2eb83af074a345c06b8cab02a21f7c3f1879b0f3e20944758d9f0e96060c317821725b51cbe05c87830efa175c2e68127182a04a40958ce71a3615c42b687310e5e324c59d8d171a3a13947308e9908ae10fc333487b81721dfc3be87831a460d142c387811a421dcc2e686a90a3221ec0938c150256346c2b8856d0e1212d43a388e70f36238a43dc77d0f021e0c69085190efe348c35480b9068a161c0b887730bae05443ef87e30f361e7c43d88eb09ba1d2c1dd84571c591f7628c87a382e20bbc372c11915de054205cc77d0f061b9405c806d151a2a3c3ccc01f001d1b963c1877d0172049c3c08d21075e0e741d283ab016603ac9188b3b05de14843bf8d23068a161c0b8877302a21f743cc92cc8c4b009c00740df82e2037a213c1710e12037e2aa88870f461f6c0a840b9882a1e0c3be8c1501be346c0958591084e2cec3be87810f06348417785210efe348c1a2858702e21dcc2eb83b1075e05443ee87990f96225408c85c7007e02e491b44278efa1e0c1ce8c150b2204ac3bf8d23068a161c0b887730bae0e9468b81511ba61f6c3f188cb0f461e7c44388eb0aaa1d2c384870f0c5e339c22e832b0bfe31aa06fc77f0efa1e0c69183450b0e05c43b985d7084e189459d8d1702a2374c3f188cb0f3e23ac3a580df19d91896213877d0f0617340598c150efe348c3c08d2101e203bc68a8625197233c468984bf0ade18ac372873499e30bbc29083450b0e05c43b986a902a24a9c3ee4cb981661df43c18c1501de03c43c08d210a42109c29b877f1a460d142c3817106061bf46498d130d52374c0a886cf05421f7c6d6879b2372238e43d84da884f1df43c1839d016630541d2815b0252339c2138d1311c61c2419644278efa1e0c0598c150252339c37e8c931676055c68b80d5197201ac21388cb1afd32e63be8783196b2a34547800e99271df43c185cd01663054546877f1a462a3c3c08d210ee6174c29082ef01e203bc68a8625097e) (ReplayFast.packedGroup 6 0x49ce0dd81b9043206f49395291a4da064415687f503764a368c8821903dd4a1e2a588c7061e21c48dc9191055a07cc10c81baa4e71e340f75271805602c4009878b0f56020a937c28d24db09c48d88190a4bf0c3c4205257908e225c31f525590b6218c3f98797031a48fe0f7923b837a48de10c81b6a46300640c6522b861e488e13981f123e30a140fa81a09a370d241094cad89a612e254cc3691531308e08d80e2967b180c1f14817845a205c3c24b1d8c0600a41f14a19840a110431f48f18d460c9414048e580520682471c4b923960f2a46bc17d0d2a47c246ac441083123361428280918f152c25e48c1916e224a1f0c3b507c122fe3bb8a188b7b05cc2de48b98ef232b2455c2f324e51f762c087dc8fe305c43f848a5a4de2c72450c1810f31227e0368d1a8fa7146c3e9489d876a238a200c4930801220e0b98882911f1ddc61143858ef20e1242bc77b1679210e17992548df71de437d46f78ef21bda37ac7790de905460b881508ecb1dd43b247678eea1d9a3b1c7750ec51be63bc86f88d071dec34146818ef61a02344c77b0d1104660b98118822b05cc08a411782e6045a3a3c7770e8d1d2e3bb874a8e931ddc3a446858ef61a123f2c8430fc920d644e88568fdf22743f74795906a1e52410c83510411ec641a87b08fb3223c3ec47af911e1eba436c8b910d9205e45c88168c1723343054885919a2212429c8cd10a520b6466882c91132394444486591ca2192419c8e51065221e4788886913322ac46047d791561f5a44bc8c711491eae46387aa8f4f235c3d3489591aa22fa305c8a10c15171e44f85c6912722642e34891912e171a41fc8950b8d20f644985c68b3f22442cf4393907e0e4a3c2c83d0725000e3c280028f2b1e5400147898f12000a2a8c7770b1e1c2c2bc855082cb05bc0b2416782de059a0b4c16f02d1058e0b78162817705d405d416b82de05aa691c62b1a4532e624c8cb898931dfc6244c938efe324a65ac17b196932160bd8c84a43700a49714bb5876a2ed243cc17d10f148660c0925e90730d0441c4b71876a2dc28f2c02523c92a3e2bd8a8ea3c71dec9694c1d876a30728efc3b5250d474e295926c827705dc09d4b29894e2ca2163c17f058d47461da923ea37b0bdc915518f804a486a8c1cced23c5032e0bd80ca818b05ec06240c382f6030a064c17b01910f7e1da83de818f05ec0634435876e10d2348c7830d210f761da83dc87c70ed41f144c78772131a262c3b909893aee3bd918287b70ed41ed44c987721322265c3b9099510c61db843088730edc21c41b782fe06da219c3b7086510de1db84369d3318a48de475b8efe1d6a141c181050506e60bf81b8836b05fc0da419d82fa06720cfc17d033d06660be8198833705f40cd41a182fa068213fc18104fd09f60c0827c8503060414047718efa1dc23acc77f0eb11d5e3bf87568eab1dfc3aa4cab82f632aa5dcc3b5177139861aa9250907707141c9883b10032334400484184ea121c0f848378726171c92b884090630e4c18b8831106d38b641b83929c030e4c4218840903b09d40f98487a4322072240c069015908f624385cb090108de11b83990479329e57e8ca69a2717c42f98d131ce5373e458881591e220526d6c1b30c39367e3038e109aff0ab413a4d4f8c12388268ec7810efa174c2e68d1c99fb1814710478f8f1e000a1d8c77f0efa0ec2618cc311a0633f2695c6051d7533f63bf877d19f93496058809a9a471dfc3be856923a11ee644787b89a431e0c3c085d70ba60ebc1d581e70826188a68ec69f231e1baa066c0cd0211346e2b284389a2f1dfc3be85630e65236e45588da9a2b003c06a810a9a2334546888e789a1f088c6874d1588d611bc7364d138e823a02688c4671d2934362a68ce0911b1e0c3bf80b31a321c3466d45518aa21d94446889d11f1341e75184f71b311e8e2eb87a29a0b153c20e4cd38e3247d425e4ccf99da1e0c3be8ccf0ce2334a409c8130e3220d446f4d038e221c3c0aa4cfd986234243868d0699a33aac2328e7298631dfc3be8ccd19a61c2c6684c2f986219bc6174cfb989a2d940398ad899e71c2c62c4cf1840a3aaa677cc530e1a31fa676c67b0ce602ca673cdcf0a9e3aea660cdcf062a3aea573cae715f2025c5634cbf99fa33ec3198c62997b199c3c1877f19e619bc630863319e91f4e0b882eb02311f063e087d28d731ae436285ee99731dec7004cb584be031a655c4b104ce0322649c3590eb1321e25385da8d0f1dec3434c85895e031a624c6c90ead309e12f821298470d143a44c15a5761f225dcc0230bea31225dac5fb07bd2dc62fd83e2967f172c22c4b3b8a4a169c25085da9607184c30a8062953305bc2458097152b171c54a816a8f7f0d043bb82410c6e4a443df88388803145c1de8400951f05c419c812d02a1238e32d929891071454078811490f3009493848398eee15fc357874a8fa31a5c1dc84e7099116f617785210b8e16f408a477380ae02920aac7d1003e175c441815508ae1dcc035883887631a6c39a41558ee61f443bf877d152e2a641d883af074a34144718213190e21e403e802117724a5c0aa48e38efe1f443c183af074a198c10685fd03c24b023e8c77f0efa0ec42eb83af074a032c58388e3151e1f441094a8f8efa1dfc64248e38bae220c22e87d18bae)))) (q (q (ReplayFast.packedGroup 6 0x1e0c3c0877f075e0eac2648565083e1e6c2f985f70556083c6658c51186a315462b8c4d18b21ab43188eac99972cac95748a18c0a39ca1ecc6350c66332a165c5e30bc2177c26584c7085a003c1ec85e30bc2177c265842d001e107c2b284c70bba345c59585d7075e0e941ce8025003e035406d82170196043469082cb065a4abc3cd8cfa8277178c2f085df27d2228409d80d72556034a450c8a127d3177468b85e30bbe0e941ce8281065a01b49f448a1853a2282955c42d099122862ee8d171656175c1d2839d11420b2c955832d0aca01b422e8436914317842eb8d21251601ac45054098bba345c2f085df0bae0ebc1d2839d113e0cb414092ab28120b2c083813b0bee348400f80c700be1844030413b8bc617842ef83a5004e139400784c90276038aa04c5df098e501e06b810aa80b18dc0f7540396560ebc1d583a5073a3ac41009232a55f08149575401804e0f7a9ffc8ef0ec9329e0108ca6a7fb059c3cf85c6a7f700741e54d35a3aa1062653c1cd03392cae59582190f061e043bf83af074a329c2fd861b081a4fec32f81f5041a2e1469a8d411c2207bc009802f23b134d63048d3503de004c01891d8a7f71e043be85e50f06329c2fd861d16560ebc1ce823503661baa653cb2b075e0e742f88ca704694fe61e3884510114fde8e584b8a7eb06cc11a53f3904246ba9f8c5f90bdd1ce639c841887630e941ce83b11a460c9a9f7c31123b94fb65c282349a2f1a8468b53eb82fe48b29f4c3b70aca050c26480db001d4f9e00e8ba4a7cb181c7124813902607ca9f1c8db101d385e71c88b31c2d4f864f5866f13c938a63038b851c514f7e0be85fd0bdd203640681f0a7bb4b1c41f53db916e1f8264dc66919354f66155828d19494f5e21d84cd1639470e2a484bc9d3319bc64d4d9f8cee19b40594d4f99161c3464b4d118c0e38a2646c41f0ad5322664487830efa32443378c8c99cf470c1384b2b9b3e39e46a78e991b3e3a543c087830be2187430d85d70b9a11f43bf83af074a0e745c28dfd27ae34446bc8b2b041a07fc054865f00d2189c6738cc10ae20cb462953d79b3e2e146fe85f11d323a543c087830c3a06f41d783a5041a1e0c3bf86630876106442d93d583fe1fcc9184d9f9d32175c2e6847d075e0e946cf8b85041a30bc30281ff1bcd367e3028d9e9cdb18147364c2f8f061df461753d3916e23da9e8c1cd036d30ce8c881f2985f31c46178c3298e333b43c1877d18da19c46384e999d3218a43c187810efe175c2e983af074a17c430d865f0c3a104c0f0820ca79f0c444204e998bf63a629e6c6ab1d6d4f2e3148434a793094c24e88bb0d114f1e928835101cd4f161a59250a72f1a8c9cb53c380520f7a9e0c35504254efe293861aa77b096c348533d8d424cf29ddc3f90c3d4ee605680a7276f096406553b5a38212f29d9c21925b54ec62328418a75f06740cf81f5050a4d129d6c5ab08f94eae11880ac8f631ec443153a986764e9e3a392c724cd4cce1569332a74b10f49d1c3cb0836133429b84c8a7430ab40dc539fa3b207c29cec1cf03714e6e10c9399855a20729cbc29d05014b8697081a0967b180c0fa81a1050a10ec31b8b3d099a1ada9cac5f70bdd4e4e2b39338a7230d1c193538f87724a5a9c6c069028d37161a782550765370e6e28dc307654e2e23b9389a3d61a1a9c3c53708354e1634a86c90e754e0e8ec81eea703134c35b52f1855a4dfa14cc6a305324bc29bfc19f033a0a140fa8271090e07ba9bec2610d214dee92986f8a3e747cc2a953798e8a15e441b537783ea0672924d2490ecd4dd642e841aa6e70a7c13f5371829602129b7c4ab19694db697d936b9022207c915536980d220929b3c20501054d960e781b6a6c7127c24147398e72218a6bfcd7f03754d86187881ca62f103498b535f899a13229aec017005a1e2a998c03126614d6e21e83caa6b308640f9535784ea4d568d4878ea6a7465c0c6535186ea08e29a7c73d0e660d343ad534d8aea0f2a9a5c015036649ca9a4c3530eb54d1e3fa919103e14d160f8848704e54d0e29b843b08354d0629b84c9267f133497fd2ff07954cf62b384c88ab315642ed533b89c6131a99cc6a109954cde90484bca66b4bfc1e342c183aa0b040dc5333850a09c2998c02b1ec54cbe2548690a65b1ebc042532b89461a42994c41d240e12ea993c1d3036d4c9601992cc90f71a5443d52d38a964b4a991d20708391ee63dc8810a643133425d531f878e020c98ec7b110991ce63cb81ee8e6f1ce42f28736a637070496e5319845207ba98bc02323a14c5600c81909b9f373c1165313802a4b02988c6a305054c3e3f78392a61b0604907530b90da224a984c30302814c1e1da85f50bdd4c1608d801f00c94c0e8cd8418a6030a3413852ff908a000a97ec22303dd4bee01491c110c2152c20d84bb0876133459e410182024be63e3878ea5ef00ac3c852f58f22207c13852f38f2a218c20c52f186360a02191c31d06454bbe30188e486470c8c1d952ed854a0682975c71b0bdd4ba618181f0a5cf23249638746a5cb1ad444a8818a5c702c404152e1850a09ca96fc2a111e14b7600a818ca5b70ab40dd52d3883a481c46352cf8a96482446352cd8f16000c8c887f3259707c40c888cd86062332960c02d0f214ade3d78810a54f0d5c3ad5299855a) (q (ReplayFast.packedGroup 6 0x17cc75686751cb12e9600e86ab0d522e9255cc6670f0619a46324675965637dc00e87810efe4abc8d1843f0ff231a4633884b0d520f2a1ebc54b09750f3e00e83c6832f2ae42fb80d3032e177c2ee877f0efa31c439987350a6e0c0c1e78ced07a608040f6881110c239b420d867518a10f4e6f684651bcd0f3e2fb83a5075e2cac10780d30bae173423e8ab90f061dfc1e98c6f1a1618d41e78cf487a717dc1d283af1656083c06985d70b9a11f455c819707ae17dc1d283af1656083c06985d70b9a11f455c81970f0631b431883d298e3034c0cb8e6d0bee0e941d78b2b041e2ae40cb87830efe31c423292a91bce080468981550cde320a638c5f7074a0ebc595820f01a6175c2e6847d1572065c63a8c7123060f5e31b83d3997a0f3e22a83d7079e0f4c8e84c758bee0e941d78b2b041e034c2eb85cd08fa2ae43c1877f18ea500c6378c6d0c621ce263ac0d30bae173423e8ab90bee065c1d283af1656083c3028de70efe1814689820118dd2ae659588a1032d1e8e26983c88c4746a413842cba33e106a0cbc5f51cba1e0c3c0862307f217dc6fe801d01a63a545958eab087a0f1c42391911cf218241008e21246e07ba069c7a3157231e4165819701a61e042e985f50be639742778eb709a631d255cc2cb032e2ae463c80d30efe174c2fa85f30bee39742778eb71bfa134c00e84b918ee21bc3558c898fe6064263ccb2b032e3aac10085f71bf92ae627885df15710b2e0cb80d31d45065e1658205032d0eae0aa87830efe3a6464a42cb832e0b2c62886671656175c2fa845c85970b2c0cb80d3075631e4334863b0be61d047524c7981a622a441087810efa177c37582ad0c0e385c2f985f704e23a941468df287570b2c0cb83ab18f2340c385863f11521e5c6cf81ec98f331e43038c889997225c31e4c898f021df42ef86e909e2322431f8741199531e64598c78999717cc7124c89a76a229a63cc5df0efa1e0437484f1097a21c444b863f0f021df42ef86eb055a1ba427887410e1a46e42f98e4487572cac1d783a507560b2c38480d3032e1e0c1d2839d18f218c43868c551a3a0ca263cc7830efe19a46414c738e122cac3bf83af074a0e7421b806d065a084c6778d0319e53146059863102a90b2e1658b2b075e0e9462885f5041e1df43bf85df0bba0b2c39980d318a2500c2f98e651d521e0c3be85d31d7e13bc2698c790cd231ca628c77d0efe177c2ee87331c510b2e29b80d30bbe1e043be86e90dd613c415682cb1d52314472484bd10ee20841388e291c0a17cc1468ebe98a322cc68842cb8f021df42ef86e901a6174c2e682cb0a152ff603580ac8597177c2ee83b10f021df416786ea832f2cac0cb8dcb0bbe034c74f87810efa1bac69182ad1d622ff471e831105952ff659585508597177c1658b2b04ea207c8e085f50be612e472c84d31d59154645986071c350b2e3c0877d09e21ba20cbc1271656034c74f85df0bba1dfc3be83a5073a065c758873523160c9c4598e1a832f049c3be85cd074a0e74384854d062a15bc1968ce10cd22232069cb2b01a6228416540d38bba177c59585d701a615946288cca81a70b2c06986690bba345c0698197073a0e941968b2b0efa0ebc0aa86330426316a0cbcccf0595034e0cb82cb01a6177468b83a5073a32241968551083e2ff4667cccf062a18146dd4ccf8bba345c744860505952ff659587830efe0ebc1d28ce5199218dc1d58c548aa33224059836d0bbe13242ee8d17073a0e9419680d3096a10542f185e10bae1734242806b0aa21e6c8e482808aa302cc3c1877f19ca154466d4197832e177468b8b2b0efe0ebc1d28c891bae17cc2fb8dd3041e369c3a0820117a5065e2ee8d170bbe2cac3be83af074a0e74093832d199e02cc0aa8bfd0c661e6c5ea81970501333e2ee8d17073a0e94093832d05961e0c3bf866918262fdc38686051d11065e0cb820e991317746448cca85970ebc1d28b2b0426177468b839d1912332c19687830efe33047558cf10595332e0368565086d32262eb8b2b0bbe034c20f8c5189920f4c22e4c4f8f720272615cbf317ce03d458c489f8e162ff23d1cb2b075e0e941d5c5f7041d034e2ee8d170bc20e941ce889f065a0e742ee85e1113e345c2f18b2b0bae0ebc1d280d30c06085c9578027001e01ac11c80c70f4630bc66040d381a6177468b85e1113e33041ce85dd1656175c1d783a508ba084c21a806b047230bc09dc5f7255d034e1ce85dd1656175c1d780d318ae30ac11c40d381a6366472e8b2b1d5639e401d85f71bfa080400e939e81a7177468b85e116560ebc1d2839d0276227c19680d30756313c3cd8c51047233c462bcccf191131462ee8b2b0bae30aa627c0d30bba04ec59585d7281230ae035845d08691e8e5e28c2f18562b640478d788757034c2ee8d17073a178409d889f074a0cb459587830efe175c1d7845d042610d40358239281230bc3cd8eab0597315462c86311899034e2ee8d17073a178409d889f074a0cb42f185df1656180c2ff9251255e0b2c140940900d6009c27280d301c50b2e1d283af1656083c1ce832d0f061e043bf877d07561e6c1558c4f18b6315462b8c59186a19bc9e6413b8bc617842eb813b001e01ac945413b8596177409d8b2b000a314425f87a3086d31461d2839d0bba345c19485df1656) (ReplayFast.packedGroup 6 0x19a4671442982760f643498cf30b9a1d0421445cd82761a7c2e683d91a0233ca2e6ccf307b21d843af83a5073a04ec34f83290dfa12d406987830f021dfc1d78ce50ce2323c11a82390346021c5fd8dad0efe1e04674877d0ba617343778cb10a160b8c07582bb02d61fbc41743d9874a0e7409d869f06521a4c37e84b519e62cac06987830f021df47558eb71c861d04188861d11660f6427886ef1cf2341c30482d71c4122ce3bf878119d23adc59586ad194646f46788c5887b3034c3c187810efe33cc09d869f1c860c441d2839d06522cac75586931d6e1d0467286fd0c3612d42f281970ba6335c25c84ef10e20f3446c83d90e2e14dc63946fd82761a746798b2b02760e941ce8e9f1d461a4c34f8ea5065238e41888cfc8d6f1d0475b466798ca303a2a8c12b172d10be5958dcb19e61df42e68e9f0ade34321d5c311273104ee595813b1d560eac71e8d9f085d10862108c8e885f33cc18887810efa46ec40e442199221c2c64543ab8aa204ee67980d302760eac210874118d63ada210c42f0276065c06983b7075606042f78b2b075e0e94333820f23261bf421d84210d6d1bf60cb877f18b21bf43bf8c69116611240138e5c9167065c03692028ccf10bc09d819701a60edc1d581810bde2cac1d783a50426065c59586670876108467886b690eb0f2c42588c28d6f05543c1877f190618fc63788a9091e1e5c0f6836b048e22343b44667a3423adc0698b2b0efe33c463481f10892202472e889500520f8c0d084cd050a1ada217c13b032e034c1db83ab030217bc6798b2b0f061e041d783a506060a0421792b9060633046798d03165633c40aa8281032e034c1db81810bde33cc3bf8cef084a159475182851b663adc43a80d3099a134c60e8e5c885f340c0cb8b2b0efa0ebc1d287410e1a3adc0598667234210ba1d5c13b19e6065c1db80d316561dfc3be83af074a0e7419483ab116617bc0be820f1376273438689ca916733cc09d83a5073a0ca41d580d316561e0c3c0877f075e390c18888b30e823adc3668c2f25723152617c13b032e33cc45987411d6e390c18883a5073a0ca41d5877d0c6230bc62d8c4d0e1610946294c2f8f02034c3bf86cd16561e0c1d783a5257122ce09d8cf31c860c441d2839d06520eac595877f075e084c62c488da7a61a1a1d5c1970f061dfc1d591931c860c440fd888d19ca0f6421084251862337c2c68b850efe1e0c672848f032e10548f08c8f1a1e4e2423a488d832e1e0c319863701663324385842511190eae0cb83b701a617bc0be9192827733cc0cb83b701a62cac3c1877f075e0e941ce813b1a060eac2f7817d0302083c19489bb145618cc51743ab99e604ec29b8197074a0e741d5870b0166199c21088b3065219ac61848b399e604ec68183ab0e821c2c0598633032e199c21088b316560ebc1d2839d046a30bc62b820f065246849f243ab82aa1e0c3bf83af073a367c1d5823519350eae0aa8cf30276340c3c1877f074a0e7445983290f3504ee0cb83b701a61e0c3bf83af073a04ec0c085ef190222cc11a8ced234233d41d5842b192e19c468c43aba3060eaa67accf30e824f92676c3af073a04ec459823501a6065c1db81810bde2cac1d2820f19ea30bc10086071bb532060cb8b2b0efa0ebc1d2839d016605543338633084210946848c8119da083c9f68c98885f083c319842e827733cc09d83a5073a0ca467e8d018622181471a4cfd8e8205543c1877f0f3719a4672442f884a320209dc13b08531814740413b8f020e941ce832901a61dfc2e683af0d961b34266813b046a46d4214842f0ade1e6c645442f832e01b406e8140885346d40698225230a46dc704413b8f02034c3bf86cb0d9a065c1db817f0bde04ec21791c8827705fc0698197076e17bc3c0877f0d9a1b2c59583af074a34048e4820f085204ea67ac197084210ac09d4cf39a563a22668c20503dd333e2ce836d24fd32fe1b68766997b134c4714b1196a603bc5884c9591de1d9a63fcba1180604a46634c798ace050a63bcc4d16ce04a45e446758cea2d9a5e7cb43179e04b45e24c75897e15b2638c091011e1ce2636c20503e1314647587e38fc6054257ec2191afd154659585511d55199e628866682771e0c3bf813b18c631fc3188c7c827707d43c1877f231a04ea55cc029033922868e084ba8baf0c540f94197a316175c2e6847d032e33f470843d3802a49ca0cbc3a5075e2cac5c2820f01a62bf43c187810c3a065c4508cd115720f4c23282011a824d2c6174ab991422cac0cb8cd101a61e0c3c08afd170a18740de8e791a9a37f40188201002a4d4a450c0d30f061e0457e8b85032e0e941d78b2b041e18740de877f114235347558dfd040200546368c6f031a18c455c48a1832e2cac45080d3170a2bf43c087830c3a06f463887f50c0a35046f3820125b931c642e88d498cf01a40534c6599be04a45d84ba58622207233ac12b179104ee3c1877f197d034e09d80d3032f39b474a413b832e06f40698b2b0bae17d42f985f708aa19d409d83a5075e2cac10787810efe3adc6fe8e5d087a08046348ba518cd04ee33a813b18c92ae620c88610ff104ee21e85f7074a0ebc595820f0bae034c2fa845515722cac09d4c658bea181472646758bee2cac1d783a5041e034c5958197037a17dc2eb85f508aa))) (q (ReplayFast.packedGroup 6 0x1143ca884d00922ffc1428987131233bc2ea81770bb201cc63f8bb1180e0f141e68e6308aa184431585ef10f61a842774bb182ee05e426680e4975f13dc25e42b982ee0e8c0bc82b917621d6c5d792318d821afc072521b808e093c6f68118975f05dc15c8bb1163e2ebc177852102ee2ebc3bc83a30eb61a9c5aa836102f62adc0b685d9075a17cc37c869111a62eb41298e01066e0cd45b692b916f920ae38e88ca857305dc5aa8361163e0cec15c8baf05de148441552158bb20eb4348482b8eee05dc0bd8ab702da176437d88d31c02092c1298b6d26fa2eb215cc73f163e0ae439b8cef1d5e05dc0bd8ab710562eb4318863318fe2db46a48d510092011c5cd861916c135262ec8d4902f60e8c1d6817900ce078410b482b82ee05ec55b81790c2a184c5b08067008e354215cc33b0eee05dc5aa836102f62adc58f816d0bb20eb436f8b8301de0b843488bad04a60c3c716882b057133be2e7839b0e121dc46775203912247d644284faa3c305dc5fc812b172915460bb8550961b05dc0bc8b0d02562c628e6cbaf025230328e5c1290b0e303a58fc17702f22c7c0948b12a3931de4177852124f133be1d187090eb205ec0bb85d9084646ec8db8af32392472c125825319de4df466d51cb82ee2e441d187090eb2337c2c3834517ea16741b6877502da492c5fa859d02f22ccc0bd8af30eea05b417582ef183e337430a8cdb093a18643438cc51176147c44d51c982ee108c1d187090eb246ec8db85d9075a1a443348cdaa38f38b441582baa37b03bc170930f02d546ee0bb87110e1a199a8dbc1770e1615462a88bfaa36b36fc8d0c4411b910c6618c8280a33f07fc0c6519382e205d40b78aab00b22d2a8c6c5a10a1501fe0b8817500fd462e28885930b8d46162288436a30708040f84f8183e23afe8e681909d6f00040ab80fe9d631a4c9f84ead86ae09541064eab8d36189c39e4c4f989e07ca754ccb50a9a4902752c437093e10e2751c6270d2a1d3439d4e9f80460f7274cc20508820b2a74ac3b90d2e4f7a744c60309ca307266cc01719b13a06015846b234939e640d887104e612ec1428e73899a03a2736c211137d399600281429cbb18ac9a74c9b86de068464d8e8c985f127c3509339185e132272dc3b52435396625d91f50e2d393637e8e498b4610da722c1cf0c3d390e10392309c7b0aac0724e3982f20b5c0844e3589ee0ad48dc4df387f237ca714c5d9260e17bc2f8845c9c4b05ec0534e2187f20182708ce111c3718243028e1e9c2f392c3028e5a9c2339dc704c6071c19381e6d486071b99381637f86cc9bfb39bc3028ea09bef05440b392bb0fb537ce0de86209bdb1f349594de78b3a0db40b44ddb868a1d1a6ebc5f30dfe18826e9c69904fd372e266828501c937161d483ad004a007c0f34dbb85ee0bc40dc4db3853a21e263ac5a118e932d62a684bc9553017c03284af1969085656580ef1551084610883a1042936b621f931e9b4f0e9c1cf82f1033e48f40cc4d9f80ca017c29284af032d10be12b825b085d3666129849d0d0d355e1778521022e355c05d4d7f811e0da40b54d79892e15f44484d4d85de1be26a0c03500563c0a695c54d0975348e105820902a9348625c8d1da3960f2268bc3531891344e315922c913b22743674d1185a206ea687c4f709713436257861e9a1712a49de4d09839a00842fb9365033e329c683c1b906ea0bc40594d038c06067a680c2f5037133d667a8d0108d611bc8834d01a22e119c8864cfd86ee1dc20cac195036d33d67c28f7f08ca3e02679c7370e7a1a543ad4cb18b4232c2678c43f078d33b62fe866499d715249944ce9a7ba1d1a0eec02103ba067a672c021039a06741a7819e99c716ac3b84cd987fa0f1a651c5491945335e2d185a7099533262b193389983075c0db4cb18a4a0eba652c46b0839328e20e92070979326e1798c8a9923117c05780a8991709741a48154990f073c3104c8382f605e401081cd00bd3206012817702f24852639c877097131ae8e584ba98b70fe40334c578652050262ac6091c0d30c601380e2985f148c5c2c5a7032d2cee39682829657158c21b48c38d460a02459c43d083120be351827e8f3701ac31584368f0716dc2df85c10e1a0d8c9d347818a0e1a74263477f86ba0b74933477d85d21aac37c46fd88a24f2a35bc3570cb61d622edc2670195174e30885ee8ab308149b392b703dd10be2f0861c8853178c30e43d98ac60f4e35084c88767075416181b8816702cc6e243b181661562191c0b306450ebe0598c86874b02cc59d439d81664992198c0b324d50cbe0599274832f02cc2ed415581660eca069c32f072a0cc2059c197016618ac1d88197016618ac1db80d3261904ee10083d2816704ec349813b074a0e74059869f065102ce67983d902aa0ebc09d80b308521a7c958442999e60f640aa83af01662cac09d8741062210a21d7cb2b0d6e3aaa059c3d902aa02cc595877d075e0e941ce842f1d5a18cc62d820f170a08d471285cd844a3242217c7810efa0f6467581550dfa12d46798b2b0276065c3a086a90d5610bc66c8ca500da03740a38537238a10a634f8e3c87b333cc595813b0f061dfc1d2839d0d3e0ca41ec84291c7a0c443cd8b2b085233cc09d869f1c7a0c4437e86931d5a0f641d2839d06521e0c3c0870b238e) (q (ReplayFast.packedGroup 6 0x2c2428a852116a61b745ac4217832605dc0b0815d025e05ec0968aab242a2d5c24e82530ef605e45848cef02da1a9c10b8b5b0af20cec3a388eb1136146c28a852116a22d4c5ac86c30dba2d1c21182e70f05085e1d18759032605dc0b0815d025e05ec0968aab242a2d5c2ec83ad042e33cc315845904262d3415cc075179d085e0bb83a30eb21a540bd8aab093a251c0bc8b09128a05b438e85ef0d721af45a88b590aea47220c9c16102ba04bc0bb812d128e05e44a285cf07460e6c2c5858f0b1a2d4c2118b4f0ee21b8c10b862b0bde1cec3ad86c50d8e03920aec17b0bb20eb40ae8ac3032612743488bf6832717641d6869102c22c340c991e10a4205b40bb815d169215ec1bf82b90846163c44d88bb02f62b0c5fb86691b310ae60b08b0d032647840bb815d169215ec0b682b923910e0695a8118857305840c991e102ee05745a4857b161a162c2a1858d17e62fbc290897312ea173c1d1839b0ee21b8c10b862b0e7617bc3ad86a70d8a35349618bf0842f173c2ec847c83270dfc0ae816102ee085c15c81930b16163c5f986dd08450dfe0ae897312ea33bc0bb83a30eea1ddc69684230c222fea15cc15d02c22c3428d851f17e22fac0bd8ac302ee2d242ec807325b22fb210bc17b1586127424d8bf70c262faa0c9c16102ee05745a4857b02f62b0c586816d113620fc2e388eb100a493495a819317ee18543098bbd17d60bac5d8419382c205dc0ae8b490af605ec5618b0d19de0e8c2ec867f04a60ae4353875b0aa2223c318863317da2f3c1bf8bf103262f841738bb125b22faa0c9c3a30bb20eb410b845d0bee064c1e6861e86ff05ec56183a3075a1abc5f082170306064c5de804705d6071a15cc17b158605dc5a483a31bb62fec3ad86bf0d822fc45f082e7176248f20aec16102ee0e8c0bc815d0eb60ae491891e0857305dc0b0812b242a164415c84230eea0e8c0ae875b0d4e1d64679862b161a0bbc29085dd0de605ec0bb8ab1172612740b685d90c361be4468889b0aee15d45c49199171905760bd817702c204ac55892151726127412982b908461dd40ae8591161a33bc0b685510e6e15e475786330c622d945c4837f23c20bbc290883711361d1446886f886ff05ec0bb8ab11a9235440248047170e18645af42b982ee058409585d9075a0ae43488b92857305740b0812b0b9e05dc1cd877106fe47841c08579172e1c7415c438182c22c340bd817702562ac424e859102da47221bfc17b02ee04ac558849d04a61dec2c88b0d02da0e8c0bc86df0dba2dfc0878b8f01de0b846ca85150dfe1d6c6ce93790aa10ae60bb895312a20e8c2bc8575172e2e3435c875a82bb05ec0bb816102562ac4586838106da05740ac836906ce108c5b98b7f242a1b7c5c991e1093a355c023923716bd058615c85d9075a05843488cda85db167465f416182f20ae459982ed19ba1484177837f02ee2e440bd8af317ea05b41d185bd18ca1d643ad87d3029a05823e9ca2714522fd40bb836d1056108a0b0c161093a094c0a7c14f106d058612981608b7b094c29082ef068a16f40b0c16102b616fe1c98bb7022916f61a28587093a094c29082ef106e05642de42ed86fe0ae40bc8b3302ee2e440bd8af317ea33bc0b683a3177e0bb417582e105ce307c6578ca10c2a1b7c66d8423093a16742df875b0c32319466285870a3e333a2dfc179166605dc5c88bf502da1a9c36186c119aa31942c0851b19d10dfe15c8a2714522fd4677817707461dd43bb8d2d0846184463242ed85722f745df82ed02f22ccc0bb8b9102f62bcc5fa8cef02da0e8c1d6839324ce4acc5db85bf258e20046628989183e011c3e98cd506fe1d6c63286130b0e223c0e38cdb030618cc10b8c5293130ae45ee8bbf05da26225eecbf502ee0db41b384230dbe32ba5dfc17705722e445fa83a3067e0d146508bdd18c926260bc8b3302f62bcc0b683930b7e186466245bf976e147c5d8437f8d4e1afc63285870e8d0bb60bd8af3049e094c60f861519b50ae6677817b02da05dc58f82b902520ce456682ed0b6216fc28a851f0a4230245ff8c0d06fe1b7421183c50f9e38041278253177e185c60547cf85d618645df43c591f61d921bfc17706ba0d8c5f486df08450bb615c812902f62b3419c8b1f02da05dc1bf8bbf078a108c90a8c0b0ef626241ae8be90dbe3034175824f008e05dc1d183ad00e22f3c08c82170f9e060c40182ec93130bac90d43c5963e0bac0bd8129159a0ce40b6877506c6486a1bfc2b9025205ec5668b1f19de05b40bb83a313120f141bf82e105de0b9c5f48c0d17ca1854605849d0dbe108c3708c090b2a1d9447c889b23962f76360875a878b0ae409483c506be0d745ee8be9246f06cc364c3ad073608d2308c82b0eb50f1615c812902f62b342ec83ad078a094c30843c5857204a44c4817b159a0ce458f816d25661f345d88bff078a186460643c5857204a41e28be5163e05ec566816d13120ce495987cd17622ffc30b8c0b1c02220447683a3246e1d6c35386c9180e160491e43c582da0ae4094898906724acc3e68b1f078a046291ec11900e613740208045266948de15c8339025233bc0bb83a3075a472c607888f0e8e1aac3198be525a22f3a5d8c049023126263bd87791816185460646118d22302a1e2c2b902522c7c0bd8acd0082) (ReplayFast.packedGroup 6 0x17bc32186451312314a05cc54302ba05dc0a28dd502ee05141888dab01721c340c080df0bf20eb41cd8dcd14ba1bfc37582cd1b5208d411289e3192e19042f740b98302037c2fc86a702ee0514694862f150e2ecc2f780b90fe2347a05cc0df02ee05ec3238649017233fa52ec177028a37342e683111b5606042e785d90e1a2a8c2f783b714fe11f43378a5c954705dc0a28dcd01be2ab455181e90ce231f43248d18955b05dc0a280df0c5236fc20d841d0cde01cc5d64aa3875a0e6c431879703de2a8c56c8234954705dc0388b788b9b037c0bb8145144e338466d8a290bde18a46df8dcd0ce219bc8eb454381be17e40bb81451baa0ea41d183ad07361a4c5518dab03022b6c6d48ae30b9a1c2c2a185ef0c5236fc6e682350a9208946478aad1b85150e1d483a3075a0e6c1db83b90a852bae00680a68b9b36a41d6839b1b9a08d42e64ae382ee05145518dab0302375434980df0bf20ea41d183ad07362bd40bb81451baa1c3c3888adb154636ac34983a3155a36a41d6839b1b9a08d41128c9c95b705dc0a28aa31b561a4c56cc2cd05052a8e0bb81451baa1a4c06f83a907460eb41cd8aa315b60c442fc83b70c524f7c31483b707460eb410689bb0bdd2a8e0bb81451baa0c440ae817713121a4c06f85f900e225445cc89530e162e5c32385ee931305dc03a86bb80e22e220aec177028a37540bd83a315c605744c4875715b21aec34c8aa31b552b660bb81451baa2b8c4c48ad915460a046d54aa382f605dc0bc831115862a8c5588af715d616442bd836d067e37dc077884095b30e8c0bb81451baa05ec571815d0eae26241d68aff1b560c446ef8ad895ff037c1d18177028a37540bd8ae302ba1d5c2fc83a9075a0e6c0c08aad15eb370c2a48dbf076e18a42f74ae382ee05146ea817b07462bcc58083110e1a36ac57f87a10ead26260bb814513122b860ff8da495b736fc2a487d11b852ab61408c49099126261d18177028a37540bd815d0eae109e0fa83d182fa47920b0c5cf0bb2120a0aec15d0e1e1c2c57b415d95ea1c4458340df87a205740bb81451b9205ec1d185d9075a084c10280df08b246d456d40df82ee05140ae83d1075a0e8c1098dc9040a05ec56c8ae1084e1c2455683390af605842c8841501bd109e0bd83a30eb237543878ae287a305740bb81451b920f4421d91a11b7e26242138d2f08922ee46d8498988760e8c1cd8437086618ac3ac8dd519c637240bd817707460eb41098073040a02e45b6870b16dd109e03580b11aa50f460bb814502ba372410285d9084e11641d183ad04260f42456c17b02f2078402f43d1884e05dc0a2815d02c2176422e8989115a2d9403783d103e220440bc8b6716450f460bc8b2300460f446978049189526260bb817916da2c9c0378989131a07bc4088b7300460f44697804918b92dce0bc8b2716cf2d4469780410f212d460bd817915a71034030498982ee2db40378d53011e02249c148ad82c216441b0841502ee05140ae8dc9115a354c0b487e9111226248f4898d80d605ec0c949898af21c3c2aa48ad82ba05dc0a281611b92023c0f78809114618fc38788ad0c563752457c1e1033922b60bb81451baa1cfc44fc69b0e75109e0ae8177028a05841d183ad04262d9c6318c4d0af616441b08339113e109c1d187591baa1c3c634489f98e220ae0b487d38fd21e0e8ff81508e73173c1cd87708d8f17cc37f861a8c2317cc37f861c842f0b340dd416182ba05dc0a2861102c2085c36383b70e3a0e8c3ad8dc9075a20ac46b8da5041e08044b446c782ee05140ae8dc9236a081439c42178c22085c0bb814502ba372434d873b0c56081436386310e730e8c2ec83ad08b2084c5e446e388d608a439c46c787460eb41098bd28d8b0bbc290927a8cd34f6c0a8416182ee05140ae8217074605840bd83ad0cd22b4c038821317a919a63348dcc8c2305740bb81450b9e0e6c6ea86110d871dc433ec67d0e1e1c34608467d913e2fd2308c177028a05746ea83a30eb2173c1cd8c0f17f61c443b88c188a87370c2a48dbe842f05740bb8145074617641d682170eb237543488bf718161c3c609421782ee05140ae8dc9042e150c3ae86c304323734308869b0e7e19f439d88ad115e18ac43087971b7e501420c46c38d8648545ef46c3874617641d686910d862fda2a1c21702ba05dc0a283a319e61cdc315873f0a851b0e0f4821317a1150e6df8dc9236a10648f3885a842f05740bb8145074617641d685430c2233cc348862b042e302a308c5d9075a1a441d1898b131a1844609454382ba05dc0a285d9075a1cfc3488c0b0d361cec31582179b7e105c22c8c0482c305dc2ec83ad02c21a445ab416182ee2d545a4814502ba37242ec816116b61c3c3188dd5169a1a6c39d862b08b1064e10c80a482c305dc0a2815d1b9a251c4a283a30eb21d6c415866916b905760c9817702c20574097817b025a2aac90a8b57093a1dec4a381791612251467783a30bb2085c3ad8b5b0af2150c211873706c63abc75c86310cde2d345a786bd0a36145428f852116a22d4c5a58b59079a183436c921d08a91af60b6927e8a8705dc0b0815d025e04b41d1875b16b60cec2bc819302f62aac90a8b57093a1dec67785cf02da17641cd877106fe1a6c39d883f0c564b1c3a4863108b22d321bfc17702f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0ad8b831136210c475838516fa09e42f7430b829a0c144c6866702ee05ec55b824b16da037c05c8b9104a620ac32a8ba10b060e1c31787cb258e0c2c3a443c582ae057c3ce8116860f05dc0bd8ab7049e2d840bc8b130092185c5cd430582ee0534364842102ee05345c880b916aa0d840bc8b1302da0e8c1828709060e1d5c353873908461dd441686570a420bbc9bd92b2860b05dc0a68b9101720c140bc8177029a2c4c210817b156e0f140238b6100922e6c30c865705de1de45c88b5506c225744af80df02da4acc92985c30c4e192438d85d28c933aac06f45c382f205dc0a68b1316c22e6c30c865705de14841d187570d4e1be21e2c17702f6053455b83c501761eec4778ae517222d541b08179162602e42e186571aae03bc078815b17062eac3b286e70845170e2108177029a2e445aa836112ba257c06f816d0b8619341c98337066a2db45be86490cb222f436b85ee8c9b05dc0a68b9112ba257c05c80df0ef61dd4696882b0846189c38d864d0bdd170e0bc8177029a2c4c17082e717062df436f88bc88430f140bb814d172202e45aa836102f62adc33385c30b5e160c2bf8c7f174e0c2c21084230e6e1e1451480bb27fe1eea514c17902ee2c4c0bd8ab7009201140208b9b266a1f3e1e68e628f0b05dc0a686c996aa05ec55b83ad0736021c047823916f110860bb80b90cce170c2c18c7f029a2d540bd8ab712be173c1cd8785011e2de436484210ee11e160a681770cce170c2bf8ba70172160c63f85af17220cec3bb83c516aa0d840bc8b1302f62adc0b691bd17061b7c32b82ef0f0a136405d803f0092474c5cd45c38cce170c185c7090b9e0e6c0bb80b90cce05341858b908b8705dc0a68b9106761ddc5aa836102f22c4c05c80df0c5e05b43a488e111da23bc70082e105de2e0c32b86df084616743b243c582ee05345c88b5506c205e4589817b156e02e406f862f02da170c2dc8497093a31fc41586550ca2199c94783c50e9223b470082eb05de2d84361c6150cad0f1605c85cf02ee0e6c384830b8e1a053e3b88422829b02e40a683c50d860c2c0a746c382f602e40a68129159a037c3bd87771056303c32886c2878b05ec05c814d02522b34129882b01be05dc1258bcf0caa1b0a0a7c0b9029a04a419c8b1f02da05dc1d1814f0b62145428d85210a3e3024603865717fe1b743e784231c020f1438491bb0d7e1d5a0a7c0b9029a04a458f80df0c5e05dc0a782e105de0b9c5f4865717ca1b7c21188bd0cce472c8dd888f11c223bc3b285950dc2302245ec0df07461b043c9ceab0ead1b0e0398c02829f05b40a683390f263804476817b017204a456680df0c5e173c0bb839b029e16bc0388073179e31fc32d86670e921c24361479382f602e40a68129159a037c0bb8497093a31fc41586418caa01c45e745cd8b9a1dc22dec6a10bdd05360bd8af3029a01c4629414d82f62bcc06f814d04a616f20a6ca490cce05ec57980df029a16f666d8655145105362c38777029a05ec579817916662fd405c80df0c5e05b40bb85bd093a195c5ee91e3117a22dc700879305c2307c32086190dbe3314211851f0b3a224a524c17b15e6037c32d8a2980e6331a0a6c14d0171278e3a5849727b91cbe129849d0e5d26360bb817b156e2e4405c80df0496094c5b686531055262632891b69183127446091e2905b05dc05c80df1d461ce42118b5506c22c7c353816d060e46ec18986c116fa0b9c9339243052120ae0bb8bad0252302a3c9c2eb029a380232bc0b90cae3372333c0b902ee199a3b0c3630ec91d7e0948b7c8caf05dc8e64641817205dc6578be702562dfa15dc28d0f2612e215bc179021502e605c85d9056e190415d8457076a108215dc177028a19046df80df01723a8c15d869b0cad0aee6e885d5076a0ee46d884ef087e0aec52446578172037c15b817f2449190615b817f01be02e41db85cd8d364892210c69b01be189c39d873d02fe0f4e313865725d50aee1d483a3075a0e6c26684d307a6370a15bc177028a381a145c71b260d05763028db681730a2c0bb81451baa173c1d1839b0ee2057405c8757056e17342108711057517366e685cf02f617641148d530156263423e42bb88421c3c64e42b782ee05146e88dcd1a5205b40bc82b71b560c442108b3319be33841b582450ce208943a18cdb1b5206dc362861519b90ade0bb81451b9a1a7c15b8c99044a0a0c1668da8856f05dc0a28dcd056e08a46a742b782ee05146e6875f0ec234a40b68179056e10845fa8b3319be09141128743237a36a41668cae856f05dc0a28dcd0e1a325c11285cd1b510a2e14583ad0736173411a428b82ee05146ea8dab06221ce405c8dd107461d5c0ae8219075a0e6c0bc8dcd047208d404381a3056e20ac2c7870b0ec22e5c59a8bfb02d215ec32087e90fd6203c8ff882d23520aec137828b02a10aee07782e1057520ae0bc8b371056320c6978047039e3082415cdab1ba20ea41d193d91b49190603881ec856f1ce415b8ce08b9b1a7c56c430d82f62baa15bc177028a37541d183ad073605e43ae80b90eae173418683110e1a36ac59c8c0f0b3a05a43f5882d046a068c1668cbb05c20ada2e6c177028a37445fa8b9119be0db42ce85870e8620aa05cc6930171150e12986848173150c06f85f902ba02e45138a290b9a) (q (ReplayFast.packedGroup 6 0x91c34340df8ce61a1a05cc5a50ee102263988328808b0bbc37d40418b9e05dc1cd80df0172011421180410ee2189c44f404182ee02e40228423029a0104097812d01be25140bd8aab128e1ce4313871b07a617bc5a686590571011604480b9029a0104096817902ee04bc58482ef0a4205ec555877901be18bc0b687110b1e0d8c0228b5b0af20cec3a488eb11da226c7008497093a092c5a68b570caa2f3a022c04106c6053404480b9025a05e40bb812f16120bbc0bd8aab0ef2037c317816d008a15dc5a686510cb62d5c5e783370e5d011606f80b9029a0104096812f008a0d8c2c78711011205e40bb8b090a421de435e404582ee05ec5558497093a2d343288b56808302243bc814d0172037c0bd816d02ee2c3429082ef021e3a8c020812b0af62b0c39c84230b1e09e40a681770172037c0878ea3008204ac39c84230b1e05ec561857b0d4e022458685210ef205b40228497113623446a64045829a02e4020812b02ee037c0878ea30e72108c2c7817b158615ec0448b0d05de14843bc862f17da0114320817b158605b45fb849d045501165f5817b158614843bc804702b62ef2020c0df021e3a8c05c814d161a05ec0bb8ab1029e01240228041170e05642bb85750a7a2e2499a87cf171905660a680b902ee2d240bd8ab1161a037c0878ea30e72108c1b685910d4e022417785210ef205b40ac824f11a2234c44d8e01092e12745c48b930caa1944947424f8a4235320acc17702f62ac405c814d161a053c0248b87008e2d7c12986171725053e0bb80b901be043c7518739084605345a4859102f62ac43538089161a0bbc29087790c5e05b40a781591726093c1c3824b16ca19543298b8913c61542127c17702da2c340bd8ab1169216440ac8b9306da0e0424b837f13122e220acc253093a0e020a7c0b901be043c751814d0a7a14e43e88ea6821f05ec0bb814d0172043c0958ab1161a037c1d181590af215dc2ba85390aa22e245c687570c8e053c023838b16bd053e06f80b9029a043c095817702f62ac40a78b930c5e0c14127438b82ee2e244a9895102f62ac4024804500822e1c99a85d3079a1a84729424f82f605dc558849d04a602ec57293c882b305ec0bb814d0172043c0958ab1029e2e4c2c88089161a14843bc80df0c5e05b4460414f82ee053405c810f025616440448b0d0a421de406f816d0722053c5af824f0b8e4ad40bd817715622c341778521023201240ac424f829a02e4087812b02ee053c5af817b1562126c0acc617170d053e06f80b9029a04ac1c8817b02ee2ac42c88089161a0bbc29087790b9e05b41cd838b092e2e24328855102b21c24385814e82b304ac0bb817b156205b4586859107220e2c24b8b890ca2154432a928f008e093c317837f0e92056447387cd022d0e460bb85790aee15443288b888717011c1278381878a171c3e180ba86ff05ec0bb8ab10c5e05b42dc849717121954328928f0aa238044768748821f02e406f817b02ee2b0c5a4810f06fe125c24e8bed0c822fda087c10f177a05ec5618089029a02e406f85cf07360e0424b849d17da2fdc3b886430ca2227a1c0cb0d02f62b0c0238177169215ec4ba897305de14843bc862f02da0e8c1c088ed0b8e151c44785510eae1c6c912410f829a05dc5a4857b02f62b0c04480b9161a0bbc290877901be18bc0b6810f0846163c13c815b17d50dfe05c814d02ee108c1bf858f169215ec0448b0d0a421de406f862f02da0e8c44d88eb111e1e4c2a8437f87461c243ab91b682b705ec561816d0c2e056a13cc049093608ae1c085c6821f25d44b9810f01bd056e4608bf6821f173c1cd85cc811302e40a68089025a05e4095817b15862fe44ba897301be05dc0388073179e2fb432d864b1c52154436b86db0db21a6c33e8c2b021e3682044c14d0172037c317817b02ee09e4044815b161a2ac41bf822b093a126c5c98613170d08ae0bd817715622d7c023824f045602ea1bfc17b02ee2ac45a48305810e02445c585cf0bb21212115c17b02ee2ac45af8047049e0bac3de8ae50f9a22ec3448b930c262e1c28f811882b7053405c817b02ee05e40978aab16120c145a082eb049e011c0ad8b570c26019c5a58d4b0a3e126c1bf8805038a08ac05d87bd04771f3408c422b834605dc1d6839b010e08ac11d8b4486ff05dc0bd8aab093605e4584851f0b9e176457288350176100c043846f090a2d3a0adc17902ee02e40a6812f161205ec555804701be18bc8f188b1117623bc0ad837f08460c1e388876082b72edc1758118811302e40a6827901be18bc0ad8619060e05ec0b68177161a2ac45a48b93170e16443bd8253093a478c28f804911762b9441a889b017610142bb857501120c2e00d92fe860f053405c80df0c5e05ec0b6817702f204bc5558b0916ae2d2c3bd8253093a478c28f8049117622dc57288350176100c202803700361e544268305112615dc9a64305829a02e40bb858f0b16108c36e8b5284f305dc8f0812f16b1056e0bb815b0c2a2e520adc14d017205dc097861516b1053605c817b02ee05345c88ab7060a093c1298b6110561b0c06f814d060a02e40bb8b9102f62adc129882b060e2634333824b16da19545d08583092e193c322824f16c209145bc838b07222d540bc8b1312ba257c317816d07361484185811701d6) (ReplayFast.packedGroup 6 0x7d45f051cb86220b2a672cc8319c92bf63cb882115f9472634991b6a37b48040b591bb8f3e23ea8dbc6ff0da142ce6958871216621da8dac2a907a2067c0fa863f0e7e186436751b1803630aa8d0c693233f1bfc374519d8a9e106a115c6ff034208ac36651998c56483a672cce527a2073465381b9033e09541ba8dbb02a9462e18890449a0f4d940e7819f1a0e067207bc13701ee09d28c2cdbb0165460e1bb82d8a193218c20d50b3a322208491550558e7e41522dec62b0b79415614286d2884f109c1654fafa31200e48ec4f438c0e455266ac5f719a93afe2a5843d170d2fd601a8bf49d730de46714aad89a62ab271ec179074605dc1d485d509de38f2757d1d923b53a9e1878afc9cdb1dc43784e53856a4bd2726c30f1c0f0ad49ab48558df621542014ddf840207ba6cac5f11b29376e98183ce9aaf17c46ab4da788d645526d0c0fd04e12e1e5c383ca9b3b15a421b4d958be63eba6bcc179074605dc1d48e3c967b07fc59e4d578be645726a7c5f1229535362f8909c9a9708045fc4d49a192181c8944bf58f222fd26a0c03925fd34b65c783ca9a5300cc68fc2292705347630391169a33181c8864d09a21a181c85f4cff826e03ec13a4cf38fae04da677c37504651cbe39783ca99d3181c84f4ce18c0e40ca66fd3fb0e5f1cbc25d4cdd840a2f8266dc5f3229d33562f990a0999f08045f04ccb803a2d1a663c5f322c133160198794997f1bb41bb8ce29977081c9384caf8a964672650c26704ca018a64ec43d18e1326e46383ef0839219e202885310cd2fbe2fa8bee99330804243c30f17c2121c8d74c7d8be231f264bc31103e531fe2f88c7e991f0fc44634c87861e4e7a63ec5f718f931fe2f990f098fb17cc8594c738be217cc8b64c718a964824634c4d307ad3196302916e98c718148194c5d89a6307a629d31d0109313e2f885f32245312e00c81ff232931261fc8064986717c42f9906c985f18148814c2b88924bfa610cb6f061e2fda60fc3f507da348260cc05f190a0192609c72f254130468d8827283171fcc0c54c0f8ad21cea606c03b1f95302e3029070981313bc0724c078c0a4472602c03b08de08a40ab8c4e980715a421c4bff8c1241fa44bc73f112d2bf657e81f297f708043fc881117f348fc8d14bf7902207c25fac81125f92fce01b879097df17cc2f8914097d34154187910497cf18148004be58c123f723e5c8890f952f8618781f097bf075c5d84bdd861e2f560eb81b9273606da5e9d3f727f52f3e16181ba977f18245dec60521a12ece84b85fb21610aee26982ba97630b5c0dc4bad8c0a3e3a5d5d09f0c0e41da5d3c82111bd2e8643b84ba91834c4c4604b9b807613dc44f4b9987fa134c52eca5d07911b6e2a586da972b152c8d24b938be6455a5c8c5f122a52e3e6658846971b0c549cf4b8b8c0a45e25c4c25902a92e1e9ba8846970b055493485d50a152e0e2d1857096ff152c9054b7d887216842b74b7b8ee21baa5bcc2ab06a2038a5b9c14b02692dbe01d879096db0d1c1554b679a1e005c1fe8d1c96cb1d0438b4897832218fc44b87f496c318247ca4b5f861e20843ca80fd04e92d6e9aa827296ab18147ad4b4b87fa4cd25a4cf9b09a63e525a3c30f04022cf693982ad10812ce618787f0966f103c0314b358bbe1774373873d0e660d3490f4b3386de0552595c1d703712c4e1b78b128ebf2cac3af8b47025a2f923afc12f0ebd2cae5bd8ca102562f82593cce30dd52c7e21c8ea517092c4e1b881ba961b3d5c7ad84651ea92c1e7a1830f1e792c062328fa095ef05e457b4aff9f0a0a347d84af782ee038257ac84d07952bce12c82388fef0fb43c84623831e188c3fb4aeb8c0a3e12572c3790ee1234e3cf88d295c708646194adb8eba1baa524c7fb1042292256cc28d14912ade0dc860f0dd92ac63028fa8955b152c18791c49547152c20d4a878ff229fe40f8a499492063a52ec849237e343a15dc28d003a12e415d886f0fe621140c8863727f529260de93a104e128a63028fb093c70b3413f498d90ee213425c83eb079126267bc86051ee1254e4a98f7892bf1ba467e86ec915b22b47af49538c123e62460c7f9031d22f6277852f01c122e63038f98915b181c7b5489f8f2a21dc463488f8a961072028c11300a121ce2b183d3185e10e2421c7f3103246ba416c54b234d20ae4398d2a900b0c3c9aa91ae8fe3080475f91828f9f13c415686f30dd91ef638186e88f3b207c29b884b086e1e4e21d93fa8f0b15bc020477f851a1d86189854d23891ce612d82328e6f038490b80e88e5f14dc3974731807613dc3ca8c728e5f10ec21b46db90e612ea36cc17323791b260148b3c8d8b1dec46046c382ea1cba35ec1730d8919f60b78cce8ccf0084456465782e64722327c48d231519360ba8d788c97180464d4649866a1dfa322c1731171190e34b933a81bf091c06f46418032467a2edc2f31b4d174e2288e4c8b9b05f473645c380264b8a2a8c7770fe1011629080448a8712742a145478b0e376a29ec6292309108e2ff802709da498a210c0371a810f4e3158b2a878b17dc64343918b0e223a1c5c37510850e1e6418d08870312c42ed437f8d4a0a0a182c60327850ae6352828084f31294063422b86ae1d620adc399074e0b620acc2d70375053e34f82cf04fd053612a8232821f))) (q (ReplayFast.packedGroup 6 0x4262409c2270eba238c84c881321a60e1c7908017005a0c3c3c5919103e6332e10c936496bf00246834813856a0c3c7268011002e204c79048e3844e1d7407584b5003a393486988e3229e2d1c8a5874d0fce133498647e78c4e1f9a471c01d1c9a434c18784d3051a46bc402881f103200b442588951e420f2435a81d727351f3e269828d0d6a12e43e7827091af07fc420472f90ee2134397475d876e18ac3ae887b02fe235c5d583b70c561d7443d817f0be61a6c00e88e3099a46dc98682850e9a39345a4cb3921ad238e00e83b70c561d7443d817f001617cc37f869b01d612d43f38e4d11c6383486b843b241e10d415691e5074a1bb23f3c6ff0be61a6c3a6930d1c0a0a143ce82ad0dd61bb43b585230a151e7600e827124da207c0fa884b0f2619923aec7e70bee17c43ae879d09a62d223cec75d16921e7484e801b0892238e1e588e316be2132663c01f1df11e7600e879d193220140198f968f3b18ac035830f051a47143ce91ae9693355c6658cd495b721dc4268cde8fcf18ac1db922d02fa05fc3aed2f50eba41dc3b0c1ff090d1d7601c8bab0e2b0074402460b83c221e227ac6ff0d260c4c2a68d2b0ec221c443b828511b2208470282750e7e0ab456d8714857703dc968422789ea17dc2f985f10c16089c85c9181193245f2113c60b09ea17c42f985f722ca428c269801d044e0aea305c4f50c1617cc3ae927f09a6331a3aec75d09a64582305c4f50be617dc30590990efe453a305c5f30bee182c25a87e709a6355c66a8201003a34a4741918316911f9e91590808c17181c83b877f21b513d627a916309ea1f9c0d183130a9a49fc26684d31cb20c4c2a68eb51d663334408881f11ba182c09f81f304e609d438c8241067a0dac15892b28fcf0c4c2a6875d099a134c72c91608ebb0c4c6958877104209d415a90d889eb13d426684d30eba43cc8a883b702fe459434987e7236e18a414282a922be428c00e8b388ebb13d426984cd0a9a0c4c3ae914f1cb31a4c8db930d050a1cfc1398ba70e2d334e189854d19fe3b523aec26b024e396466984f101a60c4c2a684d3099a439c008801d23061d740ab92050e7e4c3473e518382fe2c161db8b04a1cf09ac0938e5919a613c406983130a9a134c8738cf30ebb1d747cd50e782fe0edc266806b001e3a0c34987e7236e4c343148e8786a61d62741c3130a9a134c00f8cff1e51396630384cd01d609ac66984f11cb21a4c37f91b70dda1ba417891829cb3134c86d44f59cb2439c9158227003a005c279d0a3070e3caa113c4f509e63a1c741830f16be21dc42684bb07960f2429c849311261b54201926b1022207c5f081f304ea09cc19e8241044e4902915c3131a5621dc410827501fa4b42879c60721b9439e30390dd0a9a0c4c69588712322236438c86770bad396672c83b719a6454272cd0811cb1257e37f86c70c42099434885cb0ba2142c4af42bba2ca0aec8af5081a4f612e272cc60721e639642f3800b2102334c8735081824e12d48408bd3087610dc21a85a30add43ce25c8877104221c48c890e5804a48aa83cc31301ed396630390f321ce41e42a683130ec21dfc72c828521ca1cfc702c6931c0943ce30384b910ee049c25a9081003a34845e98cc507f210ec9da90f327861bfc36391e51196188413292eb0b9615bc219806b1ee143ce3bf82bb21e54f0e3038cd321f14ed63148eb1276942063038cd321014ed686d877f21b948e63a69238a56f4adc1e553a7806a3d1a690c01d1a4136763158d9c980718ac60153a18c0a438a9a6d34d22214e6e1fc86f30c414e663c88bfaa44746448d49222a713148c376537b85a608c40dd40ff82de05cc07f53798c0e456a9bbce7d21b54dd6254934ea6bb06ec37586ed0b522b929abc1bd0c3d4d4e310934f84ca1a42635cc6b26b54d363029128a697181487b533b8c0e458a99cc871232207fc09f53298c0a431a98fc3f519694c7631488caa42f182430290f4999b47043ec921723c5204e42081e126ed1d7634986ff0dda1ba465f82d30eba1dc440985a50cf23332986c6930dfe1b2a981ce4d21b54bf63499055a352236c82a8272a5eb4bd48b04e7da14239f468352f58c0e436a82ad0550e2d4bae3148690a5c7232c8b052dd90e221dc3ea92150f294b4600d8794a587453430390d2a58315348a852b98e9a197295bc1f5256b10ec33252b184c60322957c0330f214aae1898e06a5530c44019928f84524772945c695244949fe695927ba3823a9a93cc56d008149d60e7819ca4d7005c9605269904203da933c7911d4d49963ec91c10f22485c0168f3aa4bf00e40198f769c0f00e47034e4d80723932753c81f10223a9a67fc02d26ba1e3c95087d5235233fa921d20904e549061588836a47f10fc0ff82caa47b0c449ab52378cf61c62918c5490622475a90fc73f0cc92ab61468aac8eff134c3bf4eaf8c0e45e23c2c03506223aba195c39b07460cac3c24e818a923a0290ec54b21cd486e2d48770a42f153418a8cb5242b03e409b51e1a3c21e3a907c20124bd304e6099334a41709b40c85209850a46da8f4c54d062633ce019815719e61e3a8f3c5e50dfe497438e86cc997f32fc3744897850a225a8f2c6ff0d8e1884132932aa3c7006c3c851e18f8e0412669c3150a9a32d46698871232219dc0f951cda322) (q (ReplayFast.packedGroup 6 0x101c30f50a58b4a065a816d0a5206a40bc2a4902ca14b42ac2a7854d2149340e0148d02a19b438422490cca07f43dc820854f21c540f681e90ed207e153c86f503da33215342a4903ca333487482251978d4a13228bfc41f0ae143ce82081571fcd439e28382cf0221439634f82cd0de142ee19a9026a1031a9413f50798d3e0a0a813c2e51c593ed613380c69e77192c1404efd86ea096c0aa4ebf8cc2197475ac3570ead3ace2918b1e9d0f148c2d081969a27344c9314e838952186a73ec5e31cb31284729c4a30c35393652985cd1c1f18cc5274e0589ce15aa6d6c43f083536863108d9d8c3609949304d258286034a690c5a90e79344e1f18cb10991341e2698d2099ff0bcc0f34ce98bc60bdc17d862093e327c44fa83e513f1339e9318ce18a46065a66fc2071379336e111822921d533564f289b30c6627a2669c17f001d33363da8d24998f07846d940f3803603ca397c4d30e5d32761548e8c81e71824079817d03360edc303905d004a32ca279cea508b903ce3048ce901e60ad430384f30c5618a48ad916304024f3a279c00709e60edc30392e281e7068c30480f28db30d9c36c4a998b362a62362c1750d891b0e3bd86c298d7006c6d6467d8eea19f22dec3b70b7931a61db8d1298070edc8cc48738c5621ca5afc5f716bd2b6e2f98e04907717cc98647ff8d3a278a06fc48f01bd174e31485d28f9701b46ce412180da300a079cbab01e6070415a802d24d6381c3fc87ff263607a40d841058c0e3c9a080c2f9055503ce0cd80f3001601b40358101204e3d440ff8d29208104060cd8ce111c60a147038415076e066c143828d0c0e0c4408084f120e241cc46585f323cd040601c878f0f8e1e5443b82b503364a8408084b9020a134426785910aaa1f2c08c40f3876e03cc00740fd8abe10e2079cc6901e61e542f380fd099a134c09085eb0bc641dc850920911c5048600187f30f1646443d581ff1896190403f81ef03e20a1c1448243034e0d7c707883a81fb2b6c5d540f389e217ac075826b007203cc07e90771e0607fc93790db0dfe1ba4376815b06ee0b641cf8121041a24aa634cc6900720ad4471879502020a1443b8113097213340734c698bce17ac2f1819b20ee40ec0ff83bb18d2133426990db261a46dc14281910ff21fd48e09191097a07c429b83111d4a10dc86e874d08b931a656d8bd30f2e10ec0f88d9d06224372632c2231039304e1a48326955b1d343994a5d804a37fa4afc025198d227e0108f0290f7007c7814227895a4df20cdc01b044e2ab40cd822717361cc42698c648337227c0bf8227076e257c2fb8387039e344c43d8a5d0dfe232c30883c50c5212b49be93bd032b066c0ca819c94bb4994408881f21c9257e44f822712be17cc2f88c6910f6304c52e8efc9827177401d84f707fa1e54950933510a214dc21d83f708be10c252ecb471e69257e1db889f02fe089c07584b51a2631a46098693119618a44af83f914ba13349868e87236d304e01d84f7182621ec85d854d2541304e43d84f7193a0ff46098ccd23d218148c04c13982631ac3148b4722fd33366698fb4982700ec27b806b182531ae27b8c6a993b3cec635d339196931a65ee889e96930a140fa8ae3861e09cc40d919117c1227e00d8227113e2ab62f986930e620c3c5b784cd103e490a463c4ad0a4a104a44fc227242e21ee26987308fcf17dc683477f876e05fc315887a89eb465c98d44f3851a238a113c0eb044e13cc27a877f113e004400e80170dfe17cc2a58aad0fce10f4657881316fe216c77c84cd114646d41e2489f8efe13d4279869b044e152c07588c7155a1bfc2f9802d24d6227c36d881f09e213343769333236d2ab63f388131e49231e2f9854b087a32bc635882d10be13348d491bf236e231c1428da090271bfc2f981d7036e184431084ad27791f9e2f9817f0d3612d4912874d00124c3457184cd055a1f9c0dc81d715591dfe27a82270efe004400e801710262f74556cd3d1a0e3be23bfc4f509e6089c3bf8aad169231a464e90a1070e3ca2634d09d070e3c925a4c81302fe068c34d854b244a00249bb8cdf18d11dfe2a5877e955b13d41138bdd155a3ca2571c5f3261a3814266828519cd13d600d84f4902717dc2f88cd5193a427227ac0eb044e13cc27a8ae3005a00e42f9881320ee3c0c0f080210552067a571c6ff0be61a6c135889f0db613c4266925d0dda46dc3b682f105b1204e27a85f309e61a6c11380eb0072204c26691b7261a0a143a68b48902712d475f87e721ad1dfe1878cfe8ebb05f491244f5844e4c0c2698c6910de211421f83ca89e7089c3bf801b0eba152c4098cd519b61a4c27984cd236e333415490a289e713d436d802d09e5204e2a584d318d21b6c4388877005a1f54410907909e51d7600d854b10261d742698c690db621c443b80390faa208483c90dc8eff089c2a5801d0efe2ab466d85f30d26393426691b7050a33341878cff04e63cac40d81d715c606da666c5f3199939362a584bb19bf0c3c96e928699b745941898cff1e52075c0dc82ad25aa09d440f87d9242a1e423bfc01d0efe1d74409c5f30d26152c40984cd236e0a1447190dd199b0c4c72c48e38072394a409c4f510251dfe00e84d30efe204e36d803921b91d768b292ab21b5089e113875d102617dc66d8d4f1932) (ReplayFast.packedGroup 6 0x2aac2e285c106aa2d741bb83dd01be2bcc5a243dd917620d420183e50dce2d4a1aac5c5071e0e0c2da866f0d0e22c44779200866317141c783830b6a0a4e33781cd8d0e4f4c3b34199844638720c3c17102e6014c0b78b088273007c6694131830205fc16c4099926624d4007405382ea05bc0b98053153a249c0988099004204e458a825f030e312458d93691909061e0f0809882730264010816f02e6014c49389250262061c9448b19027248aa0c3c1f5013200842ed817502de05cc0298a9d124e2494098816d03320d444be8b1703d24a2458c40998262054c04c4139827249da04cc13100a605bc0b9801f124e2494944813100a605bc0b9809902062c5400f8175153a249c492816d163207a458b897d05e6312458d8c8502734a14952410386aa083204cc17502de05cc0298a9d04be096458a8b1703d22c6400f813102de05cc0298927124a4a22029c13102da0bd400f81530236033c068809900ae25f408187ad07ba061c1cc8bed241204e40c0897900a5061e098809902a6040c3d683dd02da0bd44be805901a2033c091801f02de0cbc5eb818700a605242558331038702b4063410380ae033c00f87b5033217f4613409982060344067811b003e17042dd838f071a0e240ba816f055a00fc5608ac915a21abc0e681830526209c414880310fe137404c8abb1d1a070c6cd80390036479a04cc3890b76033c0b781751582040c56880d115921abc1c681cd03060a4c91788e70e9618bc48189010262007c0ec92892782026455e41cd819e05bc0ba8ac102062b440688ac90d5e240c480811b0262054c00f81cd2512026455e829184ba08320e6c5bb071a0e240ba816f1576073455e8205030a1f143a541cd85ea16ec1c68389041a08441cc82550c5e1d2c473922f052209ac9044103819e046c0988153003e0bd40ba816f07c224044818103157a073402e865925123ab4106839917d907360ba816f07c2040c55e80d11592240c48080cf023604c40a9801f0b8a170401f8ac5080a396c32c825d039a490494493c100d222ac32d8abf1c162b1a32cce8d033e19643ad4405841a0844130825d0c5e196c5678abb19722b1c45d83bd106a1012081c17502de0f8448189010262007c944809983ea05d4068816f1592033c56089031202046c098801f02e60ab456181e9157e22ac55d8199030a360c920928500d22b346ac803301321edc3e3810309e212dc2628dee87c30344067813102a6007c17a816d02de015c02c87d503320f744be83e10272061c5eb43e182da0bd44be805900ae048c08d801f00a612ac0cb83e102920dbc904818112f3003c1db83b512f10f862b087570abe108c4bc418782de04e403683e117e225e40c3497d86ea2e221f0ce9f09560f821eec05900ae03442e285c1071e0e340b7803f07ba01b40348f3b17762f1c5e68bd112fa101442c8835196e22ec0e286071d7525f61dd83bd179225e625584568fab007c613825f0cb21ed410647ad84be08320c3cbd9077a2f6a098c18702622fac1eec16f003e033c4b5924106aa097c02b8c27041a17f40cf4131830e05cc0b78131019e1f52098c18702622fac17a801f24a2046c0689241017e016402987ad076e460c0078181072a0b62029c1f502de014c02b805903320f745f8897913060ef44bd897d001d260e4c18981001d25e64bb8979001d2fae0c3816f02e61f5649389250f31061e098817302ea05bc0c387d5153a027c58b81e9278a2c625ebcbeb03d22f5a3eac1310faa027c17a80bd065e015c08d80cf17da0e549284bf183fe37825edcbf103d22f6a5f6d21924112f665ec81e917d91f560c3800b02ea05bc928834b06b20d44568820502de05d456181e9157e2b041c68389023603444558ac915761abc41c81850f8b239c9178292830f05d40b781871cc22af20c3ce61030d1ed602b80cf033d061e09880a1017e01ac002817302de2c5402b8059030e1eb622b80d107c1061e0b78173162a04c40358005055a2f246b3818702361ed20c3c16f178e2eec5e581710f5a00041df818701fe1f143ea8133082e37a47278d878c0606726b3cdbd087e11046d78bb51b8d1ed66c7843f0882361c5da8d92830f05bc0b98b15030e033c5e147ada3ce00ec03f817102de1eb43eb8133082e399a098c16f055a487473087b500a6015c02c811b019e03440cc8131178e2f346d183dd17920ef46b38d871bc2006490a4da3895649441d080c6826307fc0b8817502de368c6ac8d83006604c407f496b92d225ac007497592e625d400747b582ea05bc7308abd243a0ab400f811b019e1ed493b8abf03d24f1456147b582de05d45608abd02e605c455d8199030a368c6ac8d830066485475b81318f8a1ed43ea81310131382e1de8d670446382a920c17502de240c480800ea43b39840ba816f02e62a7458a93c5163207a490e8b16a45707a458b521d84b24d4290bd2c90df1485601991e6a41306dc16c4fb58ee21ba279dc4b11f690a7e34c829f1e75481601a8790a3d309749e051e7a5f203fa13bc277232e03740a251b782e605c40ba816f1612014c55550df85ea437a261c2f5098546d61b4816896670bc459942bf8e9a189c75187350b4a15b214bc2bf052e09fa554c01f02362aa28ccc5f309ce4722876d25101c1438634c8280a1bf14a426150ab8bea)))) (q (q (ReplayFast.packedGroup 6 0x10429b817702f205044c180051c6e038c00d843f099a2e1a300c6011269237e5b78bf68c030e8c1cd8329008214dc5ae86011306188c18688df0d7638ac71b8af11ac51aee1868b5d008214dc35d8e631d363604578c43f198a432235dc17b02ee0c445918d691ada10fc62686bb15e12c8e1888b5d0b9e17640198791102207cc10c847f12f1237e00d801907a2378a41ad3b324b103de5ae80410a6e05e409f88411022203c3ec91a9026e03dc07780fb0f222cb459883c3097e2cba300c3a307360ca45ae86011c56391c6d5801b1c6200ec3c88811027e20d40ff8ddc8c032d7447380410a6e2f5c3008db11baa006c46f873f0e2e23745b78db691bf0e8c1d68bed178a37242fc86290cc918065eb88e7008214dc5ae860117b6398c5f8807716461c5c314921e80ef237446f87d90f2e208409a81f101ee01dc3c84bf187460eb45f6c83504192f6e4738bd70c020e8c1d68bdb0c522fb474a820c97db2f5c020853716ba05ec0bb86650e7e2fac5f681ff19f52fb674a8e0297d71c5c46e88df0fb249a48f14bdb80360e8c1d68213178a2f6c0ff83d11be918061d183ad0bf218041098b23178a37d40ff801b17b72d746108e70978b11241028c4c96472d740bc8e57040a21045e280ef16452f661878c0497af0c3c1888dd497a713b41f14b1b84722c6a5e8c18118052f3640888a719a219b431e4bc783fe07ba5ddc627076a48424c1c17700da260c0a14b898056312a5bbc17702f200940714b5182ee2d425bac5f10cc92d7615b8d8b056e18146cb4b5782ee2d5a5acc56515812d5e034814096a315945a7c06d02852d2e0c0929682c730540b14b458d361bb25a0c5cf076e0ee42b64ac182ee2b0257dc02316a12b9e0ff921295bf004c3c84aaf8026481215bcaaf056d2ad655a8adf00fa2bea4bcc17b02ee25e45738b41185a01c45ba4b41811e024c6004b1b8a6e106c20e845f12f1063e00e818e930715942b48934811317641dd84571c6e0c3429b81770282260c1818727011248fc74c8ddd19da38ea15bc2b71c6238e462a490387460e6c2b18041064e2c54481462380d2240a15bc2b70c452c662fb9274962f0aac57b4b1587460e6c036832681130e8c1cd8088961305dc0bc84e518612b762288bb487ab0f542644ad582fe4c1a15bc507056d21fe8d7801526a90cae1958c6910fd188e3118e391c352b469308620959f050c193462395a220d40bb81791bca2b3c07180e50022007c14281091a7a0ab416b862303823832567cad1106a37943538e6f0baa17640bc84cd09da392c5678af7056e007c08484f108261b845e982d7089237146ab862095a339bc135817702f22b3401380e315ee2b3e266828502f2042408582ad09e23952566c5d509de05dc0bc80e3004a38f249ac32b02ee0e8c1cd893506522b2603681408657173c1954abb800a173c0bb8041028215b2557c179157525e60bd897915922abc03e8abd012e2b52557c17b02ee2abc04b8aaa959305dc03a809100e62d0a4bccab300e625e2559c17b02ee2b7403e8ab2915f173c0bb800d077215ac0a1430d875a0e6c2e785d908fa0c3411c8e1126ca22ba186c8af02f60e8c1d680a7061a01a44738213158b1a6c3ae4ac38b9e05dc473856b158301a40a14abf882e4a8255dc2cf0211278e19285670081233e4f18e69119e39da4f1c46708de3a4a4c1c8e7120624d24bcc17716ee023c5a749478d421d72473c5cf07460e6c47349358b9e0e8c1cd83290ad60102493c069014921fe2e783a3073621fa481c17707460e6c63c8c5691cf0cb42b88040919f11942358d6a9187079c30f48b5800e00242f748af875a0e8c10648ab83ae017a43fc32724f113d601784f490b313dc9504699850a2bda13dc5d502ee05e434c827b0d4a302241ac02505522bda414ce212669130626085ee904f17540bb817915ee038c15484ee900738547508faf1b2120062e7817b0bb211f405347d580622d2a274c4e9032d1ede0c091ee8f6b1a7c13f474b8d324dca36ac895270119662fa86208b8b00942fb85c48bb710fc5c345c590f2322c0d045c1859a16d22ddc52d098d16d60dc8257037507460e8822f036d1376294852f098d101634f89e28807098c06543e19ee63de42328f7087bb0c541889028871f17dc457438d8b321dd4129866f24950c6e18d88c287070e0c82b92c122910e0e1aa91590a9e41621aac54b0a92418213cc3b71965071e20b8577014320fc444855480a7071c029817102ea05bc55591b7128e2514050809f001d07161f28402830f0f9423b40a182de05c402981c7236e05d45558945128e061c0508b4e830f09e447a805302e205bc5a2818702ea2aac02b8b41232617142e0838f071a0e0c2da803f06aa233c37d8b5907ba216465b81c5044a480436f8b5c87bb100c1f286e116a50d5640186d5038a100c11283e524022d4c3738b5c84f305bc0b88053038e46dc2e0838d24a60f745a7835516ba1b7c13c43dd82e205bc4a2894702ea2aac050c0a1001d0d56929805302e205bc5a28187038e464c04385c50b820e341c185b50cf6480447b886d08ee0f945a986e104f31bec5ac41c7830e014c2e2838f02e205d40b7803f1556464c02b8f3b16822d5c1aa8b4f04f2097c5a181c7100222d41028688838f0e3c1c681ff038d0d560ba816f02e2) (q (ReplayFast.packedGroup 6 0x30ac9128dc8856301dc04487cb16ba064c019862b075205dc1d183ad073605e46e188e7000a25e41588537008219d458a497996ba13dc6db48e796ba00cc3c487b3086a10dc22f8537056237341148d29013602740fa807501e222ba158c39b07460ea41d692a11b85064e03b80890f962d741d483a3075a0e6c0c98d5300d61e6c1e98db70a6e370c076c4f701d9064e03b80890f962d740bb81790326001403582b11ade066c6b1867581c617541d1817909de0a8487642b18c56173c2ec8563090a10c20c9c07701120f4c6fe808916ba066c03b862b086e0f4c15b85d50b9e142c0c984f71c6239dc704869b21ca0b3459d4193811201dc31584370a6e2d740bd80ed1ad612f49508871005a1a648c880a51a7a320c10c8bc71bc903b601d92a081130ac45ae83a307360c340b08193115e03b43ca878b10c646440448dbf083614dc0208303064e07c46408ae081132d741868161032622bc076807701124cfc99e408996ba0c340b08193115e03b43c8881f01de01dc0bb81790cea4bfc26680e501c60a1415080051576050c8c3808883270c34158807702ee05e421f84491b7e064c74788170cea31e44f18567000a38dc02080e106060a145ad46758baa05dc0bc84ef159a038c002929e82c319d40b048af82ee05e4587817b02f22c940388aa48ceb05ec0bb8675169a01c4563467582f605dc03e807515550ac61588077061a22bc40b83d125a2218c0bb88e7087e36b429b854b0cea1f440ff8df091cf05dc0bc8e8f1bd646c46e58c4a915f0ac49688863115e2ddc4738deb115637fc6bc84d31be2465c6f589358a6e36b2473c17902ee03941428c4a915f0ac4968884d00ee175426684ef23620ee435088af27f610fc74b81ff100a4b3471b48afa5fe10fc6f5875d1d1d22ae21f92fe902f17e491c42b1824e01dc2e7830d03260ac418180410ada0c0c0bb843f18ee1a84093804116822d7401681ff040a22ac40b8d310eba351a455c6a116ba00e46ec875d1c31205e350817f190648946fa419382f60c345ae802d007205e46a18e13190637ac0ff816101da064a158c30d16ba00b401c88171a6610fc15881ff1bb20e3e010838e902f05ec3a18817014a029c22f843f043234d240bc30d000a2c641868b5d005a205c698843f03fe0ac240bc00502f605e4455474396ba00cc01d8d6a865b0cb4300442d803e2c120c9c6bb153d05860bd817717922d0c0398abc80ef385c216807702f6064c47388af102e05846b68ac300d22d2c052821903e620243f989350e86350a49ac6a500362d740108deb03fe4b3401d8e688e87006c6408deb03fe064498d8285080a384a0b0c8e7061a006c21f82b10e861064493886302c21e5c9ac474382f6117c3a18ac1015614dc10c91d51b590ac65ae817903e22c945e482b11021249e0bd817715f231840388b9c82c3239c0bd892702c1205e0c9830d003610b45ae8033102e0864111897908be24d421f92f2926b384c0db81bd10024d946f5480183fe4d1c32046bb82ee05e458580731649064e00d842d16ba1aec400807703261aec1db818107460eb41cd82390d3e24d43148eb127be1d5c1068b74926b0e8c1d682131ae208142248c2c902f006c5ae8801806647723a1cc8103fe356a35dc219032601dc35d8229044a085e10b8d5e8d7708646ba8223042e387a0c9c42d00ee05ec035819300362d7415b85cf07520e8c1d6839b03e6204440487f30d761e4493586991a7a320c3b88de503fe064487282cd050a42045c246bb80361aea38cc06910011aee5ae803b23b9188e00f80e2885b01dc18180410c0210b45a88b570a6e188c35d801b0e3236b443187431902356a3a1ccc516b91c666408dea8d7732046f1462380ee0c0c0208601085a2d445ab830d05720eb41cd86231ad2394400c81ff16360a14644885a8c470a1400e8b510d4a14dc5ae81ff03221fe44308dad264a35b2216c0770606010431185cf0ae21c64035842d0606180415c828516ba1d0c18a8d810066320462586ba8e870a146a98743190236923a1c01b07460eb40c181ff041a06444bc928d0fe9188e03b83030c020dfc1668177060601dc30081410c46320435d82b9050a2d7401c8c4a8e3336c418a8e628d77380c18a8da48d332d7401c803b1c19188e6d483151c4d180602085cf02ee15bc564856a856303b43c841f982ee050207bcccd0f1501de57889350c020e8c1cd8329075205dc03b81411306188c002830d15ee0aac35d801b00260e3c69c407791ce2d7457883a30c021d5c1cd8329008214dc07b8e5f1b62398c5eb807716ca395c31487611bc600942fe8af71692199207bc8e716ba24d41d1839b0652010429b801b03f2374475e830f19e603dc7038d7b03fe388c52e918283f3239c49a83a307360ca400d8b5d0772010429b83a907460eb41cd8bd71c0e0ac467981f91b02389c035918302723a140128d51007621fc91942b187520e8c6d482b11a5e320c00f8b1685632d74016926b10fe207c6d28273004a1a620fcc01b16ba0104703853702f22fac07b807719e61ddc3a181f90e320ac43ec91e3026a04dc076807d16590ac65ae816d1022207c0f992590cee0dac158881695e30e8c1cd8329008214dc5ae817b1c56391c57888e71b560c5400d8cf31ac601ac718803b23c620440c981f295e3) (ReplayFast.packedGroup 6 0x2b2650e8a550e1a08140be81ff21691f8e3f18392958f450c18891009587023c4a64ac1945e28b43548a22957b01749304abb80e201cc4df4ab98bc6187a55bc17d04212ad62f185e702fa084432e826104192ace2c6848b038d2aae0be81ff154b425421f90a6953f2f2c0518bc09537094c05d4a5d804e13943f342778ace4ab413b88f0946b0b5c28381109467152491f498383fe06424bec14306960ca24bcc11b0215251e8b6828d214d249e24f8903880e0f7a473c5a707be127c35d48cf9706132a457c69709c61f9a3c6c78d03e121ce1dc8978873b00941ce4829873e0bdc87648038732031a3f3c7e7098d0a7e5198a350bdd0106020829e8fcf0104689474380824612395c04112f91aee0208ce689d3010427446998082338233ac0411df9199e0208eb28c97010458f45d9808242922eac0411d0d173e0208b328b8b01042e2453f80822d7a1d8c0410fcd0ebe0208872875b010469143a58082367a1d1c04119610e76020864a8737010464540b3808202ca196c04107610c8e0208322865701041d7430d80820e9215bc04107390ac60209292832f01040cb41558082055210ac4d3170d080e16b8ab683f3005c5cc41798a924cda0bbc2cf20f105b60148d870bee0c140b0c6550c3d01de03585d280df01a49dc4041808201bc5ae817702f205b400280690e86038c266879510ee080c687820303f201bc020816d00d21d0c03b8b090f2a218c0b0843b02ba35ba101c1f9008205b4034874300de01dc5848791103e05e40bb800501c20a1410a8537028a0c0c73785491d0a09cc1928e3083f301bc020816d00d21d0c036807716121e5443b817902ee001407184cd16ba3a2c6878e6882db01040b6830303f105b60b0820300de2d740b6803b0f2a218c21d872b0a6e106c5ae803b00de47742e785d908fa389474982291ad9080e0208177261201dc0b0845100822d440378b5d02da00ec3ca88770f2220440bb81430a6e2ebc6368e9c82db05b410a417b8c4e4faa0b6c04102ee14dc0a14161873605841958d6b0e8601bc5ae82b70baa173c6b7850b09ee1e54431816d040614dc196416d82ee0c346b6816d02f6106c03a807316d505861cd8743008201dc15b85d50b9e0e8c2ec83ad056201b45a882030a1614dc0b08213090a1bf223fc79510a20fda0b0c07716ba05840bd80b10d7603c45dc86988563173c2ec830d08fe233c333417b96ba058415880f102f605dc55a42b182f605e445786750561080e481804082db1d0c0378791103e20446938177008214dc0a28303024e05b46b6830d0a9214fc0b08d8123ba07c4192824106d246d41018d63257638b413982dd04e91aee45780750d75199e0bb8927156601d40398b688737199c020806902ee050402087cb0736173c3b883a30652010403482b70b9e2d642ea817b0a160eb41cd80a521ca08d2395c8e70081085610a806f0f2a21dc03b817702f2009c5848e6f2642038a38cc60315711a6603792a11a89199e38c8040865b01bc9508d6e842b085403b427b8bf6114437e800507bd085657d8214842f008c582415d88ce1062055c28525dd0106195804102ba3732020c32d04f601bc15b85d50b9e02ac10b856d00820c0c3338802842f0cb413d80770d3e060410b40ab80ee09ec34f8181065a02ac10bc62b260d02ae196827b0b9e15b4020830300de2d7415b85d50b9e02ac7498faf0cce384a055c5cf0bb211f402082b70baa173c0bd83ad0736085c05582350ccf142c34f807721ca1cac56a421796ba0104181806f0a9633cc1d6839b047235d47d78216865b0e8c1cd832b065918062328d0487531144314865c84f701dc2fa827b1c210cae584807684f701dc0bf8b09065508565ae803b005a34f2037c07700de00640098afb1a6101be333807716122d7415b85d50b9e004c6a283a91a7a142c13d84f7042a01ba1d4c01102f205dc07184cd01c20a14640807716122d7415b83a907360ab416c8c831a8a34dc138881f2382343c69e406f82f605dc5c0806f15d908565ae817b02ee05e407d8b1100de085213dcb5d056e17542e784f70a1605ec0bb8acb00de2d4a03bc0770d32251c0c0898280ef05dc4a3869900da20a45a8929f0c0229741db807704f638a252ec94700ee17644f1c62908b920a64a389830d3301dc2ec845d153620a46f2869913c62a7c52e817b02f2001c0304a9f87520eb49308a5c93c72a7c41489e30ff2190254fc699105205ec0bc81bd00ce34f40e08e0d02fe297234cce1700ee006c21d83f9266a29740bf869893c7385c03b843b16ba05ec0bc884b24d60f3c62d8d3c90532a7c03b89e316ba00ec70b843b02f605e452e800710512a7e4a385f10c520edc2ea83a90bb20eb42098a9f11961bfc5684a9f80ee10ec4a389e316ba2a6c01d8e1725fe13342f88629076e1edc6bc4a5d928e18a42f883b70f6e01dc52e8e289537251c03b85f10c520edc0be8e290f6e297634e832a93c7006c70b49798d4248924a3c0770bb2115a481c177169d239e0bb8142904f07fc938407780ee385a33ac07d153d0ac60bd817702f222bc58580751535064e1dc894681130a34625407780362d741d183ad0112064c158815702c208341098077004a209a03bc5fd02fa16f403b42b1832601dc04487cb076e0ac4350890307b206042668b5d0066))) (q (ReplayFast.packedGroup 6 0x311461f8b210d7e1424281920d177213ba298c4931a5e16240b88d250b8e021c3cf875e85d70d4c1ab834d186a0d645b18d2f0b12016c61b817107420bac56b8bc306c21f3447d85310fbe171c24c8d268fbf0d4c1ab834d186a0d645b18d2f0b9230dc3ba8c47056216942d48c3b028a30fc1f28db88a6316241ab834d06a630d42888c3f0b4216a429847cd87421e7c65c8087018d0bae199835906ae0d4c5b1834d186a34bc02d8c3702a2126c5b185c90b1205c43f287cd1786024461d82b10b4e311c61f87750a22171a02dc35906ae0d4c5b1834d186a0ccc02d8ad705d634bc0a88c35032e16243ed88ef0f9a2f0c1b0809118760ac42d18531988e14c462047cd8fb64aec61a8b631a5e16243afccb917850c1e1838c468a631c443b242eb86a60d5c2998b210a6231141778525187e0d645b1834d186a0ccc17586e59a5e0542175c7df0f9a220c5e1405b86b20d5c1a98b63069a30d419983a1110e2c8402d850d0a62311461582ef1a5e1b9202dc35306ae221c5908359069a0ccc1d08197190a032c043803f00b6306c1758c3516c634bc37281510a2a1f6c61f92bb0b1230d42d08bc30ebe32e61b08168910f0e8402c80ca8fbb30e43e9c07315ad1da63b88c4689230d5c1a98519092230ec1a68c3506c20d645b18129074216dc2c0857b187a31042d185d5032e30fc297852b164230dc07882ef02ce1fac3e68cb9007e01240658ad68a330d5c1a68353186a0d841ac8b6302520e542e585190b0a15ec61c8c41095612a424f8ad7188630ec04881690fda22dc6cc866f188e1d9e38f87708a330d5c1a68353186a0d645b1812906661f4c2448c3506c204a43bc817102d214648ff883f0a3a144c61b8c3f061a12bc61d809115ad14666998c3489230d5c1a68353186a0d841ac8b6302521de40b883330742124461f87691a6e1f6c8ff88ef2576221c0b4808701222b5c064803f0ece30f428c87dd107e2c842468059186d1d9e1ab834d06a630d41b0835916c604a42ea8699188216a462387110ece11ac2aa476986a60d5c2488c3f06b22d8c2c087690a4630f269bc35306ae0d3461a835916c634ce094833302a1349e6218d238ca21a42248c357069a0d4c61a836106b22d8c094877902e20e842898d2325761e7c699864f107a30dc248848f09162b5c6218c390196349c32892d89a670e841a9835706b22d8c1a68c3502520d8469187eb110a144c2c08c3d0ed214bc2958b21186e03c4698c3e509f91da61ab835306b22d8c2bd8c41032e0d5c1a68353186a0d841ac8b6302520e842d085a5187e311c2898d310ed223e43f78d2382d2021c0488d229a630d5c1a68353186a0d645b181290ef205c419983a10cde310c3488651187216142458783107d34be0948bc29a4f194498b845c9a4b01cc691c0c715ad344e0ff8205206132ce1cf8cb29a1f023c12280ba822f03bc17081168d5b14643564cfb82de1244048864c99e712dc2c592028c9b166c54a4301860214d490644018c9a214c2004ced9cca4a5a673c4950d09061e2c981869537127454d4ce183fe081484e4ccd8a52065a65cc0f1022d32de34e8503099532ce1d0835306ae079c01281a09963336c7ba4c8b868e0dc40aa4c89a35246fc46d827309761abc38b474386ea1d0a15bc6fd0bf614f415b8adc9907137c0cb4c8188ca08948eb4403894a100a63bc549062233ac25d88712322236491b81f298e30a344fc4c5b8bd61bc262bc53117b712840cb48fd9806065a026c04d17b623f262ad0f5051a431a626c25104922722624c9d914be19c45324c31830233d41368b2e985b282c0d289d897032e044984c2b807e032a613c335068228ba60ad2d702d5302649680471211301604983e098033bec6008f129807128c30f4c01851a3cda5fbc905000e017c4d189291336002c0848967014e03bc0488ec095ff26ac48289a302fe002c0c0817d136219bc11a89950152024c57f8f6a97e324145f6c049133d2fae51b84af12292f6e0258936959326fc5648a5297af268c4cf83e5134d0136023804d12212f2e2d487328a37146c28f8a38979305fc1888f0c978b26540c289b2978327041f289c4973b2e7450780ef13092ebe07d8ff8973b03c407a8970973325544ad83e512b12e161cb8234970324a40d2892c86130c242ce830f06222dde0b391bb0ec92dd63bd82511c592dae2cb859d14f51ab635682e90df125f6005818101a60dc44be4b69856a27425afc17f046d2d761b8823496b317ac27084c696af14dc0a34b538bd6131c2d084c896a307fc00c9382969f007495e8190969b001c0058a27025625d25a5c5e3094e3a0a5a4c0070246038a5a1c5e30a660bf46ce4b4184ba498259dca6107ca28fa599c34d06512cc6529807d13952cbe518867b13a50f760c0817d07ba06040be908f061e40d2596c37319c52c96317820708821732591c54f163f0c545134b1b803a4d6a58cd0bd0c0e440a58bc8110fb204d2588c17d04ba2c4258ac17d16230d241064b0f800e03821c2c2e9070a1aac90b465386ae05f43298261041d2c2e245841708e92c260bf825504692bee0ff89b495f310fc6384af7851a27ba578c00701d126be1a48ab48aa326bc2a8894895db088c66a4ae18212046c0654ad1801606046924ac783022b1a566d101087e4452565c2670d21) (q (ReplayFast.packedGroup 6 0x79c1cb823291cb11ac464c43f083122f6681806501ae396a443c0251939215e05884410ab10b1638282c50dd91f7601383df24c6127c27447d39cc223941a892508f9b103c030479b96f2039a38dc84b0e351e0e29b8b868ed3036c0a3476787420e9c155475f862220023a9d177051a42b23a5d09b051a455a37ac5df0aca1bd426542038bbe141c101472389ce4cf238dc86127491c469e380e28deb177c2ee856500da199c26446e584ca0bcc0aa421384261d7410646d78eee0d849d446b98936343a340c0590249061e24681868caf167404b867b2379193e17e81e68c1f037c04b836918291836247938a88ef123c33980df23d611da2dcc395074208e22d8c259018d163e30490448af7197475686608a33379c96b8d9889f314940cb44c186de0e6a004c3b9076a002445e80e8892336645778a9a808301043a5442b85fe0552212c69707ff139c26343918eea19c424a9280860f05c42c393dd07210bae28b83bd249d0a4e20591d080b70d5c1a9805b07fe2b5c1498c3d0962310c3bd8333069a30d41ac8b63060e1604244817108560d5c1a9805b07fe2b5c2528c3b0b960e5417543ff872a0ccc1ac835306ae0d3461a805b052610942e58b6307fe0bac61d43ff893e0ffa212cb63060e30f42c0848902e21094621877b0857171c3f286e4884b2d8c25483ff80e630e2183cc3d0a2e30dc25384af0fb90bae2cc858d05d6311a149c35906ae0d4c5b1805b0526310c2548c3909621f4a149c05b06b20d5c1a98b6302e20d3461a877b052631042bd83ff094e127c61b8c3b060e30fc32787e5151d0c1e1ab8353052631041a68c3506b22d8c547835706a60a4c620805b07fe127c61d858d094e30dc1ac8b630af61dec2448171069a30d43ed91ff11de20fc28e8c450dba0c1a1ffc35706a60d645b182931882016c61c83ff0b1a30ec25287d287ff0d5c1a9805b07fe146462243ff86ae0d4c1ff8c47069a30d41ac8b63052631042bd877b00b6174424481710d7e1b7436b8c3f151e47fc41f8511186e101c26584ee87ff0d5c1a68353186a0d645b1829318820d8c388858f0eca23cc8ff8a8e85271dec02d85d106b20d5c1a98b63069a30d41ff8c45084a1c243a8874f0e3e311c1b18293187216142608c3f097e13bc2158599187612842fa940088570d5c1a68353186a0d8c02d835916c61d942c2848902e223e444d80730a3a2b5c2578c3685271224255849f15ae30ec1298599052510961ab835307fe311402d85cb091210ac25584a7093e2b5c61b8c3b04a6147421287550c5e113c344856b116212d425f91ed187e0f942c984f8884b016c2e58e0506ae0d4c21589b5136e109435c442b86ae0d4c1ff8c4500b6172c1ac8b63072a30e42c284910b7212fc2b58771188e10ac2d885198a322f0a215c357069a0d4c61a836306b22d8c61c85850ef6016c24481710c1a10ac61d8599250518361ab8353136e26d435c45b98ea60d5c1a98c4500b6172c1ca8c3f0ed21306289877b00b612241ac835706a62d8c0b8834d186a0d8c37a449187fe016c1ca87550cfe17442e584911d7e177c2fd84ef097e3ed2248c5cb0bca18a43b8856b097e1ba21ffc77b0cfe016c2e5835306ae26d41ac8b63069a30d44db833307420e5435f83ff0eaa17c424886610bca18a43b8856b0ae2311c25f812706c630fc3788595098248043378671187630a42508235036706cc30f44c1987216143c188f28923172c2278647098215aa1ffc05b0ba21afc244835906ae0d4c5b18171136a0d3461a89b70e121c7c3928723245a311c983860d06c613bc61b84b5097e30fc28885950eca23d447c8885113613e42c283e51872127c61d405b86a60d5c4da835916c60d3461a89b70742016c2d785b90b0216142bd8c3d187231041ff8c4706c61244622852d0d7e065c2d18c3b1a46310c337920111ee22dc34086870c5e09443aa8c1b0e4a183c916449186ae0d4c02d85af09222f0a1ffc35706a60d645b1805b0af631041ca85a50ecd0bae3b38c4080b70d5c1a9805b186e0ffc621849905d61f341ac8b63069a30d419983a1072a195c31787510be21dc40cb8c470c3614340b88527187e165444d85c70d8a22ec3f28ad70d02215c0a880c70cde04a454f465786ae0d4c175875f06ae0d4c02d8c3707fe0bac3e6835916c626d41a68395110e311c32b87710e361c74983845d186a310409683950ee21c2428e8171074230e45598c3b1a4a1e6c9d6488785d6065c1ab8353069a30d41b1805b186e14741ff8c4309320bac3e6835916c605c419986f5187e14a45908045119247fc37246f58b2a226c47c88d10eca1bd438486a70ea9195e38f86c70ea90ffe175835706a60ffc32b8c468fbf0c4489a465787420e543b887510d210ffe1ab835307420ffc6918c3887ff0bac0cb835706a60d64615835706a60bac3ef8c45032e0d5c1a9835916c605c417587cd00b630dc28e84931122214c32b8887164230fc2978c3d077a0fac1ff488786a60bac1ac88869857165461f88878d3214a407248838e0e065a3efc2eb0a611f361a983570ef21d7e62285318e06065a175c35706a6016c61b835916c60d3461a83a10b9234bc1758c390ebe14c43bd87751886311c15885a5187631040a284171b824bac218475f8b920d5c1a9839f0a2e1474288851f187a) (ReplayFast.packedGroup 6 0x19cc546467d94b225fc33e8a64888b002c0758979088a129405680c2888b122400585e30bce1994052823d15da371c6e58445190219ec52c897f0cfb144433e4c81939a01d44914aed92f629544eb86571489111600580a5047a05fc6e58d8b088a08942208f72888b05fc7cb8fa119023dda14fc5e30bce497438285eb0e6a1ccc378836f135e1994098810b0a6a03ac0bf81810e12111414f8aed0ac6159c19683270742297411a8b6d001602946e5823d1b1637126e5c9b300ea24226c5cd8b011e024c4bf4dc59f5a11247c74d8b9202248c32b8bea96db02bc25284af17d625dc521865713a92bfe0c0817d16d92bb62f185e724ba1c142f587350e661bc41b789af0cca04c4085853501d6001c0bf800b030205f46c583df07c6371430c8dd31772101c27480d70b46158419383a1046a032c0528d6d15fe2fdc8588f6b15da41fa6e2c5eb233d362e2f5919f24ba179c2f587350de20dbc38281310e66042c29a800709de362c1a3834b01d1362e3828007030205f41558dd4853f1c142f585e30bce06040be829f12f626fc5298b6b0686372c353861916da3712222c5eb233e111260bc96900fa2512222c3f9000e178c1ef85e724ba1c142f587350e661bc41b789af0cca04c4085853501d605fc0c0817d0e1211142778567065a25e406b832707420ccc11a92611b8a187c2518d6d1802305c89f9103212e451464c9052982f0ff4224915a888b49742f586f10e0a179c39a836f0262042c29a80070bc60fe41ef8733135e19941568709098e374c30f8d8b1bb20cbc9308b9f00ae376c2228a4f0932305a6edc18102fa440c84b8a8f228911161de844514e20dac4ee4dd9800e06040be83a10ece3756193813d01d1374e0c08dd107421a3c1938561032d374600585e706461a4499585cb086a15b26e6c5170a22299a6e5c18114aa294c1b682ed11e623e496387ef0a8e059c4ab81271b930d2c1934dc78b0616144b14dc592f629544d089f3137e05bc5b5836d05ca09246b44c17948e25ec60b8a54969b2d340968129130d111624983bd14ce245c4c08a6b14e214440ba859701162e8c47b8445116e150a6e1c9bf00e2255a6e0c77b0ef22a226dfc00b0bce1214724823c9b7b0de41b887349b77166c3074db7834a19cc7bc4db18e76169439a4689891e1a226d7c3e508ed02ce1b880b2822b2c1c08a4da39d8e3c242378f02982f145c33e4aa789e22e7407d893092b325944a6865712b12a863ba82eb8b3a0baa54ec5a1032d22963a6883a90a322945538a9d012e2a8208acf491e963d046408f46808b01142908c1702291ffe10285c28b83103498b860b03c2368a1bfc6a510c61e5c42d87f304024b2a166c7ff059a0dfa169c79510a2218c2e0898c85870b4c16181549b57007c9c74d398542438421284e70fa2039469c93c49b5318ac2b184308e3b08147b445d38bf6114437e85d318390a2e38e828a9b4b1a742654c1d983a500425084e89b47035c0334d9f9fbe366e3028fe69b2f10fc10a4d93855246ca6c8c8d500261104058885b0f524d9a6c5c25706ea4fd20b6c1e1081a05b256fc03115bd361e3a684589b070014457c5ff115d360600a92f69af71ea442280850796052c7394d6f840e11042e14cf791ea221427e4ba98afa2ea2646c5c919192ea62498d7a974716546b74b9f97522e7c2bf858117452e7e5d48b9f0b0e33da5d4c57d0b0616145d44d7b877a112a6bcc175113535d635f84ee9ae300340a04d6f8eea4a0217dc35305f5115632884549adb280c4fa896f0cae273a5fbcbc5030a25a44e689c10caf0da432b4bf182262fc45fb4d6b92d235fc48342eb892615f41754d698eea4922359c8950d6532563ba8363192a42ea323c6470eb11b06393875885f70bec36082aa81170db43b240438086091404580ba9acf10d42ae8c569ac70cac2ae8b3e9abf00a41d84d5b8b9617442854d598952065a6a9c44d032d20be9cb829d073620ba6a8c5a30159351e16b80d502192ab634a862715590dfe697837e9a8b1bd452e80270bd609e26a1c6ed0dd60dcc90d4d2f868e2c4c2da8d2e9a7b17d452e431b85360c6a69cc4bf027a039269bc06b075d34ce0138603053a0e6c13f4d2f9b760552693c2cd2559349621d88169a23128425780a69a1f11e421a4bc38bea2f0a262c6a514b910763508a5c87ab17fc271869707b60f5493143f787fa005c01883f7083a13c429b83c9099a1312681c11b0211156e2ad8cb699b30a840a74c9d8542374a64dc17d2729311e14e92188e8706e40cf81b70e860672622c6ff09dd310e2a588612382326a620d37b0b6a0552118c2311a2130fe3028f12987b16842b84c3b9916050261cced11d823b240cd8ec2986f0c449a24c3599560324615c4ab0cc120ce3028fa28b63075c2d8464989e204422e0c3f7096e1072202c69f052e101416685c10506322c0dd4317866a09b43248833062d30a6124833d0725306e1a5813d24a1305609581508b9f0d1c2e748398b46127c0cb47c58d5e1f1441c4bc38b4e1aea5c3c5f702fa14fc2f7439b86de06840cf82f307352de629693888b6306dc1da840d00462ee403184ab19a6027c2d84b63887e376a119c395074208ca590c449040a18fa577c69d098e13fc0cb4ad782ae13dc7544a9f88923362547c28d003207fc93649b784ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59450189eb151a27343f782e506d21dec614432d894a099c3818155032e0dbc2d18eaa84a30344538410fa4ba0a7c045810f037a178c00585e7047a094421b8d670c3d09465b5816f011606040be925d053e0bec2f586f10bce1c2420f873d06de0c9c0938445140627ac54682e506d21dec0b387ef1852273432d8210821f128c37f875b0ca236fa045c18102fa497414f82fb0e0a17ac378800b0bce1c24045873d0b5a10e41a6836f064e04c409380eb021614d40cb8251015a043c6b6816f16d6111453289eb19ea0da404b816725761fbc19689b105ca0cc432989cd17ee3574614433185ca29944f5809706d205f452c85b305123daa196c36f02aa08fc0be84c10dca273452c833d1aee16dc7b5410f801602b42f3836f026203ac0aa8439030205f44c38985132625fc4b7858b12da043c67a836b0cf6259c26086e504c625a44c58901067a05d4049838d050e3daa128c17f00161cac0dfc0a7046d043e4bf8993091208fc0bf800b02fa02b44b6836b0cf61d9447b84d9116e043c480809301763dac0ccc1c11ef1043e1338b6d1d76262a045c18102fa497414f82fb0bd61bc4003817f00161c24393832d06b60e541cc8375015a022c4ba8985132625fc4b7896d0b2a1d9433d88f7116e043c4b38243192a06646b9410f8c2a037c4c5408b8e0a2dac0df9261007e186430a8a5904a2022c47a88f711f2214c45b87ef0662276451b8a5f0932043a198c33113be2754288848d03890cc627e80df145509465b58a7b14ca27ac5218a8d012e36ba0dfcb6b02de06040be82fb037e28c45328a03136227ac121809704a242ec95d8cb9024e04a4928896484a305fc6b086071aed06fe0b7817f030205f43ba808b11f223bc3f7833104a2025c33d84fd1ed63de47c289ef133a0a240df85b7850e38b2128c9cf132a19f4128824913ca194c4d944fd8302025c33d8cb9061e3e12198ca1f13ea268c4ec824321750cb614f8727030205f492e82fb0e0a17ac378817f0e1204c4075832d066205bc5b584fd0b6e1dd41b6808b11f223bc3f7816b010e08dc4ac8d6d06b2055411f867d0cae287c85d89a28cfb274c85d89948b6f28c4501896513620d8419a835905ca16cc32986750b3116ce532816f02fe2a345ba92bb02d6021c04b823713d513f6198829f24ba1c1438484fd146225941ac815504ba095c2ccc9cd03d227aa27ecb6b0bd61bc4382813101d60db404588f711f222dc3f7816b010e49dc4ac835902aa1b9411f826314b21bfc3ad862f0d0624740488a5e866306040be925d053e0bec382800700161c244ba8985132625144bf896f06c616541ac876502aa23bc198896704ba095c4b481e912d90cc611f877506c642ec0ba83311202099c4c5432d8bd61bc492e87050262042c075829f0e4e06040be82fb000e002c384814b02e20cb427e87750b6616542cc867d12ea0d8c3b288ef0b6e03a233ec17f0e120db4045812911f2287c3f7865702d6274c04382368b6f035c30c861312de259c4c582512175166638480eb0b6616541968007001611144ba833906c61d9447991ff12f205442c2858112f6474c4c044fd853e1c9c2f586f124ba1c1409880eb0e120cb40858535132613f453245618b6e37da27ec727146204a41b083390bd61bc492e8705026203ac53d859702ce1fb445b84fd14aa16146fb44fda4ba1c142f584fd02aa08fc8cf875b0c2618bc3448a8c89fb1d446b1432d865a29ec4c98a3114ca290c2cb836102520f94288816709fa22143f5432d8b3216cc1968a1b0ac225da2d9c985144a15860948444865b001c0058511065a25d44bf836307ca33dc3b2432d8a221114045812911ea287c4428d30853f497438285eb0de2179c38487350e660dbc09880eb021614d414f8839065a16bc2b085990cfa16cc5208a791322298c28883e519ee022a33ec94512b616645cc89550116144467b45af830204f46e445998b5e16622d9c32d0bce17ac399925d0de21c1439a836f0262042c29a829f10721c242c385610f8a16662d985950b3219f451d47c5a4ba179c2f587350e661bc41b787050262042c29a829f107215842c3834502e20cb43ba80eb03021c24319844506da022c47988f9258e1fbc3a4816b024e0c9c60983a1010e18bc2f1817f02fa33bc9978cd50c3e195c04781e700ae2452319c98512fe305c4bb456183020cac2b0855d1826129c2f185e70c26197c22c432d8bce17ac399925d0de21c1439a836f0262042c29a829f107203ac0c08a7b13262a5c532859702de1ddc4d7832718260e8419983470696273450189650b0e305c52184a7157a0cb44d882e5030a18cc3e28a71079a467c27746338c66184c5464c178a220f942468806935f1ddc41c8a650ac204f4195819712ca290c24485870a220f94403c80710790a7e2f586f124ba1c142f3873506de04c4075873303021c244d7829f07420c9c093813d16ee305c22289cd00fa25925bbc97b14aa11165b5836d16ed0a7e14f85e30bce497438285eb0e6a1ccc378836f135e1994098810b0a6a001c0bf832f0b9e08d42228dd114b2168c62b83df0dfe362e2778af0990318d431b8a8a9893372c4eb44458bd61bc42f3873506de0a7c0bf823524ba1c141978733135e04c408585350a6e0c0c3848563088a0cb2576c4a500c5296662493e10cf6) (q (ReplayFast.packedGroup 6 0xb7c077893f0a6a0c040cb84fd056a09b414f89f9019e05042a9d0410c0a40ea27ec17f0016060427e90c70aa608d44ef82291eda155605f80a48aa706040bf90c7001603041c880a513be08a47b644fd930a03bc49f817f0016060427e823513be06941118225134e1dcc7c244fd80160604060839113be02941118499844a3e121c8c0c1000e05fc005823704ae344403142df8256022c3b68131141e26140228a2506c205fc0c0817d07223f347ed8ff5044a277c11a8b0904ae096412d89c5134e246453a820103fa0b7c3614391808a28941878045144a06040be85eb0256022c3b681310dda283c13689f905f629e419d87770bce1cec4c2836102de05fc005870907220abc24c814112b63f142c3822513be08d411f87e2893305bc0c0817d06a20aac0aa80dd0d4e08fc533857f0dad0e4629b8fb71fbe3f9c9c985691fc63f8425e846526450e362f585e3030205f41a88cf9055504ae4c28045144a0d840b785e3072e0e9c16d870514ee04ac49f838d13f20bc417b8b9d134e12641c883370676271453c86530c3912660bf8243046a277a1c8c5210ef216fa1c6c12b127e1c1453b8779074e0e5c4c28045144a0d840bf8335043a0bcc4d3823513be090c35e421d8e0a05362f586ec82571c142f582f50dd90116045872114f201140a68499173a24fc095870505f20e32095c04501161c8453c814d09322e7449f86a7130a0dcc3968a73025617ac265800b030205f457f89f90d5e1aac5338a770a5a13bc1808bb901a21dac0a181971826114c68989c4829b01144c2808b06e61cb4539812b0b221c8453c85790e12053453b87050262283c5ce8367127e093c4fc834105ba0872127c00b03020d1c0678ace829b01144c2808b06e61cb4539812b0b221c8453c85790e12093c5078b9d06ce0b8c49f814d043a0d041a289f9019e256a10ec77702de05fc3a388e111da4aec7008169047e021c10e8390829b1ddc0b7817f05f20bf44fc89a706821d1c47088ed257638040b482430492021c4ef814d1389093e3908a790eee0dcc0b7817f0302056c16c82f30b9e08d416d82f5134e27e44ef893f06820da412191ab049d12660bf818102b61b7c2e7838d94ee1aac4fc412b8302049c09583270696256a022c08b130a0e345078045030205fc222cfdb0c123fba1c6c72d14e61c8453c857906e605bc2f585e302fe0604384815b05b21b7c2e7823505b629dc4fc86cd13be1aac1a0836909323fa2022c367055a1cb4539872114f215e41b9816f02fa1c241c682af088a01144fc834109320a343038fd689331ddc0bf8747204623b41128e0113be08fc11a404595fe1c1417c8a77008a24fa222c59114f215e418181810d4e11144fc8347064e049c0b382730fd2206c96391910e8e0d0c0f844458d4e29e43bb816f0bd6178c0bf828506821b343a3870511c223b495d8e0102d608fc10d80870723055411989de871b17ac37687050dfe05f40bf8fcb1fd22bfc638436b8b3228c21b1c11d02150cc617b8afe853f03ec1878a2484a303440a1410f850e0a246b4408b8bd6001c00587090de24974382829f0116043c4c289930b2a1dd412889810a1e0cc4393897506c61d9447c87030b4620e40cb897b091212942be8d7912010cc628789930b2a17ac2f381810e121cf44c3834d06de0c9c2ba84b70262049c2a980eb23ea222a128c10f132626142ca808b053e497438285eb0de2002c2f3818104a21cf41a6836f064e04c40a182e781a2042a128c52d0eea06040be82fb12de001c00587090e4e168c41c8975032e25ec1b18335094612943b2898b120223ec12981751c0201cc173894501a22492087c08b24ba1c142f586f1021e0dd4098810b0a6a09442d18c57032e128c38285e30c3e25e412b926084a317ac378925d0e0a0a7c045810f06ea04c4085853506d60cc4075800b0bce0604384873d069a0c9c0938143088a09421b5c375026203ac2f585e703021c2424481970b461cf41a683270e5619d40938445151a127449143318bd61bc492e8705021e0dd409880eb02de0a7c2f381810e120cc439e834d064e19d4093844514f62a14546850f0aea1dec67943318bd61334263925d0de21c1408783750262042c29a80eb16d605bc045829f0e121c9c2d18839032e128c12f856d024e11145bb8a7b14622a342be850f06c21dec9fe425f82fe11e411b410f8116497414f87050bd61bc42f1817f0bce043c1ca834d02621cf408585a30a6a315c0cb84a30c3e046c659410f96d6022c14f925d0e0a17ac378800b03021c24087825f0e4e0dbc193813102aa049c0a180eb0216111454289eb13620da41318167014a1fa411e8889082a15542ba825084bf043c92e829f011617ac00385e30016179c0be873d0b46315c38181971072128c25283df014a08f46648d7504be1bfc3ad82910cc10cb62878dcd1475097e5b5816f133a26c44d38995133e26944d589a106c214442be8390821f022c92e87050bd61bc40bf85e70302043c07582d906de1cf42d1825f094614c212fc08b24ba179c2f586f102fe1c140c0810f01d60b641b7873d0b46315c0b2c1bd1571043e2f5919f0116002c92e829f021e029404381bd030205f417d87050bd61bc42f187090eb60cb40b28eab0b46315c30f416596d605bc0c0836f064e0554093825f088a) (ReplayFast.packedGroup 6 0xba41b484af04c649140aa803f00ae0ccc1be809713a227544968511038a1f0408b437d92e225b44c5892506ca091c339817305c247f21b4c36912da024c48042e982fe002c2f38f471e823d2c1f28465044a3d244ea84a70869061e24c81c7049e022c3b686df01be04ac003818705d22cda1b4c09701222422174c1c7049e126404586df01be1db409585e31a19061e2f183011a1a05fc00585e71572344425084a7046e10d40c3834106d20ba40238c09122a19cc48e42e982fe3b6c77082e91dc50da60bf8b8110a23d021a0c17f02fa3f9c7eb81c11dc9061e0bf823712ce24144d589a3132a19cc0488f4a825705fc00585e7094612a425884ad0b6e10d409583010c2a061c0268edb1dc23b8c77282e988ca30b20c3cbf1125104ae25880071605037e045824f0dbe1db40e38499008a15d4180803f02560b7c06f805d00ae18540c3896d12ee24044c582e912fe19cc1f280931f310ba61228489000e002c2f38709093e08f44bd8ea50e3e1cb44c889750b0618c419d874911d2136445b80bb0452339a0c3c4890016179c0b7859701f627445088a07121a1dec288808f0d721eec26c886b1126061c505849f047a282475285830e3e28520c3c673030d037e16f803f0912001c174834106d203ec4e88a1106fa018c50384a50a22282c0e2882301bd0df625784a1121a282c047867309210da60bf800b0bce25c44b681a5157212bc25084a7120225fc21a8c048683001c25884ad00c5093e0e38499011617ac12743078bc6186a174c99b01f6259a127c76d049d0b9e00580a5094a02b2127c6ed02620bcc27e41c789321224022808b0bd6179c38480eb0222042c1bb86df05ce132c0e3873b060e093c3bb8341130e2a044fd816f0b2e144c3be82e90d56234445f889b12ba15fc0688a68868312240bf800b0b1615e41b4837d0a26143c1c283411a2212bc3ed8237123e4aec6bf89e686fb05bc2bc858b0eee171c4488cf30fca494c1a0877d13ee03444a7834518290d062bc8a6d13fe0d040688c1512c10da64c7896f0a260d043be86ab25cd071e1bb85e30e121c8472c8b4b001605242f38ea5091216dc1b484b1095a194c0e3891b149a01d44e341c7801602b434181c7131e25ec4bb897f12021de42bb8175182d071e1c281c70ef228b459d812f1b710da6341800b0292179c752848906d212bc1be85131502263c51689e714c22944544812f082e19cc831437d9b82002c0a4837d001602b40e3897b12fe262c480896d082e19cc0498fa286d3370400580ad0d0605241c2837d038e25ec4bb897f131625b42bb84170ce63a4460b41c782de071c50f8a45025e0d842bb93fc838f05bc1b489d313ae04bc0e343858a26144451f436982de0da404b8a95161a14ec29c8f9e86fb261c52d8a7d0c1e2782183c5d10b9612242f585e30bce1cec5418a91049e162c3bc85130d9a0c1c24f84a90b6e0e12183c99102de178c529857719e629bc2778c1d0b6e298c54c89e885cf022c088837702161b7c07584990b961224022800b0bce05f4384871f0e5a0b9c27d86af07120df40a581410ada10d412f84a3094a19f41088dc11662052c5cf83070b2e1a22183c1710b8e0c1c3cf8cd51ad618dc70743898d5e17442e584890656127c25484ab0b6e1a0c6e0838507122604480857f02ea18ca1c4c16f0ac20e24535838d14bd158651c89d5146e24442bf836919f50e260b7838913ba27641c6c57f182d0e260b783690c1e295c48a857f011e2a521c2c99114c62a2c30789e886fb1abc088810b05ea12241be899114de258c5488a5302de165c2be838d0ef2224450092530d590df6357811102160bd42b0837d0b2e1a0c4c7894512f6128c1c6898b12de18c41c2437d8bc6044408582f501d6172c244800b0bce0df4093856d1cb210d21bec5eb0bc61b2c00585e7030205f41be838d245205043328d1312950df62b0837d02de0e244c7898112de1df435492e68d5f144c2878a6c8d07165c2c9897e86fb1ddc2b085c71122226c3cf925311d60df44c7877d12dd0df60b3837d06c22b043a345618afe160c52344fb8b96002c27d856d01a2050227dc5d10b9617ac2f1800b0bce035c36684ef089a307421a42e781161cb438f811102161b7c0758499008a12d43c085610d060b9c4a2896302de165c4b08779091213ec8f6883d0b062d2c4ab46838a2603444b0456181d6122434183390d5e165c094836102ce1fac442856109f51abe0b88489131e26443bc85130b0e480c2c9897f093e1294344c97b00e62402341c17112e628b451785970ef2144c2c392028cfb178c2f3849f094619722c8c08f160d126604584990b2116fe1128f4a8b6f05fc0058235046e096405345b38e0a1666003818102fa14b4383879a8b2317ac3b585310dd915d65538b9d1249126604584990e0a0bcc17882f50ed6065c00385e3248e18822aac96d01e224b224cc08b06ee178c0bf818105b2042c3b586df032e14cc1b1c11f053f2d0c3104045811601143b5829f06c6065a14fc08b008a044408582f50dbe0a7c27e849924c113f62f18621095a10a224cc26304ba24644e28b4b00ea292a1c8c39102fe060424c8f6c872305fc0c0822324410b7e0058554853f25e4022412b82fe0e4411a4045930a022c2f5817f00160114512812b0ed61db40988a0f0dda))) (q (ReplayFast.packedGroup 6 0x16a40b08a59069a19443ad4175830e171c02280070bc61cac0cb852502e91cae2548a590e4f1b745a545c7808a17ac00585e7086a10e4396870714b212a454e4187801602b402285eb0bce06040be85c7030e10e43968707153a12ac227833f1f5a3d6c7c28f6b19323ec2383c5270dd5061e2e38187001602b402280070bc6196c19f84ab0e0e05840ba4707801602b432d833f03020d3440183268d77273c4fa809712dd196e0bf89528b8f061c00580ad00e6178c2f385c70cb61d6c33092510d673cec19d4685a35e0a3435988188cb7060400580ad030e179c21a85c7064e0e5c57f8373008a17ac3998c750d09171e039839507420d341a3834b0676031c0618af10bc6179c00380450bd61ae439985c70dba015c27e418780e61aec1d0834d0696061c32d46bb808a14940c08327072e0e6457f86850d760e8c1e6832b196e13ba35dc07324a2196a342c0070dc9196e00580ad190a0cea32ac2b518c9194e4b88a0b012e27422d7c1810b5d17b60cb8523169116be67a839113b114ee2948746898705fc20084c30a2e0ff41128f6e8a2f05fc1128f70898728f43398a36892f0184395440182fe08947634381844a3d7a1b4c2251ef50d8628b8400868300745fa43178bd6179c39985af0e69061e0228525030d098624f848482eb1aec22b4161808a17ac2f385a1179501ce0ba807302fa084432d818704c2178c0b0426182fa0844039865b0caa01142f585e30bce2c44109c7070e69061e02285eb0bce129c1d18bcb032d05d60be821100e619540ba804480e705f410880450bd6179c039865304c22ad458a8103072a36c439d8b09030e12c41c081970baa2d220c3c5e70bd61cec6d8800b014a061c21a867d0909061e0058141008a15b427f868b032d01ce0be8211008a13c42f685eb000e178c00585e703021c2432e853b0af60d5c3938213014a0e6412e80730b4e16842d4873d14b22ae419383f902860c5c0c380d116a60f8c19a833f86d225fc48a808f13b10cd67d88f8f1ed6341c7d44187800e017c21486e1030d0c5e48289a1092e1eb20c3c109001602940bf817d0682061c0cc8f6a830f0da4428897f01de282a039c04500e6065c0bac5270a4a0c1a039c17d0302084429d85eb0bda179c2f1865d06ae084c3b3825d047e0e642bd800b0e4e02943178045091217443b98c1324a21e7c18b807303821a140ba890112122474485816f06c208a43bd833482eb18bc0ba818706c2023c4a689cf13ca0cfc17286c2830f0114384898b12de1dec5878187098625c2342c7c102ea1eec4c5896d12de1dec114835f066b0b9419a91fb0d091f06480812911fd1eee0948ac2838325cc487808f13a501ce0be82110bce178c32e835724a20e640c08c130e4e15ec3dd81c11ec20c3c4a8890f00e628720e0c17d03021d9c12e85e302fe1f040e084fd0c3e3de436e830d14b11f060c08ec91daa0c3c57b47bb82fe05f47a88ec303823d3a3cfc007166d1dce244817d0302084429d85eb0bda179c2f1865d06ae084c3b3825d0af61c9c0fa80450e121f2c3b98ab9061a29643d6840f061a0fe400580a502fe06040be840709fa1e7c370819906d227d46168c548333066476947ad94b2259c48289a3132a26c44d089ab0b3a0bb404b812b11ed1e7e77d90a9212e3dac0588c6a8ee7002c390871f02911dae10887270cb91d260cb8529018e031413183a48e8f148c071472b8dae039a393c17d06ae1eb2383c6dd0c351b9692880e88daf178c6748da08d73148c35c46bd84ba187a35cc4bf18ea13bc22683de8d5f128c25484348d5b178c0bf817d0d571c1446146a989461a260cb85270c411a0e00380610c6f178c6d04633808a178c2f3874d114a205c32f85231ab1037e2c680de8c6327044e4866f1399183e370857e870b268c61283848b8f001c0c0832706960d1c07045bf8bc636722c8ca0b13a219ec50b458785b21bb2026c04d120a2fb449445838ca210a210ec2f3043915fe2f186208ac326d44a780711215151e17e84fc820306040be8100838b071449d45439682187a29dc5e30bce4ae229cc2fb01c1144e2f586e8838b05f449f8937038a24aa1c2c9ad120a24a44d089a90a420e1227dcbc1137912667d0843f1f1911d6257861a871b18146704389921a09b4487438582ea2aca127cc81049d0df6253861e86bb084419dc33b06ba23fc03e890686bb01d455d894a8677370c489433382fe05f4131805703cd0c5e48289a100e62522174c68b04210b162f582c4849f272431889ca838f05f448c8907122a24440e2c3e519c1061e1ae8316825721b445b84750882150a06fcb0b0aee4c2a045c5470b0e3142022c24f0e0a071c24c8045011605fc3b686df01be04ac0c381c505d2095c11a42e9894a128424f8489000e178c00585e703021c24173823d1d4a1f2c38f872d0cba0ba44c5897b132225d43188ff3061e3f0a174c33306fa0ba44e9808f048d0ba62cb816f03022c1c04789d513ae27a4288833b05d10df60c08a2b0b222792199c59702de244c4888921121e144419d891d05d3160c3bd863127ba1d22123c17f066507160bf85b705ce07144bf89d914be1dec12382e9122a023c199c5bf1e810ba650589d906ca05bc0be80af04c62fac92281550a2200fc02b83331276045c1708dec838b16dc173848902fa) (q (ReplayFast.packedGroup 6 0x17ac2f3818102fa1d9c17885cf05561b9c1a98734825f05fc051823680b307dc0228059025e169c03982410bda0cde252833a8483011402c82410b4e0c34198c5e30d520c3455c424183ee001c0bf817d0482193c91381e68483002c02c812f03ee01cc0038045061a178c1ef85eb0bce06040be839907420e9c13287670b7e198429386dd0eb61cd41938c791b1507de097804500b20c3403985e30016179c12081f70806084c05283310b7e498436e861507320e8418b86610eb50cc602285a7061a178c1cf870524a2186c3e584a30905084e0bf817d04ae2e140f341f7848204bc02c8073008a17ac00385e302fe179c0c0817d0426128c33081e3066207dc11a4331808a09040038059061a05f40c08213094a01842e8800b014a046c02285a7001608f41d7850a860f088c83f42db92d2023c483426780ea27ca125c90900ea275a109c5a7032e148c29482128493018c1d284a51999090602280590b4e0c342f182410a4e23f2120c04500b20c342bf41f7872a1d6c6de41758b4e11f2097c04500b2169c1868007030205f424f81970a4614a43cd8ce901cd016603980450bd6001c2f1817f0016179c0c0817d00b208dc2db80a7072a0e5c1b883791b7a061c39e875b00e2065c2ea81298a521e6a038c4b118550166039800b030205f40568129024e01640978175136625b44ec89d1121205bc1b3859b049605a495d8071129a09040fb89cf067a0b747168d7d1aca0a346ae4241821207a60ff823e82eb04bc02c8129001602b403981e5030a05d418e81e902022bea0f4c00b015a07940c2800702fe04241208a0b13da2bfc17b867900be06644cd4175801602b40f28185028205d40f481f7021209020f4c9ef03d226d20fbc351020104be02c81290242002c0568073008a04bc0a081870b5e07dc359818102fa27444e9826d139e0d4467482aa83ef05fc0ba81ab131106961128f8e82eb26e40f48a04825f002c056812900b2049c0bf831d025e0b6c38281f702ea040417b8109034a09044cd8a0b0cf2069c7bc4241801602b41c8824702fe171c15a86791ef1069600580ad021208fc03989b312da27644e881a513ce24b42cd877903fa1b6211fc17f030205f47af8f6103ca2da479f41f7801602b402c817f02fa22b4097870500b204a400580ad00e606144d9896d13b227440d289e7178a0cf42cd877905fa1b64496418587220a340c24175801602b403989cf13ea25bc4f689b513fe07940b783670b3609043bc91b5257607f4716412f80b204a4093800b015a01cc0bf8aff0646098c133812f02ea06140f2828d13fa27d44f68db7133107960bf817d07023daa0c2c17f06d23ec20bac9b312da27644e889cf132a27940b783670b360b7419e8b75257605a2097c18102fa3d841c88bc5139d01660948121001602b42d78653067e04a400580ad000e06040be8059060609b40a086bb0ece0d4408082ab05ee306406140598ca60cfc094800b015a01cc02c896d13b2274c1b3831d030a06940ba812f05b60b7457f86ba82eb26cc19e817506621aea0d2c073136608fc124824d064626544f281e5195506164ec812102fe11bc23592c282eb26cc19f800b015a001c2f185e7030205f41a1833d13d21aec9a487670202306461a412f92da166c0b780450e1235a44f585a90e421cb436e86b313d227844f389d50eee15e4246851d106d01663298129024201cc0bf822906ca04bc02c897f12d209040ba8967034a438c23390d882eb01cc4b4833f0e12098c19182db0e0a0bf417b898f124a1aec3bc81730a420cf471692b311de494c3b189930e421df44c840598452194c19f8129001602b403985e3012e270402c817506461c1421481e508ea03220bac229067e05fc0c0817d04c61d9c4d186bb034a061483f40598bc605fc655826706461c140f28621134601640d28109127603bc7f3412f83ee25ca094c00b015a011400385e3030205f40ba8187025204bc19f84b119561acc0cb85230a4e14a4310821383ca1e6a0fbc097143d04be00580ad00e606040be812f1ec20e440ff89b2825f05d400580ad00e604bc1098307136625b44ec89d10b360d9c0b7833702fe05f41878f511e9e35540b482af03ee4c3a183c17f061e08947a8421393a619e450f412f82fe0dea094c175001602b4039817f04260c1c395812f02520dee7ad8f79061e274c0d58a04825f002c05680730bc6179c0c0817d1ec23e141c88f5306f626cc4b6812f040227847c1871f0cbd04a61bd8129138207a44ec41299b8204a44e481e913c904a633989b312da279c4e88337049a05bc2cd836705c609b41c986d9139e1fbc4968169019e04a44a6437b9456274c3398a1e860f002c05680450bd6179c0c0817d0de61b7439a8a590e7e3d6c7c28f6b1f620c3c342421382ea061c02285e3067e1acc10983070e0a1b741bd861f04c60552183c04502ea061c19f86b3060d084e0228175030e0cfc35985eb0bc6179c35c835304251ae60228175030e0cfc35985eb000e178c2f383070a4e1b740cb87350e7a1ae41ac8af08d6714942578196830f01142f585e70b4234820bac00b015a01cc02285e30302061c0ba86b314b20dcc36e832707420d2c19d8c850c351ace00580ad278a1aca395c5eb0dd5171e00580ad13b225fc49d80ef048d05d60c3804502ea) (ReplayFast.packedGroup 6 0x4bba045c345011513062608bc2863b0db418e45218952348a196c4cd0659147664688388087126c02144c18bea249a1cec2a907390ea62fd83a8891f00741e444838b4645fa23ec02119c911d62f991c888ab0bcc26043a7869a1b021d2c52b06550e4e37f86930be61b2c1a991c8870b1bb42d486ea87031c640148b71060a345c30b866285cb0ed4312428f803a08043fc8811234606440f881ef05ca090c146828f06be20c21a8c605209d0c1e6ad85d485db181483142eb8a4e065a16dc605208104be2208549234d043e097806080e707dc4928937127a496c4a182eb1271016617082ef142501160228073021e01642e486330a4e178c29285d104374d4c30d41cd861e2c5c0f9418b80c21b5a087c17f039a021c10d818b021e12c4126c237067d0246522897b0122244a0c3c96913820244483410f80b201cc08788170316086c0e68087032e061c0b08acb067d05860bf82da821f062c10d81cd010e043c02c80450bc605fc00585e709522a740cb864b02c2061c22a824d19560b6c19f424da62e1034126418b84360734043818b021e01cc022817f0e120c1c0cb85a9046e26544b689d913ca29644f58c4d091e223417643078436172c1a841cd821e01140e6830686f7178c601430783160164039804500160c1c1a885a10b52061c556837b015a0df61b885b686f705fc0be8237136629647b582011f590d460c5810f00b201cc2f181970c660df42f1800b06a2344430f43518bce002c21a817f046e0dec4d94307831601cc0bf800b060e065c25884a9014e08dc6244307831601640398045001605f42e585a10b522ab49de89b3015a088216dc3710e7108860ff871c8317002c10c821b015a062c02285e70442065c2d081610c960b6c02285a900b216845568073000e178c5e9836885b7361c02c424d8d7e1882110c00b0432086c056818b021e016403985e30b9618cc11084a906f9088600585e7086a001c2f1890306d1086e0878045039b178c18685a711f9062e114805900e6011400585e7039a169c2d085a90c962ab40c541cd84460c1c114805900e605fc0cb863321de08044b482db012e12944e0410f80b201cc022800b0bce1c240de81cd043209342e585890b4e16842d48187015a192c5568303269e2964087818b860e05fc11190ef21c6436410084671381043e1c8817f03ca3eb47bc8d730402088410d81f1139a2024087818a849b073410c805900e60114278800b0bce065c31982e7072209341a883af0c9614dc2b4838503ca19b47d68fa907023d6a1c2c00b075e0e4402284f102fe08a4183822319b641048778381897a4a6c6674307845205fc0be830686a3073410c819705ce01640398633008a001c2f1817d06a20c34252849f07be0da416d822903fe0814858436983ca07fc4df8499088211247c54351849a073410c819705ce01640398633008a0d441fc86b3094e0cfc0f283690ce627045f5807514890da67d68b251f450d4602c824d0cfe1b1a17cc3fd092109360e68219032e0b9c02c80730c66001c2f1817f049a0da417c8617094612c41ef833f03ca0d444df89c11b8a08941f0435186a2291403a891485f30864173898b1392293c17c84a500ea247217cca5f012e0be21b4c21905ce4d8c25484ab14be272419f82f986a20792126c05900e6065c12584a90499092e00585e7086a129425189c9123a01d452741cd80b201cc022800b0bce0be40e6864b0aba065c12586af13c9092e0cb800b0bce192c4d9836913b220e4252824a86d319fc0cb800b0bce117c21a824d894e1b1a0e6c2f912da01cc4d98059008a1c241b485cb0b12169c2d085a913b22ab44f5836d269e279452c824d091e07321b4c07305f226cc02c81970c660b9c1b484ab096212941bdc9d713ca276431a837b0702456c235914a870311bc233916a86f705f41a88f6886d30b9c4d9817d18924d8c4ec833f06a23dac7b284651ec50d461a882011f2d0d461008b011f590be602c85eb0bc605fc00585e7046e095c109823506e236f40c3874d032e344405f91e5014d090618791dc83ef05bc0b989248387001c07180e905f22bfa094c5eb0bc606040be824f14ba2b345528947051a10fc8a04059808a178c02c86e102520bcc12081c302c2065c29286208387090409483a702fe0e5c11a805905e6011437085e3001607dc310830d03850c5e4fa867b139d07de094839f0eb6016417980450dc2160c09483a702fe0e5c11a800b014a016417982f5000e017c120839f008a1b9c0fb86e10bc606043848621061a149419f81970b42061c1938127070a0c5c60481e5030a066433b8a02862f05fc76986071d8d0906094805905e6011437084fc8253011402c86e703ee1b84039800702fe060409483990742056c28481070a02065c120875b062e0382120c5e30bce1a345a586608253016402285eb000e179c0c0817d048205541b781870e7a04a41a181f7008a001c25f85670dc90d0e16a8d5a8253065c34c8128863b16740b5424180b2011437085eb0016179c1ca81310a12041c2808507032e0c741a683590e7a05042b6835104810c7602c8395008a04c42848501032e141c08386e10bd6179c3998735063a15b41a183518956129c341434380b2011409885090a02065c08386e10016179c120c435061a129434141f7808a)))) (q (q (ReplayFast.packedGroup 6 0x97c0cb84dd0a4e043e00385e30c42043c10943a39232060448f80450b421c9c1ee86830016179c21a83a30c6227ac38689e90d6e26cc319852710a2080448146338bc6186c32886328c63247c2d0868307ba1c9c48c81810bd601142b785e3000e12fc3f388370016179c21a83a30c62247c2d0871f008a15bc00384bf0e2118c60c080451186002c2f3843502fe05f42e8844f095212ac495821112060ff410389c9120e08dc318808709211c9e48f8683123201142f580070bc6002c2f381810b4a15bc49a84bf0fce20dc4a284350e4e24024a2c0450b4a15bc25f84831d720c344a1c9d713ba0ef44ea4935923e01142d2856f0d0617ac00585e70302131c4618935086a3ae44ef852b07d62752295c4a10a5524d60c08045123e15bc2f584c711860f74341817d083e0e945ac88511256240c1088207178124ae022818102fa2144481821119bd249e4ec89df07ca2752380c52d0e0214d43cd492398ae32fa48fc9230d06199c48c80450302034c0bf891f163e05fc0c0854d0c12430a491c6830cce2464022818101a6412446191090a9a289a333c5eb0016179c3334683923201140c080d312461a0c4938945125301145c1492792861a0e0bf8181126a248c2f580450d06233c2d3857112551a0e0228573125601142b9818101a6412c4948683144d248e48c80450302034c4918927128625164a28a270a9e41224a2c0450302230a4a1c181220d24d630490c0924f248c493892912572464022818101a605fc591891e925324640c083152095249e49180450302034c5138609123205fc0c090c10a9e40da491c0450ae216942d08919008a0604069892714f628943868a792342248a493d1a1124601140c080d3123224940bf83ef1a11249650f8a650e1a298a491c04502fe002c3ab8395074208d4056855c87bb01141ee49218c12230a48fc609206d24760038ad292370dd42db4919830201140bf8d4892231a74333c4c90cce3692481c90306220c3c8374903a24a0c5482642558876133420d92072529083e12a8235072a083a480c69d15de155c26448ff86e61dc247ec34d0eb109ee25184ad04f523ee2ff84e30c860c341ed43a98bf618a41d48eb50cc123d63148ebe8d5f11e435748f3845208947b948ef844a32c2476c4b10151235e15688d691d7214c0cb8431099523a666d8fa880ab098c25580550195238626f885286a71adc3ac835325dd230e461830f062a4442461d0490622418245fc02319a522f612e8d1a915b2dcc07448979aa636a45ed83de912718a42278a9d0c9521ce0228872886316842d38430912301ac68747838f02141c26687831b492236431884d08320f9c1e345ed90c617b2184cbe3061232a2445c69d14b913d600a84f4911311243f2480380361124401486b889221aa442d01922ea3e9c8748831223521ae5c783c690a7155c0cb4851889e065a41ecbe9106f0c54188904690630c4432a482380562d42406c01b18a60f1a401d3f919a11fee00c80131ded1e9601587a48fcb006c1e347e3a7aa20220e5c81110121ebc4518083092218f20e4c1c9039605523eac1ff0ff61e5c5fc47d383fe10fc3dc8bc68f8b11d444b883a8f83403426990068f770f2c95f8847050a464497482b88f73006440888090f5e212c3f98083079e012c0c647ada39e4afc3fc84cd10c24e1c8cb479f98ba1e4e3ca898c8efb36148e347798d2a1d3c366442b84ba10aa3b9c02103391d8e008819d033e1d6e0fa8285186d14ae29581968d63080440646238236188a12cc01f0d61027e002806500be027c12c8c8486332c6c21e925681b3001419288f10ad203640a3429b85360c6239cc06d075d19de14686768d63178c2f09296826705bc0b88132885b1ddc3bc86b0868310b463f81eb18e631f45f7801d087e355c399884b10c20d041e383e987d21062399c7f91022190491d8bc6885b10b401e8d56885b0d04216472d926a1322216c8110ff231f432081a7178d0d0663e8bef003a1e420f5c72d0e66178c0f58c7f068210b46ca434198fa07fc1a08bee83d707ac39c8d95006e355a3a3cc11239d1ce639687330bc201ac09c428180da04e20f5cc7d03fe1cb43998bef003a178c2ef80030f16312c3f99191050a19040de81b7043207ac1818281189e0c3c619801f04f11cb63968c7d17de00746ab860918fe1b6600187f30db11cce2f985f11e691cb60188d568e571e2c3ca885d0bdb21349d2427f8bda09fa390c3710b720c9a38fc52915390f3659483cd13c610e238ec997132a003a38cc2fd00ae48322cdc2f7191505a62cd81688dcb17e43698665099a1e4a36ccb510daf48ec32046c18bee353235cc46b0452475a359c031007a3bca357c47b032d1aa641a8c9681371ee404d468d807200d47a4468585fa3402341c683223e153c88946838a96153488c467b8056198a33bc201186d198e00187910fe629fa32fd2db24b1194e90790508c6b10ec5bf41258052180c06b82a3024a498a319c62126ea186a0d2c633034a3dba319c2230452434205cc6ff23421bb41bb80b88c4b112499a45ed9a5e0a0a2ecc52b0bb10b0e11782c31881171e16b81108b5f00942fb8455853a311c6d987b508aa06822c1c6030fa515e601188bc8adb0e6461d4185830a07922aec23d0b5d0e0600b87d480df172c03743458702) (q (ReplayFast.packedGroup 6 0x2540bf83110b1d071608a830f0129055e003800b138a26e407d896a822b0454022818101a6002c2f3817d143e055c21a843916be274c2dd8655038e113c0e286308cab01140c080d3143e055c00585e708722d7c4e98537012a001c2ab85a514622cbc4ba8097049a03ac32b41c7808a17ac2b784dd032d07160fa800b0bce10d40be84ab089e129c0e281c68b77002c0be871f0a52224c2558211121e26ec0e2c0930441055e5af8157008a15c42d2800b0302034c0038975143e05fc4e98b2f012e254a0abc00b008a0604069800712ea287c08a8a2702ae14a40e285a9032e2d7c4e980970dba165420b8b4b143916560bf88f31f450716022818101a6002c003897502fe08dc2ca415782fe08dc022818101a617ac265823313a608940ab4115808a06040698007001604545af81c512e9055e022818101a6088c0ab41c5838a16ea2aac10b0dce042208ac115038a042c08485550dce2d7c2dd8595808a06040698a1f13a62cbc04b81579eb63e8c5918fb2822b0714022818101a6001c0bf800b02ae165404c8a1f12ea19545138555144a03c45af89d3012e045232ac0450302034c50f800b000e25d432a89d3012e14dc34686ab140a03bc3418b231e911aae022818101a6287c005800712ea274c04b85eb09961b9c5978b0d16463e8a346ca1f13a6025c022817f1efa08947d946558a6e002c022818101a6001c4ba80950bd6178c0bf817d0432107c50280ef0d0619547ec8feb1e9a00d452e8241003a400a341cfbf1e7a119c7de4655812a01140c080d30bd6178c0bf817d16463f843468fd10482297400e8ffa8b2b07142b985bb083e0254022817f03020c3c18890651eba411415a85951415107e0bf8181083d16ee04a804502fe0604187831120ca3d74822822313b2165623388c28ae702541878095008a0c447e44555808a30f227dc04506224092268c55513bd107e0ad8cee82af071411980450ae602540c080d3000e002c20f8a2712ea13440ab854f0a9a40444188f9e82af13ec2a58fab02ae406a27dcfa502ae405a268c0450302034c2b98a27046602542688fc90caa3d72268c4d11eb220c47e044d18a923efc32a8f56883f08cc1f8c04503022482119c0450ae602540c080d302fe40f4513830f2315071602285eb0016179c21c81c50ade2df42d286f10466011400585e7038a2df421c856f021616942e58537012a17ac0bf818102b61ba4677861314b20934195c0c7067d08ce022800b0bce071421c856f0b96001c119832b00c2098c06343a3812a01140bf90f7208243648758fe706222b5a195c233008a002c2f381c516fa10e42b7810b0b4a172c29b8095000e05fc0be89b725620cfc1268a590c2a20a42df424d808a05fc7cc8fb31f523d2c7bc83111c6908ce00385e300ca08cc655861e8467001c03280450016179c0e28b7d087215bc08585a50bc605f402686210c3e1c1412682110466088427d8ecc846717ac0bf833f046619d4378424d8016179c21c8537000e05fc0c082b70656093461c432b812a01140bf8181107a3c5c7808edf1c6a3c6a0e2c5e7001610e421a855707460cac0038197095601840be8851042205fc0c08711097e139c0e2810b07e243b41ca83a1073e08cc16c81e7067e2e740268ec087e3001c255806102fa12a42f1817f03021d9c3558b4a8747001c2708710812b02541c883a3123e011404a8219078215bc34183f116b21aba1f8c3a3123e011404a8219078215bc34185e7001610d405483e589562d640cb43c1801635421d1c0950432247c341800b0746107c05683c087bb494429d43c1872202521d1c683123e01142d0856f097e02541d181970bd6137400387108747179c4488390812b1a0c022818101a6002c2f3817d074602541e0843507ba149c44983e487bb247c04a800b0d06179c1e0843507ba2d2c54e43dd923e025402285a109fe15ba1e0c0450302034c1d1891f012a16842b784bf144617ac2f180070fce05fc241830d143a286c1de8b18812b01140c080d30746274c48f86830bd60f7404a85a304be15bc1d2c5bb032d0256022818101a60e8c1d28a3107ba2894341800b0bce05f421a8a1f012a0f041f884d10c2628ac3379103211a00748ee44d1830205f422883e5842226ec0ff820521150f0604a83f900161a0c2f3843508760e8c48c80450302034c0be9049210a175c408884b079e43ec22886b6812b0e8c022818101a6287c00586830bce10d451283a5146216543ba891f07ba24642f580070bc605fc0be8a1b0a220f942468e2f209242fc84285d71022212c8e0872724c6131c51190fb22120f04268897523ba0db404a803915291c9e21d84cd0a5a34ac9fd910921f6113442943a5923e0f74022818101a60e8c51289d30d0617ac00585e702fa169475c856f086a287c26383a50a5a286c42883e50d6f3384318c21113750f76022818101a60e8c4e9891f0a26169457243a38e4e0e8c1ee86310bd6194693e85b68c63060402283a307ba230c4ec83ef13bd0f761d18727123e1a0c48c80450bd6178c2d184830ade131c1ee89eb0e1a27a4318852d0d7e065c3aa84a311e918c61d187270a250f76022891f0d06168c2f5856f098e14ac12f819709ba14b408743a3923e1a0c48c80450bd6001c2f181810b4215bc25f87e7106e0e8c241830d1286) (ReplayFast.packedGroup 6 0x39f4121c23302fe06040ad86e1043e169c0cb850d0196043c4ea89e7125a2424177849b00922152119c1810dc2087c373808700fa049c003806500c24a941c584a50baa279c49689eb12da146c1778de711a61bea10fc5a70bc614a4107ce53032d07f618185a700fa01142f581fd0a52065c28584a3093e129410789d1140e2844504890d1d721dec3758a17254a25c4180859d097e00fc1b08a0c841f083c0c082b51a3107f610785a7000e178c0c0817d03fa065c35784a3093e12941ef8061039a0ad4089908521f61f4c88341cd800e01842f181cd13a107f610785270a4607f408789d083fb07f4051892d01de25b2107c04503023fbc188900e83fb001c24b41139e220ad47704095862e280a03ec09507e201f204ac07d012a0c3c25040998016128c476407d80fa044c04c85eb001607f410786f10ede16dc056420f83ee02620fec07d022602642f5816b02df07dc378416b808a002c57280ac80fb044c04c80450bd601f43788eb90b560b9c341819680fb01f4022818101a6044c5128099010e17ac003800b12ea165c0b58ce314620db418e87ef11f232fc90087050262042c29a86af119e181c119416b808a06040698113144a002c00389750b2e01f404c808706b60e541cb837706ea05ac4e992bb0fde23e40b741c78a66070629a862082df28c43ba8a250b2e05bc02285eb030205f465f92010ce228ac30a91a1133a0aac3ab824313de309c813407d808a06040698113144a026404a85eb02fe05f407581c1056a28140ad81c70caa07dc17a845f1252233c0988a27072a0dd481689d30706089427b820d24a2459c4dd895100fa2b9a0fbc00b123602b20e3c0450302034c04a81c1056a281404c800b0bce071c0fb84390ade246c1e041f7830201140698113013217ac3578cbf0a6a19520e3c045022602642f584c703fa17ac26585570132002c2f3821e8383044c04c800b0bce07040e381f7041e087e21a83e5014d083e08985eb038207dc2638045013207f6357852d197d07de04c8113008a06040e380070bce17ac005817d0ade163c21c8197197e1c1438041c78bce17ac005847b0872169432883c0838301140c080d30226289404c85eb000e002c11988cf099615c41e089750b6e03ec1ba8a0482270254022818101a6002c2f3811313a607042e485a70b42192c2db8375140a071c15a8cb70465071e022818101a607042d08a270b92179c005864b02fe071c11985051f6e3fac2a78fe0838f01140c080d3038216a45188099010e002c0038975063a1fbc47c87ed10da1fac92987e910ca169c08989d30b6e0e642e58a1f038e19bc51586910c5e0dd45028775072a0db40b785a1144e162404a82af0eca1c2c51787570a421a9c50e86f70916105c2bb8a2d08e6112c326861307f6286a0e3c0450302034c08989d30382169c2db8375140a16a4518800b000e25d41b685a1144e17242f3864b0b120264043809502fe480481f88f9056a1fbc18e41c1808a0604069811313a602642f181c1032e071c25884af017e0736109861e838f071c04c800b014d071e0e08197008a0604069811313a61294251849f121e28742f1817f0bce05f403a857b041e26ea0e0c0450302034c08989d315ca07042f58706838301140c080d30226274c1ba81c10b6d044e08980990432002c056811503820e5400383dc8383149c186817f0302140416c82f30afd044e10c8099008a06040698113126605ce2948115801602b417385a7032d044e0898109008a06040698a05000e002c08a80ef12e904561b2809502fe05f40d58fb71f963f9c10f811502fa05fc7e582e102e60254144877c822b0b840b98ae303fa1df204cc0450302034c003817f0016070432b81c7013225d408a8a0501de08dc4e982470452088c8794115838e01140c080d30cae107c4e9817f022a07341868a1b0b4e16ec00385e30016179c130843707be28742b784bf034a0ef451141c7812a01140c0830f038d073632b81c102fe08dc0e684d10ae507360bf8115039a08dc0e28657038201140c080d30caa274c123822904460e8a0e6c6570b76070408a8095008a060406985eb000e178c0bf800b03ee18c425a8667098e14dc241852b07be137404c8a2512ea287432a8a1b0a2a165c24983bf1f763f747a28d89044616140e643bf8cae02541df804502fe0fac7a3900f0f0a3f7a2c2c585240513760e086570ae615d420f84d189a20254022830f09b91956003800b0caa0262318c1150c6216ea341c5eb0e061bb22bacb9d0aea24fa32bc1c1021616ec32b85070b1d195e08a85a70909195651280f112e916ee11e811489bb137425041c196be070402281810b76071c022818101a605fc4e98223045241022ddc1c1012a01140c080d302fe3d747a8831113a608947ad44dd8622088c7ae44a1812a01140bf918a8383045411e8095061e01140c080d3022a16ec2f5865509ba065c2508a1b0cce120c50e817f0bc6001c1ef825f13a606941de8a23097e289428884a314561294487800b12ea07042cb81e50c3e06f435884470d8919562dd81150c63163c24245bb812a0c3c08a80450302034c0bf85a70b4607145128a27169a254411b89d30b7612dc0688a228b7705fc47788e88b1f011400585e70b9615bc75241c58bd6335a08ac1c5022a060402281c79186))) (q (ReplayFast.packedGroup 6 0x131c2f192630a6a014c022817f001606043ab811105aa1b7c19480a30292065c28e856b094619f455a847904be2b2408a81630382435c0e2c60521dd070611282231b89058e00385e324c601144e98943158d026604c805302c61404085417585e616fa04cc1630132014c2f1836282c702642f182330b4e083a087c39907420ca2077cb1507320ca204cc30d046501d60228181068e0ca2029c0450bd6014c1868075022e028c491407580a60c342f586f10dda16ac62b4053821e17ac04c86f101de058c17e8333021e026403e80450bd605fc005818102fa056c1c5811705b21ba40f380a306b60e5429a8615007e014c363819702820b7c3ab8489093e0344081823d0cfa045420a8ac900ea0cb40e08175147501d648b807513850706287857d02ea27545218a3d0ce22e8a0bacba9077a219a0b1c0ef000e05340b1811705ea028c0ba4163821e087a0a6c5e30381043e07780990b56058c1bb810f0a6a0532087c0ef0b56043c0b18397000e05d60cb8aed2419058e022877082af0bd4098410f81de02642f5817f03020bf408782b10a6a161c2f5811386ee1bb2087c11301de0bf419981bd008a3ae404c807d0bd6178c0bf800b0bce06040be85d10946127c906810f06b60e641bb82df0292050429b80d1019e040c263866119260454442816302ae40847f9875f1fa9055e0bf817d24be055c670807b10b1044e0228b2c81df026408980ef094a071411d837302e908ee0e28117043f026462d421d83fe00649cf41c581de129404c80a3032e07142f587bc838b03bc25280a3032e044c04c817506ee1a0a0bac5eb02fe060416c81750dd903be08980ef013201142f5800702fe0604030926107320e840ad8329014639b2089c0ef01320872077c21f022603bc04c823b0e0a0714098837505cd08ee04c82338bd6011465f421f8226045c077807d254a02640778113022e028c02285eb0ad61abc3818cbe8227026408984a50bc605d431041c58bd607141d241758bd61bc438182b0822703bc04c80450bd6002c0528eb90de103be00380650226013404c817f01de15d477086091db503be55c84a3022e03ba089c04503021294064839907420ca4077c485014701f400585a3029102662f185a701321a241bd80998bc6001c47385a701460264294819701de05d40894129955604a44da411385fa483424f84a300fa05f408980cf02a60a440e6c2fd066601142f185e7030205f43308c9303c605541ad811502c62aac5668aa5139226d44838289050e1b0a0bac5a700fa002c2f3864b0aca142a0b1ca0913e61734527891305ba0cf436141158bce178c330824f1c99044e24f82fd0666001c0749235067503be2d3852900fa002c0688143097e142a04cc0a30132178c00388e70b4e01f4022817f001606040be80ef032e128c2528061136e186c382924507320e841948149022612fc62241138bc6186c3828007030205f437f879a81df02642d380070ba2149c29180e70e920bdc03085be8093275449680491211028e04c85e30b4e1b8430d84a30909026603e8045000e05fc0c0817d0146086404c815b0dce1b8408b821f01de0bcc0f3803f00a60454952850d0a4613fc28e879b0d4e01cc3228a93131e28fc5368aa114a103be30780998b4e001c0b1824902c600fc08980a30432021c2d3807d008a17ac003818102fa073404c86151942065c28685290a4613fc0ba8d430d221054952862f0a3a1e6c35380ef126e24c44a0893d05c61bec468893910d22ea2077c07d024e19144c780ef142507362d385e3039a4efc0cb41cd814605ce10c82e682c7028c10c81630a4e04520b1c63702270e5c38280450bd62c9a087c04519c5028e02285eb014627540878113047624b40b181cd02e60e5c3828b26839b169c1984173808a05fc0c0817d248a0e641d08263065224244e9804917923bfa0b1c17f030205f40ad86e119fe15fa08bc23506de04c2089c0a313aa021c03e8127000e05fc0c0803f02260194496896d0a3e03bc4e8823306de0bcc16c40ef86ce03bc0b181168227028c0b9410f8c12044a051c1130c12028c089817f039a08ec087804d04871814784410f82fe05f412b810f0e0a079a11dd0df04c1073615780a3008a3ae42d3807d000e178c0bf800b0bce05f40e6806100c60c0c29482570282065c35788390fba054c06780d10946040c23a857b0eae2b2412790cd087e2b1a089c04502fe0604089823b217e437418881cd022608ec051817f04860984781821300990abe03e82af254909862d380450bd614a4180920d072e2dea11dc173022601140bf818102fa24b44b690bf1fbe437483b80ef03fb07fc9e74113822600fc0fe80870b4e01f40938045039a274c4ea8173125a147c08a896d0a4e279c17788ff13d6379c11d87ea846b01140c082e0839b169c03e8045000e178c0bf800b0bce06040be80a300c2018c29482fd04ae065c357850b046a128c24f839506e21b1c50e814105561d5c081857b025227ba089c1fd008a17ac0c0824304c2128c25283171d72084c3758301039a01340894317808a17ac0c089d313aa27444848d4302260c04024892c85c30e5c1cf8328855f01144be42618b4e065c293824303fa01142f586eb1d72350c4e94243808a06043708e7d04860dbc194839f026107f618181fd0dc2) (q (ReplayFast.packedGroup 6 0x196083811900ea001c05e8065020e028c029813d02c232ac026833f0dfe3b5209ecab9017b041c051807500a601140bf8181017a184c08c86ff046e04f41a5832907320dcc0648a59067e3ec209ec0750e0a041c57f8b0e8233014c03e837d090102f6003805f020e014c03e817f0232120405e8b5c8233041c022818102320ca41cc8c8482330e84642410780fa002c0a480750e0a04640838075027a042c38281310bd605962d286f0820f01f403a813d00a617ac0b28075020e16942d98196820f05fc11b8106827b168417541078732014c19580a300ea01f40c081071f0e15742af8882820f01d4382807d020e157c08cc599032d041e029839906b6016403e8127008a001c00581071f663e647d18311124a118c4ba8a3102d21fbc47c9200820f014c03a8059008a001c52c86150c260194063804d1dae3b3476784651249039e029817d1ed607947b28f6308ca2762051c0750e0a014c03e85eb02fe002c0c0817d0d4e028c296819701de03c4277810701ce052429b85d50b4a042c378815b05b20dd4056855d018e0cfc48e824d03ce296404a8613051a013476240e783021a9c02280e700ea1c14051852d032e01f4003810701c2054c02980ef099a002c181813d065225f41cc837306de02b42d6855d0212031c278833f097208fc9f9887681cf01d438280a30a5a065c353807d000e041c070815301e2014c0778045001606040be80e702ea05244be8329015a0e6408c417580ea028c29681970d4e1c14078810701ce014c07785eb02fe002c0c0817d0baa169408586f102b60b641ba80ad02331574063828d067e3d9a083c0dd15fe032a078c55b00f9039e03a80a30a5a065c003807d01c2054c07389ef125e016450080750a5a065c03e8045001605244b785d50b4a27e40858a0301e21c3480d40e780a601f4022800b030204f4194897d196e0dcc05686bb012a3ea2051c6a700ea1c14003818102fa1e6a03ac0590bd6001c2f1818102fa01d405181070d96039c3cd82f10dda044e2d084f8820f028c03a85d50bb2144a051c5e301461882071c05300fa03149db8480814701f403a805900a617ac00385e3030205f40518263018e120407185d50d96039c17b879a81c717ac0c0810b07161bb2051c0750bd6001c03081750b7e0bdc07385d50dd901d603e80750016052203ac07d00ea054c02285eb03020ca41b9836f0dd501d6022800701c2028c0cb80cb00ea2b441b98112819701f400581408147001c071853b0b9201142f586e919fa2de202cc045014601643b885a50195028e02c8107014601f402285eb0bc6002c0a083590eae04640cb85130d321b440c582f10a0204c20c5c5eb0e0e144a08cc0590196028c089c5a10a25041e02281811665032e03e8045001606040a1814906b20ca202cc0a300fa17ac0058059032e01cc28985a102920dbc1c2407380fa002c2d283730291016602283950eae13ac2868107008a0e543ab8399014617ac00385e30da2044c02c80c703150166083807d072a028c02287570d4e0e641ad8053024e002c04380a70902032c1ba8379007e18cc039805902321f245db92bb11a21be45308169131d044e292811282cb12041ba83790de1044e2f581130a2505360638060820f01141ca87570146041c091814d032d058e52c8952829b058c03e85eb001603440a0814306de05320b1c045072a1d5c1cc807d0bd6178c00586d1019e05040a185cf029b1684376410787320e5c0bf817d03ce041c0cb85330299041e1cc839700fa17ac2f1800b0b92483407e86d101a205040a185a106de044207ec07d0016033c0a081430b9e168408840ef80a601f400585e701f9028e37f807d008a002c3ab835901330d340a04053814603bc0038107013206040be8539020e092405180ef0132014c0b18ab70cfa065c293810a82c7058c08382490a6202620b1c107093e0cda083c1070b4e026429381970bc6028c00388e700a601140b180dd0466324c56d850709dd058e05180ef000e041c2d380990a4e065c2518705030205f4363879a820f028c077810b00a5028e04c830d0146315a077c0990a6a01f402285e30016179c0c0820f0b4e065c251849f02c60504083867d0cc20d3407741078016014c107807d02c6050c0a080990a6a169c0cb849f0946041c3828ab7074e04540b2811b047601f40938007001605f407481c300ea1a9c1cc856d248a15420b1c07d02a6011412f8c93013201f4029820f0016087c0a485350b4e065c24f84a30bc6001c473817f02fa084408a811b01a21ab436e861f04ae141c564816305ce15ac125836b038219c4877425f813214d410785a7032e127c25185e30bce05f433086bd0419087e04c8535041e169c0cb84a300a6178c022817f030205f41a583290732187c08d864e8147028c10f834b0491083e029811b041d093e48582671369083e04c8535030205f411d820f05f6033c1248197093e129433e835c849301f400582488477026429a807d0016034411d81970493168c0a1423b82fa127c252835d0467127c2518099008a178c2f3867d0d7e3afa107c0990a6a01f400380e902a6087c1078196843f014c0228181014604441b78328841f026403e800701d2054c02285e30bd6083c36987590e0a179c251849f0a861982107c09900fa001c07481530bd6) (ReplayFast.packedGroup 6 0x1c425884a90d1610d45dc821100ae08a41b4407180b2103c02385d10bc6179c30f861b00ea12ac38c80c70dba1b7c060857500e2091c11480c280eb178c02c840f0c36014c10c85cb008a001c030805714b208a428b87710dba1bfc1ca8101030a27c202bc053043201d2025c047008a05fc7698f091e7220c4772404780a6016405e84a900fa12c4633804b000e12b4030817f02fa08dc0238057009a025434580c98422312204ac2290801015e023805300fa016405e84b118ce002c2f384a9086a12b40bf82370aba015c025800700c2099493082f305ee08d42c8809504da30c450f404780a601f402c80bd0962319c00585e7095210d4256817f046e157402b804b000e01842f183df008a17ac0c0817d0192011c30a826524c20bcc17b868b073e08d43ac8ac9049e1b346e2838901623002023c05300fa016405e84b118ce05fc11b800b0bce12a421a804b000e12b4030804d1da63c9c797804708ce2452064c059017a05f417440bd8096015c05e80c780a6179c02c84ab095e178c0bf817d0c3e186c131870503ce02fc11b8a59018201c4061c045000e06040be80c3022a0bec64980e0818705fc877860922b5030602c84ab0bc6179c0be876a817b015c029807d02fe319c11b8a5900eb0cfc32d404780a6011c4ec899518123c9c2338f2e808f014c0bf80931276268c02382231e11019602c8007072e0e643e6926080af1554025c0530016016402584ab014e12a4075817f02fa08dc19f8057089e084411089c112d226cc6dd89c880af016402584ab00a6002c053817f046e0cfc254807502c5012e025806500b2103c02b407580b2172c03e804500161dc447f82d5029201d4088405780a6016425980571571019600580530bce10d402c80070bc605fc0be84ad09620f7c053868b046e084419f8106809701642e5805300fa011400385e30016179c0258065095a12c425483df014e10d4283856b0292028c0b0833f162a1a2c063407380a605fc2ca8073080202f40d2406580b201f400385e30016030c253806524c61134060825080cb05fc032823700a6016406184ab067e1744253804b00fa002c0be80c9029203044498211044226cc4de89071392130c03982f9034903260bf85e302fa028c327861e818705fc032823700a601f400385e30016179c0be8435018205240a180a301a2030c08183e3067e1984063c3691891030602c804b0b96011403ac5070ad5019602c85cb00a601f402285eb000e178c00585e702fa12046338d1102d616dc03a84ab072a05240a0843507be15ec1088759019e03442b581150da604a4564404b8222012c02c84ad094e12bc0058d110b9601142f5817f02fa0194327861907323ed2032c0530016179c21a817f046e0cfc0738065033210a436f8a5880cb014c19f8059091201f4093800700161c744d089051356268c4b389a70ce6164c09587ed2369012e088806500a6016400385e302fe002c2f3817d0d1e12c4254864f014e10d41ef8cef067e039c06089951212249c4ea804b1d990306029817f034a16540398bd70332100405ec46507fa28da039c5171f31019608882f500b2014c2e5804502fe07dc11b82d50ee229644a980530bc60cfc199861e80c70164060800703c62cda02cc0c900ca048c0cb805900c601f42f5800b00e605940a1407381920194091819700fa054c05e807d008a002c0c080730b4a4a8a05ec5eb00c61bc402cc0c900c602f4032805300fa17ac0bf800b03020bd40658b5f01c6045c098815b0dd20e5429a8141032e034407780c7067e4c5c02c40e380ca046c06440cb80ca0bd4064807d02fe002c0c0837705b2047c0cb85a50292050c051832e8193018c03285eb01920c0437486ed06ee055a064c05300c602f403e80450bd6001c2f1800b058a032407880fd032e03bc06581110292054c16a80e30a6e16940aa86e916be0cfc2ae805924c60f8c30c8613087629641348fb31f4607d48e54059817a01642f185e702fa115c55a8665020f08841b489b281fb01942f185350a660a7a078c0650bc605fc0be80a30c9e03c40e3819681e3028c0648063058a0194003811101fa0cbc07440c980c6014c05e806500fa01142f5817f00160604266852f01ae065c06880ef01e2032c0a181110606028c29b85a506de33bc064855d0dd20ca419f834901ce041c20991d309da31240c28560820f05fc032817d0c9e02f40838bc50dfe0612083c05300c602f44f891c51f29018e032807d001614a40cb85a1029208d403185092419018e00381070bc60464931810f00fa01942948197001616840a4823502860d2c067804501460cbc07785eb00c6350c5818b1508ae073208cc0650a52065c2d0807d00160942087c0650a52065c05e85a100fa002c0a480a3018d041e1fc807d00ca14a40cb800b0b42052411a8143019e014c2d4804512fa028c19784f1017a01642f585e302fa140c2848d4301a2483434086d3067e10343098a59066902f6032805300fa011400580bd0a52065c2d0848112fa052205ec06500fa002c08c80bd0a6a065c0a485a500a617ac0b740bd82320194029807d0bd605fc0c086ed0dd20bd41bb82d9254a319c2d28197023e038a03ac05306f90196083811900ca01d430c81070146001c0be817f00ea1c14032814d03cd028e0228181021d))))) (q (q (q (ReplayFast.packedGroup 6 0x83c91884652065083e2029028841b0b5c34d80cb0332083410785b102e5083e09d816e841b416c09d85b11dd5080e2d88eec82c70d448244103862200540b140f18622005401881a4818f07fc98a40c381e2013408180c7041a030c0bf84050c0a41cc82781c18a92080a081c20d0186031c0bf81c1009a007410786050205084e21e888c8383007420284b50382083e302816120e1083663180c382fe031c061902b009a0d5420288c3247d080e188923e83ef15243ea810990c636b2061d02b02fe0134061810883d305543a782a715b50426202904920b6080400e9273055a49bc07e905e818705fc063902b02123ef420290490c4e007425a85f10382417c269828d03d20ab4061930083d306e459581bd11823baa084c17f018e40ac20280eb05ae05640f481090d0a3d540bf85b520921a6c06384b5009a16e411e872120ba08e415f846b023e0de482f82ab14420a3418441e9803a0b5c93981f5176206f420290490c4e12d41d985f1188207043a8905f0cca134c146843b27cd079e34d811e83cb08bc99341d3805600540d241cd851a005433d40c7818e06fa0e3c03b034907062f8869b0dfe0afc3a686cd16264e420dfd0670c0a4162063c0c701e1058e01681a4818f031c0bf8063033207040b1801d037e00ec302904f20e6070e18881a4837f00747e48fb90622069401881bf1db1070600e806320c23ef416688c3209206940168eeb037f235c59541a5a47a4ecc8ee4163859a05fa063c0c701e3414c3029050818f05fc0cc804d07721a7408f801d0e12018c063816301fa08045fd92550f2222cc1f98db91b6a03c482f416387721a7408f801d20b641340b186050ff2207c0818ad920d9058e82d8b6f1f85018e2838062818f01340b18605018d0666631902a83171c6c5fd40c7818e41aa0c3c1f1030b4f8c5b24181862241520bfc0ef0aa505f634e84e523ee131c281857082ef4c5c12a8bb882eb07fc27a410d876a043464f84ed0726191c41d41738c0a3bba0b7c60520d505ae2069304822708949f740cf8d3a138c06784070c86044c2644169899a1e020b2c5f51115058e063905a82c3134c3cf4007800e0b920adc0071b55055e0038cec829f001c10b414d800e4a120a4c00704f104f60038b048263001c916412b800e16f2094c00718d1048e0038798823f001c9124119800e4e3a08bc007260d04560039296821f001c68a410d800e232a007c007001d041e00385ee820703f483541019636212c14740fd8402039a078c43d051e212c4308b1b079e22cc20d84d509ae12342c691f281df1824303905c81cf10f400e87c5099a0c6495f873f01c70a1456d40e1840213d206bc50707fd034600385f3077248b427387d10e4a20ea067c3d5187a190a065c007177503262c68476818f080421e801d06fe1eec20d84cd0a6e465a061c79d10321cfc36a40c1887e0c2a05fc2a907a213b444e4051821a06f402840bd976205640a7817703a6166a053c0072515028e142847481330aa404ac4ed08e9024634f807d9a66311a03ac023023613b49e38c2280e7001c1da842309da232c205840723be20ec1c98647032e0a2c28491a080e30aa423a4067899a11d2032c8fd15b5018e003869d07720b5c1018da50de217bc2d287290ae10166305931701ae07845dc840d02da2cfc64184ab00cd0126012829d0091015e1fe848e80a7073c30e88c7078901361769056809700941d84049a1020e6c15c4047800e0edc98e404589e610da005c02701d1001e026805902fa002c00384b10d16015c064400b80b2014c00584ab014e05fc11b804900b212ac5a584a900c60134023805302fa27940228395041a26cc0258a590dbe0cfc0f4404b809a2424024803f00a60cfc248404580a6016425484ab009a24244f28049007e172c0228771067e29642484007800e012402680590bc605fc2f3817d13ae15ec02580bf046d012e029800b014e1734029817d01220882003c04d008e01642e58053008a178c0bf800b0bce06040be843b086a001c06082110cba15ec1ab80a90aba08341cc80a302b61dc44e989d1067e296427d82b51ef1001e21d804b0016014c2f38435009201642f18661000e12cc2048aab014e002c02985e7087610d40c38498800f179c2f1843b0cc2012c0058053086a01240268059000e05fc25780bf07be2aac11b89b2809701f4022800b02fa18bc10881150eb2324c04c404980b2014c2f1817f00160124032861f095e06fc00580530bce01642f1804900ca187c2538435095e13f4038804d008e26540548c090aba012c52c86dd0dbe0cfc2ba8ec080cb012403880590426019425780bc80cb01344f280590b96014c03e8127008a0194484877112da0cfc52c851913d50126038804d00b2014c0bf800b0bce12b425884a900ae10d44ec80a90092157402586071b45015e02c84b100a605fc00581be809b01340b98058809b08641c8805700e6012c03a809500e2014c026833f017b01642f184b104c6186c3829260809b01642f1861f0962013204ac05900a612bc19f40758cb601ce02b807100a6086402c80470b960114114824700e629643b8839707320ddc93085750dba13f2039c22900ae014c02c80070bc6002c2f384ad095210d41ef807280e3011c02c85d1241a0c042a3405780a6016400585e702fa) (q (ReplayFast.packedGroup 6 0x423477d803104960d5409090b906220f8c1ed815887c7048485c831120fe1e147b5848107b708648ee405185ae01445d84317876e18a42f887b6849718141ed824b062e0f4e30282cd17fd0c5e3028efb04960c5c84683e317fe004c061830f00621a740e1830907a642e21f1c60504963bec01883172152009c08c8f6b0026119c3ca88630832469421d853707bf1a742fa84c91b4a32dc1ef84070d31092e30290ad04960f6c302831721523bec1f19033017a3f5c0098b9a87c7181477d831721520f8c5ff8fd7002613dc018879510ee470c69390b887c7181405ec0bd17fd092e302908d04960f6e2d88bfe84971814856831721523bec01883db2066004c12586db105a42c4266843b25890f6e302831721520f6c8568fd709ee3bec1f18ca321720b847b5869b0196364485843e388ce0b847b543db8c0a3bec5ff803100262b7c40881590386086485c8cd10d360f4e06590b086cb141c6d240f7802603da12fc27b08a2097c00284e516e10c5e1dd860507e20ffc8468317176642c41da817b0c0a0fc41ff908d07b642e41e9831100262b7c1b243db806e00c41f143d38b623bea18bc5b1076a3bec18b90b90c5617d49f5431780620c44184cc6d0026476213dc4510bf618a435083d307b20c5c00285cb0631097e1ed84510a7a0c2413d885311c2102c12f42f390220c440f982f30f1d107e2668d2a881f13b4962440989ca4b12200c6971a790ffe20283f18c0a2ffa1f2c03d18190f8e77d814f1ed50f6e2288d8307b50f76270890087b723ec37e43d58c5201ac357885108690f3e5898328879b07fc9a243c58876209a1e0c2730f7e1c5a1d2c1ff07490efe0a98140877b08a441143ab84320eaa09dd20f055a04ea1d4c1ff00321f545fd844911521ebc31f808b01090e9e21f86e2834f00640d343a580320e8e94c8a8e87432184543439f83ea46a49704109803604221cdc1ff03e10e5e0198cc5255e000c43188110f520cb21c8c08d01050e2e9728272871306bc0d6881c870b052c311437f8e66218446a437d803633c21bdc01b1b2d043e034810e8573153c18a8e98849310fc26687ad232e0a1429b824905710de6255845c86ef006c16a43738ace1da499e436d805e044a1b5c01b0bb507660ec8772857736b442f88630fae46a415d43699b5a10fc42d88450fc90d9e06e833286cb477440f883486c71a7408343618aca1f421aec31523b90d6e0ff9273055a4f3a1acc30f251d0d5e188928e86ab425c00b8efa867f006483a433d867a007400b8ef4867b420c00a8f0e8677006c0098eca866f004c76d43358c061072199c19f23d20682151c2a310f10cc62f88106865f4ad420d432d91aa1104668809326cd0cae01681c28157207c408831103e209cc0fa80aa863b17dc024420d84020832029c38700a50c6626f8896862f137c47540df8916037a115c69304550c3600d886a861311441d44307894e0f32000c001183d035e34e80d68603006c3fd42fd897e0c1a17dc5f71c89095e12b859a852f1a7c14b42f7803635ea115c5f704550bd60ff878c85e708648d4865e85e316e433a42ef83fe0662176c01f02290bae18780c285d307fc57140f180d203c2173c1f506060a7a172c6091a31089e6eb82270c210b8e0ff843f257d0b86034800685bf068c30492c2843f07fc21f821e85bb4dc40a342d990c6232216ac79510c610fc9a08dac858b133445042bf8e9a038a0ccc28d033106a600c81a885631a8469e41a98352069e3c887f916a2069c32041a9835a06a43f18bc6855f1fe4155c84b23824fec24784b90976162c2bb851109260282103c0030f521e544548441040e18fc8ca8085051a022a153c6070c1244c214fcea32686205a148ce3f1c82448488191270203134c080428ba24203f4881428988320a1e8cd83ca81e30ed407842798c4e1a543a68dbc84d34bfc43b84170975099e2fd8a5c84cb14b43744263887e2bd2130c40d0846455a128cbb904a24c5a12fc5fb07b508d6142823484ab1b6c26683e3087620b2128c4cd0c69093e2fd8627076a04c2126c695057d092e220882c843f087c0014249860648fa084c795021104160ff84f50209036603683b701b2003a123d09103363f3a11fc5f5025108ee008813c846b133425b88ac8467158c35091f6844b16a472e421fa32a0a146bd41eb83d604a210bc2231bbd080e0178ecc8333210c0c8417f80d6174a0b9c4e7114905be00e81ff087e1eea0b1c1ff259903c6011800e819f17d426240c3818605fc0268203033205bc0b180cf01e216c410b854902e600ec3028859002a3bba0b9c3110b623bac00a802d10fe48f482f82ad0d261bfc9ae40f19f923ef407885b11db1033e10f85b1042e0c4406780f102e5033e82c8eeb019e00b443f905e843f3f247e08fbd062216c40678ed91f8e00c443f416382fe10140b14217a0c2083e302907283a70c440e9416f8332080c061817f0d36032c2d8816f02e63baa0b7c01502de08041078fbd0c0a3f12107d313041b1fe4408818d2476377a0b7c16f20b5080e061817f009a05640318219041a083c05e82170406087c11285b102b20864778923108ca3bba112c03116a1087e83088c306aa325c408880f2382322494a905f099a17fc97e4203a0b2080c0789068842f02f40b1420f82b2086481a902f2056) (ReplayFast.packedGroup 6 0x171c7fc8adf1dbd063e7749051006247641cd4179a26a18148a3410b817a042c02788c3210a40ac848909f0a9a009c8c1909918ee3a64266909d16e210ec8ce885f10ba1f5c5b98e788217013c85140bd880a02f40348007021605e48849113211243fc179843f10c64ec488e417982f201a45ef810b017a001c00f818f034a006c1ad915922d2406c01d821e834b44b47fe913d062200ec00c81a4831f426c85790931fa60c4400d81c682f30b440c7810b817a042c0a0cc072211042e05e814300d2001c1db81230602042c1ad915907a61b62085c069076e048c05e82c10462042c117815502a605041818bb1037a20040a1c04f2135039603493ab000e10cc18380551a1607941d9814301ca322c0a3411da0060d2c78f40bd80d2001c05e811d02460edc5ef8179210a444487d81f7220d05e612c817904da00ec00e86d884db3fdc0fb8ff082f3423c7e6908709ee10fc0bc4259a10644147f690fd09ee00ec00c8549254104760348007017a047488681bb867a42341a48f12823b01a400380bd067a18148428f1103fe49cc16b834b1fdd02f61688537023a2f7c9bd806903a202f40dd909f22c6075600c835a8377013c1d98b2b02aa0ab40a98274823b02f4168853700d2001c180806f04b24dec3b8811d009e4dec29b806903ca0ecc0ea815502a609d416184f7097a21dc4108a4904da06ea161c35b204909d613a84f7261246e213ac1fd20490966034800706020b0416b85c7188213c40a984bd028221dc1818347069a208456d81bb0497013c84f41bba35e0d6c8c0411da13e0d6c8b140bd85a201a408e81230bd2074412c937b017a0ecc59582eb02aa46340a980b90012173c6b8411d849604740c7c06f0ad5047605e832b037601a4003830107660b0c0a9814706060d1c1a68adb0c0a0b9c08e828d09a646bc0cc8a4907162064670884d0de61fcc2f887a31be6063a0ddc06926f607940db81bd03760ab45e78007060205540a9814706060d1c1a6827515b620643f9860505ce063c146811c80df168c03742e7a26a3fe40818f16849702f41958069000e0edc091830105a24dec2af877100d2001c29b81d50c0a04741468a4910ee12ec26987df0799075621482fd234106ce0de86408287054c22e8155094e075430f411d86b64592085c0690902029420181b6817b02f403481e5058208c40aa81530286171c284856a817b0cac1db80bd0a6e0edc03481230496460c00881e5058208c40aa815302820c0c0858111037213c428081bd097a0f5443787f3071a0632085c069000e0ab48dc84f1021604741ea86af032e0b9c5fe8c671a2212c42ee81b2865701a4003804f214642442098fcf0656426463b84cd09a64284214d37b03ca0ecc1c981548657460c008832b12bd104e851831100d2001c8488413076e17842f490990a9231dc26684d32142056482a8219101e325a209d0a3062202f429b81590b8e0864278929c88230b5c0168fee881721848e08791191e34121ffc605222d0fc66218ea685a301a416892a487c7181480943db80623b921e9c03100763b9a1e7c60520490de66678d4b22090d5618a8308869700b436c434980621b62179c7d521fd0bae0eb84110e061882173c06b18ce0de421a4055815201540db42d182860d2c1e7424b80d6172c23d93b8843715a4036853d19c1084e19383491a4906d61888bd481ef00ac07b4157809e2eaa07acba724b1037e013811880a3212c54f400f8772003a027c6050496014402780df1ed6425c01b80f52152006c0ab40df8d42425c69b90a90036037c83f803d05a9037e69b90a90772055c01d80df1fad055e350815681eb0f6426691b101e9055e39580f590e642c2027c05107a6181485c824b211a055c7b59097009e006c188878517aa41fa027d09706aa3bec1fe803706221e145f9878923ba41fc40f87a7043249640ac82ad1fae06d40de87a5009e03d4049847e82af181485c908d0622055c01e803120fe2f5477d41578c0a42e4846824b212e01440ab90a903f31a741bb415780d60ee4091831106aa055c7eb8e0716de0bcc83f41578772003c04b8bfe81bf018c04b8114819b105429b856705d61ae205ec115254a055c1a5832906de0332007c06b001d025e2838d470f01014612580510c0a42b405e8fd701be025c8468609080a41fa04bd097003600ec30487950f221cc483f8863042620442698cc1216242dc10c809681bf0144302824b215a02f45ff8fd7212e42a406f84052119037e1db819b01e640cc140907e817b18145ff8bdf00a1017e00f811b1656075c66082d115e6017a028c24b0c0a425c85683551df600c41fe8051017a3f5c1698381082e03b205ecefb07fa00c406f80bd2119037e3c587952322217442682130f4642c485b8097043205645ff4097992e07cc0f782e72171014612586051df60d5485690a900a23f5c10d824b212e07e485b8b670f420c0c64e82ad099e13dc1fe80311bf237ec23f92a1070247748f0809701bd086e77d90971fae2d9c26681f9216e4234079907f07261dfc023875910750486209821a80a3181485480bd0496181484b8efb07fa00c41aa90ad211a0144819830f0f2a1e44426881f0f4609cc85b828500ce2632028c6050496425c77d83fd06aa048422f860920fe00c43c4847f0f4e13c402841218c0a))) (q (ReplayFast.packedGroup 6 0x16c07d81352216443c0808137018504067178e33024e0b8408090fa826b01d409d8135018504ee384812705c2181414840fb8012016c022800b01f6030c09a910b026f0064220813b041904d630291210032110436c83f5259d03ee004805b008a002c07d910b05c203f487d40fb8012016c02280fa82671e4410640fb80160b84302828a80b7013c842400b87fe441a004c075008a0024061800b00b604cc34d80cb0a960c3c9438ea7026a13c43ec8861238204dc44784bb0b8e054c0cd80fb226219e49b041538f823fe209dc861154504d62a588a5099a2dfc25d843b10e2473440b413380ea011400480c30016189c317805b21320c3c753884b1a9e1a6c9bd81e507662b545ea8155026644ac0fb8751229e121c26992b68013002c02d804500ea04d409d818f038e007434d937b0c4e07942f883b3023e0c8c0aa87510e7614dc0049291149207d4431832e80130a140a98008838f1a6c06581c6831f4dec0f283b30646063c0aa413b80d2001c84881e92142134c0348007212205e400d85370bb504d60938709213239ac733869b019644ac00e8135229e0a342698a49055621dc462881f0f9d04d634d80cb2256007431388a50e9a07f2005c05b008a084c061813b045e152c1878ea7250e1f6443091c109e204d409b84bb029613342e3800b046244bc0cd90088463483c6578bae801733845718285001508be2a5909d043f0c3c74c413ba132452c64c813b229e204c7904179a6f601a40f283b302aa0c8c0bc41e9a6f607941d981e880b7011402d821307e2030a109c1bb00e906fe00e8160831f1a6c31387510e7614dc4528adb099a0d3c25d9207053d04ce126818f064d016e02d80750d36032c9bd804f008a04cc0618605226e066c8098bdf226e07dc79781bf0702084c12641bf9e5e06fc8b7418f8ea209341a38ada8267016c03a804f008a063c03a869b019607dc09941fd899a07941d98adb06460a149c28a490a6e2e820e8c01905dd04461f78b9480b7011402780750376030c1878ea707e204445ea805b1e59044600a811080b704ec02d418f83a201a49bd818e83ef007400a8f18837701a49bd81e5031f0ecc19183bf02a904ce30283491e5d016e3028f2e808b01140a0804500ea18ac1db813300b618bc5c893ea80b7011409991830286004403a862b076e454c100869b26f64fac3bf81e5076605545c9874b00b632640cc90590606303a0bcc153028d04ce8c180450286004403a862b076e181434d937b07661dfc0f2811f02aa1d4c8b987f116720804181906700b6303a022c1790266460c008806b00ea063c02290fb0c560edc3ea884d034a442c053872f221d069622483cb09a61dfc8874045a3060044035862b076e06940dd80450c5e07da022cce1034a460c0088709008a2cf4939830f055a416c54783a8834b0edc0d280a7038f0e9489941a583fe460c008912f24e60ab40228652831f063c0bc8133230600440358075076e071c31780a7003e06940fe81611e2907f631583b700621e543978341026107de1a093ea838f063c0bc8133230600440358075003e18ac0d2877f038e00c461f41c78f2a1e443978bfb22450696787803115be2d443fc86d6831f063c0bc8133034a460a0dfc031100906960d2807483770a34524872e834b06941db81e6834b004400f8605034a1814753884b0f2200c41f688891e65069678e813b227d063e0bc813300ea0edc30281e723060044035862b0e120114835905307521f543974179826601d40279183210a4244008806b0c5605e4815830f0efe428457e872e82f30edc31593eb008a18bc36040458ad201ac31580448267009c8c140f980761b62076c605224102f6695929b027d01d607680f9017a030c0998405031e01d48a488c3070648fa03ac17900e9063e03a831502f244248a4912d07061d840ff8e9922ae0b2c8a9843b081d05e600c831507362044430835b223a18048894075a2b245e48b4911f003207fc3b08465061e321c610917b15ce00c480d843f1e6201d489e413381da050a07cc0ed017a050c8c1801101f210140df813306b64422099c31503fe49cc30282ad1082447207ccb8b22b103b620280bd02f203b407c81330706230c0c7801d06b648fc883418fa47e4542099c0ed01f205e405e818f01860074302813306b6445a0c7c179017a030c302912907e245c207cc0bd01f203b20bcc4052306007c07680bd01f205e48c18011003e063c0ff835b0db249cc2088f10831f0eec1ad8605037505e68c1801102f244444618b3c82f307fc36c927305ae0f4a0accea7022300c43c8410b86220e6a07cc3bb009e4214461902b2146091c2a681590432175c408880f2382322469590a1099a10a2076c405017a042c07c81790186153418a811101da04cc87d81ff07363a641658811221610ec8e0841f258903b618a854d220e00641cd80ed10223fc48e082d70c9232d2099c31500320e6c205881082230c542a68ea70fb221848e08137026a04cc65a8d2b0b0213c42e3818f07e234148ce848b0221063e2a68315026e063c07d81fc831f3fec1e680270469044628784f10b2e07f43b082ad01f6493c0888d8c82f302f408580f901864d341878019167903e68c18011004e007c0bc883d031e03e4408839a81f315343ec91c10f2204dc65a80f909e2) (q (ReplayFast.packedGroup 6 0x47c8854045899a134c02240cd810216c47888f7f011b00ac00a86d88103020404680cd21323d8c11e909f045211ac06a80a713b61bfc13c842f0471035684f9099213a037c64f84ed084620ec2038d86819b0234071909b1ec6020484c86a1213e033426491f7099a035484840e3811a02048508f632132427c071909109a6035600d80d481c73d8c84f846b045216c407b8ef881bf424421e8ce10dc50236040808d02021a547c985f302663e5c3a6811f019600347c480e501c6037a099c20101fa3e242d88ecd002a4a4404ac2850129040604683a51f35039600e80151f123b341da88be81bf2294266874d0c4e4a44524879d03ea218c42682ad053e34bc372408d81ca0404040808d01be21cc1d2817881bf0e940ff80190e12050435080df102607fc09b802b190e066206fc1ff22ba037c0998b2a811b07fc00c912b229221cc108845b2296112411e914d18c208a49cc808d0ab105e68969157114a133402d4141a25a0e9c8aa41379e2e062c792413388820e5c371813681bf0e9406f41018102039409981ff0d4e006494882850202049e3a68ada820307fc00c87090282049c0bc819902fa2cac66086d9043200cc5e3818f102210fc08087af072106660159271040e10fc897418f85ae3fe20becf2507523c5a0bcd12b0752452a099c709003207fc0999291050a0a34899843f24e23ca4660801f04320bdc4048bc68267399c735912b229e0a342698199239e0c3c15740e58102039434a83b50b62047c0ff80190db249cc019802b026e3c840998f248283030c1878b3c826f0b5c80540df81be453c220915c81cb00640ff85b107463ca41de9160810303947b18081051a00640ff81910ff21ebc0cc8303061e3d542b487cb00da10ec16e40e581ca1dfc09b90910282426c39c812b20560c3c43986c119c211245ea92711df1050609b909121420edc0a08ef917ba0a04815414189a618ac1db802b23621b0409841378b623be40a0813720550506009802b06b2427a09bc7cb043605e2072c77f026e06ec0728b2b055a05042b1873902562cd46644141951e455a072c0e5028221cc0c7414183fe05040df817d00560a348ca41bf9e461ce477541bb8b6204dc2fa812b031f1d2c5c48f22826f1dfc09b417d9e52417c1e287ca82f310ec9384141861e05040cc915c828332646678f291b02204209fc87f22b904de09b8bd5061e04fc00f8148827f0e9482f413ba2c21d8482e41378c5608fc072813b005604dc3ca813f2262458482e806d0e5d04fe6c088110452377c0e681ea82770edc20a87091e2e34fc69d8f2909a61a6c08f8f2519320aac1474137805600541ac880522c104d6114846b01ed04ce235837e823b18ac2b487cb00da13ca072c01d002a3c5a06fcf291976457206dcda71f2902063bf8f9a80c3046c00f843f003211ac4728b6310b60fe43d4884500c20f2c05784cd070a020206ac43f050e239204bc033005a3b3202ac69d0239002e04b803b0012035402a804f00161a7400c80db0f22083443980e481b7032c30281332241025e00480970016037a06ac00900aa34dc00583fe80ab013c06a80550012025c00580da823b016c3ea84cd10c61cb206dc0db0076006434e860505aa440a072d1210282440206dcff502823fb206ac009012e002c02780df0076001c3028069209e44a418a821c80ab002c02a83ff0016013c004937b230604ec0088143023a00ec00187910fe6204406a813f040203b206ac3792249015600583ff0016013c004835126f604ec8c1801100d61a742b286f5196e369426484ff01aa036c0ff86af032e051c21980e509520c0c02a821903da20243f993570319047604b80df8c0a3fd2005c0df001234dc08e80c3009e002c187803b0439002e04b869d026a04dc439800a82a710fc17b400b80321a740ff815300162f820a9d01d1ffe050623281008017204443087970bda002c8004137861e032c8fb840103fe14dc24382cb0882407a09acd370ec207a480a411d8012037c2b3817881f300ec188821c81bf03e40da80de812f025c007814081f3013c0048019023a050407c83ce823b037c00483b900d6048a06fc04f023a002420a8141026e037c18081c3007604d209bc009082a05041e980df06021b6206fc009082a037a08ec137023a00ec027815303ee1b620a9c009026e037c08ec00926f6047409dc06b0d3a04ea08ed1830022013c1ad91830022013c0a1803b01d60474302917c823b1e445fd811c828701ac0034137809e002409b83e30283018c04b8118827718a4488855707aa1dc42e884ff04ca240209bc0092306025c0088605058504d601886051dc9037e06f817c820f0c3c17a407587721a5c2f981068013002403a82c70d46079413f82bd0636055207dc2010c7d0116452910e801300240a08009028603ec0229155026a44b400e914900ea07fc3ea810124e6218c1568dad0cf214dc0bc9361018504d603a869b019633848a98019041a49cc16b9007262616c479140fb801203ec0a141018faa0b6207dc1010c0a0e948bb405b803a1f54131400b88ca2352004c0fb0012011403a800b00b60404887813521f606ec57c80c280b7002402d81370202181488181bf224d04de07d8075026b0ed42fd817a820307a403a400b8012011400540fb8012011403a87090016) (ReplayFast.packedGroup 6 0x15e207ac16b01ea071c75786090c0e45248ab9109200e1d0418880ab056a218492c88411032206c0fd88a3112a23643648717083218e42a2860c81eb05ac0e381bf0c12009c09782e10706230c0e99107229e03d480241d383a606d47de80f520bd074e887904916ca4bec46e41cd90c2470420d93d7252904be08d812e837f05ac0e381850c5e180c0138609201e3e748a89111036a41840788f2b0026238c14281be838f0614301862f004e0a7466381bf86661cda0b5c16b004e0ed47578b61022a18248a482b920b106ee01e820282d7009c1da816b037e0244304812f022a0e0c4618e9903763c82097cf931d9a00bc09741bf804e0ed404881bf022a18248a89061036a44420dfc6091f3903d615a80f516c906ee017830882cf068c0ab4137955e3c8204cc08701320232097c013025d046e5dc838f26de170204cc0990c5e059c0d8813702360b920d8c4ed0846221c64f82a90c320d4c36741678446180c01a862f004e0a746d981a1037a07d40f7880b0ffa06c415688bd04f9046e30480270c0e4554111831103e6203c8d488310c0609cc5d28285056606840fa9161044607cc40788db1012228c40587b3006a1d0408d87130c7e18ec2a0854d2402125447b88f910da1fbc2388167013904de304933a813302443048223013204dc0dd910922ae325c3a08809114628620ddceaf026f024404c8609044606ec2a48133037e1e1418880ab023621848e08e7f1cf604da0dfc223034a3c420ddc2230c06009c88881bf201e0ad49bf81e1037506fe0b581bb834a3caa0dac60326d905ae0f0816a834b004c42b419b800a0dca029c5f700a502e634980b88333006c19f418f830a171204bc03b012d062e004907a8017002c022418583be0a8a0bec18300890026004804482f300743dd4177840a2f320b7c04f20ed05661628474826f1524918841b252a470c23484610afa143c1e1924e826715240bb411b830a476a081c223192d03f6013844d01c713a41498196812b17ec445408d808a055a02fc16f03fe092202dc69f022d01162028045009e0064071808d00b603f40718095008a017c081860500aa3e8a081cf91021620445b78a351e89017e07e83b90d3a017c080c6290661017e022805f012a038c02d803f044218147d98dc51f5a072c085405b820203f40718095008a040c39c933d099a2eb402d8832820703f407180450206030c5a381368207017c07e862b0ac61a846648b2b19821b9c390873c81fb040c071805f008a2ac407e81611451040e022809501c62eb207ec1d7165633041d982f10c2103962b18cc9044a0c6204ac5b100bf006402f406380da0ada02fc04501ca0564071811b00c6011404a80fd0e46017c3028fb3020604ca07ec0fd02fa18147d481791f1d05f60ea8ed681fb017c01880fc82f300c41fe82d307020fbc55f40fd8c0a3e3c07e8fad057e198a04ac0450236038c02f8031012a198a0acc0e302360114419877f0c0a07547d941418dfe1a5c36583930eb104e617b885a826f18144398fac826728d47a5411b808a038c1d28a2880c7018c08d8015187e011208fc3ef2541046e0318101808a03960718aea813700dc237822901364c62071c045006e1b62046caeb0089018e00c804501c62d540718045011a0394031926681cb499c0188ed107e23b3a031c03b0062018c760408d81c6011408080e501c601143bf9267006202347688ea723824c7a072c0e301ca0112080d267007600c451a8ec081cb056418782ef1da9038e02280e501c6030a072c0450202046c01b877f041e0c441ab939f0402039208dc101008a00dc3c7800323521fcc56c8c0a8203038c02240e5808e41aa071cbf31d4d027e0188ec0811b00dc0188ed680cf00c402fc6051da50116022805f1ec6023404f801f0292426485190850622092c11486b908d614dc2a48d35213610ec5ef80671f9e424400d92a8813f023402f9085008a428c815831317a9023602f9085008a428c77c933100c3004c0e1405f80c207fc00c8f7f221a0ef46948f1100be3fba033c02707bd0186022806103aa3e72030c08d036a011404f8067011a01840da915080c3458c00c8061051a0404071406180324594072869700c20b54019900e82030e8447240e5a2ca100489a408181023c5a046c019008a0d6c0468f2a81ab23543d88d6e80cf03540da806681ab019c02280e500ce011436c803300be403a033c0d500ce074c791406781aa011404f810100321524033802b25ee3a043ca8811103e237473a887710c6325c92c8311252a106c1e0939e820345440e98f2081ef0c441e640e5803a038a033c5491e4e03942358285051a33ac0338f2881cb3c9c1d08ca481c716c489a40dfa0c20d848ac409f83aa011406a85b103ae2cac6609135055a08641ba8a8f22ca17cc04f915900ea18a411c915f04b64eec401409f876e04e4036809f20c2046c0cd900e81ab01147958d81102207fc98c916281033c8c2008f28808b02040229084819b004c1cb404581023dfc06690fb003a0354883804522121a84439818b221501160408f7f019a43ec06a910701be442c022805a81bf07fc06a910701be134c073910e81bf11249fd87d510990356886822901aa4424439910b1bbe0f6440884cd109611249fd40d5a21a0edc00e81ff26322044425869b034a)))) (q (q (ReplayFast.packedGroup 6 0x23348e740e98f420a8427387d1183603a209bc1ff0736054c40440fd80221e443ca878b1022218c3d580fc824f00840a440e58c060392064c2050882000c3c592f31146464442e863d01923342090c5fd024e0a64090832105924c42099c3b70c524f7a093c29503b904862fe8155075a076208bc31f050504360f08227071d03fe5ad91f1273d039645786a104f603941ec40fd800a334422088d5043232449b340f7800a0eba059c56306c90136026831d016503d663682050892045a079c62901b503ae1428ae281c3141c4bc40bf87720d8a059c063054e1824303910d017e181c30480b322c502b605683d11cc2043206dc3b90d3a326a060c01b087e1e0a056c3b9004a1f440a6810c814300940a4404d8b5e01343048f42809b03d402680a1004a04f430480ad1efe0e3c0fa801b17e902b6012813d01e602fc056801b018102b6012813d01b5028602680ad004a02fc15480a0815b181c02680ad003602fc012813d224e3e14894814909a600d4415904e815b013405f802500c602b2060c607204a1e147a540ad8c0e182409e85f7015a00d40178ed2815b04f406080ad050a06840fa801b273d03061889162815b09cc40f881b2322476c19d87908143011c115407b8f1e1e2c1889222809b0094026804100f6181c88e80bf00c644ec00d80a122f101ee03d804d07a207d4154802500c6181c05685490182440c6d6843f027103062a4831103e2056440840ad85520f440fa8609004a02b421f80f705ee06b440481ee80f7013430383d103ea0aa405f80630c1601ec00d91711a3a0c449cf803d005e3c8203dd0fd22723c64188802f00264e7a026c5f701fa0132037c3150a9e0b2a026c04d0c12443c304804d00f644240378d1c814b15241b5404d80f602fc304804d014a45ec059c01b014102968a78025087e0294188854903620b2c1cf885e814b02fc8b2404d80f6182402680bf00364564050c31107120c4491e81ab23b90136026806f89a602fc00d837b087e03042a48d41006a0e0c7ce80a5201d013601280a10072038480280bf035a06bc40e8303061e01bc02640a18036134c97f87950f1e1e440598443088e21dc42688c50f8e46a49b58cad09761e8c216858b0a2203ac15a925901fe0282075cd8f100d038601a8f92816703ac00d84d325fe1e54221844710ee21344628cad09761e8c216858b0a22399c403407b80c6182487d860900c644cc031912d015a0c4405985491912217c40781b1192e07c403d81ad0f1d02ce031912a815b018c05f9134814b01bc03480e101660ca405680a507320dbc2528ae080df4a942b585a112f201ba08dc01b0c49045e17b8808820b212c4308104817f02fc08b85f70255045e05f86a10772018c30486070eba0b7c898915b0036044c2f681ad0f29044e00d8cd10f2e17b2086c4e71b25041600d843f274502fe05f86090c0e44342fb8025105d03f6012845481ef006c17b8002817f02fc154812700c602fc44381db03c20aa40c285f70d2a11d437f84eb0ef205543b691a10dd60d0c09040db871e078455440b3830a17dc0128371031e095c059819c817f02fc3048f43004a04f407a860722c2134c8a680db2016006c21f8d4081b703d43039161229a134c00d80f701b63c9c01788aa81ef06b445540f580c60a9a06dc5f7004a07849788d02817f17dc09481a3046e018c11e80bf05be182431385f7026222e401a822313b6036c235913122c2134c00d879504d102fe03186090c0e0a9c7cc916122aa456c26980352361018e03182b1017e06a40b340bf817e018c304807d1a3103be55193d707ad02fe03180bf0c0604a205fc6091e86018c34d80cb05be009c05f81b5004e0ed408a80ee817f0b7c304811b0c0e3e648ad80bf1e4d03861ca82a5031d01f6351807c8133180c01381a11cc246b2031c16500c501de01e8039274d018e03180770131018e070809908a2327c07a802702fe018c0b382e50c12181c09d40f581320c5c070c6091e860384303914d0266458a070c10502cd02660708183013206fa070c6090c0e456c0b380e10402181c304817500323c9c0a78bf51f31038e14680f681c3038c0b380e10c1203d48af914b0266454a07ac0f52212456433b826081eb103421181131772094406180f101fa116410b84a9215620240de87f31c850326064841a81c3038c0b3860901c2442c792915f021a0c44017813e81c3043407080f48227441c8a88677229d03f67cd8f7f0cee3e7207acf291e2219dc79540e38d3e18b408b40bf8446069203bc0fd017e180c013818502da040c07185c9241a03d403b862908a2018c56e834511ea10c40fa820b075a185c30990ed1b660a143b786ef055a182446181f1101e46a41378d1881c7009c071410388a6101c5da40fd81fa03d605f860901e903f605f8603004e18a42288add01fa4b1447a84310c2e501c0cf40bf8846221c30c80be81eb02440b6810322b23c8c88480f522a9040e0b68027076a4cec68c8311020604541c180ab10c2470425d84cd258a10ec2c181b11cf245348c8918882070c440558113026e040c2a4880f0c0e32248b041139d9a06ec0898f98837f18249bc40fd81fa0c1458e840709d1044e00981128363152420d40f580260db204cc09902ce18bc0d880f50286182445c416b862231b2097c1e1081a) (q (ReplayFast.packedGroup 6 0x21840ce9009274a077a0ced37b033905d61dc8811103e05d48048ac50d52403a0bacccb19a1021e8058229037e07d40f78811010e3f7c5fa801b02e9021e043804508fa3b8497b801b03bf222c7fc41bf837e07663038fde837f021c0228ca7026a3b8206ec04d01b9064e1b5914f01c645420c8c08d05da3bca0c7c13f219501de02a8d08806b00d403b8988831b04fc83a403d807a0f9401d805f1fb905d60318ff882d7004c795411f8a92047c8d2415d908e0f1c0aac3ed0f1504462a5811125a60fcc950411187ea0442051c4d3014505362a780a88243112486b410d821a18140ac843d07023c22086c605004205540868119071e182c0fa828520822b8c0a6410d8c0a10fc0908605021a43ac0eb84d300020762090c60b050a0e3c0fa8121001a431c571904082ab10fc0aa4159832643ba0aac989006e05749688862829b331c8634145887e006c42588610f220fa41be4131837e0f82017c02f031d00d601a8174825b09440e3411784863c0a077cfcb00163f3a06ec3b11f6d027e30481c6805700ac04f40bd8e8208143c3816a80130ec4004404180820662056c02d02c502963fc88a7031a064431e81bd051a19fc30881d6812f045c2f285dd052e007c14d815503c6328430f402b810e00dc04b802b1dc101c68ce843b00e2435c052843f21950296384834508122c740fa90d5099a02f2038c07121b60294181831301b9029603890db015a4354052881107a207d40f840a590c2470465780ef219501c62a7831516ca237443091c1083610ec21e90cb1d1203bc86a4005a1aa01c405190d3008e435403880a321a6001418b90be800b435403885f10146434c1db81e721ba0c440e881ed000a01b4859903a814702940544071899a134c86d814d00e241dc0ff80a30fea46440f8810b060603763d090be8147006c26684d321b601c483b80a3130502a621f801b21ba0374054885b108a0f2c266814d09a604b2054c0a920762a8c096c87321a9037621f801b21ae04c420d8537040a037445388a90f5e1e5c196808518da3dc40a5812d06064e3481d40dd840a10fc20c80dd0c7904c686b843f10b6218c4518797040a334431e866d21b1037633590d881b3180c52e40cb859e077a006c13f01b200342f88627019602bc29f81308197032c09f9329027e0364054c0cb015242fa006c00d028a189c06e81e5003605840eb86950e9a05620f2c145049e2efa06ec14503260792006c24f028a07cc00681d7177e06640b0860510e643aa006c8a50e9a079c56d800d050a037498483cc83e7013c0a241a1809600220a2c0a901b317c402580af80120ee40bd40a9828a435406c90770bfa093c865801b03e6075c26980250142071c21f8cbd07960a242788847109a21243d591911042226405481f503420a1413886b5055a1bcc5a240a988be020c0f780af01260864054898883e71d3434a862702b3221c15483d11986082410582ff08560c8c3b68734828b03640c9907681b3093c86580d921aa1ce499e81c7099a0b8c146817303ad036612790cb0e1203640e387cb087607fc0ac83b7257e0a3405381d681b3093c86586270e1203640eb814d0bf21a54266836b05c614dc1428ea3060622d409b40d9849e432c14684d305c5032e35180cb027e09dc19293970012054c0a28277064a4e5c00480d9087e071a0a2c277064a4e5c00492df03ae03640e388f1050a189c0a28009033241d44c181ff0ff21fd43d788612322020c20c8bc7015e117c049821901523dba0a2c009033203640e388f1050a1a8c19281f30a6e1cec0a2873f029607dc0c581ff265a04e20fbc4d310ea4e020f9c0090332106c42d87f3130600240c5821520e90516192814483db0edc41241eb81663f9a02cc0591e1107a69a590dc83cb181487541d183ae07440b7409ba1ae026c87741e1827e071a0efc69f003207fc3da8283050a0c0c7c041dd862a40ea0edc205030d0766269830a83af008c87a41d587da1e52011c60521b5003e007823304be13946a290f921e2410c1aa93171e15003e86d8037006226247858023001d074e009807a839b0a3406340b7840a005c69683cb108e1eac8c893670b8607bc63680b71b320d7c6e741178d3e0b2408b41c9845243620dfc1c9037e434a0e4c46f08ce438a0e3d3a121a506fe23590d8835711f4022419d804a17f48c783ad03560672032c3170be61e841508bd100c906c633f82fa835f182c3ad838e80cf06bc03380451311019e03381b0813f025c04f8f4680cf17dc0c981bf08fa073c6af9365273a08641ba823904b6187c1fc80671f2e200c7c441bf837e071c7c481b1008a064c7cb81bb1f261a8400d872a838f06c46af8044837f18140d8804507722b140dd8fa31f5a17dc23e8ed30882357c1c08f8e837706c40d6c62b035906c64c481af809a06a4046418f8062063a0d5c5fd035506b63508d37170e0112072c0f701c906ae0e483ad25d906962fe847c815301a4054419fa54e4d249774197815615240e6418f80563dc20c2c0370f2905fe2a484268283108468f40d189ce17cc068814082eb00dc0198fde82db0f740cb8853196d059e8638605217d056626684d30299054e5df90ca82130da41f68108829b436c45290dc827f06a409dc04d02cd03a664e80e91a72109400f90de827320443fc81ff0736) (ReplayFast.packedGroup 6 0xddc089802d0432330477c4029866a0056003800f005609ac00a8039214601540198059226a351401488c3230603fc0ba816a80b300ac00780150072001c851803300b203cc8af40598036000c3d482050892321c9cf9061060601b42b282dc806700cc0168f9d1e5600848c14055800e00e42fb90a28073003c003805500550056003800f0056005401c8055862206745ea8ef9005a018201cc007001e00ac851869d070e357c7959135005a0dda00ad151000e42640ce800e800f003c25a800700720a3402c8303061e0c4400a87df22ca015406f9150802b05f40c183b91a6e0054061405980720a34142800f000e00ac02c817d1a6e12d410e802d00ba3c8402a808080bb007c02e9199226501761dc80f5026e452c053914e80b300e4142800f02fa001c00c802b0772087401680590246007c035835b226a04dc8a8405986b63caa01cc3cd001e00e402e804700b2001c18887df00aa454202ec059001e001c00c826b0d3a0f341ad80c70fbe230c8af87f9020a11244259151079615949af4059879a003c01c817d1a6e060c1878723018500e6007817d077200640ff83cd05d20d6c9398303055a49bc82f9165002b066c08a4007801e00ac2008007037a06dc0dc8219055a16c45a88a8f005a3ca2003c00f02fa100400a828d000e0064083806920bd00560078401005616c400c81ff03121fe498983a31e51003e015800f027600e40d3400f802a00ac02c800f00e2013c07c805c80e300ec20a8071011a41f40778205062208ec9cf407183fe03e40f4873905b6121c61081d708020662007c02b00b20054007825f0bfa0174302803b0132434202ec3b903ce07a2007c02b00b200ec00a826b00ba1c240388401001e00a43018d45033e034c0e28311275e01ec18882050e8202f462c807904ba4f045cb407180ba2efc188803b00364e7c10281c480bb00ec20a80ef03d22624072873907b2133402e91b10389017681c8bd921a1016600a805900e241dc03a805d0dea351486580998036009403d405d80ea01c483b80990022006c00990cb1e06180c27287110ec6017472d409980ea0c440389077273e081407990d680eb01c483b841521ba03bc07287390376432c81d801b03920902038c01903fe0874643831120761ce486e4059802a00ac1dc8035005a01ac0918f02802b00ac00a813f038e016483b8071207601d401a802d113e046203ac071207601d478180210232262404c801b025e432a04cc39721ae17f400680dc80eb01c481d80130f2201d40f480ab03f2432a03ac0130f222044006933d0ace435c1cb8c6d13120c0c2fb806901fa0d9c0a3407180e200b4009807480e33c0c01080990bbe1a849b581e910c201c204cc30f01b2432c0a682ba80eb1e44643820521ae17f434e936b00520ddc8654059803204fc0e38015005607fc86c8d29131201d4781802d2626016410e87f9241501d60c1815b20760c3c17481d1050a100400f8137219501660168795109a218c989881f247a4c0486e81d70d42100486593a502e6435a00ec04d0352092a00ac609005601d400a81650c0a075c0e3803b177e013c34e828d0e2a00740618b5b0e560c440334015838e005402c80878c0a2efc784810d035e07a202cc605002a016203ac02b00761a5c20081c706ee2efa00ac02b0076027c00a86a708021a5c304808700061e243c5878f0c0a2114427885d21a20fdc9d283fd00ea0f1c1e4834121de189c20b84cd030207a2043c401002e2ef200ac02b013e005401d80130f22000c42280870131037603d81e881332efc1fe837c810f013430180ab083a07a200ac04f0c12075c01d8015051a21fc3029195100a0c4410080c300cf07a400690ee8057019c04383e303460264080801b02f6019c015860501ba070c81240dd80ce068c0bd802b0132040400d879104d6002c07b87391d4e037204cc06701322f940bd81a3005604943c881ab062202ac9cf81ff011906ae033860900ce3fac30281ea824b018c19b40998346019c135800b024a06ac6a28098835706b4801412584d6019c0ce800a813300a42728099024a1c420bdc0671a6e0404135800b0c0a0674812410180ce18246cd8067a016068c7708101201a10047fc8017010e40140bd8d3700ce1ce40d5417b8c0e3f7c0f181a31dc2040480684011ff2005c04390051f9e011469b817a8203402c0ec8087200a0ee40df8fcf008a34dc34e900f0cee040480441bfa016068c7708087200a004c0df9009040a077c0f1c19d201d077e69b80670056347a0dfc1a31dc2004c8058087200a06748078d3700ce00340d5c02b06b23ef20d1c1a32016068c0d5804d070e3f9a0d5c1a304d6002c3048fe6834718140d1804d070e3f7a0d1c0870c0a40147e786071fbe011469b801902f70d6c80741758c0606aa077c1c71a6e07a2043c17501de06fc23e869d03be06fc07781a3010e078c0bd80ef03be021c1ed81c283c71814043417b87724094772817b00621cac80e41df8036068a0dfc5f702e9068e07781a317ce021a0d1cd5f02e903be0778d9e82eb021c304826b010e002c6cd40ef8c12021e0ba826b034603bc2fb8086833b4e741d59364810f021c0bacfdf009a06a47e7408784d6068c04380ef81de00640ff80551ff210041d1900c810f021c7a3869d08fa3b8400981751096))) (q (ReplayFast.packedGroup 6 0x3c0058063003a3bcc0488efe803b018c00e401580c6059a001c00b001e018c0e3800303d2065c779907700261acc00a401d802600c400a40038016003c03183b502ae045c0f38063038e009c1da81b50aa6000c86c8135022a2622001c013038e181401890ef0612000c3ca820508820c0c3d488630066021420d806902962d5a00ac11f038d003e0ff801900c6045c007869f019600543028fdf005a4b3200ad0d900624b32007c00f0306002c03181c7022e00540618019003a059c01090d91fce00c43988c4b099a0a1423a8c548043006430281351fbe00b410e80c90622435c00681e8803b018c0e381ff004e0ed4039811503ae262411b823d026202c406a809b0206003406281e915d2038c910401583fe00642fa802700c6095401680311fbe01cc06581d7090e3422007c1ff00c617d409481e90032050c4c48421171a009c0a485528017001c03190eb0c0a4352003c00f000e002c010813f2651003e09f8007019e002c3028007005643bc00790d080170b34003800b1abe18140038021005644840079102800f005401582cd146a001c0b290fb01a2012c88790850056442c03b87d50892441c45480fb035a1d048884015802a007486c4015805600e4684800706ca00ec0b280230aca00a4070862d01b63384180808d0c0e050400a4023807600e4684800701ae0d9429b802b1186010402690d70046076c86e4041807600e44618d09000e035c30381d0807700e4684800706ca158c0f08507272614dc01d803d809a06a40ab403b8056435c10f903a807300ac09f8041027e00e42d79076807300ac09f90d7040a05940c7805f024207840bc84cd232e0f6429b856521ba07740c34037827e431a00ac17d1311003e01b800f0c0a005426b803b19a200e4636403b840a112400d881110121ebc4519367010a2c8431e8d990e8a19a201cc449003600e41af8037002a135c3028609040a1124007801b26ce0214122833902a21f6c3f0881509b222dc1168d990ffe02d401d830c806f112400d8205006e203404287ab02a900de00a8449001e006c01b8b21114e212c3fb83c6806f00dc045403b840a00ec408880917e6228c54d863c807708146688245008602ec3c89319114e366431e4037840a112400d803b26ce00dc186863d03aa22a201dc449003600e63d5815c806f112400d8037078e00e401d8c6c8073006c2248037078e00e401dc7f7102100e6386870f0036112401b83c707f6081466880390c0a0be201cc49d0eee16040b893190126023c6cc88bb113606141f5859e806f094c224801b108e2134425919102ee3344636835f027e36644588815030a08b200ac2050892006c1e58d2d108e213442587ab26ce05dc09f80b7030a1242007c00f146a001c007802b059a002c01b803b23c6229c00a80ec806f002c7f9844907020112007c037001e001c09f81e9077600e4024803b006a3f6c077803d028a20446368303272d012601c800f027e07a4350801b23621cac26683d9038d00e60078007027e07a4350802b218a3f9401d91e3027241f43028158806f04fc00781e9018202cc0e3400f8072439c00d84b5062a003c102844918da202c40888090f661ebc42588a300fe020c0428a9f078e0f2c59091f90c7a126c2c083fb0e82094c26d888110fa49343e188b7107e2a6c343846d02be00dc114809c801f00e4015800f027e28d4862400f80920134007404980161824015907d0ec2010606881d680730104003802b062a00e47f9844518da002c408884b153e01161c38edc80730c5409f801b005600ec1ae8b8d043a08640fa8205211600e48624041859a0c5409f804118da20244518b210e8203a40eb4041827e00ac0e240398bee073c0ca401180220102015c039009200ac02286a5009e07fc00c92cc809300ac166813f21ce011401d8d9e808b04fc01582cd00561a9401c907704ce439c0c7805f027207840b685cb0ba2478c1ea8034807300ac2fe8048805700ac01c8053009a34240038781099a0d9429b809521960dac0224053805600e4684800710e617c402983650f02141c05f8537099a02e4314819302ad014e01c802b012a063a022c5f1007200ac05f8629258500e60158095009628d400390fb210a17c405f862900ee441a015c021027e4ca434e800b005618140d280951e260ff4099911706d214dc9ce8039099500ae04a8c2e8053001c28387810772043a010c609001f00a4007802b009e011402986051e1200841c78127027a07d400d9041131200dc6434053808a00ac02780290776003c04381c6808b00a41fe8031002e001c3ca884d02d20f22015c00f00521814003826b03fe1e0406b84cd18aa2d3c1f68c4a8053003c015804f00521824121804503ae10045df404580620222014c02909ca4c5a015c02b005100ce0e38989026200dc979402b8bee222a014cbbf001f09ac014400784d6003c00380298096002a00ac2050892046c31e83f90361001e003800f00560ee400a86a1006600a400d8053008a02bc69b909d213217b41bb8797005a337477c82ed2055014e00781cf0066003c012874280731b840294029802a003c0198007007200a401583b9158a11f4095912f1e2e44ac0168013019a032201cc88b212100ce00380330bee17d48484033802a1a84003800f005617dc0d686c12132) (q (ReplayFast.packedGroup 5 0x240018001033200140b081d70be618140ab81ff0016011c09490ef03d21124052810b07022fcc0e5400b8c0a07fc0e381110212039c061854900cd002600286050012431a000c003000a2efc00d816103ae0aa423a84cd00021e4a002c0070012342486a80032196003483b8005038e002c21f80a903ae0c440bf4005801a41dc01280091a12000c86580a12076003c00290d6801f0c3c10280eb01e900160038004801b002468480032196003c0e3801106220c3c0f4903b001a0472008c0070006432c0048d0903fe1d1c1428005073607fc86b812101ea1ee443d400f800e43540e080a88013001c0018009027e071c0078c9d0f420e7418180112196435483b8a330151004600787a1060632741ce8cd9001204fc00181c70d3e004400981450272013a009c18d1fba07fc46f400f800604fc0a980070006002409f81d70016181487581d7000616bc0cc81608017001c0e390cb01464352004c00900061a7c09f800b21963c0c00b85af20ee032c0568fde801716bc004813f001e1814005831700ca075c269800100263bcc83e8449016d004e00991b11e0d004e34f8057109604e2007c00302a5002e003813f0d3e002400190cf1e0a435418b85af21d2062c02881388013007c09e8009198e0232004c01f027a0064065869f006a058a001c063000616c4206842303ae2ee421d800b0bea00240078d090ec2038c0e6903b03d21fe4078812910c204c420c81c6801f001c004800b00c6000c2d8801921aa10340c180cb00b61a7c0b18035012e053c09680c28013002c00185b100c6002483b400b800604bc0018063001602340a7800e8017001c001840d08462ee421d85f50016018c10886050b62009c0ff90ef21d6004c00c8129038e094406180f10065004e0eb81e90eaa1d0462f83e707d631bc2608c7a80170024001806317721144005800f800e16c40e3803f076a062c0c882510185002e03180030b620ed4206842303ce07a40eb8bb908a2071c21d800b050a002414681ff00de030c078898908ce484c18192190029002e0038009000616c403183b51772103498b843b08a2108c26681c703ae079c0f4800b01862dfc0c581ff00dd002e2d88bb908a2071c98b84cd0876103401f83b5032203c44c484670832216c3f988950d6a1bcc0d98658801304bc001c007004e0024001800f00c6009c2fa812903d2002c048801d1e063424009807b027a00ba00ec063004e003c001800b012217d409481e90c0a00744c48421022e074c01b401d804e04f4001400b827a0232001c063001e000c00581e902ce01f40b7400b8006002c6848063001e024483b400b8006) (ReplayFast.packedGroup 0 0x7034200f400380050c0a43ac0028003177e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42573 : (runProg 6 (evenMask 217) (s42573,get4 s42573 0) p42573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h79 h85 h99 h110 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s42573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R Z7358 u119 119),(R u1 Z3 1)⟩,⟨(R u21 Z1102 21),Z4462,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1840,(R Z5277 u79 79),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6392,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3715,Z7500,(R u6 (R Z269 u5 5) 6)⟩,⟨(R Z1305 u73 73),Z4698,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5502,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R Z2861 u52 52),(R Z6592 u99 99),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R Z536 u9 9),(R Z3982 u79 79),Z7692,(R Z536 u9 9)⟩,⟨(R u96 Z1458 96),Z4897,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2225 123),Z5813,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3081 123),Z6808,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4226 u79 79),(R Z7850 u119 119),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1629 32),Z5132,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6166,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7120,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,Z7391,(R u65 Z64 65)⟩,⟨(R u21 Z1159 21),Z4524,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1900,Z5372,Z1900,Z1900⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6436 u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z330,Z3787,(R Z7536 u99 99),Z330⟩,⟨(R u74 Z1343 74),Z4737,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2061 112),Z5603,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R Z6638 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4042,(R Z7723 u119 119),(R u74 Z605 74)⟩,⟨Z1505,Z4953,Z1505,Z1505⟩,⟨(R u48 Z2261 48),Z5870,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,(R Z6848 u99 99),Z3135,Z3135⟩⟩,⟨⟨Z934,Z4278,Z934,Z934⟩,⟨(R u96 Z1649 96),Z5160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z6290,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,Z3619,(R Z7419 u119 119),Z146⟩,⟨(R u32 Z1203 32),Z4582,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u6 Z1934 6),Z5438,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2762,(R Z6519 u119 119),Z2762,Z2762⟩⟩,⟨⟨Z398,Z3847,Z7580,Z398⟩,⟨Z1394,(R Z4771 u79 79),Z1394,Z1394⟩,⟨Z2115,Z5706,Z2115,Z2115⟩,⟨Z2985,Z6732,Z2985,Z2985⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z4110,Z7760,(R (R Z665 u73 73) u79 79)⟩,⟨(R u32 Z1532 32),(R Z5057 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2307,(R Z5996 u99 99),Z2307,Z2307⟩,⟨Z3163,Z7055,Z3163,Z3163⟩⟩,⟨⟨Z992,Z4338,Z992,Z992⟩,⟨Z1727,(R Z5208 u79 79),Z1727,Z1727⟩,⟨(R u48 Z2467 48),Z6319,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3397,Z7300,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3668,(R Z7460 u99 99),(R Z189 u67 67)⟩,⟨(R u96 Z1242 96),Z4638,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,Z5473,Z1981,Z1981⟩,⟨Z2783,Z6560,Z2783,Z2783⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3873,Z7607,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z4808,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5746,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u123 Z3035 123),(R Z6770 u99 99),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z740,Z4178,(R (R Z7791 u99 99) u119 119),Z740⟩,⟨(R u32 Z1575 32),Z5083,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,Z6119,Z2337,Z2337⟩,⟨Z3226,Z7084,Z3226,Z3226⟩⟩,⟨⟨(R u116 Z1031 116),Z4402,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1762,(R Z5236 u79 79),Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6361,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z7324,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7365 u99 99),(R u65 Z23 65)⟩,⟨Z1134,Z4478,Z1134,Z1134⟩,⟨Z1857,(R Z5298 u79 79),Z1857,Z1857⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6408,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z305,Z3735,Z7515,Z305⟩,⟨Z1312,Z4710,Z1312,Z1312⟩,⟨Z2030,Z5534,Z2030,Z2030⟩,⟨(R Z2866 u52 52),(R Z6600 u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z3994,(R Z7698 u99 99),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1477 21),(R Z4904 u79 79),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u123 Z2234 123),Z5831,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3105,(R Z6814 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z904 u17 17),(R Z4236 u79 79),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1634 32),Z5139,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2401,Z6255,Z2401,Z2401⟩,⟨Z3319,(R Z7128 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7400,(R u65 Z71 65)⟩,⟨(R u21 Z1164 21),Z4536,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1907,Z5418,Z1907,Z1907⟩,⟨(R u113 Z2713 113),Z6448,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3817,(R Z7542 u119 119),(R Z349 u67 67)⟩,⟨(R u74 Z1353 74),Z4745,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2070 112),Z5631,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z6652,Z2958,Z2958⟩⟩,⟨⟨Z621,Z4058,(R Z7729 u119 119),Z621⟩,⟨(R Z1514 u85 85),Z4971,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2275 112),Z5895,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3145,(R Z6853 u99 99),Z3145,Z3145⟩⟩,⟨⟨(R u51 Z946 51),Z4294,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1653 96),Z5176,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z6298,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3372,(R Z7154 u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3637,(R Z7435 u99 99),Z159⟩,⟨(R u32 Z1212 32),Z4596,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u6 Z1943 6),Z5453,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2769,Z6532,Z2769,Z2769⟩⟩,⟨⟨Z404,Z3859,Z7587,Z404⟩,⟨(R u123 Z1399 123),(R Z4777 u79 79),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R Z2134 u73 73),Z5721,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2991,Z6737,Z2991,Z2991⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z4126,(R Z7769 u99 99),(R (R Z670 u73 73) u79 79)⟩,⟨(R u96 Z1547 96),(R Z5062 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6012,Z2312,Z2312⟩,⟨Z3182,Z7060,Z3182,Z3182⟩⟩,⟨⟨Z1016,Z4354,Z1016,Z1016⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5213 u79 79),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6330,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3432,Z7306,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3677,Z7473,(R u65 Z231 65)⟩,⟨Z1250,Z4654,Z1250,Z1250⟩,⟨Z1992,Z5479,Z1992,Z1992⟩,⟨(R u51 Z2792 51),(R Z6570 u99 99),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3877,Z7613,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z4818,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2177 74),Z5750,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u123 (R Z3046 u115 115) 123),Z6783,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z748,(R Z4194 u79 79),Z7802,Z748⟩,⟨(R u32 Z1580 32),Z5094,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨(R Z3236 u59 59),Z7090,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u21 Z1044 21),Z4414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1772,(R Z5253 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6369,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7329,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z7370,Z35⟩,⟨(R (R Z1144 u70 70) u85 85),Z4498,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u116 Z1864 116),(R Z5306 u79 79),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2670 116),(R Z6416 u99 99),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z309,Z3757,(R Z7522 u99 99),Z309⟩,⟨(R Z1330 u10 10),Z4722,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2039 48),Z5541,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u119 119),(R Z6613 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4010,(R Z7704 u99 99),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1484 21),Z4915,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2247 48),Z5837,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R Z6830 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4246 u79 79),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5143,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),Z6266,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,Z7136,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7406,(R u1 Z92 1)⟩,⟨Z1191,Z4550,Z1191,Z1191⟩,⟨Z1918,Z5427,Z1918,Z1918⟩,⟨Z2748,(R Z6498 u99 99),Z2748,Z2748⟩⟩,⟨⟨(R u6 Z354 6),Z3826,(R Z7557 u119 119),(R u6 Z354 6)⟩,⟨Z1363,Z4757,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z5661,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6688,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4074,(R (R Z7737 u99 99) u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1518 u85 85),Z5006,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2285 112),Z5974,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,Z6868,Z3151,Z3151⟩⟩,⟨⟨(R Z957 u17 17),Z4310,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1657 96),Z5185,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6310,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3380,(R Z7167 u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3651,(R Z7444 u99 99),Z165⟩,⟨(R u32 Z1219 32),Z4610,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1956,Z5457,Z1956,Z1956⟩,⟨Z2774,Z6538,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z498 74),Z3863,(R Z7593 u119 119),(R u74 Z498 74)⟩,⟨Z1403,(R Z4782 u79 79),Z1403,Z1403⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨Z2996,Z6741,Z2996,Z2996⟩⟩,⟨⟨(R Z694 u10 10),Z4146,(R Z7775 u99 99),(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),(R Z5066 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2316,Z6026,Z2316,Z2316⟩,⟨Z3193,Z7069,Z3193,Z3193⟩⟩,⟨⟨Z1021,Z4374,Z1021,Z1021⟩,⟨Z1751,(R Z5218 u79 79),Z1751,Z1751⟩,⟨(R u112 Z2481 112),Z6338,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3437,Z7312,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3701,(R Z7483 u119 119),(R u6 Z261 6)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4670,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1998,Z5487,Z1998,Z1998⟩,⟨Z2796,(R Z6582 u99 99),Z2796,Z2796⟩⟩,⟨⟨Z519,Z3881,Z7624,Z519⟩,⟨(R u96 Z1440 96),Z4850,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z5787,Z2189,Z2189⟩,⟨(R u123 (R Z3051 u115 115) 123),Z6792,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4206 u79 79),(R Z7814 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5101,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u110 110),Z6150,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3261 u119 119),(R Z7098 u99 99),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4430,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1783,(R Z5261 u79 79),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6374,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3467,Z7345,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3553,Z7378,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5312 u79 79),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z6430,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z321 u5 5),Z3761,(R Z7531 u99 99),(R Z321 u5 5)⟩,⟨Z1338,Z4732,Z1338,Z1338⟩,⟨(R u48 Z2047 48),Z5580,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2928 113),Z6620,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4026,Z7711,(R Z591 u10 10)⟩,⟨Z1498,(R Z4926 u79 79),Z1498,Z1498⟩,⟨(R u48 Z2254 48),Z5864,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6840,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z930,Z4262,Z930,Z930⟩,⟨(R u96 Z1645 96),Z5147,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z6280 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R (R Z7141 u99 99) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7413,(R u1 Z102 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4562,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1923,Z5434,Z1923,Z1923⟩,⟨(R (R Z2755 u50 50) u53 53),Z6508,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u6 Z366 6),Z3830,(R Z7563 u119 119),(R u6 Z366 6)⟩,⟨(R Z1383 u59 59),Z4767,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5692,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z6698 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z652,Z4086,Z7747,Z652⟩,⟨(R u32 Z1522 32),Z5049,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2302,Z5990,Z2302,Z2302⟩,⟨Z3155,(R Z6880 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4322,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),(R Z6315 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z185,Z3660,(R Z7454 u99 99),Z185⟩,⟨(R u96 Z1235 96),Z4626,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1974 u70 70) u110 110),Z5462,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨(R u74 Z502 74),Z3869,(R (R Z7601 u99 99) u119 119),(R u74 Z502 74)⟩,⟨Z1407,Z4802,Z1407,Z1407⟩,⟨(R Z2158 u10 10),Z5737,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u123 Z3028 123),Z6764,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z736,Z4158,(R Z7781 u99 99),Z736⟩,⟨(R u96 Z1561 96),(R Z5070 u79 79),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6113,Z2333,Z2333⟩,⟨(R Z3208 u110 110),Z7075,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z1027,Z4390,Z1027,Z1027⟩,⟨Z1758,(R Z5226 u79 79),Z1758,Z1758⟩,⟨(R u112 Z2485 112),Z6350,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3447,Z7319,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3708,Z7493,(R u6 Z265 6)⟩,⟨Z1284,Z4686,Z1284,Z1284⟩,⟨Z2007,Z5493,Z2007,Z2007⟩,⟨(R u51 Z2806 51),(R (R Z6588 u99 99) u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z530,Z3885,Z7631,Z530⟩,⟨(R u96 Z1451 96),Z4868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2210 u59 59),Z5801,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z3075 u59 59),(R Z6797 u99 99),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4216 u79 79),(R Z7829 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z5110,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z6156 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7103 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z4446,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1818,(R Z5265 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z6385 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R Z7353 u99 99),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3512,Z7361,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4466,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z1843 u52 52),(R Z5280 u79 79),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2558 113),Z6398,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3716,Z7512,(R u6 (R Z270 u5 5) 6)⟩,⟨(R Z1306 u73 73),Z4702,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R Z2027 u119 119),Z5504,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2862 u52 52),(R Z6597 u99 99),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z537,(R Z3984 u79 79),(R Z7693 u119 119),Z537⟩,⟨Z1466,Z4900,Z1466,Z1466⟩,⟨(R u123 Z2227 123),Z5815,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z6809 u99 99),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z883,(R Z4228 u79 79),Z883,Z883⟩,⟨(R u32 Z1630 32),Z5133,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),Z6237,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7123,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R Z7392 u119 119),(R u65 Z65 65)⟩,⟨(R u21 Z1160 21),Z4526,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1901,Z5414,Z1901,Z1901⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6438,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z336,Z3810,(R Z7538 u99 99),Z336⟩,⟨(R u74 Z1347 74),Z4740,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2064 112),Z5606,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2937 113),(R Z6640 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z606 74),Z4046,Z7724,(R u74 Z606 74)⟩,⟨Z1508,Z4955,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z5871,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,(R Z6849 u99 99),Z3137,Z3137⟩⟩,⟨⟨Z936,Z4282,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5163,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6293,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R Z7148 u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z148,Z3620,Z7420,Z148⟩,⟨(R u32 Z1206 32),Z4586,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u6 Z1937 6),Z5439,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2763,(R Z6520 u119 119),Z2763,Z2763⟩⟩,⟨⟨(R Z400 u70 70),Z3848,Z7581,(R Z400 u70 70)⟩,⟨(R u123 Z1395 123),(R Z4773 u79 79),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2121,Z5707,Z2121,Z2121⟩,⟨Z2988,Z6733,Z2988,Z2988⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z4118,Z7762,(R (R Z666 u73 73) u79 79)⟩,⟨(R u32 Z1534 32),(R Z5058 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,Z5998,Z2308,Z2308⟩,⟨Z3165,Z7057,Z3165,Z3165⟩⟩,⟨⟨Z1010,Z4342,Z1010,Z1010⟩,⟨Z1730,(R Z5209 u79 79),Z1730,Z1730⟩,⟨(R u48 Z2468 48),Z6322,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3399,Z7302,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3670,(R Z7464 u119 119),(R Z190 u67 67)⟩,⟨(R u96 Z1244 96),Z4642,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1988,Z5476,Z1988,Z1988⟩,⟨Z2784,Z6566,Z2784,Z2784⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3874,(R Z7608 u119 119),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z4811,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,Z5747,Z2170,Z2170⟩,⟨(R u123 Z3037 123),Z6771,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z745,Z4182,(R (R Z7793 u99 99) u119 119),Z745⟩,⟨(R u32 Z1576 32),Z5089,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z6126,Z2338,Z2338⟩,⟨(R Z3233 u59 59),(R Z7086 u99 99),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u116 Z1034 116),Z4404,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1763,(R Z5239 u79 79),Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,(R (R Z7366 u99 99) u119 119),(R u65 Z29 65)⟩,⟨Z1139,Z4482,Z1139,Z1139⟩,⟨(R u116 Z1858 116),(R Z5303 u79 79),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u59 59),Z6409,(R (R (R u51 Z2600 51) u52 52) u59 59),(R (R (R u51 Z2600 51) u52 52) u59 59)⟩⟩,⟨⟨Z306,Z3737,Z7517,Z306⟩,⟨Z1314,Z4714,Z1314,Z1314⟩,⟨(R u48 Z2032 48),Z5537,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2878 116),Z6602,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z3998,(R Z7700 u99 99),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1480 21),Z4906,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2237 u99 99),Z5833,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3108,Z6815,Z3108,Z3108⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z4238 u79 79),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z6258 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3321,Z7129,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7402 u99 99),(R u1 Z89 1)⟩,⟨Z1167,Z4538,Z1167,Z1167⟩,⟨Z1911,Z5420,Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z6494,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z3823,Z7545,(R (R Z351 u67 67) u79 79)⟩,⟨Z1355,(R Z4751 u79 79),Z1355,Z1355⟩,⟨(R u112 Z2071 112),Z5649,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z6676 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z622,Z4062,(R Z7733 u99 99),Z622⟩,⟨Z1515,Z5001,Z1515,Z1515⟩,⟨(R u112 Z2279 112),Z5942,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3146,(R Z6855 u99 99),Z3146,Z3146⟩⟩,⟨⟨(R u51 Z954 51),Z4298,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1654 96),Z5178,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6306,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,Z7157,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7436,Z160⟩,⟨(R u32 Z1215 32),Z4598,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1945,Z5454,Z1945,Z1945⟩,⟨Z2770,(R Z6534 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R Z405 u70 70),Z3860,(R Z7588 u99 99),(R Z405 u70 70)⟩,⟨Z1400,(R Z4778 u79 79),Z1400,Z1400⟩,⟨(R Z2135 u73 73),Z5723,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2993,Z6738,Z2993,Z2993⟩⟩,⟨⟨Z671,Z4130,(R Z7771 u99 99),Z671⟩,⟨(R u96 Z1548 96),(R Z5063 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R Z6014 u119 119),Z2313,Z2313⟩,⟨Z3184,(R Z7064 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z1017,Z4362,Z1017,Z1017⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5214 u79 79),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6332,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,Z7307,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3680,(R Z7479 u119 119),(R u65 Z233 65)⟩,⟨Z1254,Z4658,Z1254,Z1254⟩,⟨Z1993,Z5480,Z1993,Z1993⟩,⟨(R u51 Z2793 51),(R Z6571 u99 99),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z512,Z3878,(R Z7614 u119 119),Z512⟩,⟨(R u32 Z1430 32),Z4827,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2178 74),Z5751,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z6784 u99 99),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z749,(R Z4196 u79 79),(R Z7808 u119 119),Z749⟩,⟨(R u32 Z1581 32),Z5096,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u110 110),(R Z6134 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u123 Z3249 123),(R Z7091 u119 119),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4418,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u51 Z1773 51),(R Z5258 u79 79),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7331,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3525,(R Z7373 u119 119),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4502,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1866 u99 99),(R Z5308 u79 79),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2671 116),Z6418,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z310,Z3758,Z7524,Z310⟩,⟨(R Z1333 u10 10),Z4726,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2041 48),Z5558,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z6614 u119 119),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z565,Z4014,Z7705,Z565⟩,⟨Z1485,Z4916,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z5849,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6835 u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z920,(R Z4250 u79 79),Z920,Z920⟩,⟨(R u32 Z1642 32),Z5144,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6273,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R Z7137 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R Z7407 u119 119),(R u1 Z99 1)⟩,⟨(R Z1195 u85 85),Z4554,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1919,Z5430,Z1919,Z1919⟩,⟨Z2749,(R Z6499 u99 99),Z2749,Z2749⟩⟩,⟨⟨(R u6 Z356 6),Z3827,Z7558,(R u6 Z356 6)⟩,⟨Z1371,Z4760,Z1371,Z1371⟩,⟨Z2079,Z5662,Z2079,Z2079⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6689 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4078,(R Z7738 u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨Z1519,Z5007,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z5978,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R Z6874 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z967,Z4314,Z967,Z967⟩,⟨(R u96 Z1658 96),Z5186,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6312,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3384,(R Z7169 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z178,Z3654,(R Z7449 u119 119),Z178⟩,⟨(R u32 Z1221 32),Z4614,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1962,Z5459,Z1962,Z1962⟩,⟨Z2775,Z6542,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z499 74),Z3864,(R Z7597 u99 99),(R u74 Z499 74)⟩,⟨(R u123 Z1404 123),(R Z4783 u79 79),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨Z2997,(R Z6744 u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z703 74),Z4148,(R Z7777 u99 99),(R u74 Z703 74)⟩,⟨(R u96 Z1558 96),(R Z5067 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨Z3202,Z7071,Z3202,Z3202⟩⟩,⟨⟨(R u116 Z1022 116),Z4378,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1755,(R Z5220 u79 79),Z1755,Z1755⟩,⟨(R u112 Z2482 112),Z6340,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3439,Z7313,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3703,(R Z7485 u119 119),(R u6 Z262 6)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4674,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1999,Z5490,Z1999,Z1999⟩,⟨Z2797,(R Z6584 u99 99),Z2797,Z2797⟩⟩,⟨⟨Z521,Z3882,Z7626,Z521⟩,⟨(R u96 Z1444 96),Z4854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2193,Z5792,Z2193,Z2193⟩,⟨Z3052,Z6793,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4210 u79 79),(R Z7823 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5104,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u110 110),(R Z6153 u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3264,Z7099,Z3264,Z3264⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4434,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u51 Z1784 51),(R Z5262 u79 79),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6376,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3488,Z7348,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3557,Z7382,(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1149 21),Z4514,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5314,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6432,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z323 u5 5),Z3762,(R Z7532 u99 99),(R Z323 u5 5)⟩,⟨(R u74 Z1339 74),Z4733,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2048 48),Z5582,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z6626,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R u74 Z593 74),Z4030,Z7713,(R u74 Z593 74)⟩,⟨Z1499,(R Z4927 u79 79),Z1499,Z1499⟩,⟨(R u48 Z2255 48),Z5865,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,Z6841,Z3132,Z3132⟩⟩,⟨⟨Z931,Z4266,Z931,Z931⟩,⟨(R u96 Z1646 96),Z5152,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6281,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R Z7142 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7414 u99 99),(R u1 Z103 1)⟩,⟨(R Z1199 u119 119),Z4566,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),Z6514,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z3831,Z7565,Z378⟩,⟨(R Z1385 u59 59),(R Z4768 u79 79),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5700,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z6700 u119 119),Z2979,Z2979⟩⟩,⟨⟨Z653,Z4090,(R Z7750 u119 119),Z653⟩,⟨(R u32 Z1523 32),Z5053,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R Z5993 u99 99),Z2304,Z2304⟩,⟨Z3156,Z6882,Z3156,Z3156⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4326,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1712,(R Z5193 u79 79),Z1712,Z1712⟩,⟨(R u48 Z2464 48),(R Z6316 u99 99),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3392,Z7297,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z186,Z3661,(R Z7456 u99 99),Z186⟩,⟨(R u96 Z1236 96),Z4630,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1975 u70 70) u110 110),Z5463,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2780,(R Z6554 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z503 74),Z3870,(R Z7602 u99 99),(R u74 Z503 74)⟩,⟨Z1413,Z4804,Z1413,Z1413⟩,⟨(R Z2159 u10 10),Z5743,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u123 Z3029 123),Z6766,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z737,Z4166,(R (R Z7787 u99 99) u119 119),Z737⟩,⟨Z1572,(R Z5071 u79 79),Z1572,Z1572⟩,⟨Z2334,Z6114,Z2334,Z2334⟩,⟨(R Z3210 u110 110),(R Z7078 u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u116 Z1028 116),Z4392,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1759,(R Z5228 u79 79),Z1759,Z1759⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6352,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3451,Z7321,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3710,Z7494,(R u6 Z266 6)⟩,⟨Z1287,Z4690,Z1287,Z1287⟩,⟨Z2018,Z5497,Z2018,Z2018⟩,⟨Z2807,(R Z6589 u99 99),Z2807,Z2807⟩⟩,⟨⟨Z531,Z3886,(R Z7688 u99 99),Z531⟩,⟨(R u96 Z1452 96),Z4870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2212 u59 59),Z5807,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z6802 u119 119),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4218 u79 79),Z7831,(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1624 u79 79),Z5116,(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨(R u48 Z2352 48),Z6158,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7104,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1099 21),Z4450,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1820,(R Z5266 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z6387 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,Z7354,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3514,(R Z7362 u99 99),(R u65 Z20 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4470,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z1844 u52 52),(R Z5281 u79 79),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6400,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3719,(R Z7513 u99 99),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1307,Z4706,Z1307,Z1307⟩,⟨(R (R Z2028 u99 99) u119 119),Z5505,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2864,(R Z6598 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R Z538 u9 9),Z3986,Z7696,(R Z538 u9 9)⟩,⟨(R u21 Z1474 21),Z4902,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2228,Z5816,Z2228,Z2228⟩,⟨(R u123 (R u116 Z3087 116) 123),Z6811,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z894,(R Z4230 u79 79),Z894,Z894⟩,⟨(R u32 Z1632 32),Z5137,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z6243,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7124 u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3566,(R Z7394 u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1161 21),Z4530,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1905,Z5416,Z1905,Z1905⟩,⟨(R u116 Z2680 116),Z6440,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z3813,Z7539,(R (R Z347 u67 67) u79 79)⟩,⟨(R u74 Z1350 74),Z4742,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2065 112),Z5607,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2939 113),Z6644,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z616,(R Z4054 u79 79),Z7726,Z616⟩,⟨Z1511,Z4957,Z1511,Z1511⟩,⟨(R u112 Z2273 112),Z5872,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3139,(R Z6851 u99 99),Z3139,Z3139⟩⟩,⟨⟨Z941,Z4286,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5164,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6294,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,Z7151,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z7422,Z152⟩,⟨(R u32 Z1209 32),Z4590,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1941,Z5440,Z1941,Z1941⟩,⟨Z2764,Z6524,Z2764,Z2764⟩⟩,⟨⟨(R Z401 u70 70),Z3849,Z7583,(R Z401 u70 70)⟩,⟨(R u123 Z1396 123),(R Z4774 u79 79),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2131 u73 73),Z5712,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2989,Z6734,Z2989,Z2989⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),(R Z4122 u79 79),(R Z7763 u119 119),(R (R Z667 u73 73) u79 79)⟩,⟨(R u32 Z1535 32),(R Z5059 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z6002,Z2309,Z2309⟩,⟨Z3176,Z7058,Z3176,Z3176⟩⟩,⟨⟨(R Z1014 u52 52),Z4346,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1734 u33 33),(R Z5211 u79 79),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2469 48),Z6324,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3425,(R Z7303 u119 119),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3672,Z7467,(R Z191 u67 67)⟩,⟨(R u96 Z1245 96),Z4646,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,Z5477,Z1989,Z1989⟩,⟨Z2785,Z6568,Z2785,Z2785⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3875,Z7609,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z4812,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2171 74),Z5748,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u123 Z3041 123),(R Z6775 u119 119),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z746,Z4186,(R Z7795 u99 99),Z746⟩,⟨(R u32 Z1577 32),Z5091,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z6127,Z2339,Z2339⟩,⟨(R Z3234 u59 59),Z7087,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u116 Z1035 116),Z4406,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1770,(R Z5242 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6366 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7327,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R Z7367 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4486,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u116 Z1860 116),(R Z5304 u79 79),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2668 116),(R Z6414 u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z307,Z3739,(R Z7518 u119 119),Z307⟩,⟨Z1316,Z4718,Z1316,Z1316⟩,⟨(R u48 Z2035 48),Z5538,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2882,Z6604,Z2882,Z2882⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4002,(R (R Z7701 u99 99) u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1481 21),Z4910,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2242,Z5834,Z2242,Z2242⟩,⟨Z3109,Z6817,Z3109,Z3109⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4240 u79 79),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5141,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2403 48),(R Z6259 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,Z7132,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7403,(R u1 Z90 1)⟩,⟨Z1173,Z4542,Z1173,Z1173⟩,⟨Z1912,Z5422,Z1912,Z1912⟩,⟨(R (R Z2731 u85 85) u119 119),Z6496,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z3824,(R Z7548 u119 119),(R (R Z352 u67 67) u79 79)⟩,⟨Z1360,Z4753,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z5651,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,Z6680,Z2962,Z2962⟩⟩,⟨⟨Z628,Z4066,(R Z7734 u99 99),Z628⟩,⟨(R Z1516 u85 85),Z5003,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),Z5951,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,Z6858,Z3147,Z3147⟩⟩,⟨⟨(R u51 Z955 51),Z4302,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1655 96),Z5183,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2453 u79 79),Z6308,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3376,(R Z7163 u119 119),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7439,Z161⟩,⟨(R u32 Z1216 32),Z4602,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1951,Z5455,Z1951,Z1951⟩,⟨Z2771,(R Z6536 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z496 74),Z3861,Z7589,(R u74 Z496 74)⟩,⟨(R u123 Z1401 123),(R Z4779 u79 79),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2136,Z5727,Z2136,Z2136⟩,⟨Z2994,(R Z6739 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u6 Z679 6),Z4134,(R (R Z7772 u99 99) u119 119),(R u6 Z679 6)⟩,⟨(R u96 Z1549 96),(R Z5064 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R Z6016 u119 119),Z2314,Z2314⟩,⟨Z3189,Z7067,Z3189,Z3189⟩⟩,⟨⟨Z1018,Z4366,Z1018,Z1018⟩,⟨Z1749,(R Z5215 u79 79),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z6334 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,Z7309,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3684,Z7480,(R u65 Z238 65)⟩,⟨Z1255,Z4662,Z1255,Z1255⟩,⟨Z1994,Z5484,Z1994,Z1994⟩,⟨(R u51 Z2794 51),(R Z6572 u99 99),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z517,Z3879,Z7617,Z517⟩,⟨(R u32 Z1431 32),Z4843,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z5767,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6786,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z777,(R Z4198 u79 79),Z7809,Z777⟩,⟨(R u32 Z1582 32),Z5097,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u110 110),Z6138,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u123 Z3250 123),Z7096,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4422,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u51 Z1775 51),(R Z5259 u79 79),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2520 113),Z6372,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3464,Z7343,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3536,Z7374,(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4506,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1871,(R Z5309 u79 79),Z1871,Z1871⟩,⟨(R u116 Z2672 116),Z6422,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z318,Z3759,Z7526,Z318⟩,⟨Z1335,Z4728,Z1335,Z1335⟩,⟨(R u48 Z2044 48),Z5564,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R Z6616 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4018,Z7707,(R Z588 u10 10)⟩,⟨(R u21 Z1486 21),(R Z4922 u79 79),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z5859,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3128 u57 57),Z6836,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z923,Z4258,Z923,Z923⟩,⟨(R u96 Z1643 96),Z5145,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),Z6274,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R Z7138 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7410,(R u1 Z100 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4556,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1920,Z5432,Z1920,Z1920⟩,⟨Z2750,(R Z6500 u99 99),Z2750,Z2750⟩⟩,⟨⟨(R u6 Z357 6),Z3828,Z7560,(R u6 Z357 6)⟩,⟨Z1374,Z4762,Z1374,Z1374⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6691 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4080,(R Z7740 u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5010,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z5980,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,Z6875,Z3153,Z3153⟩⟩,⟨⟨(R Z984 u115 115),Z4318,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2460 48),(R Z6313 u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3385,Z7171,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z179,Z3656,Z7452,Z179⟩,⟨(R u96 Z1229 96),Z4618,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1971 u110 110),Z5460,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2776,Z6544,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z500 74),Z3866,(R Z7598 u99 99),(R u74 Z500 74)⟩,⟨(R u123 Z1405 123),Z4799,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2150,Z5733,Z2150,Z2150⟩,⟨Z2998,Z6745,Z2998,Z2998⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4150,(R (R Z7778 u99 99) u119 119),(R (R Z721 u70 70) u110 110)⟩,⟨(R u96 Z1559 96),(R Z5068 u79 79),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,Z6111,Z2319,Z2319⟩,⟨(R Z3205 u110 110),(R Z7073 u99 99),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u116 Z1024 116),Z4382,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1756,(R Z5221 u79 79),Z1756,Z1756⟩,⟨(R u112 Z2483 112),Z6346,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3445,Z7315,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3704,Z7491,(R u6 Z263 6)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4678,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2001,Z5491,Z2001,Z2001⟩,⟨(R u51 Z2804 51),(R (R Z6585 u99 99) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z522,Z3883,(R Z7627 u119 119),Z522⟩,⟨(R u96 Z1445 96),Z4857,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,Z5794,Z2202,Z2202⟩,⟨(R (R Z3073 u52 52) u59 59),Z6795,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4212 u79 79),Z7826,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5106,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z6154 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7100,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1095,Z4438,Z1095,Z1095⟩,⟨(R u51 Z1785 51),(R Z5263 u79 79),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6382,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3491,(R Z7349 u119 119),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3559,(R Z7388 u119 119),(R u1 Z45 1)⟩,⟨(R u21 Z1151 21),Z4518,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5362,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6433 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3763,(R Z7534 u99 99),(R Z326 u5 5)⟩,⟨(R u74 Z1341 74),(R Z4734 u79 79),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2050 48),Z5586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6634,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u74 Z595 74),Z4034,(R Z7714 u119 119),(R u74 Z595 74)⟩,⟨Z1502,(R Z4929 u79 79),Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z5867,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R Z6844 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z932,Z4270,Z932,Z932⟩,⟨(R u96 Z1647 96),Z5157,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6282,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R Z7144 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7415,(R u1 Z104 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4574,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1930,Z5436,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),Z6516,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z3832,Z7578,Z385⟩,⟨Z1388,(R Z4769 u79 79),Z1388,Z1388⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5701,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2983,Z6706,Z2983,Z2983⟩⟩,⟨⟨Z654,Z4094,Z7753,Z654⟩,⟨(R u32 Z1530 32),Z5055,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,(R Z5994 u99 99),Z2305,Z2305⟩,⟨Z3157,Z7053,Z3157,Z3157⟩⟩,⟨⟨Z989,Z4330,Z989,Z989⟩,⟨Z1723,(R Z5197 u79 79),Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z6317,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3394,(R Z7298 u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z187,Z3665,(R (R Z7457 u99 99) u119 119),Z187⟩,⟨(R u96 Z1238 96),Z4632,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z1976 u70 70) u110 110),Z5468,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨Z2781,(R Z6556 u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z504 74),Z3871,(R Z7604 u99 99),(R u74 Z504 74)⟩,⟨(R u32 Z1414 32),Z4805,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),Z5744,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u123 Z3031 123),Z6768,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z738,Z4170,(R Z7788 u99 99),Z738⟩,⟨(R u32 Z1573 32),(R Z5072 u79 79),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z6115,Z2335,Z2335⟩,⟨Z3211,Z7081,Z3211,Z3211⟩⟩,⟨⟨Z1029,Z4394,Z1029,Z1029⟩,⟨Z1760,(R Z5230 u79 79),Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z7322,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3712,Z7496,(R u6 Z267 6)⟩,⟨(R Z1301 u73 73),Z4694,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5499,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R Z2811 u53 53),(R Z6590 u99 99),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z532,Z3974,Z7689,Z532⟩,⟨(R u96 Z1456 96),Z4875,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u59 59),Z5809,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R Z3078 u52 52),Z6803,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4220 u79 79),(R Z7845 u119 119),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1627 32),Z5122,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6159,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7106,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1100 21),Z4454,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1822,(R Z5267 u79 79),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6388 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R Z7363 u99 99),(R u65 Z22 65)⟩,⟨(R u6 Z1114 6),Z4474,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u116 Z1856 116),(R Z5293 u79 79),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6406,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z300,Z3733,Z7514,Z300⟩,⟨Z1309,Z4708,Z1309,Z1309⟩,⟨(R (R Z2029 u99 99) u119 119),Z5508,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R Z2865 u52 52),(R Z6599 u99 99),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z548,Z3990,(R Z7697 u99 99),Z548⟩,⟨Z1476,Z4903,Z1476,Z1476⟩,⟨(R u123 Z2231 123),Z5830,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u116 Z3092 116),Z6813,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z897,(R Z4234 u79 79),Z897,Z897⟩,⟨(R u32 Z1633 32),Z5138,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6253,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,Z7125,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3568,Z7398,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1163 21),Z4534,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1906,Z5417,Z1906,Z1906⟩,⟨(R u113 Z2712 113),Z6446,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z3816,Z7541,(R (R Z348 u67 67) u79 79)⟩,⟨(R u74 Z1352 74),Z4743,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),Z5624,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,Z6650,Z2946,Z2946⟩⟩,⟨⟨Z618,(R Z4056 u79 79),(R Z7727 u119 119),Z618⟩,⟨(R Z1513 u85 85),Z4961,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2274 112),Z5883,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R (R Z6852 u99 99) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u51 Z943 51),Z4290,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1652 96),Z5173,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z6296,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z7434,Z158⟩,⟨(R u32 Z1210 32),Z4594,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u6 Z1942 6),Z5442,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2768,Z6530,Z2768,Z2768⟩⟩,⟨⟨(R Z403 u70 70),Z3854,(R Z7584 u119 119),(R Z403 u70 70)⟩,⟨Z1397,(R Z4775 u79 79),Z1397,Z1397⟩,⟨(R Z2133 u73 73),Z5720,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨(R Z669 u73 73),(R Z4124 u79 79),(R Z7765 u119 119),(R Z669 u73 73)⟩,⟨(R u96 Z1546 96),(R Z5060 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,Z6010,Z2311,Z2311⟩,⟨Z3181,(R Z7059 u99 99),Z3181,Z3181⟩⟩,⟨⟨(R Z1015 u52 52),Z4350,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z5212 u79 79),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6329,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,Z7304,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3674,(R Z7470 u119 119),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z4650,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5478,Z1990,Z1990⟩,⟨Z2786,(R Z6569 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3876,Z7611,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z4817,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2172 74),Z5749,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u123 Z3044 123),Z6778,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z747,(R Z4190 u79 79),(R Z7799 u119 119),Z747⟩,⟨(R u32 Z1578 32),Z5093,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z6129,Z2340,Z2340⟩,⟨Z3235,Z7088,Z3235,Z3235⟩⟩,⟨⟨Z1036,Z4410,Z1036,Z1036⟩,⟨(R u51 Z1771 51),(R Z5247 u79 79),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2517 113),(R Z6368 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7328 u119 119),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3522,(R Z7369 u99 99),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1143 u85 85),Z4490,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1863 116),(R Z5305 u79 79),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2669 116),(R Z6415 u99 99),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z308,Z3756,Z7521,Z308⟩,⟨Z1325,Z4720,Z1325,Z1325⟩,⟨(R u48 Z2038 48),Z5540,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2885 116),Z6610,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4006,(R Z7702 u99 99),(R (R Z563 u67 67) u79 79)⟩,⟨(R u21 Z1483 21),Z4912,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),Z5836,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z6829,Z3115,Z3115⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4242 u79 79),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5142,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),Z6261,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,(R Z7133 u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,Z7404,(R u1 Z91 1)⟩,⟨Z1180,Z4546,Z1180,Z1180⟩,⟨Z1917,Z5423,Z1917,Z1917⟩,⟨Z2734,(R Z6497 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z353,Z3825,Z7551,Z353⟩,⟨Z1362,Z4754,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z5658,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,Z6686,Z2965,Z2965⟩⟩,⟨⟨Z634,Z4070,(R Z7736 u99 99),Z634⟩,⟨(R Z1517 u85 85),Z5005,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2281 112),Z5970,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R Z6859 u119 119),Z3150,Z3150⟩⟩,⟨⟨(R u51 Z956 51),Z4306,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1656 96),Z5184,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6309,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3378,Z7164,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3644,(R Z7440 u119 119),Z164⟩,⟨(R u32 Z1218 32),Z4606,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1953,Z5456,Z1953,Z1953⟩,⟨Z2773,Z6537,Z2773,Z2773⟩⟩,⟨⟨(R u74 Z497 74),Z3862,Z7590,(R u74 Z497 74)⟩,⟨(R u123 Z1402 123),(R Z4780 u79 79),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2138,Z5728,Z2138,Z2138⟩,⟨Z2995,Z6740,Z2995,Z2995⟩⟩,⟨⟨(R u6 Z680 6),Z4138,(R Z7773 u99 99),(R u6 Z680 6)⟩,⟨(R u96 Z1556 96),(R Z5065 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z6020,Z2315,Z2315⟩,⟨Z3191,Z7068,Z3191,Z3191⟩⟩,⟨⟨(R u116 Z1019 116),Z4370,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1750,(R Z5217 u79 79),Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R Z6336 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,(R Z7311 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3697,Z7482,(R u6 Z258 6)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4666,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1996,Z5486,Z1996,Z1996⟩,⟨Z2795,(R Z6574 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z518,Z3880,(R Z7623 u119 119),Z518⟩,⟨(R u32 Z1432 32),Z4848,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u110 110),Z5785,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u123 (R Z3050 u115 115) 123),(R Z6789 u119 119),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4202 u79 79),(R Z7812 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5100,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u110 110),Z6142,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u123 Z3256 123),Z7097,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4426,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u51 Z1782 51),(R Z5260 u79 79),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R u113 Z2521 113) u115 115),Z6373,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3465,(R Z7344 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3540,Z7376,(R u1 Z39 1)⟩,⟨(R Z1147 u70 70),Z4510,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1873,(R Z5311 u79 79),Z1873,Z1873⟩,⟨(R u116 Z2673 116),Z6424,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z320,Z3760,(R Z7527 u119 119),Z320⟩,⟨(R u74 Z1336 74),Z4730,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2045 48),Z5579,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),Z6618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z4022,(R Z7708 u119 119),Z590⟩,⟨Z1489,(R Z4923 u79 79),Z1489,Z1489⟩,⟨(R u48 Z2253 48),Z5861,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6839 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z927,Z4260,Z927,Z927⟩,⟨(R u96 Z1644 96),Z5146,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z6278 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R Z7140 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7412,(R u1 Z101 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4558,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1922,Z5433,Z1922,Z1922⟩,⟨Z2754,Z6502,Z2754,Z2754⟩⟩,⟨⟨(R u6 Z365 6),Z3829,(R Z7561 u119 119),(R u6 Z365 6)⟩,⟨(R Z1382 u59 59),Z4763,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2084,Z5679,Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6692 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4082,(R Z7744 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5011,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z5986,Z2295,Z2295⟩,⟨Z3154,(R Z6878 u119 119),Z3154,Z3154⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4320,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6314 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z184,Z3658,(R Z7453 u99 99),Z184⟩,⟨(R u96 Z1232 96),Z4622,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1972 u70 70) u110 110),Z5461,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2777,Z6550,Z2777,Z2777⟩⟩,⟨⟨(R u74 Z501 74),Z3868,(R Z7600 u99 99),(R u74 Z501 74)⟩,⟨(R u123 Z1406 123),Z4800,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2153,Z5736,Z2153,Z2153⟩,⟨(R u123 Z3026 123),Z6747,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z735,Z4154,(R Z7779 u99 99),Z735⟩,⟨(R u96 Z1560 96),(R Z5069 u79 79),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z6112,Z2332,Z2332⟩,⟨(R Z3207 u110 110),Z7074,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u116 Z1025 116),Z4386,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1757,(R Z5225 u79 79),Z1757,Z1757⟩,⟨(R u112 Z2484 112),Z6348,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3446,(R Z7316 u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3706,(R Z7492 u99 99),(R u6 Z264 6)⟩,⟨Z1281,Z4682,Z1281,Z1281⟩,⟨Z2002,Z5492,Z2002,Z2002⟩,⟨(R u51 Z2805 51),(R (R Z6586 u99 99) u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z529,Z3884,(R Z7629 u119 119),Z529⟩,⟨(R u96 Z1450 96),Z4858,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R (R Z3074 u52 52) u59 59),Z6796,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4214 u79 79),(R Z7827 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5107,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z6155 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7102,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1096 21),Z4442,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1787 u33 33),(R Z5264 u79 79),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6384,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3493,Z7352,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3560,Z7389,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1152 21),Z4522,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1899,Z5368,Z1899,Z1899⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6434 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z329,Z3764,(R (R Z7535 u99 99) u119 119),Z329⟩,⟨Z1342,Z4736,Z1342,Z1342⟩,⟨(R u112 Z2058 112),Z5597,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6636,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z600,Z4038,Z7717,Z600⟩,⟨Z1504,(R Z4932 u79 79),Z1504,Z1504⟩,⟨(R u48 Z2260 48),Z5868,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,Z6847,Z3134,Z3134⟩⟩,⟨⟨Z933,Z4274,Z933,Z933⟩,⟨(R u96 Z1648 96),Z5158,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2427,Z6284,Z2427,Z2427⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7416,Z141⟩,⟨Z1201,Z4578,Z1201,Z1201⟩,⟨(R u6 Z1931 6),Z5437,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6517 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3842,(R Z7579 u99 99),Z386⟩,⟨(R u123 Z1390 123),(R Z4770 u79 79),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2110,Z5704,Z2110,Z2110⟩,⟨Z2984,Z6708,Z2984,Z2984⟩⟩,⟨⟨Z664,Z4098,(R Z7759 u119 119),Z664⟩,⟨(R u32 Z1531 32),Z5056,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z5995 u99 99),Z2306,Z2306⟩,⟨Z3158,Z7054,Z3158,Z3158⟩⟩,⟨⟨Z990,Z4334,Z990,Z990⟩,⟨Z1725,(R Z5203 u79 79),Z1725,Z1725⟩,⟨(R u48 Z2466 48),Z6318,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,Z7299,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3666,(R Z7458 u99 99),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),Z4634,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨Z2782,Z6558,Z2782,Z2782⟩⟩,⟨⟨(R u74 Z505 74),Z3872,Z7605,(R u74 Z505 74)⟩,⟨(R u32 Z1418 32),Z4807,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5745,Z2164,Z2164⟩,⟨(R u123 Z3032 123),Z6769,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z739,Z4172,(R Z7790 u99 99),Z739⟩,⟨(R u32 Z1574 32),Z5077,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,Z6118,Z2336,Z2336⟩,⟨Z3225,Z7082,Z3225,Z3225⟩⟩,⟨⟨(R u116 Z1030 116),Z4398,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1761,(R Z5231 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6360,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7323 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3713,(R Z7497 u119 119),(R u6 (R Z268 u5 5) 6)⟩,⟨(R Z1304 u73 73),Z4696,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R Z2025 u99 99),Z5501,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2840,(R Z6591 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R Z533 u9 9),Z3978,Z7690,(R Z533 u9 9)⟩,⟨(R u96 Z1457 96),Z4896,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2218 123),Z5810,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 (R u116 Z3080 116) 123),Z6807,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4222 u79 79),Z7847,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1628 32),Z5127,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6160,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7119 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z4458,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R Z1839 u52 52),(R Z5272 u79 79),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2556 113),Z6390,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7357,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42573 ok42573)
