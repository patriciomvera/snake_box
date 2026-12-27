import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40419 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3244363) (lf 134149948997646) (lf 2113540)) (node (lf 1319065) (lf 918841538850160698) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 6420223629252828135454) (lf 1663171) (lf 1663171)) (node (lf 16712081609) (lf 10804838420) (lf 16712081609) (lf 16712081609))) (node (node (lf 95117487743115) (lf 3277179) (lf 134148338384916) (lf 95117487743115)) (node (lf 846773498580074636) (lf 1144046259834699888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967751) (lf 7822347321140702724136) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 10805493798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 963859940656201752) (lf 115459056353306) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 9298239956233342550032) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16376307922) (lf 9372026952319524274228) (lf 16376307922) (lf 16376307922)) (node (lf 1153060609606975676) (lf 74774709698568) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1270064576834289691) (lf 1144006675268616232) (lf 115456640434214) (lf 1270064576834289691)) (node (lf 4094009373) (lf 7895918118056491204636) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 9372026973210245202010) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490073) (lf 738667307253137420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 82465922400276) (lf 2483134469)) (node (lf 99517413499013) (lf 954873083104755784) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095304) (lf 7379481342685233922078) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16980517069) (lf 82472029437974) (lf 16980517069) (lf 16980517069))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 9002749780780306956310) (lf 7527046286980775231620)) (node (lf 130854635831471) (lf 7822104113566684741648) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465169) (lf 7822230229749414133804) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 1319030) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182981046451145187332) (lf 878304192388087836) (lf 909817289648685092) (lf 10182981046451145187332)) (node (lf 12752183446) (lf 8855139800492854706200) (lf 12752183446) (lf 12752183446)) (node (lf 103367511432038939215052822) (lf 9371900852629469298742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056889) (lf 7453223270889304653832) (lf 1056889) (lf 1056889))) (node (node (lf 120409073868939) (lf 837765199141748782) (lf 134153975529546) (lf 120409073868939)) (node (lf 4228341807) (lf 9297933718055750565916) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 1157559253780561928) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 1071933685047869452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 891802890870751252) (lf 84122371432581)) (node (lf 31338833174537) (lf 954876381639639118) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 9371783745845017919518) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 1157533966220705818) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198713999) (lf 900809545336029200) (lf 10067296278) (lf 113811198713999)) (node (lf 11879702701) (lf 7379409277394614468624) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 8043618181331607306286) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 141300801126474) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118209782161559) (lf 810737553727979550) (lf 9002902910864219226148) (lf 118209782161559)) (node (lf 12416622761) (lf 8855220865286147522584) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 8855419042361449857082) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 134149546344456) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 819754099167117364) (lf 9224281872839343685702) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 9371765730346996776988) (lf 12819226783) (lf 12819226783)) (node (lf 729169) (lf 891789696731193356) (lf 729169) (lf 729169)) (node (lf 3457325) (lf 8781325797102559870990) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624254603) (lf 3539313) (lf 14093533204) (lf 13624254603)) (node (lf 19998916652) (lf 1135023667417153620) (lf 19998916652) (lf 19998916652)) (node (lf 13758980237) (lf 6715398561528040243240) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200722992) (lf 1157559255659610148) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 82208726765350394861289480) (lf 734173610880778264) (lf 90170288537626) (lf 82208726765350394861289480)) (node (lf 3825639461) (lf 7379517363785671557136) (lf 3825639461) (lf 3825639461)) (node (lf 8929188018558074372242) (lf 9150548926545760272430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138005018534075) (lf 639585915219591176) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101715094462601) (lf 774711505823563816) (lf 13288128550) (lf 101715094462601)) (node (lf 138001394393243) (lf 9298122867041077215256) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 9298113888429124780108) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 639588120819515404) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550765582) (lf 918834390481076278) (lf 9224471046013926146158) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 9371873816738053865500) (lf 1564857) (lf 1564857)) (node (lf 1925315) (lf 10805690382) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 7453223274187839537166) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 891790799464349710) (lf 1597573)) (node (lf 29140078370853) (lf 963872585778118714) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 7822176178857304195102) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355549855944) (lf 1056788) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 86321394720901) (lf 3391869) (lf 84672461881366) (lf 86321394720901)) (node (lf 61026184060967) (lf 1144052856904466556) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 9371873823335123632168) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 17248600134) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1134996726496591896) (lf 137449289236506) (lf 14161240211)) (node (lf 4228309031) (lf 6198808653873847435288) (lf 4228309031) (lf 4228309031)) (node (lf 65426915254343) (lf 7896044233139708969014) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634747966) (lf 82472499068936) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194837147) (lf 837764099630121004) (lf 1126030756914511910) (lf 120407194837147)) (node (lf 12685107373) (lf 9297870667660967264284) (lf 12685107373) (lf 12685107373)) (node (lf 137453652033690) (lf 9372081032898448162936) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293467) (lf 738667312621846540) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 945838390622994452) (lf 11074117765)) (node (lf 810740302977712260) (lf 1117002669690388552) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270279) (lf 8855220868584682405918) (lf 14564270279) (lf 14564270279)) (node (lf 138554573144268) (lf 10067386390) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43432789811215) (lf 878287698908119056) (lf 891795194289373206) (lf 43432789811215)) (node (lf 130854635823246) (lf 6420169578360718196752) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965257) (lf 9372026947921477763116) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 16778535034) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 30238650343447) (lf 963859940924637212) (lf 90167872634916) (lf 30238650343447)) (node (lf 3825655833) (lf 6862900447727854010392) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 9372026953419035902006) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 9224110701968642834440) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539944263818) (lf 927848737299611694) (lf 134154512400466) (lf 8043618172539944263818)) (node (lf 4228309023) (lf 9297942725255005323292) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 725157614727577612) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 9529622542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370117) (lf 3539301) (lf 1098968476816801812) (lf 110511187370117)) (node (lf 97318121808009) (lf 1080977171206242382) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206375243915) (lf 8043699237328807100446) (lf 129206375243915) (lf 129206375243915)) (node (lf 132507191861423) (lf 1157555956453589018) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 783713206245908618) (lf 954852740864573456) (lf 9224263832052555104278) (lf 783713206245908618)) (node (lf 11879686313) (lf 9297870661063897497616) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 9371783754641110941742) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 1157562557281550418) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 819742003801809042) (lf 900809546275553310) (lf 9002920925262728740900) (lf 819742003801809042)) (node (lf 16711622825) (lf 7822230218754297856024) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 9372026955618059157562) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 891787500929466376) (lf 3514795) (lf 3514795))) (node (node (lf 87971467575436) (lf 927840490224205876) (lf 1071965570885075014) (lf 87971467575436)) (node (lf 516157) (lf 8855274910680699322396) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 1157559254048997388) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522863) (lf 693632410490978318) (lf 3522863) (lf 3522863)))) (node (node (node (lf 909811796654784651) (lf 3309943) (lf 16778215444) (lf 909811796654784651)) (node (lf 3288702989) (lf 1080981569252753494) (lf 3288702989) (lf 3288702989)) (node (lf 44535523139655) (lf 9371729708147047514152) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194321) (lf 311329) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907429036952849055752) (lf 878296495538143256) (lf 8781388854094412939290) (lf 82209907429036952849055752)) (node (lf 3557072917) (lf 9371783738148436525072) (lf 3557072917) (lf 3557072917)) (node (lf 64327403610195) (lf 9371927869829187059758) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372081034554964132026) (lf 78074452492296) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828750302635278472) (lf 837761900606865448) (lf 16375513126) (lf 828750302635278472)) (node (lf 1126004373065261210) (lf 9372062965723380514840) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 9372081008709192351820) (lf 67626206978075) (lf 67626206978075)) (node (lf 3522833) (lf 9395404812) (lf 3522833) (lf 3522833))) (node (node (lf 105014031999119) (lf 963877534855512118) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 9298113862040845713436) (lf 1548473) (lf 1548473)) (node (lf 1597603) (lf 1157536164438687758) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 9224110705267177717774) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 9224281842053018107918) (lf 1335443)) (node (lf 3557105701) (lf 1080966176089964602) (lf 3557105701) (lf 3557105701)) (node (lf 963883583378350274) (lf 9297915704756752678942) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136355549610152) (lf 141301337702420) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 112711552868493) (lf 3506557) (lf 693636813906198550) (lf 112711552868493)) (node (lf 4228243471) (lf 6346364587667236257808) (lf 4228243471) (lf 4228243471)) (node (lf 936862535504150670) (lf 9371900844932887904296) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028021) (lf 17248698450) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 909811795043631130) (lf 46731190542357)) (node (lf 65425170161703) (lf 6715317487938654404632) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 9371783759039157452854) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578824383) (lf 9002686722688942260232) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120407060603019) (lf 954857689941966892) (lf 111063962566726) (lf 120407060603019)) (node (lf 12685058205) (lf 7600815248872875294748) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 725157614459142152) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 1125982378402168852) (lf 22541666230281)) (node (lf 161631296618535) (lf 954875282128011340) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270217) (lf 8043591150937750011934) (lf 14564270217) (lf 14564270217)) (node (lf 138554572898476) (lf 82471291199510) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1216014782356914191) (lf 878294295977984016) (lf 1098960780235423766) (lf 1216014782356914191)) (node (lf 3288719377) (lf 8043483056850111528976) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 7379517380278345973806) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 1157536168196784198) (lf 2039929) (lf 2039929))) (node (node (lf 1252030385236410391) (lf 1134996726765027356) (lf 115459727441956) (lf 1252030385236410391)) (node (lf 8120639541) (lf 9297870665461944008728) (lf 8120639541) (lf 8120639541)) (node (lf 118761685827734) (lf 8043681238323460374586) (lf 118761685827734) (lf 118761685827734)) (node (lf 3219847) (lf 945830694041731080) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 963877534318641198) (lf 15972876398) (lf 15944730714125)) (node (lf 8523341855) (lf 7822230220953321111580) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 675616918576742412) (lf 8523604047) (lf 8523604047)) (node (lf 3506473) (lf 78073244581902) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 108856349081620) (lf 110512261243017)) (node (lf 11342749833) (lf 963886879429279828) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478159274122) (lf 8855392005370522796062) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017742) (lf 1125988427864424474) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927837191354310794) (lf 981874338628845584) (lf 945838393039405078) (lf 927837191354310794)) (node (lf 16174686377) (lf 8855193839290336739344) (lf 16174686377) (lf 16174686377)) (node (lf 133605092925651) (lf 9371864819434403758126) (lf 133605092925651) (lf 133605092925651)) (node (lf 1702429936633724986) (lf 1157562559160598638) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 963870386419851410) (lf 954870333990141982) (lf 9002956954059747770404) (lf 963870386419851410)) (node (lf 499771) (lf 9371765728147973521432) (lf 499771) (lf 499771)) (node (lf 14564384921) (lf 9298086864632337252424) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 1071931486024613896) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 963877534721294388) (lf 8781596046065551425610) (lf 1302559)) (node (lf 499745) (lf 8855337961075482624028) (lf 499745) (lf 499745)) (node (lf 2105553) (lf 141296773791758) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 7748326143371455447054) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217707533) (lf 3424633) (lf 1126008766681628692) (lf 42334217707533)) (node (lf 11068316686594672459788) (lf 1135024766928781398) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556239) (lf 9297978760649094119464) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974481) (lf 108862456250406) (lf 1974481) (lf 1974481))) (node (node (lf 97316511015049) (lf 819744752580083736) (lf 891797393312628762) (lf 97316511015049)) (node (lf 93091568025198314593222676) (lf 8043681215233716191248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 9372080992216517935150) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227619420) (lf 9224011622776840503304) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269787) (lf 927833893154439208) (lf 945864778902454310) (lf 1269787)) (node (lf 1548349) (lf 6420178592157042720796) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 9372081009808703979598) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211543) (lf 82472767504396) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802154638) (lf 1116992774085738550) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1515697) (lf 8855419025868775440412) (lf 1515697) (lf 1515697)) (node (lf 1958119) (lf 1157555955648282638) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 1071934784022036494) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 872488965) (lf 3277139) (lf 9003083042754686468110) (lf 872488965)) (node (lf 3020201989) (lf 1144016570873266234) (lf 3020201989) (lf 3020201989)) (node (lf 1646665) (lf 7895981169550786134046) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 1157509776696098838) (lf 16846282987) (lf 16846282987))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 7305649325995941199894) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 6862873421732043227152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 9371927866530652176424) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863540) (lf 16375513121) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190509573) (lf 878297595318222876) (lf 9224443978236673507354) (lf 46731190509573)) (node (lf 12752191671) (lf 7600761203478323494936) (lf 12752191671) (lf 12752191671)) (node (lf 65427317907479) (lf 9150512902146787754038) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754603065534) (lf 84671522357256) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 102815008776331) (lf 1135001675037114412) (lf 13288521798) (lf 102815008776331)) (node (lf 16980091037) (lf 9371702679952213475356) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 10805641224) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 134149814779916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098951421956) (lf 3408225) (lf 891797393312530452) (lf 9740061028098951421956)) (node (lf 26940786663461) (lf 1080976071694614604) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360290627659) (lf 8043618172535514284062) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856700463) (lf 738675003700289562) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387275) (lf 810737552788455440) (lf 111060741341206) (lf 96216999387275)) (node (lf 7583703085) (lf 6346391609265000529936) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 9150404811357684154414) (lf 16174948557) (lf 16174948557)) (node (lf 16712114393) (lf 1157562556476244038) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615582834835) (lf 774708756708950046) (lf 137449960325156) (lf 100615582834835)) (node (lf 12416639157) (lf 9297915701458217795608) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 9371873833230728282170) (lf 5973401673) (lf 5973401673)) (node (lf 3285391) (lf 108860778528776) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 1080971124630487086) (lf 16778215542) (lf 51129237069837)) (node (lf 17114325179) (lf 7822239228152575868956) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 141296639721484) (lf 778329) (lf 778329)) (node (lf 3260715) (lf 82472901722126) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900812294652502148) (lf 3441009) (lf 7919157268) (lf 900812294652502148)) (node (lf 3959808045) (lf 1080980469741125716) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493458444) (lf 9371927861033094037534) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762097385646) (lf 11006910500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 26939175854089) (lf 1135014318145765392) (lf 1098960780370280470) (lf 26939175854089)) (node (lf 20535754804) (lf 7379481334988652527632) (lf 20535754804) (lf 20535754804)) (node (lf 120410953375891) (lf 9298086850338686091310) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067229403) (lf 6051162634893771505672) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054144109948558278664) (lf 1080953531370700830) (lf 1071946879187402788) (lf 84628054144109948558278664)) (node (lf 483355) (lf 8855337958876459368472) (lf 483355) (lf 483355)) (node (lf 16711885001) (lf 9298239987019668127816) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 6051171644292049518604) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 1135006073083625524) (lf 1071972167954841682) (lf 52231030431771)) (node (lf 401441) (lf 9298077833243826683932) (lf 401441) (lf 401441)) (node (lf 1990887) (lf 738668412871671822) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 9224065669270903930894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9887652997286160605188) (lf 3539321) (lf 1098993765584617492) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 1144034165206794330) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 7600959370658021179432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 115459526115366) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 900827138058944536) (lf 84670314496026) (lf 114908697043081)) (node (lf 1098981675520925860) (lf 9298086833846011674640) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 7896044232040197341236) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025498824769596) (lf 891787497707831304) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50031738740763) (lf 1080956280485314600) (lf 945866977925742630) (lf 50031738740763)) (node (lf 8389107771) (lf 7379409283991684235292) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 9298239994716249522262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 8781325796003048243212) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 1144021519950659638) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9298239962830412316700) (lf 2105521) (lf 2105521)) (node (lf 16175128745) (lf 1125988427059118094) (lf 16175128745) (lf 16175128745)) (node (lf 3457353) (lf 108861181181966) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1138821) (lf 3260747) (lf 9530425358) (lf 1138821)) (node (lf 1319057) (lf 927843788759089210) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 6862945487022662680606) (lf 1728707) (lf 1728707)) (node (lf 16712081577) (lf 17247289364) (lf 16712081577) (lf 16712081577))) (node (node (lf 112709673787531) (lf 3309947) (lf 1126034055449444372) (lf 112709673787531)) (node (lf 1433647) (lf 1135043456478969976) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 7896134297435675148328) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 17247944742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 981874339165716504) (lf 130852219371546) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9372026932528314974224) (lf 1499191) (lf 1499191)) (node (lf 16376332501) (lf 9372080995515052818484) (lf 16376332501) (lf 16376332501)) (node (lf 2089087) (lf 5682272789415183171592) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 783720904101576748) (lf 1126015363751493670) (lf 87421711769747)) (node (lf 8389107757) (lf 8043492070646436053020) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 9372081016405773746266) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522841) (lf 90169349013516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 10066509844) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 963880282359513160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1477229061658451976) (lf 7527055295275178770462) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16980517037) (lf 141297310810134) (lf 16980517037) (lf 16980517037))) (node (node (lf 7527046286980976582788) (lf 734170311808974864) (lf 738672810179985430) (lf 7527046286980976582788)) (node (lf 130853696299150) (lf 7895891089861657165840) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436448841) (lf 9371765739143089799212) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 1056886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645284720644) (lf 900809546141335580) (lf 945846087204519972) (lf 10182981059645284720644)) (node (lf 1515577) (lf 9371648634557661675544) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 9371909859828724056118) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056881) (lf 8781388844198808289288) (lf 1056881) (lf 1056881))) (node (node (lf 6862900449933387776138) (lf 900815593925050414) (lf 13556957258) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 7600842270470639566876) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 88519813808136) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 1098955282812141580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 909817289648668692) (lf 92918464454789)) (node (lf 10920724719606218145828) (lf 963883580894396494) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 113813212455051) (lf 7600959365160463040542) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203907735783) (lf 1157536165243994138) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911371) (lf 900827137522073616) (lf 137449020801046) (lf 96217938911371)) (node (lf 11879702697) (lf 7822131135164449013776) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 8855274920576303972398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056315) (lf 1157562556744679498) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 891802894092255268) (lf 100615985488019)) (node (lf 12416622745) (lf 9297942723055982067736) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 9150566947541339553850) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 9127772168) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280076) (lf 837768497676632116) (lf 8781596043866528170054) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 7527109337371195686940) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 891801246301208588) (lf 1056857) (lf 1056857)) (node (lf 3506477) (lf 675618017350172686) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10403045515) (lf 3211639) (lf 15972810772) (lf 10403045515)) (node (lf 19998916654) (lf 1144030864524427348) (lf 19998916654) (lf 19998916654)) (node (lf 14027432077) (lf 7379481348182792060968) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161132323012656) (lf 90167872618529) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907356971112272592904) (lf 878288798956634136) (lf 7305649328194964455450) (lf 82209907356971112272592904)) (node (lf 3825639445) (lf 9297978747454954586128) (lf 3825639445) (lf 3825639445)) (node (lf 8929206032956583854226) (lf 9298122879135705120814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034555501134042) (lf 5534662808028219293704) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 119307280507017) (lf 783718705078321192) (lf 13556596774) (lf 119307280507017)) (node (lf 138001528610971) (lf 9371909843336049639448) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 9371927886321861476428) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440913) (lf 675616911396077580) (lf 3440913) (lf 3440913))) (node (node (lf 87421577519247) (lf 927841589735833654) (lf 1126030756914577518) (lf 87421577519247)) (node (lf 1564849) (lf 7896161312436369653788) (lf 1564849) (lf 1564849)) (node (lf 1925283) (lf 891801246435426318) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 8781388847497343172622) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 7748542316153569624078) (lf 1204363)) (node (lf 24741763391493) (lf 963877535123947578) (lf 24741763391493) (lf 24741763391493)) (node (lf 179226167279687) (lf 7895963155152276619294) (lf 179226167279687) (lf 179226167279687)) (node (lf 136355549855912) (lf 2105364) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 112709673787525) (lf 3416479) (lf 7453178242589612261398) (lf 112709673787525)) (node (lf 4228243495) (lf 5756068777307456864272) (lf 4228243495) (lf 4228243495)) (node (lf 131405532717199) (lf 7896161319033439420456) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 13557309514) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 115459056910483) (lf 1135014318682636312) (lf 7453376403172240179226) (lf 115459056910483)) (node (lf 3691307031) (lf 6346382606463792283672) (lf 3691307031) (lf 3691307031)) (node (lf 65426915254295) (lf 8043618185729653817398) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186634616894) (lf 7305586267904576503816) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102814874558611) (lf 900814494413422636) (lf 134148338384934) (lf 102814874558611)) (node (lf 12685107357) (lf 9371657643955939688476) (lf 12685107357) (lf 12685107357)) (node (lf 137453651968154) (lf 725156514947497992) (lf 137453651968154) (lf 137453651968154)) (node (lf 3375389) (lf 9395552268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 90169349832837) (lf 3424599) (lf 1071939182068416532) (lf 90169349832837)) (node (lf 810742502000967812) (lf 1135017068199903304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502125705) (lf 9297942726354516951070) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554573144236) (lf 909815645481811990) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 909809593067290646) (lf 43433863553039)) (node (lf 1450033) (lf 6862891436130552741904) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 9372080991117006307372) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 17249026170) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47830836387863) (lf 963877533110681628) (lf 1125990074983694372) (lf 47830836387863)) (node (lf 8120639543) (lf 7600770210677578252312) (lf 8120639543) (lf 8120639543)) (node (lf 118761685926086) (lf 9298276005921082507318) (lf 118761685926086) (lf 118761685926086)) (node (lf 2105585) (lf 9127116808) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 954858789453594670) (lf 14093828178) (lf 8043618171440365453450)) (node (lf 8523341879) (lf 9371729701549977747484) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1157503178955145228) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 891790796242714638) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 90167872618516) (lf 92919001391241)) (node (lf 11879653541) (lf 1117005968225271886) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 8855364983772758523934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411798191) (lf 1098966830100152346) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 927828394321764490) (lf 954870333050617872) (lf 7748542320551616135190) (lf 927828394321764490)) (node (lf 11879686289) (lf 6420223621556246741008) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 7600959373956556062766) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 1157559260625666158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963857191877664914) (lf 927831144039825438) (lf 909817292601770020) (lf 963857191877664914)) (node (lf 16711622809) (lf 7896026202248525037592) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 9372062984415078187066) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 8781559980984648679432) (lf 3547567) (lf 3547567))) (node (node (lf 103364831715482) (lf 954862087988478004) (lf 9224444002425929318470) (lf 103364831715482)) (node (lf 516145) (lf 9150422815860589019164) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 1125988426924900364) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 84671925010446) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1155085) (lf 3342711) (lf 1071965570347876372) (lf 1155085)) (node (lf 4094009381) (lf 1080981571400237142) (lf 4094009381) (lf 4094009381)) (node (lf 52232104534087) (lf 7379517376979811090472) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194289) (lf 1318950) (lf 16175194289) (lf 16175194289))) (node (node (lf 79724190736521) (lf 783715955561054232) (lf 738675009203240986) (lf 79724190736521)) (node (lf 7852171301) (lf 7600959357463881646096) (lf 7852171301) (lf 7852171301)) (node (lf 48933972369429) (lf 9298239972726016966702) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298289549712696230074) (lf 7305550239107557474312) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320454294) (lf 900812295390167080) (lf 966694) (lf 972878685320454294)) (node (lf 1126004373065261210) (lf 9372080980121890029592) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909905995) (lf 8855392031758801862734) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 1098955282677137420) (lf 3178773) (lf 3178773))) (node (node (lf 720663361889681550) (lf 981884785264377910) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548465) (lf 9371900838335818137628) (lf 1548465) (lf 1548465)) (node (lf 1089999768120737954) (lf 1157540562485264398) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3211591) (lf 9529769998) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 8781596013080202592270) (lf 1597587)) (node (lf 2751766533) (lf 1116994973108994106) (lf 2751766533) (lf 2751766533)) (node (lf 1035941177416278210) (lf 6420241643651337650206) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1958123) (lf 134149076582420) (lf 1958123) (lf 1958123))) (node (node (lf 112710479093893) (lf 3539325) (lf 9224065673668950442006) (lf 112710479093893)) (node (lf 7449600047) (lf 6420151563962208682000) (lf 7449600047) (lf 7449600047)) (node (lf 1071971074416656526) (lf 8855401018067335692328) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905641074869) (lf 15972810785) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29138736029701) (lf 756694358065217564) (lf 9224281848650087874586) (lf 29138736029701)) (node (lf 65424633159703) (lf 6862891440528599253016) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 9371846809433940754486) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754603163886) (lf 675614718815289352) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 120409073885339) (lf 963864889196724268) (lf 115462009143366) (lf 120409073885339)) (node (lf 16980091061) (lf 7822176177757792567324) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 141296371138568) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 111060070252556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 738675003700232212) (lf 40133852274697)) (node (lf 161631833489447) (lf 963882481382768716) (lf 161631833489447) (lf 161631833489447)) (node (lf 972891882211819656) (lf 7379517371482252951582) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1957999) (lf 88520753332246) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430656015) (lf 774708755769425936) (lf 82471291240470) (lf 1216014783430656015)) (node (lf 7583703087) (lf 8855139796094808195088) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 7600878309163263246382) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 1071965573770756166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047979033067543) (lf 1135014318951071772) (lf 130852890460196) (lf 1252047979033067543)) (node (lf 3825541145) (lf 9371657641756916432920) (lf 3825541145) (lf 3825541145)) (node (lf 118211594469526) (lf 8043699252721969889338) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227907) (lf 1071931485487153160) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 981880387217866798) (lf 137454926381166) (lf 33537051025429)) (node (lf 12819325111) (lf 8043591149838238384156) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 1157507577001721868) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 5682272792713718054926) (lf 3522857) (lf 3522857)))) (node (node (node (lf 756688309946753156) (lf 3342703) (lf 115454224154644) (lf 756688309946753156)) (node (lf 11879653513) (lf 963886881576763476) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 8855419026968287068190) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017710) (lf 1157562553523453978) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 9224317875248083648534) (lf 1187857)) (node (lf 16174686353) (lf 9371702673355143708688) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 7896134300734210031662) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204713140467) (lf 1157562559563251828) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1253401) (lf 963859941058854942) (lf 945846089620799524) (lf 1253401)) (node (lf 8254890043) (lf 8043618169236979400728) (lf 8254890043) (lf 8254890043)) (node (lf 14564368585) (lf 8855392028460266979400) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 9224443968341068857352) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 981883685752750132) (lf 945866980341727306) (lf 17044242358287)) (node (lf 466993) (lf 9298059818845317169180) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 725162012908371982) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 8781343811501069385742) (lf 3326259) (lf 3326259)))) (node (node (node (lf 24740957888517) (lf 3449251) (lf 1071967769371164692) (lf 24740957888517)) (node (lf 97318390243469) (lf 1144031964036055126) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 9371765736944066543656) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974449) (lf 141300532297766) (lf 1974449) (lf 1974449))) (node (node (lf 114908697059465) (lf 837759151089598488) (lf 909811792090546202) (lf 114908697059465)) (node (lf 134702591025317) (lf 8855337954478412857360) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230546) (lf 7822239241346715402292) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 14020102025499227619388) (lf 738665108095533064) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 32437673631771) (lf 954855490918711336) (lf 1071965570347876390) (lf 32437673631771)) (node (lf 4094124085) (lf 6641539521041959993372) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 9298239993616737894484) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7305586270103599759372) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1135007172595253302) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9150566931048665137180) (lf 1515681) (lf 1515681)) (node (lf 1892551) (lf 1098956383061966862) (lf 1892551) (lf 1892551)) (node (lf 3342663) (lf 1098956382188912654) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1409359877) (lf 3293523) (lf 1071934784559497230) (lf 1409359877)) (node (lf 3557072901) (lf 918844286085726280) (lf 3557072901) (lf 3557072901)) (node (lf 44535120453641) (lf 8043555122140730982430) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 738672804677034006) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7453223278585886048278) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 7379382255796850196496) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 9298239969427482083368) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004367540) (lf 16375881844) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 1125984577426210842) (lf 46732801187861)) (node (lf 104465954168982) (lf 7822122132363240767512) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426780905495) (lf 9298086854736732602422) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105473) (lf 738665108229881864) (lf 2105473) (lf 2105473))) (node (node (lf 120407194820747) (lf 1144008874291871788) (lf 137452242026566) (lf 120407194820747)) (node (lf 9298010295745849426076) (lf 6641602571436743295004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 9127862280) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 9396207628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143287027277828) (lf 3440993) (lf 1125984577425457172) (lf 9740205143287027277828)) (node (lf 31338833174565) (lf 1117004868713644108) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 8855274911780210950174) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826438094895) (lf 88521021112346) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431691) (lf 819744752043212816) (lf 115458787917846) (lf 113809185431691)) (node (lf 3288670225) (lf 6420178585559972954128) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 9297978763947629002798) (lf 14027432081) (lf 14027432081)) (node (lf 16712114361) (lf 1071967772794011722) (lf 16712114361) (lf 16712114361))) (node (node (lf 118207768879251) (lf 878296495940796446) (lf 7453376408669798318116) (lf 118207768879251)) (node (lf 12416639145) (lf 6641602569237720039448) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 8043735281518988918842) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 111059801817096) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569883) (lf 1116988376039227438) (lf 7748542346939895201862) (lf 51131384569883)) (node (lf 12819292335) (lf 7896026204447548293148) (lf 12819292335) (lf 12819292335)) (node (lf 778273) (lf 9395511308) (lf 778273) (lf 778273)) (node (lf 3309867) (lf 7305586271203111387150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294652559497) (lf 3457393) (lf 137447141064724) (lf 900812294652559497)) (node (lf 163831125229612) (lf 1080980471888609364) (lf 163831125229612) (lf 163831125229612)) (node (lf 1495245659191222284) (lf 9298239963929923944478) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9372022478413690945710) (lf 891802890870751265) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361898505) (lf 1144003925214478352) (lf 9224470997635414523926) (lf 44531361898505)) (node (lf 20535787572) (lf 7600842263873569800208) (lf 20535787572) (lf 20535787572)) (node (lf 133605092909203) (lf 9371873826633658515502) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067032763) (lf 630578717172793352) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210772) (lf 1116982328389730334) (lf 9224443983734231646244) (lf 84628054252200188107210772)) (node (lf 1007675) (lf 9298059816646293913624) (lf 1007675) (lf 1007675)) (node (lf 14564270233) (lf 9372026963314640552008) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 78074720927756) (lf 3293455) (lf 3293455))) (node (node (lf 86440483642843358226989070) (lf 1144013272338382900) (lf 1098993765719113810) (lf 86440483642843358226989070)) (node (lf 1056817) (lf 9371864809538799108124) (lf 1056817) (lf 1056817)) (node (lf 1892547) (lf 88520215805966) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 738668406764765198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797121270329483268) (lf 3187075) (lf 115456640434196) (lf 9887797121270329483268)) (node (lf 12684992677) (lf 1117024659922944112) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 7896107275837910876200) (lf 114912858300615) (lf 114912858300615)) (node (lf 137455330025682) (lf 130852689133606) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 114910844559497) (lf 918823944382414872) (lf 1125984577425555482) (lf 114910844559497)) (node (lf 134153036562613) (lf 8855391997673941401616) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154915848402) (lf 8043618184630142189620) (lf 134154915848402) (lf 134154915848402)) (node (lf 16980599029) (lf 909801896485748744) (lf 16980599029) (lf 16980599029))) (node (node (lf 1270046982769180699) (lf 1116985077504344104) (lf 1071967769371164710) (lf 1270046982769180699)) (node (lf 4094074925) (lf 7526983236581629083676) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 9372026971011221946454) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 675616917838544908) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 900822190994817082) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9372026939125384740892) (lf 2105505) (lf 2105505)) (node (lf 16711999689) (lf 1157562552718147598) (lf 16711999689) (lf 16711999689)) (node (lf 3490121) (lf 111060204470286) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1204357) (lf 3293515) (lf 137448483930126) (lf 1204357)) (node (lf 1351843) (lf 927848738104918074) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7379454321087469649950) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 270356) (lf 16174882985) (lf 16174882985))) (node (node (lf 95118293049483) (lf 3342715) (lf 6051225692985136201750) (lf 95118293049483)) (node (lf 3288719399) (lf 1144050655733727352) (lf 3288719399) (lf 3288719399)) (node (lf 131405666967695) (lf 8855364989270316662824) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131061) (lf 141304022384678) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 1080953530968047640) (lf 134150754304026) (lf 10403111059)) (node (lf 3825655847) (lf 9372080975723843518480) (lf 3825655847) (lf 3825655847)) (node (lf 1761367) (lf 7600896327959819272246) (lf 1761367) (lf 1761367)) (node (lf 69827243729007) (lf 6051207670890045292552) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 87421711769739) (lf 810742501865848876) (lf 1099009158747635750) (lf 87421711769739)) (node (lf 8389107741) (lf 8855148809891132719132) (lf 8389107741) (lf 8389107741)) (node (lf 137453652033738) (lf 9372063014101892137072) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244315) (lf 7305649320498383061004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 891795194289242132) (lf 9463472261)) (node (lf 810742502202319010) (lf 963880284506996808) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027399367) (lf 7600842271570151194654) (lf 14027399367) (lf 14027399367)) (node (lf 16174915757) (lf 10066599958) (lf 16174915757) (lf 16174915757))) (node (node (lf 1171471) (lf 878285499884830736) (lf 9224110709665224228886) (lf 1171471)) (node (lf 1071961176731410574) (lf 9297843639466133225488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 8043618180232095678508) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 2105462) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10182981059645553156100) (lf 918823944650850332) (lf 1071946878649942052) (lf 10182981059645553156100)) (node (lf 3825655861) (lf 6346391613663047041048) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 9150666024534118629430) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105599) (lf 9002749773083725561864) (lf 2105599) (lf 2105599))) (node (node (lf 8043492070650799079562) (lf 918829992434565166) (lf 137452510462026) (lf 8043492070650799079562)) (node (lf 8523341883) (lf 7822203199355556839452) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1125988426656464904) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 738668406630416398) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499205) (lf 3457381) (lf 945846087204503572) (lf 110510650499205)) (node (lf 10920724719606218145800) (lf 963883583041880142) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129207314784459) (lf 8855337962174994251806) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735759) (lf 1157540563290570778) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 918823943845543952) (lf 7748524306153106620438) (lf 113810124955787)) (node (lf 11879702673) (lf 7895918111459421437968) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 9150422825756193669166) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 1157555960211685458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171532435) (lf 837759151492251678) (lf 7748542328248197529636) (lf 118208171532435)) (node (lf 16711622837) (lf 6715425574329711493144) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 9298140900131284402234) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 137448081276936) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 900818892459933748) (lf 9224317901636362715206) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 7822257242551085383708) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 1157540562351046668) (lf 729121) (lf 729121)) (node (lf 3359023) (lf 9224047654872394416142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624270987) (lf 3252619) (lf 16375513108) (lf 13624270987)) (node (lf 1417261) (lf 981902377450422358) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 7822203205952626606120) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657395039200477232) (lf 90168611487780) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 756694357796782104) (lf 7453223280784909303834) (lf 82209907429036952849072140)) (node (lf 4094074917) (lf 9371765723749927010320) (lf 4094074917) (lf 4094074917)) (node (lf 8929206034056095482002) (lf 9371909855430677545006) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372081034555501134010) (lf 6051171642093026263048) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 119309428007063) (lf 810740302842593320) (lf 14093533222) (lf 119309428007063)) (node (lf 104466222637210) (lf 9298239960631389061144) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978131) (lf 9372026965513663807564) (lf 67626206978131) (lf 67626206978131)) (node (lf 3457297) (lf 738667307118788620) (lf 3457297) (lf 3457297))) (node (node (lf 105014032031895) (lf 954863187500105782) (lf 1126034055449460852) (lf 105014032031895)) (node (lf 1564833) (lf 8043735265026314502172) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 1157533965415399438) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 9002749776382260445198) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 8781559984283183562766) (lf 1335435)) (node (lf 3020234789) (lf 981886984287633466) (lf 3020234789) (lf 3020234789)) (node (lf 179226167328839) (lf 8043537107742221467678) (lf 179226167328839) (lf 179226167328839)) (node (lf 131956832010408) (lf 108862456250388) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 95118293082253) (lf 3441021) (lf 7748326147769501958166) (lf 95118293082253)) (node (lf 3154436111) (lf 5829855753602429288464) (lf 3154436111) (lf 3154436111)) (node (lf 131405532684431) (lf 8855392010868080934952) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 14093533217) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944596496389) (lf 1144003925751349272) (lf 7748524308352129875994) (lf 15944596496389)) (node (lf 7986405415) (lf 6420169582758764707864) (lf 7986405415) (lf 7986405415)) (node (lf 52232641470535) (lf 8855274924974350483510) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 7453160220494521352200) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120407060603027) (lf 918828892922937388) (lf 1126034055449444390) (lf 120407060603027)) (node (lf 16980091067) (lf 6715371533333206204444) (lf 16980091067) (lf 16980091067)) (node (lf 1126020317460381850) (lf 630578723279699976) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 891789696731234316) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1098960780235292692) (lf 1122313)) (node (lf 30239724216359) (lf 1135017070347386952) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 6862999530218191224862) (lf 13490512009) (lf 13490512009)) (node (lf 131957100478636) (lf 1157555956185153558) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 43433863667727) (lf 878288798419763216) (lf 945838390623125526) (lf 43433863667727)) (node (lf 3288719405) (lf 7600761199080276983824) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 7822230230848925761582) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 909835981346619425) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447000599) (lf 1080953531236483100) (lf 108862657576996) (lf 47832447000599)) (node (lf 3825639465) (lf 7822131139562495524888) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 9372062982216054931510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 891787497707978760) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 954870335063883822) (lf 137453047332946) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 6715425576528734748700) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 88520081440780) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 1071934784021889038) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 1125990074983677972) (lf 110511187435657)) (node (lf 101716168319113) (lf 1135020366734786638) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 9371873817837565493278) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143362735) (lf 1157559254988521498) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 927837190414786698) (lf 963859940119330832) (lf 909809596020375574) (lf 927837190414786698)) (node (lf 16174686381) (lf 7379454313390888255504) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 8855337970971087274030) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104186) (lf 130852689199214) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 963870386017198226) (lf 927848736225869854) (lf 9224281854147646013476) (lf 963870386017198226)) (node (lf 9150418326558640242840) (lf 8855256894083166552088) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 9372080998813587701818) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 945830696458010632) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228684) (lf 954870335466537012) (lf 1098987168649347142) (lf 846764701413228684)) (node (lf 516129) (lf 9297996768450533867548) (lf 516129) (lf 516129)) (node (lf 2105561) (lf 1157562552583929868) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 7305604285601620901902) (lf 3227955) (lf 3227955)))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 1098987168514752532) (lf 24740957921293)) (node (lf 3020201997) (lf 1117010366271782998) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556295) (lf 7822239234749645635624) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 1056806) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316511015053) (lf 878297595049787416) (lf 9224110711864247484442) (lf 97316511015053)) (node (lf 7852171285) (lf 7822320286348798918672) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045651) (lf 9372026949020989390894) (lf 64327672045651) (lf 64327672045651)) (node (lf 9372076526007534436538) (lf 7453124191697502322696) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7969822190145161576584) (lf 900827139132686376) (lf 16778215462) (lf 7969822190145161576584)) (node (lf 137451571470490) (lf 6198817663272125448220) (lf 137451571470490) (lf 137451571470490)) (node (lf 52232909905947) (lf 9298239990318203011150) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 76973732954124) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802187414) (lf 981891933365026870) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1548449) (lf 8855401011470265925660) (lf 1548449) (lf 1548449)) (node (lf 958501) (lf 1071934784021995534) (lf 958501) (lf 958501)) (node (lf 3227975) (lf 891790796242862094) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 873787397950750852) (lf 3195219) (lf 945833994992893966) (lf 873787397950750852)) (node (lf 29140078338053) (lf 1135009371618508858) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575462789314) (lf 6862963501421172195358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056427) (lf 141303619682324) (lf 2056427) (lf 2056427))) (node (node (lf 112711552835717) (lf 3359103) (lf 738672804811276310) (lf 112711552835717)) (node (lf 7449468943) (lf 6641512492847125954576) (lf 7449468943) (lf 7449468943)) (node (lf 1071971074416623758) (lf 9298122875837170237480) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664330421) (lf 15973228654) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46730922074117) (lf 774708756574732316) (lf 8781596019677272358938) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 7379400274593406222360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907527) (lf 9371864823832450269238) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061709118554302) (lf 9224047651573859532808) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 102815008776339) (lf 1080958479508570156) (lf 130855172161606) (lf 102815008776339)) (node (lf 12684992669) (lf 8043537106642709839900) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 725162012505718792) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 115458116829196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 84664945688596) (lf 40134926016521)) (node (lf 161631833538599) (lf 963882483530252364) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 7527109338470707314718) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 82472030093334) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1216014783430770703) (lf 783715955024183312) (lf 1125982378402299926) (lf 1216014783430770703)) (node (lf 3288703017) (lf 9297861653864642740240) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 7822239238048180518958) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259286072) (lf 1157555959406379078) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1252047979033116695) (lf 1144003926019784732) (lf 134151425392676) (lf 1252047979033116695)) (node (lf 8120639529) (lf 6420223625954293252120) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9371864826031473524794) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 74774709846024) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069845) (lf 981891932828155950) (lf 16375529588) (lf 51129237069845)) (node (lf 12819325103) (lf 9371756723147742019612) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 1157509776025010188) (lf 8523603999) (lf 8523603999)) (node (lf 3195179) (lf 6051207674188580175886) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900803498022609028) (lf 3375473) (lf 130849265991700) (lf 900803498022609028)) (node (lf 12416524425) (lf 981901277938794580) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921869) (lf 9150566932148176764958) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 11006148641) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 1116982327450206224) (lf 9003083047152732979222) (lf 9346855575561)) (node (lf 3959873589) (lf 6420241635954756255760) (lf 3959873589) (lf 3959873589)) (node (lf 120410819158163) (lf 8043708253324154880046) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140443) (lf 141304022384758) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 9224317882944665042980) (lf 13745439023113)) (node (lf 67624059232283) (lf 9371783742546483036184) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 9298113886230101524552) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 1125974681821560840) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915351) (lf 1080962877555081268) (lf 1071967769908330570) (lf 52228882915351)) (node (lf 466977) (lf 7822338307344378200092) (lf 466977) (lf 466977)) (node (lf 140751985574048) (lf 693632416597884942) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391797) (lf 9002704740385986658318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217674757) (lf 3473785) (lf 1098989367538040852) (lf 42334217674757)) (node (lf 11879686309) (lf 1144031966183538774) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 8043618178033072422952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 111061479538726) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559503) (lf 878304192119652376) (lf 945840589646381082) (lf 114910844559503)) (node (lf 134702859460773) (lf 9298059812248247402512) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 9371765743541136310324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658288700) (lf 74769340989448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859676187) (lf 963862690173468712) (lf 108859570569254) (lf 50029859676187)) (node (lf 4094124077) (lf 6715326497336932417564) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 9372026969911710318676) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293463) (lf 7453160222693544607756) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 1135014320695902262) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 9298140883638609985564) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 1157559254183215118) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 78073244729358) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 9224443971639603740686) (lf 2483101701)) (node (lf 10773132750418941878276) (lf 918844288233209928) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 48933166964745) (lf 6641611579735509680158) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 1157515274254319638) (lf 16846250187) (lf 16846250187))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7748371183765775745046) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 7526956208386795044880) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465225) (lf 9372026945722454507560) (lf 5436465225) (lf 5436465225)) (node (lf 1135041812513849524) (lf 17248977012) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801122309) (lf 819744752848519196) (lf 11006165028) (lf 46732801122309)) (node (lf 12349530262) (lf 7895909108658213191704) (lf 12349530262) (lf 12349530262)) (node (lf 103366625961301253300994070) (lf 8855392018564662329398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056895) (lf 90169080578056) (lf 1056895) (lf 1056895))) (node (node (lf 120409073901723) (lf 810743601377476654) (lf 115462277578826) (lf 120409073901723)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 909815644542287880) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 137448349712396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3473761) (lf 90162503909396) (lf 9740205152083120300036)) (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 9150422816960100646942) (lf 181425459003467) (lf 181425459003467)) (node (lf 1648386740367253550) (lf 141297579245594) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 96217938927759) (lf 878301992559493136) (lf 130851950936086) (lf 96217938927759)) (node (lf 7583703081) (lf 6641539514444890226704) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 9371765740242601426990) (lf 16174948553) (lf 16174948553)) (node (lf 136905641107641) (lf 1157555959674814538) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 7748524313849688014884) (lf 100615985504407)) (node (lf 12416639129) (lf 7527046284777389129752) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 9371900854828492554298) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 115457848393736) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 1135014320159031342) (lf 9002920943954426413126) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 8855256896282189807644) (lf 12819292319) (lf 12819292319)) (node (lf 761937) (lf 10805673996) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 7453160223793056235534) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 13288128532) (lf 9597722763)) (node (lf 163831125229612) (lf 1117009266760155220) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432139) (lf 9372026940224896368670) (lf 14027432139) (lf 14027432139)) (node (lf 1974385) (lf 1098968476816801825) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 734172511369134104) (lf 1125982378402955286) (lf 26939175837705)) (node (lf 20535787574) (lf 8855220860888101011472) (lf 20535787574) (lf 20535787574)) (node (lf 133605361344659) (lf 8855392014166615818286) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204578857179) (lf 76974940848136) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84628054252200188107210760) (lf 1134996726899245086) (lf 9224471005331995918372) (lf 84628054252200188107210760)) (node (lf 8254873627) (lf 8855364980474223640600) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 9372081006510169096264) (lf 16711884953) (lf 16711884953)) (node (lf 3326223) (lf 8781289767206029213708) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798358) (lf 837769597188259894) (lf 1126015363751788626) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 7822347314543632957468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892515) (lf 141296773939214) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 90169483231246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797121271134789636) (lf 3219847) (lf 1099009158747635732) (lf 9887797121271134789636)) (node (lf 11611185293) (lf 1135039058432458864) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967755) (lf 8855337967672552390696) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 141303216980006) (lf 2007157) (lf 2007157))) (node (node (lf 7674566190327676371080) (lf 927831143637172248) (lf 108861986488346) (lf 7674566190327676371080)) (node (lf 134152768102564) (lf 9298113855443775946768) (lf 134152768102564) (lf 134152768102564)) (node (lf 14497259730) (lf 9371864822732938641460) (lf 14497259730) (lf 14497259730)) (node (lf 139105067245757) (lf 1071931485487005704) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1270064574955225115) (lf 1134999476013858856) (lf 1098989367538040870) (lf 1270064574955225115)) (node (lf 4094074909) (lf 7600770212876601507868) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 9372062999808240975958) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424537) (lf 84671790792716) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 900827140340645946) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 9372062967922403770396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711999657) (lf 141297310679060) (lf 16711999657) (lf 16711999657)) (node (lf 3539273) (lf 115458251046926) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1335429) (lf 3342667) (lf 8781541969884674048014) (lf 1335429)) (node (lf 1351717) (lf 954865386523361338) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 7600815249972386922526) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711753897) (lf 1318932) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552835723) (lf 3375485) (lf 693636808537489430) (lf 112711552835723)) (node (lf 3288719375) (lf 1144052854756982908) (lf 3288719375) (lf 3288719375)) (node (lf 131405532717255) (lf 9298086847040151207976) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 13288874054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 1116982327987077144) (lf 10335731738) (lf 14161207443)) (node (lf 65424767508519) (lf 5829873772398985314328) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 7822257256844736544822) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243728991) (lf 675614713446580232) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 102815008792731) (lf 819749701120606252) (lf 130849803452454) (lf 102815008792731)) (node (lf 12685107381) (lf 9150296715071022415900) (lf 12685107381) (lf 12685107381)) (node (lf 120410617757850) (lf 9372081028500401651824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 9002749775282748817420) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 909809593067159572) (lf 11074084997)) (node (lf 774711505958748292) (lf 1080973872671359048) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912455614601) (lf 7822203200455068467230) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980222125) (lf 10805755926) (lf 16980222125) (lf 16980222125))) (node (node (lf 25840603766799) (lf 734172510832263184) (lf 10066640918) (lf 25840603766799)) (node (lf 1071961176731410574) (lf 5829873768000938803216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 9298113870836938735660) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 16778215457) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 954852741669879836) (lf 1098968476816818212) (lf 1237015)) (node (lf 3825655849) (lf 6420178589958019465240) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 9298239977124063477814) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105597) (lf 738665113598590984) (lf 2105597) (lf 2105597))) (node (node (lf 8043618172539944263826) (lf 927837191689322542) (lf 130855977467986) (lf 8043618172539944263826)) (node (lf 4228309039) (lf 8855220867485170778140) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 639588115115261964) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 78067875872782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92919001325701) (lf 3506533) (lf 1071946878649925652) (lf 92919001325701)) (node (lf 10920724719606218129416) (lf 981897979403911246) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410282221707) (lf 9298059819944828796958) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203907735727) (lf 1071945232335880218) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198828687) (lf 927831143100301328) (lf 891795197510860822) (lf 113811198828687)) (node (lf 16174686383) (lf 8043492064049366286352) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 9297996778346138517550) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 141301337997394) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782210711) (lf 878304192522305566) (lf 8781559996377811468324) (lf 118209782210711)) (node (lf 12416524441) (lf 6862999526919656341528) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 9371927876426256826426) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 8781541966586139164680) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 918833290969448500) (lf 9003083073541012045894) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 8043618171436002656284) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 663585) (lf 1071945231396356108) (lf 663585) (lf 663585)) (node (lf 3457327) (lf 6051225688587089690638) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3277175) (lf 966676) (lf 13624369291)) (node (lf 3288703013) (lf 981902379597906006) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 9297942731852075089960) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 1125990074983677985) (lf 1974511) (lf 1974511))) (node (node (lf 82209907429036952849072136) (lf 774708756306296856) (lf 7748371185964799000602) (lf 82209907429036952849072136)) (node (lf 4094074901) (lf 8043618164838932889616) (lf 4094074901) (lf 4094074901)) (node (lf 1744981) (lf 8855419035764380090414) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501002938) (lf 639585916427550728) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 119309428007049) (lf 819747502097350696) (lf 15972810790) (lf 119309428007049)) (node (lf 137451705696443) (lf 9372026936926361485336) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978123) (lf 9372062994310682837068) (lf 67626206978123) (lf 67626206978123)) (node (lf 3490065) (lf 76968364245004) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031887) (lf 963870386754863158) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105535) (lf 8855392004271011168284) (lf 2105535) (lf 2105535)) (node (lf 1990819) (lf 909815644944941070) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 738668412133474318) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 909805197973864462) (lf 1597579)) (node (lf 29139809902597) (lf 981891933633462330) (lf 29139809902597) (lf 29139809902597)) (node (lf 118211393167559) (lf 8855193846986918133790) (lf 118211393167559) (lf 118211393167559)) (node (lf 136354878521512) (lf 111061479538708) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 112710479126669) (lf 3473789) (lf 8781343815899115896854) (lf 112710479126669)) (node (lf 7449468967) (lf 6198790635077291409424) (lf 7449468967) (lf 7449468967)) (node (lf 1071971074416656582) (lf 9298113868637915480104) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104933028053) (lf 14094180434) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 734173611149213724) (lf 9224263834251578359834) (lf 29139004497941)) (node (lf 7986405399) (lf 6641530511643681980440) (lf 7986405399) (lf 7986405399)) (node (lf 65426781003847) (lf 9297996782744185028662) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711701987074490430) (lf 8781325793804024987656) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102814874558603) (lf 927836092177694764) (lf 137447141720102) (lf 102814874558603)) (node (lf 12685058221) (lf 6862945485923151052828) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1157502079175065608) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 76973733101580) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338245) (lf 3359067) (lf 82471291109396) (lf 40133315338245)) (node (lf 1324087980348211239) (lf 1144024267454660680) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399305) (lf 7822230222052832739358) (lf 14027399305) (lf 14027399305)) (node (lf 138554170245292) (lf 1157559254720086038) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1215997190170869775) (lf 756694357259911184) (lf 1071939182068547606) (lf 1215997190170869775)) (node (lf 3288719401) (lf 7822122127965194256400) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 6863008546213539004462) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 909835987185123398) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47832447049751) (lf 1116982328255512604) (lf 111061680865316) (lf 47832447049751)) (node (lf 3825639449) (lf 8043492068447412797464) (lf 3825639449) (lf 3825639449)) (node (lf 118761685926038) (lf 9372080996614564446262) (lf 118761685926038) (lf 118761685926038)) (node (lf 3195139) (lf 909801896485896200) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 963865988708352046) (lf 134156391448686) (lf 1286173)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 141296639574028) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 1098956382188765198) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 311316) (lf 110512261177481)) (node (lf 12416524453) (lf 1144027565989544014) (lf 12416524453) (lf 12416524453)) (node (lf 8634058123378647646346) (lf 8043735266125826129950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773255855) (lf 141297579900954) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927837191354318991) (lf 963877532305375248) (lf 9224281846451064619030) (lf 927837191354318991)) (node (lf 11879653521) (lf 7600815242275805528080) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 9298059828740921819182) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 141303217045614) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386419859607) (lf 954852741804097566) (lf 8781596025174830497828) (lf 963870386419859607)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 8855365006862502707272) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 9003083039456151584776) (lf 3178761) (lf 3178761))) (node (node (lf 103364831715468) (lf 963869287243235380) (lf 9224471024023693590598) (lf 103364831715468)) (node (lf 499761) (lf 9371783744745506291740) (lf 499761) (lf 499761)) (node (lf 1777825) (lf 88520215658510) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 7453178238191565750286) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 108859570569236) (lf 42333143965709)) (node (lf 4094009357) (lf 1135024764781297750) (lf 4094009357) (lf 4094009357)) (node (lf 43435743043599) (lf 8855256902879259574312) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194289) (lf 2105382) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059469) (lf 810737553325326360) (lf 10335076378) (lf 114908697059469)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 9372062977818008420398) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 8781289765007005958152) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 918826693899681832) (lf 909835981346619430) (lf 972878685320454280)) (node (lf 137451705688218) (lf 6346391615862070296604) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626341195803) (lf 9372026966613175435342) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293461) (lf 675616912469835788) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802187406) (lf 1080963977066709046) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105533) (lf 9371909845535072895004) (lf 2105533) (lf 2105533)) (node (lf 23891705892) (lf 1071945231530573838) (lf 23891705892) (lf 23891705892)) (node (lf 3260743) (lf 909805195020779534) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 9224317870850037137422) (lf 1089541)) (node (lf 3557138469) (lf 1135014320964337722) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575865442498) (lf 7822194193255813709854) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925323) (lf 137449758998548) (lf 1925323) (lf 1925323))) (node (node (lf 112711552966797) (lf 3383707) (lf 90170020102166) (lf 112711552966797)) (node (lf 61026049777679) (lf 6715299469142098378768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071970524325265550) (lf 9371909852132142661672) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135043461982863572) (lf 17248927854) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46732801155093) (lf 783715955829489692) (lf 1071941381629263898) (lf 46732801155093)) (node (lf 104465954168982) (lf 7526974227183351070744) (lf 104465954168982) (lf 104465954168982)) (node (lf 52232641372183) (lf 8855364996966898057270) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754603163838) (lf 693629111956094984) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 120407194820755) (lf 1116987276527599660) (lf 134153707094086) (lf 120407194820755)) (node (lf 16980091053) (lf 9297915703657241051164) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 9127075848) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 130851279847436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 10334978068) (lf 40134926082057)) (node (lf 1384489) (lf 981896879892283468) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 7822257243650597011486) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 141297311465494) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87420906365067) (lf 878297594512916496) (lf 108861718052886) (lf 87420906365067)) (node (lf 3288702993) (lf 6198817656675055681552) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 141300532691014) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 87421443301523) (lf 756694358199435294) (lf 11006820388) (lf 87421443301523)) (node (lf 8120639513) (lf 8855193843688383250456) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 8043708259921224646714) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 1125974681820905480) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 1080959579020197934) (lf 137455329034356) (lf 33537051025421)) (node (lf 12819325087) (lf 7600878299267658596380) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 88520081588236) (lf 778333) (lf 778333)) (node (lf 3244331) (lf 675618011981463566) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294115631236) (lf 3408241) (lf 134148203528212) (lf 900812294115631236)) (node (lf 828759099802157192) (lf 981901280086278228) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458688525) (lf 9298140884738121613342) (lf 51132458688525) (lf 51132458688525)) (node (lf 9372026984762365821102) (lf 11007172644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 1071939182606008342) (lf 26939175854093)) (node (lf 168229171806260) (lf 7600833256674315042832) (lf 168229171806260) (lf 168229171806260)) (node (lf 133605361377491) (lf 9150512897748741242926) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140411) (lf 630578715964833800) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 48929945346057) (lf 981874339568369694) (lf 9003083054849314373668) (lf 48929945346057)) (node (lf 516155) (lf 7822320290746845429784) (lf 516155) (lf 516155)) (node (lf 14564368537) (lf 8855401035659521736776) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 5534662810227242549260) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915343) (lf 1116991674574110772) (lf 1126010965705277514) (lf 52228882915343)) (node (lf 1056825) (lf 8043699236229295472668) (lf 1056825) (lf 1056825)) (node (lf 1925351) (lf 1157509776159227918) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 693632415859687438) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217805837) (lf 3506553) (lf 1071972167417741332) (lf 42334217805837)) (node (lf 11879686285) (lf 1080983768276009050) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929465358) (lf 9371783751342576058408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 141300800765990) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316510998665) (lf 900809545872900120) (lf 1071941381091803162) (lf 97316510998665)) (node (lf 103366442524836) (lf 9371864802941729341456) (lf 103366442524836) (lf 103366442524836)) (node (lf 12544308438262711230484) (lf 7822257255745224917044) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14020102025499227422780) (lf 9126969352) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 981877088682983464) (lf 1126008766681628710) (lf 50031738724379)) (node (lf 4094124061) (lf 6862900449926877265948) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 9372081013107238862932) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326231) (lf 7748308127873434304524) (lf 3326231) (lf 3326231))) (node (node (lf 270365) (lf 1144014371850010678) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 9371927859933582409756) (lf 1450145) (lf 1450145)) (node (lf 16712081639) (lf 141296774594574) (lf 16712081639) (lf 16712081639)) (node (lf 3424585) (lf 1125977980355788814) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1409392645) (lf 3375445) (lf 738672804676943892) (lf 1409392645)) (node (lf 99517413531813) (lf 927851485340483656) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061188665352) (lf 6715398556030482104350) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175161517) (lf 88520752676886) (lf 16175161517) (lf 16175161517))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 8781388851895389683734) (lf 7527046286980976582794)) (node (lf 104465417232526) (lf 7600743184681767469072) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 9372080988917983051816) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 966689) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10182836931263069331460) (lf 837759151358033948) (lf 891802890870767652) (lf 10182836931263069331460)) (node (lf 104465954168982) (lf 8043483061248158040088) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215151126) (lf 9298113876334496874550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 7305649318299359805448) (lf 1056893) (lf 1056893))) (node (node (lf 120409073868947) (lf 819750800632234030) (lf 130855440597066) (lf 120409073868947)) (node (lf 4228341815) (lf 8043555121041219354652) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1071945231127920648) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 891789699952721932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170948) (lf 3490145) (lf 11006148628) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 1144026466477916236) (lf 26940786663433) (lf 26940786663433)) (node (lf 181425459019851) (lf 9297996769550045495326) (lf 181425459019851) (lf 181425459019851)) (node (lf 1648379043718479918) (lf 10805788698) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113810124972175) (lf 837759150552727568) (lf 134150485868566) (lf 113810124972175)) (node (lf 7583703057) (lf 6862900443329807499280) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 7600896323561772761134) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 111061479899210) (lf 16711884985) (lf 16711884985))) (node (node (lf 118208171548823) (lf 878297595452440606) (lf 8781541981979301953572) (lf 118208171548823)) (node (lf 16711622839) (lf 7600842268271616311320) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 9371909862027747311674) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 130851011411976) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 1144009973803499566) (lf 909835984299442246) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 9297978754052024352796) (lf 17114325175) (lf 17114325175)) (node (lf 761889) (lf 9396297740) (lf 761889) (lf 761889)) (node (lf 3391789) (lf 7748308128972945932302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403029131) (lf 3506545) (lf 13556596756) (lf 10403029131)) (node (lf 19998818348) (lf 1135023665269669972) (lf 19998818348) (lf 19998818348)) (node (lf 114912724082829) (lf 9372080983420424912926) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657395039200723024) (lf 1098968477689872420) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 44531361882121) (lf 878287699444989976) (lf 738675003834531866) (lf 44531361882121)) (node (lf 1482805) (lf 9297942718657935556624) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 9298113871936450363438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204578660539) (lf 630578722541502472) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 1144003926154002462) (lf 1125990074984349732) (lf 84628054252200188107194376)) (node (lf 8254873627) (lf 8855401009271242670104) (lf 8254873627) (lf 8254873627)) (node (lf 9150562459341049888920) (lf 9371873843126332932172) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3375377) (lf 9002650696090946486284) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798350) (lf 900819991971561526) (lf 1099009158881902702) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 8855364982673246896156) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 9529729038) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 7305649321597894688782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 86321394720907) (lf 3244411) (lf 130849803452436) (lf 86321394720907)) (node (lf 12684992653) (lf 1144046257687216240) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300559) (lf 9298059825442386935848) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 141303619682342) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674638256168252850316) (lf 954852741401444376) (lf 111061009776666) (lf 7674638256168252850316)) (node (lf 134153036538020) (lf 9298122862643030704144) (lf 134153036538020) (lf 134153036538020)) (node (lf 134154915848402) (lf 9298113875234985246772) (lf 134154915848402) (lf 134154915848402)) (node (lf 16980598973) (lf 1098953083653881864) (lf 16980598973) (lf 16980598973))) (node (node (lf 1270064576834273307) (lf 1135014319756378152) (lf 1126010965704917030) (lf 1270064576834273307)) (node (lf 8389107765) (lf 7822131141761518780444) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 9372081014206750490710) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 693631316348059660) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 918836589504331834) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 9372080982320913285148) (lf 1630403) (lf 1630403)) (node (lf 15503794345) (lf 90162369667092) (lf 15503794345) (lf 15503794345)) (node (lf 3195211) (lf 130851414065166) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p40419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f061f787c107ea1ca42ef8727243e39823e0c7250e5234b43938d2f0cfe345410387250e5634a43938d2f0e3601ac13e8ca305720e0c13887bf0f821d0c3a38857111e1be42de86649a2b372430b87250e5634a43938d2f0e3617441fd83ef039e2f042d083850df222243a1885708ca18c468a821f094a31cc6fac2bd0cc937262ef87250e5234b43938d2f07f60fbc67a86990d064c5470a8dc9039e37d45e0930f0362393298cc3671a214c5e0bb86c91ca53b4e1ad8ed2a62b01ac39287291a5a1cac69487271a5e1c6c2e68e61040e09f465182b9070609c43e085030e8e348444786810b321be2730c7250e5234b43938d2f07ea0fbc1808cf50d0639841748e148cb31cac39385d10c5618c430b84648caf19642eb86569beb1c941f783fb039e2f046e48e15036237d4726531387f60fbc0e75311839e2f02987c7250b9a0fec1fa83ef020a0bec0b58e1519ea043c5a84df58e4a27dc4fc83fb07ea0fbc70a81cf178237d400a930f1cc20c041748cf4a61f1c942e683fb07ea48ac0138d2102de04445a84df59cfe1c941fc83e700c637d414f828d19794c361f783e70e720da2930c67924c14c2e75c846d1da14c261ad923ea60f018c0d653058e561c9c3098628a607133440cc0011032213c39b53018bea105a43dc1e303491d3e43d874ea4c31c9c39286e30b021ce23d5c7ab24c2102a97fc30b24594bf62948416a5f704240318014a5f315c426552f78e4a175297ac3b7033207ba979c3a7064a0f725d0c2c9043e095a5cecb9d06f20dd45d04b9d973a0e0c5e652f18e4214ec2d185c8a5df14ec390832b074e1a9495f52eda57a1f8220bc3ff082d4bae25b8432831f0f9c0f7418b831e062c00a52e980be0272973c39125cb07fc0e552b78b924adc27b52e18e3a163c36585c925c21c2a971c5c925024b8695888368fab0e440ff818d03950bc63a187d505e14afe1ee92bf0fc1225644a8897110d4b7e0ff838b07660ff296ecc430b0d4b6e1f892d987c20a7a96bc0ab01522c9a96ac6750bd54b4e3f5840aa5a3087c17b41a98aa613fa0d3c1a90016069a967c44109212cae59580a7167d4b363ef83dca597006c81b4ccb8f7a49842044c4389be138433c858a9843310c05580a91841310e62180a719954ace95983dca593081412b52c786164162962c05f01314b0e38e872116d14b061ad82dca46f1d2c4214771a46e1dc295fc6b5257b1d1443852bb8b921e34445883898c331cc1d78c60a57307fc04b81cca56f20e4410c88b104120fe3a4883f0b914ad68a1851122a51f0e1c1859d04e2116c3e1880d90822032959c7dd2563225c44a52af8882161a956c87d0ee14aae8aa857322994aa630a862ea54f0b241c7821f05014a96100816d0b9a0ff2951c21f071e0be2950c38f05920ff20b4c20102d14a7e30a85ea9c07006c8274e019c02380c1fe529d87660d9294dc01b20bd4a6630c9286a49b49343b85297909e1ee294ac453087505b6100816ca52711bc8c952919002205a947c83511054a3605a92850fd94a2e00d80191ed94a2621f823123de1ffa943c5f50bd54a1643287588e1f1c742d6870e8e6310243f587310ffe10ea39ac7590e6a1e9411852838e3a16c438752818e3a1c3a93fc88b0f1949f6391866324f70f7442d885d0fc549e64458856a4ef205c43fc86510fd49d60078416a4e72154938c897101d4826904843ca4030a34900825ea4df0f743ef87430f7e09c2936c7a70ee7213c3b9419787f60f9c0cb8589020e07b23f8c8350fe149ae1468262a4d3007c3c2d241000248443c247418e821ef239ec7bb0e77000439e873aa4cf10fc9048262a4cb1d043d552638f561034930c7410fe51d5e43e8756a45b48b411a525f8a52054292ec30d2452492a92dc72b0e5218243058419046e102411887f1106a1ea292cc5f10c11495e927840ca4ab17c42f552538a1e494620684cd249f1fac926c87d1029200643288008e731c9c39286150e72482c374524b861a0b72924c4ff1a41490e140862aa463173427e476b90f61daa39cc6150e4e1c9439c85d9246149060d8817e9a2f18ec31b8d16a4670c34287923ea3fb1a0c3408e9185b648f4265481b906a206a695c84f10311ce691992410cea1ce47484d25888218a268cc72b0e521c946968d250c6a346239cce9d24860f9c1fa83190ac21cac3948d2b0e721e9c8fe5247846e08ca922c28f04bd34ae39487270f9e206416c8d2b0995490e1868ea4a48318543938725246148fe26682dd247b206c41a87d0a4770a5c11a5239861a489291bc87d0f9548d6767846d1d6d48ce30a87270e4a19e4918d20b0dc934ae343868b1a5548be119922d8f461cc43e582dca45717342815229846a47bc3e5522785b21f2c39887a3046548961858e36a44717cc24752218e521c9c1fa83ef243f0bdc34c521d85d60b6a90dc2ed05b5486639587270c51485e42787cea42b10f4909c001100248464328732a41f03ac02e80cc99df1a9c677520da40e10fa905c3ef07ce0d92904c7bb240f20d44025205881a47ec3ff520384ca097a900c7b50e621e8c11851ff80ba00528fec233046e182a8fdc87d0fd51ede43287b6a3f317842ef91f78a5213928fac28f23d647ce11a91f18f6a47be43e87a2a3db11b420651eb851e098a8f4c28f0469479e25482bd0cc5) (ReplayFast.packedGroup 6 0x1c9c392872b1b0e0fbc26992a3150229fc0418015020a0fec0e58bfb070a16847658b67104e19f408381f900d61c6c3c6888903861bd40ba86c30b123602041c72b0e4e1c941fd83f907ce017402f9357053e063c6768c5d014e2c0c04180810c61209e39387250e56361c3948d850b9a0fec1fa83ef020e041417d84ff039634046ba8bb50d063852269d2a30e4a1cac7658b6714fe2a041fa83ef269a4d549ab80151cfe0bec39587290e4e1c942e683f507ce209c18b8697051204b46bd84d30a5d39fe39587290e4e1c94680935d0e4e1c943958d870e5236143418e7ea6bb1a64413c72b0e4a17341fa83e70cee0c7c2978826a6b70fd41f78300a5471cac39485d10b9a0fe41fa8029004a095c951843326b317cc30553578e4e1c943958d8707de0f9c02e805f00c2377439c836b0b1637ec6a486c91b014d569a687250e563b2c5b383fb07ea0f9c05281f118ba4d4e094831705114d463098650a69f184c32952eda5da0f729a6ce2307ea0f9c18b923905114d2e2e685d108654d1e2f8860aa68b07e40af80e923fb1df44398762904f35ec09682888e931d244134ecba6863b2c093872b0e4a1c9c6c387291b0a1c6c09b9345027604e4083810518ba2fec6bd82890a761a9419583a91c9e3b1c0ba817323fa3524359930d10f20c543ecc74b0fb13b2e9a39343024e01ac395872514fe2a041fd83ef07ce005402e805f00c23b2c0c78bfb18ba4d2c9a78289028235ec2d7934d0e4e1c943958d87070a16840fb871b07de0f9c0e1878b0f261d343a487951122077437a83a30d860dac6a4534f8e4e1c943958d87070a16840fb871b07524d3c0e1878b0f261d343a487951122077437a85a90d86162c6c0534f8e4a1cac1f783e726991f5e44b87d6a69b05cc1b28d48a6971c9439587271b0e1ca46c283f507de4d2633e868305f634029a3c5cd07f60fd4012816ea68b0fec1f79343020a072a765c3fb07de3b2a9a1c3fb07ea17340b552bba576070a9a0c72b0e4a17441fd83f907de1194223806500ce110c6c080ff039a063c6b78b0317f6317405481751bad4cfe43b933d90821e0299dc2b30cc94ce6739828f1d694cde74b828f1cdd4cd60328014a66705040b65279870a07125a8c68316a139fe73f83f507ce38bc18b9278a6631cac393862a9a531cac3948d28a65f1724072874710794cb699488368ecb1df4439883a8e8f1d1c3b2532b90aa4ca644b8794a64f17c43294d159a2a208a992c15f17b60712991c6af0f96218e43e8862a643132491e82d8a63f017c0c7531d87ea0f9c18c531b8f4e485c16c53198bba182298ac081002908a61028228a6232da43528b62a61f1ca439387251b121a946bf52d18b921adc95e883aa44b489474152a38e561ca4308527986160a22924c74b0ed13b4e39487270b9a1a6434f867709f91efe93c87be9d97017c0e54e4d87ba1f843a288710d6d359e38d8d6590de1ada6b1c31919a30c341444af799a22bdc393872b0c621ca46af821f19fb18a42eb860a99a31c9c39287291ace35a467e8d350d064c14765872507f20f9c1508e7f051e33426afc7270e5639343184d358e561ca439386990bbe18a25edc78d11161dea57bc7290e4a359c3938d6915ee1a0c7698cfc95ef1c9c395863100d61c946b2871b0ba20fe41f38629260a185430b8d3517b6023457b81fb057e12b4332885f0e921d9c07280a5054a124c66880ab1abd34d639287271ad21c6c1f783e703ee16841c286f911221d243c981c302e20dac2c58d3502ee358a910c74710b53b4e393872b0c6209f41fa83ef0cfa0c02730c54915c939361fc83ef050134b639587290c1601443044d298c121cac39385d70c55348e43a87f990ba1fe25dac11702222ed2689c02900291ece3a587b299eb019c00a4c738d6e19f428147c1857e12b407442898e4a1ca469685cd05121f042a084fd1a412f0615f84ad0cc92d461bf86f88f830a2439587270f8218a4315872507f60fbc67a8b511782025c0e74b518e4a1ca4696872b1a521c9c697871b0b9a0fec1fa85a1070a1be4572888907a60cd419b874318e62d4442b816f0cca01442548d1299eb1c943948d2d0e4e34bc2e6867d0d024922572c3850b421adc37c89f990de1346445888885131cac39387c10c5218ac39287291a5a34a4697871b07f60fbc1448c73066a0af467a84d10d6e21bc43887430e8a222442c86650b7a12b437c8ae5070a024498844d193f2081c39287291a5a173429d85411a46348426892210a0527e667a87250e5634a41448c73057a1ca469683350e3617341fd83f513f21adc2e085490cca2d4442c816f0e8a00b43d6824699eb1c9c39287291a5a19fc69749f98e4a1cac69482bd0e5234b419a87270f8218a4315871b0ba20fec1fc887110ea1d143a388590f5e199412384ad005a2b9404881028bff1a042a085990d6e13d4410886e85131cac39387c10c561ca41fa83ef051219dc968869885131c942ff872b0e4e1f0431583f505124a8c67a42898e4a1ca46968d130a8a1cac69484a90e4e34bc38d83f907ce1a0c19886b70c1217c44388e7f1d961d1442c866505120a8465e45ff8e561c9c3e0862b0e4a1ca46968d2f13ee27e41fa83ef07ce39342ff85eb0cf24a8c67a86831da64c62726c6771b9317fc2f54d1590e62232651c74b0f05)) (q (ReplayFast.packedGroup 6 0x29c57b8d3917560a9424380d688eb1c945698d4707de0fec0e68b03089217341fa83e708ea394c2b68e430ae2391462c816b03da38645aa9353188115b61ff84890c2e114223ac0a50e4a1c9c6a683850b42351c33e840501061c6c1fd83e702ea31040f68c5919323b2437a85730ada221c761874d0912203c69c849f08e932662ba8dc50362384262cc3ff020e19dc8fb4b038e4a2f3c569c35918b11126224806516062b4a3cfc1791ca51d2e3a5879e98ef1c945b38c5986b6394a569c44900ca1cac39385d10e8b119431844498e8a1cac3938ad300d22a04224862a97fb49ec3324b6782ee05cc62c4b038e561ca42f9860b0ba211946af821f1da52b4e3a283ef07f607341f383f906ca01a439587270c2e18a422387250dd2110c5b382a517564c741448ad3045a39f414a8ddc95a73b4c2e883f907f603fc39292a716062b4a5d5c72517fa2eaa639ce851c7a31761af826096070f9c1f7874500d2185c39587270c52110c5b38725088e0d9437492a7263a2c0a5b3c72b0e4a17d43284b038512020c15f84ad03f60fbc1fd81cd07f20fd41f382a516062d9c5fe8c5d1c7a06c47004c5d8e4e1c94116828f1932327c63b86c91da12ff6393872519e233a498b8cc897c305dc7294b678e4a36ac6dc8dcd1b6a0a341af8cc88e8b1cac39487270e8a34d431892a719f92c0e04187290e4e1c945fe8bff179e2f845d5832b06f20e7c31c927c8e8b019c06bc5d108c9020e395872507f60fbc04180d7039e2fea09bc6150dd1035e04187250e5617441fd83f907ea0fbc1f380d7024e1d1408192a516062d9c09b8af700de363c0aa8dae826f1744041813708c91d1639387250e56361c3948d850e36356c5b38549066e1d1433e8ae48e8b1c94395802d0e8a31ca417c1f71a911d1609b80d7024e1c9c392872b1b0e0e142d087291b0a1c6c2e683fb07ea0f9c3408541105e05c40f68c5d02ea36042c585870d86131437a888d0e8a208c27a81111a0120be39287290e5636143938d8701ae049c1c285a10b9a0fec1fa8d6e826f035c09387270e4a1cac6c383850b421ca46c285cd07f60fd46548171026e00b44178d751adf34046b3c54103ee0cdc0888d4982be2f6c0e04bb58c2e17aa09bc72b0e4a04dc4178d74826f1c94394872b1b0a0fe41f383ef07ea035c09392a516ce0cdc2a487271b0e1c6c3408bb5026d20be392872b195220bc6c0857f246120be06b81270e4a1cac2e683fb07ce20bc2d285a90b4635bc62e8d7b03e21224298482f8e4e1c943958d871ace3524364882e9acf359c1f783e706cd39fe1fa8db387ce0c6a417cca902e210d439387250e56361c1c285a10e52361438d83f507de15ec417874d110e4d2437a4d678ac2035c09387270e4a1cac2e683fb07ea0f9c30e86e30cf20c6c29782891af604b46804d5b81ae049c9a14d0182d62d9a4fcc3850b421bd44fc86b299db223427bc745104613da654c7250e560f9c06b812707f607b462e85cd07ea05ac9a98b6695031cac393863081af035c3a18a810cfa1cac392813718e748ac6ba4a818e561c9406b874311121c9c6c383850b421c6c37c41378e4a1cac44487271b0e0e142d087291b0a1c6c34086f881af1c9439581f70e52361438d85cd0ef621bc06b8b670a920cdc0ad811118e635d206bc5cd07f60fd40b580830e4a1ca439585d107f60fe406b8b030206012c026861081af1c94394872b1b0a359c6bd80d71a0232a45408335026e3272540c7250e56035c6808d671af61f7c0fb87270e4a1cac6c383850e3621bc3948d850a7632a41ee88390b9a0fec1fa83ef02de2a0401383010cfa1ada540c3f50e4a1ca43958d850a7629fc540871b07de33b400a8e7f05f619f43594ced8e4a1ca43958d850a761c9c6c385a103ee020c38d8ced18ba16bc2e484a726822bda676c72b0e4a0fec09e8289073e0e9c6a48ced01864bd209bc3fb07ea17340b7802d0e4a1ca43958d850a7620e43b087271b0e16840fb8a7f15021c6c02880471ab612ac2e492f101ce16bc6c080a518ba04dc0c7819b0029359e392872b0fbe1c9c6c3838503ee1ca46c2871b027e050462e828906560ea41ee87250e56035c68087290b9a0fec1fa816f1ace32a4581804b0c2132a6041872b0e4a0aec15b8c9d254e32a26b3c72b0e4a01340288b030576327206bc7df0f2e1dec39387250e56361c1c281f701061ca46c2871b0ba20fec1fc83311c9e2d9c6b385b90a7615146bd8d5b268604fc0a08c5d05120ea41ee81e1014a03fc5818db30e561c942e683f507960aec06b8c9d03c2014462e813f02d936ce392872b0e5236146b385451ab614ec6bd85b90ef6393c5b383310fbe1e5c3938d87070a07dc041871b1b6604fc0a08c5d05120ea41ee81e10576036464e80511b1d359e392872b0e52361419887271b0e1a0c6b34e7f8e4a1ca43958d85027604e46bd86a50511393e19881f70a92043c0ad477f8efe1ebe42e87ae9acb07e49924827820a1f8602f80148f1b0f740ae87e10efb21cc3be44d387f6017498f414587f60fbc0c181ca81071cac3928a7f15021ca46c292a309a6020c00a81050f1a31740a18145051235ec3528e4f1d061ce49868ed506ba35223c6c7250e56134c9518a8114fe020c00a8ecb16ce209c33e87291b0a0cdc2a4871b0f1a2ed63a18d648f1b) (q (ReplayFast.packedGroup 6 0x17341fa83ef060205bc3b385031a062dac70a81171aed1846027872b0e521842269c04f0e4e1c94394872b07f617441fc84d3160a040421686118be61822269c04f09a610b4269802701a6094402b44d38e9a00a470587270e4a01ac3088d5d07f60fd42e6816f16d6012426986e88c231c9439383fb07ea17340b78b6b0e52362430880828e9b1c9439383fb07ea17340b78b6b00920fbc0e7874d0dd322245ff404f8e4e1c941fd85d10b9a0fe40278101160a1da497593050dd11da639287270ba20fe41fd804f02022c1439587290f811d366d78d9301aa3742308c549095a0afc0fd803301d2108c3b485c18fd21ff2269c0490e4e1c945438a8907f617341fa83ef02de072c5b5805f002a04240d482fb1aee045c681433582121f82027c7270e4a1ca46c484d3101e134c30885c10e4a1c9c0278b050e9a216c42e88750e52362438d8335193e01441288b6b0a921d9c35b474d81061c6c3324335846e1cac39493470dd1013e2698611005a012439387250e5236241fd85d107f203fc027804d00d6327c5b5833503f215243a68ae91aee2c8c655808d17fe0444540815f06fa1e04681884126b61ec4103824696471c9c39582650c612ba6024922a8e9b1c9c39287291b12152403580490b9a02440478cab17fe0e043a68a818222166c6b245c1805a012439387250e52362404183fb0ba217341fc85c10b7a12b42528b051ad203fc027804d0122023c0358c9f16d632ac5ff833507023594444c1110e99184604187270e4a0af415f8c9f009e2c12269c7250e4e134c5b587290e5618440258b050f834964374c5d107f20f9c37444d389a6049c39387250e5236246ae8545005a1cac38d81f9066e05743c0884110ee1adc30882510ecf012439387250e5236242e683f507de0c042818d030d0e35da269c7250e4e4d0c5b5872b0e52184412884d30e4e1c9402485cd07ea0fbc1808d030ece385408b874c89a71c94393934316d60f9c1fd81f118be134c70e47678e4e1c941f383fb03e2317c1778dfd09a71c9c39285cd09a51d362818d768dd3125415387270e4a35c40418cf10c721c9c3928d710e5633c432b80ab1be1112642f840f90821d9a06bc2bf095a0392024c67d0e4e1c943948d890e360fec2e683f507de0f9c06b802d081e10b43a681cf17fe07dc0248b6b066e152435b887710821e040ae81270a620c7c22440498e4e1c941f783fb0e9a073c5ff81f701ae103c024802d0e522a1c54485d10b9a0fd40b58d2d009a175c2ec8b050d2e13f408380150f8201bc6b486e908c91f0604184ad057e1c6c07487671082217c5e0474d81ae103c024802d0e4e1c943948d89150e2a24041871b07f617341fc83f507ce01ac3a68b6b02d634b402680510bb22c1464f869703f60afc256833509fa03a40838767002a210402e87b110be0a7c1228663051e33c23a6c06b01ae00b433e87270e4a1ca46c480830e3607e419b85490d6e21c443987630e9a1f04582474d8e4e1c943948d890a920cdc06b802d03f219f438d86b710ee21043c0815d024e103c21683fb0b9a0f9c07581f118be134e09585311afd103e06b87270e521cac1fa83ef0c22182412885d9243d012606b867d0e4e1c943948d8901061cac38d80491aba18442a2804700862dac5828337081d012639387250cfa1ca46c480830e3601240228b6b160a0cdc2a4840f8d6e21c443988591781035e33e87270e4a1ca46c4871b07f617442e683f507de05bc5b58889081e049c5818ed30866035c269802905ed134e392872716d62a1c54483fb0b9a0fbc41381cb17fe04446bb84fd020e14a400a84d30295103e44487270e4a1ca46c4867d07f60fd42e6816f16d60cdc38d85490d6e21c4439885915d22a043a6840f1ae2020c24f8ed30e4e1c9438d83f507de0bdc10f8cab057219923a6c7250e4e0fec1fa85cd02de1d345b54ae9a69622223a6c7270e4a1d32444c7270e520fd439586110c12176434c8ba11a51203e19a8337193e01445b547df84ae2a023a6ce7f0893112469746e98e4e1c941fd83ef07ce0194223806706ca07bc0e68d4d0dd231dc5ff47438b4249e43c986f88cb314a40a540d781ae1962224c7270e4a4c3c3a68d7e81af035c224867d07fe1ca439387250e3617341fd83f907ea0fbc1408205039e1f7c00a810502122d540b58ae916462da45b585a1070a1be4444874310de2d9c144832b0a5e2d8c407853b0d652d9e1fa83ff0892035c1f783f9050208143ef8015020a36ca5aac0d708920ffc1f783f9050208143ef8015020a4d32574c3ef07f20a041ff844901ae08143ef8015020a04241fd81cf0cfa1ca439387250e36173473f8289025a14bc6bf8d7d15d22fba581c1f9066e15240ad933f0d6d2bde2d083850df207043c9c89110821e4a574c3371cc12a06395872926b1203e394872526211f7e1108ed28e9b04b471b46e789a21f7a06bd20b01ad11d623a8bf7179e05e45c5447596ce31040ba8d46888b0ffc2f985ea81af11241ff87290e4e1c9406b86e70b1616245698677143211d434c869709aa0054110844515011b9e39387250cea1854372456d808a040a23ac3ef07f20a046af8445888a4cc206bc0d70e4e1c9433a86e681af0fbc1fd81cd0e4a17441fc83e716062b4c6a3847501fe063c5748c4102ea36d46eb806f0152) (ReplayFast.packedGroup 6 0xc642eb872b0e4e2d9c1868d25031d198e1f383f506321c946558b670cc639f43828d011a7132ae39587290e4a32fc6648cc5198632bc35186351d9d198e1f383f506321cac38d8b67051e0a1418682891a1a3414383849f0cc649cc23b4c299d0a31cc6144c9990fa4b4a614d25d1da9111e0f18c290191012602484471bd217c475e8e77051e0fe41f382a101063b042f98c778ba217341fa83e7091e2f84298831f16d131ce768828f1d09312e38286409853041404185dd0bb60fbc00a81a30112073a5b4c7290e4a2da23c1cc291d69111e02485f1088e020c39487250ba217341fc83f507ce0a843c185f3091e2f84298831f189631cc5b4cb6918ee1a8c3508cb698ef1c943948b6905121a946724c7387ea0f9c0418be1063e48d49128cb298970fd41f3808307f20a845f0831f0b9a14c45b393390e4a0fbc1f3836718523404382835b1a7130a673e8e2d061a0d6c28d8d0897c3078c068484b90fa212a5d5c467087d2d9e767828f1d051e0e39487250ba23b447428ed5051e17cc2478eb92616335c66d86a30d42195e9318234888f0fe41f38dfb189a37c46fb82a50e0a32a4221c72519c2336a0d0c0830bb617642e6810909ca06b40f18530831f1c9c1448d0b0d8a343a062c1e3063d0126062858b07de0f9c1b585f1031e3b0c75e83f907ce0a8476087050091063e2f883ef07ce0dac2eb872b0e4e0fe4314862b08a64ae4132825f0f7620d440282a119f9031614183ef07ce0dac2eb872b0e4e17c406286290c56114c95c826519fa201441a87bb04c233bc1478c72818b3af41478e76810717642eb872b0e4e1c9404186e3088e020c0d0873918ee39da041c08300ce174402f85d70e561c9c232862880931c940248ce90d923322041c5d70e561c9c041862a810b18d456e80a91851020e06280a50bae1cac393808308863132041cc9907de0f9c1b583fb018a02940c783f90f060a94393808300c207340428bab16ce2f846258cd919aa195c65f4b678e4e3b446778b6697c32eac3958be10c6a339a042c7830f3e0312041c3ef07ce0dac1fc80c5014a1e0c1528c771d7a01a404280829933175c39587270b16111e22386288f07031405285d70e561c9c62f84430f0531de2eb872b0e4e18ac06280a5086a317c2eb872b0e4e09943148453193231dc21d4c99818a029421a8c5f08e211bc2f98eb498ef201441a87bb04be1e7e14a828d1cf9195e363879e818b195c64c8cab00c6019473b87391956019402e83ef00c6195c64c8e4307f60734062872507ce0dac2c58ec308ea17c463b8ebc9957195c64c85d70e561c9c6f48443888618a264cc5d1086a17c49114c4d8ba2317c24946578bae1cac3938c4d195618ac032806304ca195c64c87391ced32660328ebd00c6390c1f783fb00ba073439283e706d6162c761808301863262041ce431d860d7c2c58c7701052d9e66086c5198d020e3928083175618e469c46578e561c9432b8e771d820a0c39c8b671d8532ae62687831be237a40338dd707f6063c1f78061039a17642eb872b0e4e1c941f38629088e1b8c6fd836b08ea1c146fb4c4d8bae1cac393862b1956017402f8c4d0e723772626ccab00ba017c6eb85f1086a0fbc1f3836b0b1637ec626835f0aee34da655c5f104ca17642eb872b0e4e1c943148453195633c437286e3069e1584681d20904c133c61fc85f107ce0a8403183ef07ce0dac1fd81cd0e561c9c2eb862908a617c41328cfd100a20d43dd8cf099fb10d42c5843d087633f45f0cbe11a0318ec31c808297c31cac5d5863519862e9c3658be099fb39242bb8ed099e32b4c1304cef9c920d7c7684cab9be232ac21d8ce188da17cc6f24cab900a20d43dd825f19530a3c6ee4c9988ea31de3828ec0989b1c941fc83e71be2375c6fd8577054e37dc38280830c7233a2625c72b0e4a31346258637184906862ec85d70e4e1c9437281a10dc5317e2e887830bea124262cc1d30eb302d400092110eb11e0e395872507f20f9c14f86568b83057c21085c10f05310601982b700da4d125fbc7231be92fbe16580fe979f18fc21d920710a12da665c8cef19c12d9e186835b046a2d8e8f8825c96ab130416981008f2b12bc967478b804a07221e7c1df0f2a225c3af878b01ca0f3c0e14b23896e1752582c7230cc52ba6100813f03e12a2625f80fe91131a5438041cf83fe073a37bc3850ded203e2df85b70256112c0ee87c1a6521de23c0c3c50e311da60a0833d009d1d9e2a684b10ba91d96309865a8e9b180430180568e8b128c22d46e983ea126c05686e78b924cb40f0461186fe1c7c15692f30dce0c02225c53d0256056a0e2c1f7070201b40e243018e3e166434586f8839717243b2815a828b0184225404f8aa205aa024c7450602013c02e80a50e4e1c945438a8901060fec1f78049005a03ac00a8b050dd207ec15f84ad01ce2ffc3af81cb031605140c6889702e2353462f8d830f2a0e8c2d481de809301241fa83ef0e4a1c9c2e685031aee1ca46c4874d0d0e18423a6c7250e4e0fec1fa85cd02de2dac02485031aee0c045438a8907de368470a811102aa2ffc717882703950c06012802906011d16393872526262ffc374c0490e4e1c942e683f507de140c6bb8e0b0236184617d8d0289a70a043a2404f89a6013c308842d06030124393872507f6)))) (q (q (ReplayFast.packedGroup 6 0x211e96b8b2a908b019c43848438e422c0a225c1f908951d162cb87448def1c7c37b48418e422d4241ac723267520ce1a092a08fd30cec18b46b78e421ada35ac7210d69070e0fb81c2838307dc0e041bd83ee06f20dfc1f7037d1c2e38e870a8e1b1c7438647098e3a1c22070c1fb01c1038e0fd80e28d671c8435946f38e3e1bca074c1fb01d103960fd80e48cc31c8c330465f8e46197a332c7230cc9057e0fc815e82b307e40ac415b83f2056a0aec1f902b91bd638f86f48df31c7c37c46f18e3e1bc23e4c7e90f9120b642088328ff7210441647db90821fea3cec8410f391cfe3ed873e8fa71f6c3e947778fb61dda3aac7db0ea91e2641a87888eeb20d43ba476f906a1dba41dc85d1075204e42e88129017217440547c790ba1f1a415c8731055208e43988228fef21cc3fb4831911620c2404c88b10111e1e42787868edb213c3b6475390ca1d4a3a8c87d0ea117be42485ee907b211c2f7483b908a17ba2e4c8430b9120e641e85c8906f20ec2e447e5907217223f1c8370b910f763f283dc8e5b1f8c1ee40018e5a000239fc73f00011cbe397800083bb07d40ee41df83ea077a0edc1f503b5039e0fd80e683c307d40f044a989522fda3c5c1ff0f152226393888897df080c5f74a8984062a22027c201009d0516200814486030dfc18040d783f6035a5e0c723178133862a992ea99b707f497a4ba186822e82081c203020503f610180fc8203080c08040ff840603fa0e4c1ff039107360ff81cc889b100422641f183fa07c20f6c1fd03d9138620184e089bf100c26f4cd78e46479a20ac3ff082910461ff841088270ffc20944e38806138a272c40309c91146200845082df08040b7416b840205aa227c401089d1c6639287188d831ca43604227840a089a66ac10723f1088e1028222844b0814112422b840a08aa0f5c1fd03d507be0fe81ee8e2f1c9438b47158e4a1c52389c7250e251c06393870096ab080c5aa476984021da2669c39525711eb643987ac99a30b743e782608fcf0f742e492370fcd1f763ee83dc99930f743f487e6998f0b74662c2630f9f4a5c3e74cc383c6032a660c5f5091a105a65fc05d01d6027265bc10503c64c1a657c0eb01912f860318be0995710fc94884cc8553143c2b8925085470a8c1f182a8912f19dc2f547c5912e1f1242dc4ad0b9220f442e885b178131de3828ea4989b041c18d4b698cf217aa402c6d1251e2012569c67f08da37a239bc7370001220606a80b290cf47ec3e547ed8092496a3d1c57509951d763ed875c8eb720d43ad42a78a361032041c575099901262f98049054e17642eb87270e4a0fbc1f386e50dc616041b24049809217c43cf85d1014a12541fc83e7053e0a9c04185db0bae1c9c39283f507de0d9c3d188710cfe336c66c8cbf0d8e219c76a47a387de0f9c1b380490be21e7c2e880a5092a0fe414f872b0e521c945698cbf1986331466487a30c6a1a8c44047a380921e7c3f682350f4621f43da8b691d7211cc7684b6996d233bc1af84731c812da63cf82628e671ccc00048818be23b3a433c31910cd21c62bf845090cf32cc394872519b61a8c66b471b909e219a1b5c84f11010a9e2f98049014a1ca4392871b0ba217341fc83f507ce14ac18c85f1092a0a9c3cf8b691d6e3a0c7638ecf08e6334c6598cdb19ae141c286830506120dac35a86c310e21c2c439889a8fdb39cc2398e7c8cff31343f68eb486d71c9c024828d19b21ca466b872519b61c6c1f783e71daa1b1c3628cbf24d633541b581930f6a2e8c43e87a3247619fc1958ae498e7103462fd1fb0f69313623884731d611fb62378ebc8887110c3f64c298ae22d9e909843e909b15cc92947838aee10fa39cc35d25fd198e382844390ca213432043fb846a0a2639d87a8834309b413041978002098c3db8732831f14443f540498092063c2f985d70e4a176439386e50dc615842f881a101060fe41f382a10e5617441fa83ef06320d942c1848f17c2065c1448d1718ee32cc91a8ec083430d3c1fa83e71cfa3b3c39c92611d8a0c64186923f0a0a144c2238e2c832f48e4711830f2449063e39285d90bae1c9c02486e30ac21b941a783f907ea0f9c14f8ddd1bee1ce493085831bd637a46268c5f063237c4186923f051e110c3508d1881171b4493b84cc8093063c2f88049010617742ed85d707f617442e683f907ea0f9c0d082a10632198c3c1848908a211345f080d1019a15fc0cb852f01151e0e1f383f5063237c46ee8df70e0a3342331c0830bb6175c2e68dfb18e63b542448b6908a22f842bf852e888f04140f18150834301242f8818f07de0f9c1b383f90542068422383f50632198c1ad8caf1955198e1f383f506320fe42f882a107de0d9c0c78049086a020c5b3828f0e0a377465b828906b60c3c3318e23088204140f181ac834337ec63985cd07ea0f9c18c8ed516d214ac2bf81a0888f37c4768808307ea0f9c18c84471d9e173429887828adb146c3f5408b802a1044045856c8f7b1ef436887db1109063e1fc83e70be20a841f7836b009210d404185dd0bb61ca439285cd07ea0c6456985f31852198c2338caf16ce4ce40c78e7d0e0a352c14486a5061e34fc711852b020e005400b87eb881a00043f5887d0e5d32de2eb9218995f175c39587270e4a332466386c51a4a33020c7c3e707ea) (q (ReplayFast.packedGroup 6 0x4ae617d822aa52f04242c081a4982b2dbc60d817718294a3e2678586a4c3178c2f386e3033a1b92906c0eb00a93ad60e180d70f231d1c3c84eab866e152435a8b05244221d2752c35f04c53a76582844901cd3a5e18582d89d1310642044e83a5ca026a661c063198539be6a2817317e9364e1ad8cc69ac714a42724cbf804a32fa654c57309951fb695e88368fc31c1404547df80ce15fc227475b8eb602d23dec46f0e611cae1c2872580de4aea269c1cf03450fe60fb838100ee4aea0cfc2b1033d0f9e1868656833f077c07387470f3501260cf828307f20f9c26982a10092119c74487ed1cdd0126024872b0e4a4d42394c7d324391c9e33a86988cff08dc74145d18c2617aa2e6cd930875134e0cf80490e561c941fc83e705420a7c309848d0ca110ce24492a087df1ef4131419f833e185c2e6843307fe012439587270bd618a423083ee87eb0a5c118419f88660fe41fa8d630fbe1c9439385cd0e52185437286e30fc2161c0ce8d6309a6017c33f843307fe4a3c39585d1004a067c314862b012203242498ca9134e39f64df8635136d1f86394861524c239ba0cfc19f0fc11ca63948eaa9ac71ca421983ff0b9a081402485eb0c2a3aaa394d28f0e523a5a65dc045020532e626887e4996b2f0422480d68e531ca47524c77a41a1eea394c7050e5117362e6928f266d173675285cd0e5339bc1fa83e71ac5173633f872b0e521c9c2e683f507ce31dc33a8679063239bc75284fb1d3a0c3465a8cb90d0232ea63bceab18ee19fa6f8c4410b0932d668e863719692196362887c8cff4a3c74b4433a52e19fc219479f851208ca33fc865251e4a5c75a8e7d0cfe37c4394872b009218242e8848f241e4d2a33fc67f0f3d4ace236873090cb4a5c4328432a54b006439f479f8f3e1fb2654c295195110ce394872b0092182c30485d10b9a10cc12884d290cb1ca439580490c16182494b85d1251e123c9a582511cde0a3c4328e8898bf317c12f48658e521cac024860b07f20fd43f68257241e2192921c0190e752276910889c87df1cac39383f907de08142f19242a547185459544d38e561c9c2e883f907de134a950c61700c2118422648139026227294bc61700921cac39487270ba217341fc83ef0c1218ac314860b086611841288280a5230d6c668528f80921cac392934ea4f7193c38c527983f620e441b87470efa039c1e9815ea4ef0f040f7525b80a20d1c0b75259820e1382927c6790b02042427152398832183291bc3bb246b0cf418c52318d621ab2915c46d087548961478754a447089c114826505be37ea3aac35924b901f603e8755100d487e26892cca433096416d5211869e482e39e8260a41306c403e92058ea61cca8fcc0ab01cd47de146922ca3cf0edc1b24ed58c324952769c67908063b3a768c58102123712767c2050bd53b2e18782dc9ab709946ad4ec9870e0d9219ac40306693b1e20192fa82fb1cdc3c3817c9d8b16043764ec3871e0b041fe4ec18bea104a75ec30d05b13ae639e825e9d6f0bb469b4eb186863a162ab816a9d070b7c1144e7fa57a1ada73bc1d1026939ce289831302693986959870c9ca71954724c2d30199093e12782f30451391625d8bee9c5b144c7164e438f761f446734e41805247fa71ec251085a183271bc3190291364e6c988069c5f14146a34e2d861e351a711c5f3082537ae29492fd082a12c46f584149c3b485c39b40a39e3a006c81f409f8146000c04f4e198cf2138429185d49c2b1b94708c3bf0e31382e01280589c030cfc3604dfd890210942094dfb84c20c863e782da863b0c841f0831c9bef0d649254df5884a37ae21485d49bd315842828dc49bcb183430483490d81377612a86c08ff3108c3fc88389baf00442f54dd18046413a6e6d165051a3ff26e2c67909c903b607680989b73006c39b4db5887e36ce94884ca9b5f06940ff85d49b5713c4264475b8eb61eea6d0c8190991364e3a0825e9b1f0cdc3f34d89852a097a6c2c3130469360e3ce83dc9b03158465b4a818e362a026bfd2bd113535f618682349af70a3411a4311a3e6097a183c311060e1f9a6bbc813107135d63068609069235c62a786c09adf0d3c65b4d69869e068a6b3c01d1e55359618c833d0295357e2b0843c9abb0a3412f4d5b846e089a6a6c46f240a10ea6a5c40b1a93493c2644d4782aa006c69fc1331a731dcc39b4d378e761f4416c4d358e7e201c21d4d2f80361cfa696c1e30191345e1b08d169a5319d430c86ed0dd61c4437e83fc9a4b0b6408b84c89a3312ec0804d1786c60ff2687c399039d343643784d10de9342600d873a9a0b143c28990989a0310fc2828467082d33f62b98413082a119c282843f25222b92678c4f105da4c82677c28304bd01ee06a80190e661d4c03d4ce986b23342673c35919cb0b6c1308c9985be09941154c438c320ffc2fa8b2a8dd30eb43744af787fe081457b4c4180c6041400a4b5199321cba595c20525a9045608e811505b21dc40994b0387fe209a57bc029104d1aa638186a895cb15cc2664ad388de1032540c6af099a1c0c2b086ec879f07dc1e745c18a8e17024fcc3a525c1222e2558c40810b18ec042487d8e3e27e23a1c1f70e8521ce38f8ae490e3100c62148658c662b4a42ec5431501213e2cd8d668f031c943c0484983ee2bda2ffc71f0bfd) (ReplayFast.packedGroup 6 0x16c0dc87230e2e11d41d28bf115620afc5e08a0f10c2215c2688b9506f20dcc5788bf497e31c8c9f093f90cfa080c0fe81f302e60ddc56382bf1782218442b8cc909a20cbc61886911cde315c37c4b958cfa07cc0ff86f319922fd41978af18d222eca507c35d27c1016e0db9415279e016a0dcc1fd03fe2fc40b98c5280b707f40ff93e107ca1c5c23a93f90406080433386030c02016c0dc8d43006200dc57841b983fa07fc5ca8173181906dea0a93cf27c207f40ff940d08ea06dc6d18d40836f07f461c81ff27c250549e7940d08ea16d438e8a0f04062b9c1008b53178e07cc15f84ad1782217c430840f036e31d43038d310066151c07481b9107d06de018833301d206dc6644da384062b9c1008b530cce180c3008c751b3f016c0188d439b4a368c3828d9e97e74f845f98d428f5f0aec01883330e5a1ebc1234e6fa7c207f40ff8e6ea8331c5c23a5415a82a3a6aa0bc57326052136236884ca82b0fcc2e786c107da0bec9f081fd03fe5054a0b817702f22dcc3428b86a82f07f40ff8bf30d0a30c40b98bb297e707f40ff8bf2a82b4f84a0a8d430d0a33eaa0ac1fd03fe2f2c3428c2d02ea2eba93dc061089d04de93d8136a4ab185492a54138506033a92ac66724aa4c9c3698628a8231c5c993c6130cce4c9aa07c6670ca54f1624593c4a81b0f9438b540b857e2c12a04d2210cc9501e3c981c2a80b184c92a4d8f8a92363aa01c7050d5d500630b93ff80c2118422753e183fa07fc0d38e3ea59f080c100825100a51e463c880e8a57f09441134d499a921032686c50f07cd315623882950b9930f619b8549257d227665192491879076644e870c83af16d496741d59a1a1ada0dac1d5095a0afc3f383dd036a06e4207933d01ae074c0ad41d5857e07640eb81d507ba103c99e8c54941f283450781fd187207fc1d883a908ea342c2e783e527c238029fec67d0d6d30f60af81b101d120de41b882b0a3d2f2e0fe81ff187a05d45e54bcd83fa07fc5e653fb83fa07fc1008b1302ea2ca262ac0d70362056a5f9cbf302e6315262bc1730b42315a9fcc1fd03fe08045978173163d4fde3a3872c8faf1f743eb8314a7eb04a41948d8303c14fce0fe81ff0d961b1c73753f183fa07fc3628bcd979a30fa402c35d0aee1e0c3828804a7df09e41b753eda26a4fae278903e96f307dc0fd81f5154e01345bc53e983ee07ec03c53e786864f962ab816ea7c70a5431f4e6385d6398a9f0c71726621c629efc14703d9382e07f8e0b02014f7604b81cea7b74c049b08ec0a7b310542588416a7af0e3c17b53d5872e0b0414053d38c2a1bb23adc75b04c54f4622784af08a14f3e30a86750df61baa9e6c7370eda485c092817705b521ee002800310f521162008109108a15fc9e5c5df09c94f2634b83450d394f1e25786791b8a4d2c27153c58c3611429e1c02523fd4f06002809aa77f0a8406453bd840607fc014809a973707fc1008b3b02222e6a9ddc3f303fa0f941008e36a773144c91f53b78a220c2c91f53b588324ece11b860ea763080c0fe80caa75f080c0fe848901954eb617482da8cb307f410081070cb14eae2da83b103bd4ea61c286f4a74f070c3c880e49b17080c10082370062016c6c553a588ce032a3a8c7510e5d4dd625a9374a74700a413e822aa743018c0f1810509a54e7e21684129c5739d41898e2aa73b11bc3f5539b867208a29ccc05900a6153425f836ea72f0afc2568b04a72b0ffc20086450966123a9c9c3c10c8e1c629c8c3370a9205748fed1fd01cd4e3e20183ff080212442e5852aa71b16cc2d88955078a29d29c5c40307fe15342955389814e0eb40f0538787fe10042588490a70b129c2cb8836a7070cdc359427b876e07ba13cc5530a96105213ac27b04ea0db2139c27304f20db2444c39311114e06032848908994dfe2738124a6fb186c245844ca6f7144426453798a9a14ba9bbc3c503dd4dd616280c101fd4dce36f8716a6e30f0c93d4db58ae236d29b7c5f50ca90936013824d044d4db6013824d04514dae2a58530a6d3089c1c78228a6cf15c42665365895e124a01fc155007d32ae2b88caaa6c715f46e253618a9a20ca9afc38b03264b929aec3bd028e07c29adc2c907120db29acc5770da14d5e2889250a6ab0d9c0d153538c564d3e1c98700a69b04d420687770fe54d2e2a5836ea693054c181814ca68715f42275341876e06740f6479f86161e7a99dc05d01d6009465f809b26730e54972533780ca187422753318c3217c496a42438f6633241848242a65b043c29e815aa64b04f40b5531f877e1c5a98ec55d069605ba98bc2d302054c4e2a6855b02994c462ae816aa61f00940e7530d97b6056a985c5dd0c154c162f886670c121a4431552fb8cce17c496f92f58786194296fc5f10cce1952761c0a101360b2c0804e198cce18b2024c0491d8537d60248df49bd701246f54d29809234a26d7c0491b5d345e0248e189647012468b483380922c8a3b3c0490ecd1756024883287fb012496f436f809217521b6c04907f90bfe1b683df06dd0bf617f83e905f94bce012816324194bc62b0846708a14b8640d84ca9cdf39bc62b4bcd82ea2f3212ecd5b04b94b5e70e82dc913b227458252d389121142967c3b10e194b366dc877302612dd65c0812916392c465ba812b16214aee181850519e1))) (q (ReplayFast.packedGroup 6 0xb6a992d3d106dd4c5e2e5850299f30f0432d4b4799f230b40958b46a6230d647d953058cd6194297dc09b072a0272978c50309c14b7e1e081f0a5a30b1408052cf85d60ba47d7525b87861c52926c74b10f148360d1858a9d2f1c5c328427f84fe09dc1b64e6f8ae60d647484e4d8ae610f271ed24d0265380624393db089937f61af91ea9bd710a429384149b970bac74b4daf80c211f422f844c9b5b14942704da5881a4bc42664da38afa2f249e384509b3f10b420a4d8f8ae648526b1c3591c3a48726a2c58900b5350e1ae85751d2135062be94009a770b1c14f4d338a223682698c1af04ca0282694c8190995090e193824299f707e46c74ca583f24fd242dc72310b506ce0fc81b286ab07ec1aa47af83f61eba61ec1f9187931d6309930487f3167c1fc4c578be637aa629c05f1b5d17060fc85c093f3169c4fc4569873e15a2624c027259d30ee0fd93849873016c694488b8a8e222a3a1c3850e852aae2f88aaa90430afc41044f7856613da618c33b273530560128826981b0cbc9964bfd804a4832424c71f109106e62a481b897eb16849d44bf38b564e325f8c54927052f960838d6297af184c96f4bcd867a4c925e5c61325f52f2630e9342978f17cc71e4bc58bea37f237bc5a10ded1fa61dd87e897870ef49ef4bb3872a4f725cfc065275d2e762f9939e972b0f1438b4b8f878a07c25c4c54f1c012e1e260931696f70d2c9884b7387724dca5a9c55b24b52bc62b0850509c92b9e1a3816a956312d407f4aab8cce182a507c473052e195a44ec3e307e20c5a410c4ad01ca1124a05478d8a36102a396c2c1053d15be014827d044d15a61b983250e5913de31c8b0488eb0b0c22cc3bb053d06ee1f883eb05ed06e619b86b4836f1df40ae41b5806612ac44e85c88367152419b878c81bf168437c405ba7c2080c0fe81f303fe0804a0a867d279e016c06f8bf30e4206dc0dc8c3916a62b9ca06854908ea16d40da838106fa06ec0d98385194a33ec6a286950c4e34ec69984f7270906d606f81fd037230e40ff93e1282a4f3ca0684750762016c5f9820116a60cdc2a4820315ce1c8433e81f3036a329415b8e4c836b037c0dc81f327c207f461c820315ce06dc1008b5300b62fcc390833703fe50549e7940d08ea0ec42a481b51a8216d433e86230c4a39bc69985a10df2129c65c41b9836e016c06f8bf3282a19f49f093f90a920cdc0dc88731cdd06e69f080df03e6016c5f981b706ee4fe419b820303fa05cc56381ff282a4f3ca068475074a11640dc86210c46312404f806f06be372a22cc72106ab0afc2568bfc836f016c06f8bf30e4250549e7867d27c2080c0fe81f303fe08045e38ab1163e2e0c2a48337281a11d42da81b706ea0de41b98b9f17ea2ecc313869517ae2f9473f9384836f0d540fe81ff01be2e0c9f09415279e503423a85b5178e0e8c02d8bf304022c7c19b854904062ac4390867d03e6116415b82bf036e2e7c0dc8e6f0c4a1bcc5eb84d1094e16743f244598e4207cc726435583fa07fc9f09415279e037ca068475178e2e0c1d1805b17e6080458f83370a921c8433e81f306aa4fcc72681b783fe080c5588bc727c20adc15f8b9f0c4606e206fd415279e4f840fe81ff07ca037c0db86cb283106de9f080df02ee07f410081ff02f22c1c02d8b87066e15243908203154e50549e7867d03e60f940db8b7b094e164435b887510ee488441f8bc10b4e2e1423a86670e2906de0fe820103fe2c1c5c383370a9219f435b81ff040607f4553886f10ea13449108569171218845e08b8481bf016ca0a867d27c2080c0ff93fb1796152419b80df155606dc22c8bc30d6e21bc43a84d124422f045e48621179a15a62c986f088b307f40ff8b770b52080c55593fb066e152439081f3094e164496841b783fa07fc06f8b770b52080c55593e127f6016c5e583370a921c84a0a867d03e615a40db8bc3094e4b420dbd3e10ad207f40ff80df16ee16a41018aab27f6016c5e585490e42505433e81f3036e21bc43b84d1107e12b45e486210c4a2f345ce86f8836f4f849fd805b17960cdc2a493fd2829037e9f093fb00b62f2c19b85490e42080c0fe81f302ea165455f80df179a06dc2bb856f08b230d4310885b18751166253806f0fca202422c41b783fa080c55f9415279e19f49f081ff0d6e21d49108bc118761884311809f186a30540388dca81bf4f849fd805b17960cdc2a494150cfa21ca02dd415279e4f840fe81ff00b606dc9fd882102ea503423a80df27e2283c61b81111c2d283e0fe8693185a043c70b40df83fa07fc9f093cf036e20840ba940d08ea169c38e8203157e16549fd867d03e61a3c3488c37185a150c088832f01bd20869f081b727f64f3c33e820303fa07cc0ff8aab16ee50342d484750e3a283c3478691178a2ebc2c78543065e045c06fce170aee15d470784f50c2e4ffc41488211b5a328c3f280df02bd283e0fe81ff16ee0ec42d4820315564fec1008bcd27e2164c3788887111e4ac4910870d0c662f045e486030c02367c5c741b7a79e19f49f0820303fa07fc100817702f22a9c583940d08ea1b2c2d383a5036e2e241bc86f3110e223c95892210e1a18cc5e08b850c0618046cf8b6c836f07f410081ff160e1a3c3488b7f16e6045c70b405ba82a4f3c9f0820303fa07fc1f281b727f2) (q (ReplayFast.packedGroup 6 0x15740a6814b2abb0ef418c555ba7a24bdaaacc2ff06ce0edc0d25557870e0bdaaaace1d05b5554e2ee8341068a183a6f2c9c51392101c4e748818bba3792117d285110108961178265046e089233fc79f0cfe5222aa8c5f32969553e04981ceaa9b1f040ef4ca587523292374c5b30dd1216e0fd885a86ab1c8c1aa4b6988022da209dc5f3027500fe00d803ea8af516ca2b4da38c3a368a9cfc025273d1d0e38f874289ef127c27b547980ce51e2a16c067285937ae2f98dea9b5f186c6d74d9f8be6367aaa5c02501d6015a0dac1fb036954e620080652a7155265e58e968c7b1c8c38e863caa8f0a5ca48554586860be2aa1c34f03a206b2aa0c28d292154fe1ad9176a3ff0ffc8ff55038456540c11352ff851a4bfaa9ec38906c954ee37d86e282431db40904d13840a344aa9cd4b50bba0052980c487260154161859504aa6f187496a51d78ae6475aa9ac2270102015aa99c205253d54c61288027045152d624494b4a66b100499a52a98df64aa2a97c30d1af554b63338608a5e710c497947d5800a002c3ea46438c52190c371552b8df618aaa65c675299554a60a9814ea48f3af4923924aa47347ec8f78409247208c2a93c4510dba1942a92c5f70d3153ce33a94f2a8f31874a3c542d8c3a50b2a91c6fb0d3154861898d7aaa3f1ab420c86b10c1d5476147825caa3707dca8d524785be0b54923551b83f204829d4c50f2752492a12ed51b05be0b6c3e587cd23de1edc12e8230aa3708a4115823704ca2d8e5b18230aa3307d40fc81308d9b1c7438f86ccaa2f122c5eb5495a42e0dac16d94950d9d4ee618793b8aa2b09442b755138c2618ba8e0c5752381544637d8628aa1f049c085550d8ae610faa85c73f28f91f56a00846104fa1f549d143ef8e0a0fbaa65c6fb2995542670e924aaa0f38746fb5239846e48e25cdcb9b194154169d1856f2a070b7c11b9226aa030cec18c54ff86ba5392a7ec35929c9532e34e94cb0d3152ee0098011297553ee009801129f3185496a54f784ca18b2a7ac2892475528637d94a1279d53ce37d869ca9e3074c14b8c1ea9df0c3491d5247a48e08a2a76c61d165553ae1418bd6a8e715c4a019473099952ae0aa8132827752ac6cf825102764f7aa62c73b0f521f44a6254e98b0e016aa73c30b051e0fea6d9c5731b663932a72c30b25ad538e1a3816ca9c30a5413154df88f60dbaa6ec73f2606201c68054db861647d2a6cc5052605535e1ad92d6a3eb0d6c8fa54d585be4e8aa69c35b24cd5346377862ea99f15cc5b3473d86b61cf2a66c28f1a8b0d6c0cb436987ca0fb41b48d44a2ff15cc8bf54cb8aaa13f2976d2ed0d65525e1879496a9930c2c1879180a98f41ec083902ea987530c39b54b5882652d420b547583a651d439b54c5846619fc75e54c38ee604d2a60c2951d4952fe3db8265284552f614a819699cf1cdc39d8ce6a977186496a54b9a50252de0f0874b8e962282a58c28f0e761ea43dd94b0a96b2e7c9b09380a937205ca4d881ca9670a3ca58c25f1ab608c2a55c251085a52ac9ef54af8aee10f2a56c4fd0d3552ae5bd860ea95312345ce54a786b643eaa52c4891739528e189823299cf485c3dd8ce6a9431b8ca4fc3b90e31527630e93849c03186c700549b8f6e52663e98ce6a92f424418590f8a92b1bbca4a4b698c3a2da2a4ac2df0d39524e1ac830b23e9524618583faa91f0bb48a0548d8786193c38a473d8e7a49aaa45c2ed29130c2c69b548785da0b62691c6b51a461082a42c1d306b21d6aa41c46306dd5206241836ea8ff160ca005435a86a0b72677c26519dd51f62b9881d100e3404572547b835e0492a3cc583089d50a639d9428a8ef0a5475c54758f0e0602a39c81b10d147ae1ac91eaa8e30c3ca01546f8b0e1bb2a36c4f1099551ae2378b66a8d30edc0f65467804251960118f68a8c744c40839096a8c3114c65f545f823205faa2ed097020a4382a2dc109020a42eaa2cd023020e4182a2bd101020e4222a2ac51115c9514e829810920691f3e1ac94230f9e48723e2c7c5053151461ad8262a89f06e499f815ca89b0424822544ba57a06e2a24c8072455511e7c194458042007c81f542b8e760d64a155443859e2ac2a20cf9d003e41a2448c05315120162416c82d1121328e6518892a87f0ba47b5543d848a50ee3d9886081631d5c058543980464182a1bd0e1004640daa1ac1810f121f42a19c5530aae2ff2996c2ed26594a369468408a86341940119134a85f11cc14a81d30eb550b62c18450a8571eec13054298f763572a13c359221148f691e84cca84b03ac04c542386b20982a10c7f3103a369242ec37710b9507e11b8052a83b427c08290e8a6470c3c991541b85da048a9e6c73f279a207426554198ae634a2573cae700ad50560b48052a81b00740118ef6a7f7002c9fd540b8a2210329ffc28f1d71495e288925726f54fee075920f01964fe61e081eca7eb1444205416982d205ac2ad8056a7e7152c27e53f1a5ca02629f0c52908294e16030938506de11ec2264d198132346405053df800a10b402c53dd83fe080c04c538d87220e3c9c683eb07220e3c0808098a7b7152c28153af870e0be29d4d23d09911f563ea80a0a73f118c07c809ca73710bc02b538d814212ec04c538588be0dba9c1d33901394dce98b8c52a6870e2c972532d86b2) (ReplayFast.packedGroup 6 0x7ec061959b00a60b0c47140c387220ce401382f680ff01fc02083bd11220f4406180c50399030e1e88891105a1b2402083bd03f207ec1c5831f03c623a445288a311c6030c3c5801491d320b4364804103f202f405b878b0af10f4641686c900fe07e40fd88e907d60e2c1cc845907a2238a474c041112220b4364807f077a07e40f988ed039a0db40c2930f0447062c11182c50586014a448c82d0d9201fc020830307e20fa419d88e9261e2242474c1cd11da078c47448ed830e0732474c8e9017a02dc0fc930f0af3062c111c2230af20052474c1f903f62a545478a9100a6082400b80271a72386a471ca931522096454c482d8d9201fc02083bd03e60e54413959b072a4c3a413c3f126da0a02364c04102d304f419e95a880ff01041de807f067a04f418b407f804a01041de81f903f601fc075805d114a014c451833b002a050c18b407f80820ef40f9816901ee01fc1b681c72b5901fe020816901ee567c03f808d004a0ef40fc95ad0306062c3648015053e088a364d2db0af3239c12c88ea844723a412c88ec831723cc47a801482d3009402083bd03f207cc0fd95af00a62a4423a8a9304b2567c54c404183f201040fa81fb151a05a40468b2501ee03ac111802511c623840c58b2904b21164593416983f607d40fc8041151a238c470822303e605a40138c310af22c941ca82cb06da0ff41df8b2916661b24114818d165e1b2c17d93cf1d4d1b2612881688af305a401381f503f2010447188e104461b240c58b290af256d2364c26502d218c601382268af311d462087e882d301040fa81f90af205a42dfc395050115e60fd81f503f2010454682cb02d3309c592413185920a0208ec3d907aa12a4a1d8246808f12ec2324041823a343c0238041023a088c0988169067a07d42ab816b039e04e41f583951846018c1e8c0ff2aee12ec31841698262011c020811d04461da419e81f5039e0f7c1ca893912760634626816883230b2c140416983ea305c60c4131808e012c020811d04ca089c6134047823a1da419e822303f607d456281311576073c1f5839507160e641c88ab9157e2af40b4855702d60644013804709fa2adc768820906b6399a0c8c1f503f60eec45688ab18820a7a0b4c1f503f62af456488ad115605c42df83d115861a2c2bc818d158e1b240b4882d0de906360c8818d002915e60138c2682d316fc2dd86c9098e15e2098c11d03f607d40e7839507162ae412c8abe823b088c19e87691806306c01281fb03ea047445588ad104e062c0b48abf0fd2096455d411d84460cf43b48c031836071c0f981f501d603dc1fe836d077604744a38259127d04760fa805f004a0cf4181811d1826155c0b58139182a307412c893c823b07d46ef8131127a209c08e4131851a39a208ec1f903ea38947028d39023a04c260dc05f004a07d449c893b1832305419a8015031a3a1460bcc1b2b4e305a601c22300be00943b481fb03ea023445588ad158a3054ad28e251d1a144c74f42239806088c0fc81fb03ea072401280eb151a0324615833d02721fa40b44c2b83f607d445588ad002925464a8894f0029309e6dd826d1ca9304e61b8259184d300e111805d0391088ead882230096010499c81c900d601fc07b808f1826300c1ef92e4984724e449d8014983b25144a3801498070cf41fe85c707b207cc0fa836d07320e4460e8259186a300c61f8e391859307619e81f5127224ecad14c138446072407b933903ea4b941ef8391183a0a7c6094c1da5ca56c4111804b0392023c07b806b0b8e0f640fa83df07320a7c6118c01183a30ac71cc2090f85313662684de844707240fd81f50446567455f4223a67200940fa81fb1572096455d8475156e4b941c88abd044638e2ad8c1f903f607d454695b1072a02340e655b183f607d40fc8a8d164a567459482592b622c9aadcc2c5053d38e610483591c7156de1c5836497df02345f755b584b22c9aad9c08f039956c61628458ab5b03acad655af80a60cecacd55ad877a07baad5ce7f11194db619c936cab530ef418d5577898255daad3c4c71d195696201810900293a667468e0509e23a62ad1c01502720c6aad0c39105ed566e1ca836d0592566aacfc1872b3b0e2c94e559b8596014aaccc513099134e669c9518ab2f07e40fb81fb03ea2c1c0208aa6a6670cf49995595875a077aac9c01f0e5d0c861ac8321284556461478230ab1f161c9e7558d86b21eec3e894232b17085c16d53ef803250a23b8c5b307ba1e740ee413185b21dc409852ab9fa2402c2bb9016a1cf439c95585730aea4692955d1ad0aee4672873d109220215c487f50e5a55643b4873857121c94aae95585770aea45128c1d2b5214545fe9f78494a2f3462487b857722f543ce879918321ea15dc8bc50f3a2fe15d42b890f2a2ff45fc87d55898882162aac3d0f703a642baac2c7ff2b07212c6255581a2ca45a4278904eaaff14cc297854d082555f60f680c8aaf70dccabd47d98fb22282abdc32d0fb955e605f81ea8f931f24450557785a603faabac3bb058e0db2ab9c1550036048aab8c52702de0522ab7c62d0c520e5c380556d8bb2175c27184e52ad7152c9925569a54e1832aafd55f0d2d559e2598608aa47179ca915565897212dc98c416582c60594ab1c60f2ac3182416892c8aabf0e4c17b46bd8d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9943fe88591cf60a3412f87b523de54bc766485987ca1ff4052872d07fe021c2fa88590c263b3c33c941090b3021c13e83ff010e20b41f287fd014a1cb410285d308ca4952416c3ed07ca0d9c2c2805a8ffb02143fe85f507fe021c102826507ca20b4005806327761cb46ed8dd30c260c2c2f58cd125220d3c6fc805b0dba4c9a416c0850ffa378410181fd091a032a3fec20303fa0fdc1f282a11bde018c06447bd87da0f943fe40858be620b404282650f7a002c03193bb1bb6374c147830b06211ef613283f707ca18cc150820303fa1ef2418c1fd03fe0fb41f28109252e4d52416c3e507fe021c1f6836500b6162c2c388278cf254ca408c6150be63b3a3dec0c91bb619666e7828f04be1ed48f787bb0406080468493ff2b22364400b941e8c3f3b3c04340858ba618cc052849307fe021c2e78659010a17cc30f8ecf0f7a19e429784168f7b07f40ff83ed07ca0d9c02d85850b16108426b92750345196632c93bb063f0fb41f281050ff902161f286330e320a542e980a509260fdc15083f303fa080418f8085167e309465981291c660c3470f408587e60f9418f820303fa11c40428ebf1c5632f2364c20303fe002c9e045c588da11c46f145bb98ee097a04ac2570c19021e04383f707da0a0413280950006002c006800f00be01742e68de10b7618542c386791cae080c10085c5003a366402a8dc900a51716a148e6a812b3a2c10181fd03fe026c00b8005000e00242e280950c2a184c36485cd1d2a15840d1834f04c21eec903843f08ce11c40658de0812b0254908805a812b3a2c2b080948e6317b474d4095840607f404a8e8728d61ccc6f088011756032a2e6c58b0d91025610181fd07ee0f942f58e6b0bea50a415080c91bc1021e1fb83ed0502021c04a84530b9a366474582030402015420c842d1d0e1ef43988de108ce4ec22e6ce57003a09942298e8b0e7e1cec40387bb0b991ff61b294e88f63095c307478b8ba617cc2f884948e4f00dc55046c980b60fb41f283668b9b10f413085c78ac20d3c02d45c583fa07fc1f683e50b76171433c8367241917160fe81ff0b0e161437081a28b77173c0fe83ed0ba60f9402d8c5306c910861f683e5084115ee2bd8def1bb60a3c23685cc8af711bc62a85cd051a39ea210c10909ba0d9402d43d59036481c68084cc87a30d1c02743cd83e605aa18dc5550d810a9603280d08447155427041f38aa2155c27041d99fde3fc42368fec8337087c34e419980be01842c5419587c20f7c17b4185877a05340f54143829a07b209cc6d7172902e62d686c70e16225437a40818102442c8e091ba810302048e28577221902062b98571221d01fe2008cf4808710dc2c887e5106215ea020c04302d201fc021833d008207dc0fd81f5154e565c488890f01020eec05c95a2816f101c210408183ee01040fa804303f62a9c0258b6d00fe03ac4878b791222565c2e385c507b20f542dd802d16e202dc40881390102050c5be4139921e2444052833d08421ff43d98245048e0a3c103847916fa02ec00a8139063e0f7c1d9819116ee09645b74183880e11e205bc1f503ee0104016804300fe565c5bc85c70b8a1fdc0c180b716f9060e0fb81f5121e24440fd8aa7028702ec00a8139063902de2108081867a101c5c08141009d01fe02180410b8e0f640fb81fb03ea00b405b807f154e2de4025957716da2e140408b7d15624dd41658b7116de050c3d688590cc9050e1ec83d5048a091c146826d1b4d02060fd81f503ee2a9c2e385c501022e2c1df814309ee335c5b88633058a0a920a1c3bf067a217c3ed8421080e2e040a0831e8103171c2e283d90c6a2c14040885e823b171c1ec83cd0b7618d40ec40b7808601140fb804103ea010c0fd8aa7009603dc0268b79005a02dc22c8b71051a0a3c6f680c58cce17c430640c380c2005205bc1f703ea2db42e385c507b20f5412287b101031f6c211407f808601161de813d03e1010e18e804100fe07dc0fc81f5160e4d7458e8043077a23740fd8a8b11be050c00a804516160b2c04080ff15622a2425d8b1908222c540f78b17080e019c0cd8ead086e2c7a022c1f903ee010446e88df03ea2c1c0a1807f26ba2c74021801503f62a2c02284bf016e03fc1f582c5161a09645898199253902de0fb81f90082237446f81f5160e01fc1de8c1503dd01160fc81f70082237446f81f5160e050c03f935d163a010c00a805908ea2c3412c8cdb1625010e0fb81f903f62a2c2e385c507b20f54016802500860114abb8b09162a2c8405b8b0b023a12a413688611b4e1ecc122860d051a17c41518b0c816f55dc59082cb15622c64254840710be1f6c210407f83ee07e402088dd03f62a2c0fa8b0711be03ac05f80b7163201fc0a18147002a2c7400b8027008a2c5420884071b82396c136920527d101fe0fb81f9008207d458383bd063607dc0fc804103f62a2c0fa8b07017a2c3403f8b0b04b22c4c05b83bd11ba237c1f4833f06720cec5878b0904124a741b38195002a009c6ff82ed1cba1bec393407f83ee07e40fd8041151603ac03f83e9104d01fe0fb81f9008207d4ad48b06808301041de807f0286060c0f6407f8d9201041de81f903e601fc19c839106da567c06182cb01e207bc0c2822300fe0e4498740c38082567c1de839103e60ce41b686c903f2) (ReplayFast.packedGroup 6 0x6c4703417b86d21cdc3c3817a82fb1e146de817d07e601cc30f92a91d35187e2e7867d0c3e381c28182ed17350fce03983f307da09b472b92a925711cc603b817e82fb1e146de808502fa395c03992a90e6105f6039836907e6080c1f68201004e3664703815502fa4aa474d82fb05da2cec0388a948f0b080c0ff8085013d171e01880ae82fb07fc1008b170406080459e806d153905ee0e9817b0b8e05f2325c027257d06d62a381b48b9b01949be442180ca4ec212dc1d31bc108be309928682fb074c0be4199845e1cca039c3f307da0f941b3807305f6066412d81ff1d3638fc70382ed152206c45d7425b83321734039820303fe3a6c6de8e3f00c2027c9de82650f9e395a0ccc3ed04b6192c1f2836700b607f40ff819884b701cc1f683f304b60bec1f2836700b61364084836903fa080474d8e0715220bb45a3425b87da0f941b385cf07e613ec17d8e9b1d523a3c703835b09e20bb467b407387da0f941b3807300b615841b48ea91d1e0d6c9dc8ea080e70fb41f2836700b607f40ff842100e606660d18831112206646de84d5010a3aa46f0835b06d2016c39d87330f761f4440082631d960a0c12d8ebe89ab007c70340738b9a01cc71f820303fe36f4030809f277a099432c832080e70fb41f283671c7e2a442e6805b0ac23aa426a80730d9e185ca684073910622143c4874102fe0984039873a89ab099462e87bb1c0e1e249204421801610840088677080613545da46c986b250ba26ac6c91b7a002c21085d7089a0fb41f2836700b6135408486c9001619dc2b0820303fa2a443c294950f72098c14180c90f151e165488561288239443c28e1695230d641ad8e508f8304243e0461f8cfa187a418c1fd03fe019c41881a48f8307f40ff87c086d30da47134a8f85da55523e0c57f00ce06920edc7c103b5251e1b48e3f1bc251d4713493f8cf24a7a49dc51128411d463a880388f571eac11a4911851208c2487c02104da482a476c01b296123a66318acb00662cd246fcc67190e02b4608425b8ac210f421f846704b520c62bf85830c951ef61f683e50afa016c1b287bd106122561ac92d69123018c418482d861a521a413c2e91a6d1ff614687548f7b0fb41f2806706c90da61b4810727751cd639a80b28c9b487400e8e1c8c3f0fcc1f682fa86d30da420285cf07e607f41f282010a560c640a743699d0e3a3c9dd81050c9a0fcc0fe83e504020c640a78e070a0a0fcc1f2831906d2173c27e8ea11c7e39ac30f86591886489474a461f861a0fcc1f68ebd0c3e1f2c3e882f723de206c6218ae51d2a3a2c91d8b9f1bc1196670382e91cad1936703864d1d1e3a6c08281fd0402052495d814a8c9b0fb41f982fb0b9e13fc74781ff0402193472582ed09e22ec45a4810d07da0f941b2805b0ac234a2326ce8f0c9a0bb474d464d87da0fcc17d85cf09fe19342788e9a8c9b07f40ff8bb1185e05d40b98e908c970da40fe81ff07da0f94416836700ce068a30fc1ff040233cc5a2811117590c7e13682e91309096e10181fd04b60c7c30f8077157202b456a461f840607f40ff8aa9015a2a9a18fc1fd03fe01c4054806f16dd096e12d806f1121096e10181ff15ae01dc556408780361d42042c31f010a174c1f285f1010e1cb42488bd6810f096c007808700c6173441387bc8b8b114c681431f84b60214132831f001607f410085c50296187c2828e751cf639c4569829518bd171610181fd0ba6123c1fb83e50542033c18f85c50c96193414682951cf51936001820303fa080412f8b3f15b630943da91fb0812103420c8033025601546ca464b87ee0f9415081ff04023acc14a8e0d17462cfc08694768b8b192c75785c51d65192e23784731d75187e0fe820102920c0c2bdcd5d23e235ea18fc20303fa174c24783f707ca0a840678ddb0cb237ba12dc57b040607f43fe825b01924ec4326864b08ce0a0c44a81ff0842187c18f87bd034606941a7856124cd096e04287fd04ca096c70f88df1c760d64a1187b9242e3b2c74048df9c3e39c410181fd106239e4740830f19a20d3c02d8561274a4d5a210c5cd106220b212dc0851d0e1ff444a857b04ca080c0fe80c901960a0c326864908ce192c21088df00b60d3c12d92390f69237e46f85cd0b0e187e20186790c3d237e2b081fd03fe068c1a7926688431ff410181fd019215ec065864b08ce19341418895010e0fcc1f680050026187c21088df00b615842c28b2b05f608a411b928891bf0fcc1f687fd040607f4064857b0196192c32680130c3e10840028283010e09941a7882d16560bec114823716c522563fe820303fa225414180c8912b39d490187b50f7647bc11882371c1e080c1008d090e76367400b8052912307f40ff8ba3014e2df23fec0850ba612441f2872d17ae15ee043827d0ba6021424793b107ee0f941508265040607fc3fe857b11223acc73d8def1b8e11bc1468894912315ec1fb83e50542080c0ff85c51122376c6d4828f112b2e8c0378ada91230fdc1f282a1040607fc100829504be2e8c59f8adb0f6a01bc8fd91ef1b6e370c1188e891b151ff62e9848f0ffa3aea2bdc57b1bc6315475947fd83fe08047578e751bce11cc14b942917462cfc0868e0e810b1ff42e6808507fe021c13287bd0cf254cc2fa8e7b1d9a391c1868ce890b3184c76747fd810a)) (q (ReplayFast.packedGroup 6 0x23940088205029a36a478282eb1e21376e1a4834b11ca37d46f689710d7e0d144b2833f12ce1aec2ee83f107c237e4150871912c6260431d8dff0c1a25ac2608dda9bff258c4b8800d097e22bc06680ab1fe20c3480d4df988ee23940fc89670022178c2ee83e907c218cc5e2866d0caa14c44bc888125b6052439184bf03c622bc1b282bf272e25a4910856888ef25c424c88e503f2259c00885e3040a17741f0814d12ea36a42d5853d1bde1a9c4c087190c6619b432a897911024b6c39184bf096e0294457896f057e4e5c42a885f24e2103c41f847708ae03926fac6bf06dd37be85182eb21b137b625a84b1115e379e019896a9bc70c3c1858f34943f287c25f88c69bc300d447b4ddf93d6274c16a8a0c9bb700cc4574dd385d20c347804dcf92e225ac20389749b9300c401b88c09b8f3c547868b9b1e05370e2a18547144121764b289c51236272c01b885c9b830d6c79b4dbd92c608244c14db786160c348174daf92ce00dc4ef4da992ce04b44ba4da79b4e279c09489529b4f04ac09689429b47045c08789269b3b42a4859850f21593666472822d11d52176477885d138536564c3808d123936464c1808d122d362e1ab85b506b20d6c3a5c1dd0e961c2a6bdc723057a1f726aec5af0b6a29ca69dc68706621aca69cc20505ed34a60a88d258296345e1d992349a0314448ec4cf78022003417f83b515ad33d6185899e99e734ec3284ce98e964a0266dc35d2aa931362f380111899335e1749226997b177420a85270f7932ce0dd8205032a0a8263bc33d18bf0efc18c4c5993ce101c4ef4c5785860a7a629c54f2a59313e36a8628989b154c2a684e09893178c2ee836f084219a431486d50ca130fe7608c3789020dba61ac011029648dc0a84c318bda4362617c23d003a2442616c26d00423ae2615c033006227143038964984f12bc04e4c258236045c46e4c239506297c34389d89837179c10282fd0686557a60cc011000e003450681751839305e102903e982717742ad83472ac1300e16492c89793292c2038a28830b06140f74bbb871a0d9a5daca190c7626825d8c2ed207d2eb61ad8bac975f4fb48984bad840a0d648764bab8f2607025cfc6450e292e6e2bb835f14192e2e3dd878902fd2e0e14791ae9703150c19b868110e52dde10282c916ed2de61028b7787120a025bac347000e0034050809b0592012c9644b71822e057a5b7c33110821a0cad54b6d80220034aac4b63893610dc23b4b4985820a825a3c28d047a258a5a2c66b0ca92cfe003800d28492cf63c98bf49677004400683872ab12cd610295a096671a040ea4b2f942a284c3408a06965701b4037898c965317743064b278bc6081431482cd05012c96016815c9647081417e4b1f817e19142494b1d8b4a010e24d80429633192415041bb840a06ea58bc3b71d912c56816830b20ad2c4ea008492961f0afc0734b0d87d60fc417d4b0ba63e196a584c00f001a4a6256dc1e302952b5e0d2838b06cd2b566f58acba7b20dba564c7cb102a3492563c4712b0a10fa562c39925c92b0e5618f2505da3bca561c2eb05d23bfa55fc58b09c92af687394d8927f100c49f4abb87fe0094102864b04a204ec98a8ab9885a015a558c28d0eb52aa6475884313752a9e30e94b4943b498c1184a1b943628742f54a9d800e00242f54a999b5e0dba02dc05b2ae92a5602d956a9523016caad494780b64c92448c05b2ad921f602d934a9067016c8bf483180b6566a3e7c05b29051f0602d94de8f7b016ca40478b80b652723c2c05b1b451dfe02d93848ecf016c700427f80b609fa139c05b04e509d602d82748ea3016c9cc465980b64d8230fc05b278d175602d935a8093016c02445d380b637d22e7c05b18ad135602d8d168873016c591442180b620ca1fbc05b0ecd0fce02d92f687db016c2ea436f80b60dba1b6c05b06d90f9603293c486d30c9c096803102b61dfc123425b82960cf40b742038d8e21f2100c1550ea107fe2b8930283fb2dd45dd417d88de10ea0bdc283032d047e2368782821b15c421e4085a40e48aa039c1551b721db408f405b80e6174c02d801702f6119404293dd04b601740868de082f7016c0bd84d51b79016e0be856100b60d3c1b4873b0fa23b2c750417d82fa36f4039846103fa01cc22992151d1507f6703801b004636646248e56821b381c05281fd03fe0fdc1f28201053e39ac1468b71021a2c9a0bec4d50ba601cc03584650e761eec0be8e8f0f8238fc039820303fa0fb41f283650f7a2a4402d8ea9128e1104a098ea482fb05f426a861f06d105f62e781fd0ba636f41f9842102fa021412d80050872314c71f425b86d2080c0ff92c527ba38fc02e825a887336f41b4842102fa074c6f0805d07e63a2c0398453040607f400b80cb08ce484c21c442180e60fcc7458dbd098a114c0fe81ff0b0e017c21081a3069e021421e93dd100600a490b865905b5108610181ff000a0214962417d898a05f21f9c17b1b7905f60ff81fd1706080459785cf1c0e13f40888c4e82f71184039c369040607fc039817d0c3a51e471f83f31bc205ec6de80610136113400b846718b20a34735417b87e63784039817d28f205ec71f43f382fa01cc1b48065173e108499b8bc91d0e119c2b093571d1d05ee26a83f302f505f6042817c8c3f4c0c2898ea087e7) (q (ReplayFast.packedGroup 6 0x32866508ca706f633fa650c38306fe32825f5c4ab0fc92f8e20380a920112ee65dc8be30d4e2faa5b8c50f20510c065b88ca30601341e683839f074a3482683cd3d0756341a6b0cbe906fa046c5b0832f105d2fa6345811b10912f662d691f897ab2fa45ea85990b362f625eacbe917aa16846b04be98b2e16742cf8be8965b07d40fc8e9916594d2e1b086e4a68b0ffc20080bf09214b8e05e9276a3f31c74971469187261a42782c3ad1e093a2608781111395288618e8a2f144227144ef88f71446045c09686a7205d2dc62a18b709cc30abc01891f898d3128c2cb8e8898c31c747304b578b5616b46444aed98c20eac1d38c6891d3165c29f883910161d12393c8e90e4e2bb2474c03500622d5a471c8e9006e00d44715045a08a0bac83c470f87561c3a8e0d1c10a3d3e1ea1f8f86a66f1c742d686a725c51a461a2869105f14cae1d8870aa64b0e44aa74b3d967a070a629c54d18a54c8e25c836ea62b19d430a953a9c5717c4715530f80ca1e123c8c2b70f214c369c1809aa5ef12c425f80caa5b315ac2d684cca5af11fc226452f8a5e1052902c3cb240a32da969c2eb1a6d4b462ab836ea58f08f466b52bf8bba10549ec931306dd480e25a9202a577143c26452b9a9d608d294ec52306dd4a661ad8dfa813f027c31792e915894a4e5aa8101251312ec31640ed80ba03b276ac67908063b52943d2871dee00647b45287803e006c76e52799e7a006c83052758b961242058c0d501621cba939c1d10a0a054292ac06525a548ee27093d904f20dba91bd581047a2eba1eec2b506f60f7291ac5cb08c948ae194812d02b5345637a8d1509e9489e1da85d48e4b129c392472b8e3e126c3954bdb821e0df46068bdb03814856257836ea42315643604ecb80c21e12433c3df07d60a7a153c2a710ce3b2a906c1ad034a48161c581ce999736242398ccaa407030496851fd85864b6412b51c586720c641ef82f8a38320ac44d51bb885e01528c2c1a510f606aa8bfc3eb07e20be2215c5270856105254aca9509c544369498ffca21703cc06550eda7b20fca7f7c57d09c53d3e00c87369e4b0f140f64f1586b23c52738c5ad1ce1391e2d68e469e2b04442cd930d03811e460e2806d0f2116f6a998280833f029c1d685b70b7a067a0c1c49d0305072e0fc859b0222072a788c6871d013c3605f8b8e895312a401a943c9e0b16d4056863b29711f2694087c905313c0e1a38256867f13dc05683ad067d11e624f863909ee49cc23c4ee78b4e0eac3518d7f8e1635fc35a41c38b420e140e14ecf8222166c0df4ecd875216cc0f04ec980660ca42a3815c9c0b36dc70290209d7f0f0c38b4ebb8c524f543164eb9a7564cac9cb4eb3847a3abe1868cd69d5b0c3469b4b0996121d9a754c54d06dd3a961c6836c9d4312ac2a38033065e043c9a24e9da72e112458743d7a4f20f5c1ed8e9ba3fa057a74ac34906d9037e1c280de9d1f16c424e883e9d1b185c220862e9d1707dc2d08cb90ded3a2629f92b69d0f0e64ad94e8186621ada73dc35b233539e635c836e9ceb0e8c0ef4e718d421c2a735c68f0d81399e094832902b934ee2a08d3a9cb707d425080a91caf16cc373469f85be1ac427386870d3e046c8324e51869615740b6487b876e07c21e5c87b18810f261e583c9274d32fe012805d197e0e5404d4e4b8aba0d2c3604e478d4e1c2a0c1c5ab030538fe0fc8549107d2c3e2568b0e96e30cbc5b84e3b8aa20dba71cc12b02b938ce1c383b506d938ae33393509c4f11b414792669c4b0c4c28d81329c3f22449e885290ece122441984de9c374c8c7654e178da2098c38182830ec938362fa92fc9c031a9c4d74de18ab21afe258836e827304e42ee83490d7e38026e4cdc91bc2228a702c30f258d37e617591849beb2b0c4e04da99bc60c347894d99934e292431b8a4e8af30044003800d0af130ae6cc88f0827304e46fa44778c8e0a8219fd32b03c104e623b834506960cfc09c88ef185600dc45c84bf13890cfe1a485dd1bf20cfc260860c867f0d2c1a283490c9a36a46fc833f138211dc1f883e11c0a381c1504df986960d141a4864d1b520cfc4e0849908ee12fc25e88b913aa0aec6fc8e0591722724006899d019a08b40558ee69bf30fc41f092db054202943198e9c8c9b001c02984bf00b104e623b800d0bc617741a4833f069638143268df925b6383425f84b7097a032c09c86509c1f0c3489b413985aa04e40188e0e8273178c0068011000e04e40c54e0f8bc622fc09cc1390c51383632683491c0f1774336860c9bf3376c3264a1f91d600c445a46bb9fb617b47f9464d86960d2423b83f107c20a8419f8e051bf21aec00685e3040a1c647068419097e12dc21280cd089a381c50f88db116a18ec16a91850c9a4492703c03111fa381c4754e0d801a178c2ee860d0826130425c8dc9019a113447e88eb1146381e05581d89c0b23c46d78031097e22ea6fccd99045a00dc01889a3097e22d26f6c9ef196a22ea6edc5e30bba19b432a4da98d76081456144778d76001c1028349068a0cfc1a583f107c225946ed8da91c0a25c470384771bf21d44150871912c6260431d8ded1e45381e6d4836e9c0b36a41a485dd1c0338041b74da99bb60d141a489650d76001c19f834b0a9e156402c8da89c0312c46ffc4b30c1937b61758f4e9b53) (ReplayFast.packedGroup 6 0x1ebe0fb871f1d161ebc29c8d528fb712ec1b7449f8cea1bec34b86b906de1bec30a86290cea1a5c35c8097242a53cc58881b5023a11e42f585fb068a50144bf80490e56111424c845d294227d436f80cf016e35e46758d2718b6361c09786a71e0902de15e849f0cca217c3ed80b68e57354468d8cd915f222b46b640b7816e17f631c80ab1f59127e57a8aff15c62b7c203822d0c7245ca05bccdf19c6333c29b8035016d11e637d86750d2e025ca798b11071e0d142ee92a287b308b431c8ff08397127c33241b5871e0d142fe92a2823b19d437d86970d721854314809729e62c441c783450cfa1b0c08e83d90bd61114a0285fb12fe11e43729315009222c41b78499097614c409381b5027e0edc1b682ab0e5620d46478c9f18fe31c45cb8b390e3a14fc1948c870b62072a41ac5c301be2e4a395c88d111e1df4910866518fa2cdc5688ec918dd11e6361878126fa14ac1b78531249e126425d812719a606d60da85b708f2215c26886f1190e16cc608447988f216cc5678bc1190911e66078835180106d60da8b9118f22b3c6428c81190e168429f885a836b11e40da8c9b18ce0cfc60844799812319419f8c8c836b1cac2e181b5110e14fc9948c0518c64e2456643d98df6185431485dd0842183208ec0970cea1bec34b86150cfa1b0c08e85fb0bd625c44ba897d12e625e424f85ab0f5e170c1ec9409111d04764a686750df653cc30a8697068a03144bf8629162219f436189f5142e126425d811d26fa1cac23c8c83181631ec6458c950b66289223cc4790b5616bc6034479914a1ebc6438c9b18fe319c46f840708f122966368c0918ca32049758c8c8e5707d40fd8ab6823b285c24c8a01018a27d433a86fb29e6185434b834512fe18a4588867d0d861b9402488b115da04745ab88a5140a1c7c45486a7171a31ac3958c6c915322a4648411d9906325c63d8c8b192a324c08e85b1144b14fc0da4a178df61854314867529e61a5c1a28b1106d21192502cc9f0d4e31c2500c0c513fb185433a94a093eb1bec30a86750f021b9498a902524b24d024bfce1512db0ecc18c4049876a01224a6c6750df61a5c35c86150c5224ce22e836e925707e42d581b517f233ac2cd811101560f5a490c59b022224845798d571ab2353c6668c450e3e0eb40958e5a92431c8c4908ad915d62b0424f83ad015a2bbc0fc85ab02561b9a490c2bd066600c461084ad1d35242e5ad81111aa923e6559811115f523d637b81111ae523665518a8b153e2a6c9aa8aa4918716ac268892a917b4c5437d86150cea1b94a798b110d2e0d142c1843904ee48d2458c19319a522b615f9356914b22b46458c6d181204bc45248ad91521c2c44c889f09a21e742e18c9518e2304446f8c87025e3b32454cc97193e322464e8b990a6e1c7c24f8e8a914b32446048c651e0a32023f2cb7d155a029c5d147af8a6e06d2395c53f1d151c960e885051b4e04bc47845c38b321bc20dac71f0b3206d21edc5b5296e1c221b4c38f04fa0bda0e6c5b518d106d63f284d10de1025ea798b110cea1bec34b834527ae53cc588838f0cea1bec34b8345204e0b341b6839d0c02180c33386250d72003c04b840300260ffc30a867d0d86081c2b781cd26b61b9470a939526fa14ac3c080d102a255dc5bd872b11f206d447a8a17140a27f44908a010a8e1c7c24d8e8a836b06d446c88cb117a229445688b1118622a41bc853f064e04bc78a41b597aa06d438f83db0b8629844bf89f51266242c0888368836b07ec3d784d10de228b44de897f13ea24cc51e890b0a720ac41938377036a1c923d7c7af12560de451648f997e616bc4a647af925625b43d788f8925707ec29c8bea8e572f544aa8a3514e2294c52288cf144a282c49581f50b6605cc29f872aa6b72c4481386fb012e53cc1c786750d2e0d14166836d080610041dc85872629409e33a86fb162210042ed86150c52409c0cd856f0c1a12dc23250278df6185431486750d2e1ae420085db162253cc1a2902726b61834217935d0cea1bec34b86150c5253cc58886b9071e0f8c3e78280a6b72c4437d86150c5219d434b86b929e61f3c95352eb825e0cfa813c6150c52176c813860d0592095a813c3ff25d5087e25883f2812f53cc588838f0cea1bec34b83450c2a409c314935b26c2025c9b693d6812f0e3c1f6821f012d4df61e18048a6db004c00782750ade073c1dc83c50345025e009800f07c60ee41e28281012e068a9b0c4010c2a1bec33a86e506c64d7613f8464a6b71bec30a86750d2e53cc58890270c5212dc23185db2ad14d5e193822d0951409e3388e78a04b185437d86750dca4c540ce85869c930b1c72450218cce1c62588d2a90c2a1bec31584b9160f19d473c8696951b144c18989e6908f211c54f8a8d015a2a4a0fec1fd162204bc0968b069c4f40ac81090251c4e409a8e0c6a723821c3a9aac5ab093a1c7c74552a3a5460bda2fbc5f70bd506e60dc8549267f4cfc0ad4f879f0e0bb41758f64a6a3538414a95830f69454662e835f17151f560308029040a1f5400a4dd19ba24472039c01b00e50fd61fa91f11b114286ac891f1248940a618682329a7b032c9fc80cc9a430bb48a84b71a04a2dc48174cffa17e1f6485d4ca7a1420bb480f47d989e2408a18ac6a707560ca4096870f0fb20c52387c6a70e1d)))) (q (q (ReplayFast.packedGroup 6 0x254c008815112861a9c8c0830b21a10f5e4af89530bce00442f186e512ba0f5c09c896d02a2250c35383f50cfa1a2c0c6894087eb139c2f3820507ea555c34e43d792ba139c4a985e700221a5c4ad86810d420f5c1fa8d1702a10fd68c5831d21b20c2c4a143d78022052c470831d1b4e43621e9c0110bce139c27089530a6e257c003800d0d861b6c60e83a507a6256c3508e7111364af43be8d3b12820f5c0a588e1063a369c5f8833721a213c40ad43d789ce306a1e9c2050d222504008800d000e1b6c60e83d305aa250a1e9c011063a052c37d8e4a86d311f423f82a2823b14dc08e8a22867f166c2cb8924848f26744b18247057a0ad44db86231305091e4d0957b12c509160c995b683fb35741d8874a839712d402b41b59b3239f431d863914fd063610293ae82ef10bc98e411d8a7e14e452840df890a0dba067c38904fe2c9a05bcc1902ee05cc4ab40978e461c8453d407b8e1a075c2d6895280d33de47ab83f51edd01261e183b50dc900d633a86fb0d2e53cc1a28b11071e34e401a86750df61a5c04b86150bed00d604b94f3162219d437d8697068a185433e86c30c521ae490a81b5023a11e42f58445280a17ec4bf80490dca1e049be871906de1f6c1ce849900d214ac29884c5249e049c66981cb07ae07dc0678111016e211c03d81fd0dee0f4c193888f006a2a5a03dc72b16622d9403d8b42819f166c067872b01be13d440f8825265248845fb8c5b1a4e3b340548b0081bf16e429f8c471ab20cfc66740cf8b3607dc0fe83850dee0c9c68a88870b7214fc9948ae118664e2465840698cea1beca7986150d2e0d1404b84790bd650144bf86290d7201241b786eb09321b9438c839d162248549be87db0f0217ec22281b5023a1b0c03480b7871e0d1417b931d0442015a034c0cf0cfa037c03481f9066606340fe872b0bfa150c0888921016e00dc580892b1af107f638f83850dee223c449922119922fdc15782bb15b906360fe81ca80d3211c034824481bf4c940c68cd280d301a415d8035111e170c06f8b1a848b1cac5988b65169e2d845a1812f00f716cc19f406991b22a8c29b8aa0809319d437d94f30d2e0d14588804907721bc201ac7472442039c5fb803516b1012603494f30cea1bec34b8345162201ec30a86290d72025c90a80490fb611e42f5940512fe17ec0da811d0cfa4c541b4824509320dba122cbb3068a01241c786c3048a0af45fb846310c2215c05287b309a20c54423833305ee081c1238727006e00c42e18af4848b091415d82af11f22a4a1b4cb7b263a015c0018005019a054418ac3b7033a07ba122c369048a16dc5d34245864e08b41228bed17be2fec590863b0629091624f888d0f5a0914393811116be2d945ae85ab0f5d0da65a68d1d02222ef2034d4f30cea1bec34b834516220da430a86290d72025c90a87db08f25014222949f262a0dbc22e852b249e136403486f184ea4f5a2dbccdd02222d0224fc8f501be2d92231c7230e862fdc0fb885f10ae134406f872b0bfa242c2a181110b363a3c5b5406980920e3c1db82f7019e0884034801487af17f437b8887111e4ca49108bf708c5072e24f85b717a62ad45fc8ba9115a2efa03dc0970cea11e4a028615294201ec33a86fb0d2e53cc1a28b11071e185431486b9012e485402487db08f217aca02897f0bf611140da811d0cfa1b0c1b786df116212642958531098a493c09383d70de21cac2fe859b039604fc2a184f510522094924922117ee2c046758e6116c9150e2a1853f16b5072e06781ca8bfb35546b98d1f15fa22b466f41cb83ee19f42cd87e5057a072c42f874909ea14fc66785fd15e91f9662d8d59160233ac6c383ad015214fc38e8e568de3049c2d086f7110e22344479329104648843788bf708c613d42dc853f15e633349c48c4488c735ac6288d1d08c62bea378c3b72a790f5e093867d0de204fc1db827b06da0294155874317be2fe45fd8bd115662f9c59085b10a7e00d42cc83d68e87199442a885f10ae4ac420784d10fca170c3a1872a8fcb2abc39380e68e872ffc5df83ab0b6218d438646f18cfa033c24f85b70e562ad45fc85fd175116de37885c30b6e2f9c5ee8ba5067e2dfa24fc887111e4ca49108bf717be2ef45c28ab308c702a4766407b8cea1bec34b94f3068a2c4430a86290d72025c02487db069e11e42f5940512fe17ec22281b50cfa1b0c24f88a50932117423194a113ea1b7c458807b0e862ee42e1888f24421f9421c82ab0cca2fec5de86a717d91f962b0858725ba001408380571ca207f471347438df6185431486750d2e1ae404b921529e60d1458880490fb611e4a0288a508ba27d406794a10ac2127c38f834f0bd617ec22281b5023a114c132867d0d8607dc1c286f71092224c0b8858725ba001408393d700ae09d4713885b073a20d4120823f199101ee37d86150c5219d434b86b9012e4854a79834516221f6c23c940513ea033ca5085eb12fe17ec22281b5023a114c132867d0e8641643f2884902e2161c96e84c5000a531c83f8fb100f6015c6f194f08fcb033c3f29009237e472414b847117451f9606788a923aa406c23787e4915322a4807846d25662ab45ef8bb7115a2e8a3a1c7431f423e3c7cf8f6111530a5c2398ba2914b1bec583485b9df63bf462a8ee0906b4154828942f1f4d) (q (ReplayFast.packedGroup 6 0x13243408a6c847300442f386df09ca42b453285a90dae29bc2c9834f001a178c2ee86c30cfa08e416f837f0d3a1a6437a84e70aaa221c26490ed15224ca440a90a9215607848fd8ad284730b6c3e8881b0992139c01a41fd8bce00442f1820503fa0f5c5398239063a279c186830f0d4629b409c85f7139e1a4437286e3069e06342b0869309c242b491e82da8bef0c744f3830f040a0c34359423984720f5c53983b11aba179c00885e30d86049c61a8151029626bc19e896d0dca28241ac825903ba264c3ce8623113e29a431b870c893f28643508a1287af07f411c849f063a11e423185fb07ae1a9c2fb86fb063a11e423183d70d4e1bc416f85f70cfa04e42f385e30d861b8c34e89f30aaa05ac9af872511e224745fa8ca318191bc6353847908c604e4102955713810f5e18e847908c604e42f3801113ee0c3418786f113b6063434984e107ae3672378c2050d67136484a45fb83fa127c18e847908c6179c2f182050dca1a442fd89f714320b544ed45fb83fa127c18e847908c6178c2f383d7040a1b94348823900221a9c2fb868f09c22dec2fd45fda65255ea2fdc31d13ca270439288f1022e2dc22fbc139063a179c0088e4b0d821c942aa84e119fe279224fc5e70022178c0a8814b067a25b437286fb093d13d650c89bf04b2266a24fc1fd0022052c7258151040a47142a184f5093e16e428785c38b860ba4175906c8b87523c82045b9840a411469082050b6f0ba4822454393b61a844eb451f93021a844bd449f8bce00440a581f325e111e635086a513ed118e54286a713e10f5e2ee84150ab2127a170c4c10ca107f611c801103fa0b842318d29069e00442f384e11aba1b0c18e83d713ee279c392932b113e1e7423c93ab0a3e144427a91f722e913d62ee84f48a3f47dc8c044799aba1b0c18e89f72656226426883b113ce0f5c4f2834f0022179c27081f50bd2178c10285dd02e2074c28f918122a64054a498cc723b20a0c142865b08f2122c4e092dd070e4b944f581751239147e1a786c3098e0b744f587d10db61e244f986f702fd118e008830302a24304185916a87b71cecac643d3825e0d6450442e1802207f411c82e1060605441e98a09025e43021e9c2d5218204a40978901139e2dec60d42e183fa08e46ae820505c222541e9873b0f521eec3e882d905ba0dcc1d183db1cca412c171846304b208d227ac4150ab6127a231c1f52852118c12f43db8e761f4416c82e905d60f6a231c2851b0656521edc03521010f4e0fe8205225217b401a918a85c3091c1029136848f008c83341fd847235742f380110bc61b0c1e982e10dca07f40a889f713ce4cac44f88a125621e744ee8d8b0e4a3ac44e0837307621c740fa8359275602947428323068e4b6c6648287048d07f62f185e705c21bb42b086e507a6139c11c80110d860c740938c3502960cf42ab83191cd60e740fe833106b228644d0828f051a0f6a198c205225217b437d918a83fb35740fa820503fa077453989bf14322a143cc93290e4214ec95e882b0a3e132c40e87d305b20dcc19887dd0d660a14175912885c30044694834f07a608e46ae81f50d860c744fb89e70e3a0ec4995889f11421e741eb87251d62270423193ab23ee0294102912921f20b84172836319920aac143829f133d118e1e9831d0472279c3928eb113820814231912905d24162231c23903a60c744fb83b11aba07d43619493198e0a0c142846288f30b841728c6088c70c7416e94e50f9647bc119800d040a0cb41078c611fce0dc41be837b0192261c6ca819087af357418e89f72656227c3ce83b1216607f40f08171014a0a341eb899e87a708e40fa8011040a0c0c1d4815108f229cc09790b3060a118c27a81710a86266c2db8def07a6276a2dbc2052146099c71a86c30cfa1bec5438383243e1bca2a1d0b3001a08141c4953d07c20f8c1da8281137e08b414689811f8632bc96444f594e6357484881dd0f2e1e6426892bd09ea19f42db868f0a862a122dbc5e70bc61b0c3718a8703262fd449a44f5840a30c485144638bce178c10286e514320b5423189da88f335742f385e3040a1b0c995889b257a13d485990a308f20c146c586e5141217b486c868f1426150e29d86b289eb0814094812f061624048948eb109b2273a23ccd5d2656227c3ce83a9040a42cc85181fd03c205c4052828d07a60f5c26c899c87af0ed4433836487a708141c3836507c20bda11cc2050d86254c4af83d7063a250c1d586a71c8e226c3be8479047223846d3853d065248ac0ae90b3214608f4174893712820d04aab423992be0f4c4a783d708f2254c361831d12860eac72388a10d4e1c74758894109ea0c744a18325040a38c485990a305ca33241428267047224f449c8937068e489a27ac953063a250c3538205061644a426cc2e91c0911e61eb83d3129e179c2f184790dc9127e2ee8aca88f300440068007183a0c744a1820505aa2504231c69505f90f5e1e9894f12be1c744a985ad0bce0044003800d0bc61b0c0938c3502a2052c49e8303067a155c1d7896d0dca1bb460e8e6b0ac2256c350853b1ce2226c45092bd10560f5c28f43f58c46194a1ebc205099620743e982d906620dcc3598e6305d63324142912887a7257c4a985e70022178c27384e107ae0f4c3768957098e0fd4692831c87eb) (ReplayFast.packedGroup 6 0xb041648ddb0962381a0bbc177098521e60b988790f01221e33685cb0bc617743608881268e20ac25882c30ca921e633685e30c5921862f185dd096a218405e8654857b247415e89f290c3178c2ee84b52b72195242dc30927ed215e5b185911aed2126242800d0bc6177406684c10ca9211e242800d053603d4066483594d2233453793971252215c2688bf4905719b410285dd268e182421782568a13001c10285dd0c1a095c5bd8054857b2fd42d08baa836f247c48d82d5123905ce0b98509057a06dc18e90c116f61aca412c00d040a0b0c12b910b053d1f9616182a08e9b3edc1478fc08bf717ec49e80ab115517ee05680a9116907f626080070e9906de0fe87e5057a14242ee81b727b2172c0b9831d0d660a1c1a3816d005a014402585fb025e277c45d931909662f8c4f145fb8bf617744a1895b12920cac30484990966252c2038d2283fb17740db81fd001a4bdc40f83c30e32191c3044823a1660a347e1481f801a032425a80d08fcb0af428490c0857b07f400882bc8dbf16542c889248bf714ec29c8a288a3b029c373451989621822285c5990b3a28c2284c1fd00220af42ee81b727b212640b981fd0bce004418e85fb098a3b446e284e10ac21b5436f85090d661464285851d0d860c3c4f9871f1d16247228ed2e507d23a12284c499040a1b0c28e830d2152421c71090950a121454ac683590f122854745817e8e4b178c25784b30c51147618e800d1286277428e89e326e212d44cf88bb0192029c988451d92860e8c28e9311015a207a28ec9430b5e003405292f703c2277c3cc8539080e20ac28e45fb863a17740db93d902e607f400685e3040a1cd418689430e4a17ec28787e513c6208c06580d1097613040778eba90473eec146881f8152267c45d83c32b711f9618e800d26e212d44cf80c9051a3eea2fdc735063a003486285fb13be101c4f19371096a267c064828d1f7d17ee4a1800d25ee12fc25885fb1f7d1c962ee81b727b21f940b945fb917602a44f141b782e6179c00885dd0bf605440db8725082a0dbc0f987350e921ecc3f2ca8d0a36464a3d9c5e7002207cc39a830d0aba08142ee87b3213a183c5b8823719ad1ece28790b68e93177420a90c12332179c00881f30a2246aa3a1cc1b0d351cd66ce873522ea14448c047358a26146c8b84725836e1bd62ad836e836f07f42ee81b7082a10a487641b78e8607f42fd81730d6600440a885dd0e92183c30482d1036e1c9429d86f48e4b06dc3a185dd0e9218240fe85fb02e61acc00881510e4a36748548bc926c619142474725861a431c5e493710c8a26ec14790d68deb08dc10286a5065642cc85190c70d6a0c2443693290e4a238447b85af080e078437a828d0e691c9635a8877267a21b410281b902ba0ba4016872504ae0d044a041b78bf623c43a189f1066e05cc29e89430b5e1d244ef85dd0c1e182416881fd0d6600440a882050f66278c9b88645133e1c6424a83ad07c2029412b81e1005a06dc3cc47b3880e42da3a4c74303fa17ec0b986b30022054436186f10e921b5436f836f0a6a154c3d788f113e227944f989dd066e0de42cc8b328f5f36743d6c30d21811e5e18690d88e9305cc2fd86b3002205443788d9d21820c343a489ea8e970c34868474986de154c4f284c721751cae006872a8e8717ec0b986b300220544393836e8e570a8415182c501951c9e2f38011040a17742ac85550d7210542708b7105fa33fc4e582e9194d1c962d7932903c20a3461746f583c24e2405488eb26e223f2378cc4d06dd1ace3928da711c117ee00885fb067a052c18e46a1927a04ac47545fb98be07f22fbc55b02c9164e609860e82e707f40088173057b054463b814a850f177430784bd261508e615189ae82e70af411c8593063a279c504828712a60c744f38a090022003459a81a3125205cca4b4593857a08e418e89e71412254c008800d05aa273c59a81a3125205cc1ebd087061a424215ec953047228241d181f503fa17741f083f1064604e453683d71202164c4e7834112ea0af42fb837506f2264c53786230c150af615782bd135e11dc53445f78a921c841028cc910f24ff417e4593863a08e450482d513cd0f5e11c8a09067a0d0c4f3828785aa273a11cc1fd0dae29bc11c8287063a369c48083d702720d0c2fb43d7847207f436b8a6f050e0c746d389010cfa06344e7868b07073a14528428792a607f41dc86df14ca0e0c2d486d714de164c36183d714da04e418b89e7075217ec4e7837f064a0a1a2fdc3871a710f5e11c895303fa0ee436f8a65070616a436b8a6f0b261b0c18e89e71b4e0ea419589010bf60a1c1b8837f1a72273a143c71f03ea1bd44438893265233240ef82ab014a0a1c1eb45fb8e3e07d41a18347139e25d41bf86f5110e224c9948cc903be0abc15a80a5135e1cb44c945f794da1a0c4e7438382e205d41b2838b125108e60fe8953063a279c1d486df14ca1b5c1dc82050d8608e4859830507062c8c6f789ce870716a45378593069e19f42fb89cf070e0d940b881dd05b61e5c3e684d10f6e1bd41c182608bef19f4537871f03ea179c16f837f0d321bd409c888711264ca466481e105560a1405283d786da219c4d74239875200442f386df09ca1b5c537834f040a0c3484a90ad047242c4175921d139e1f440c6881b0272))) (q (ReplayFast.packedGroup 6 0x23fc4b9803111912a965518177146a2a2c0b98139069a0dbc4208007001a02645528aad83c60c72552c3f10bc610c49494aa382ee28d4545817302720d341b788410aa63b440b883e907e208140e7884f1546119418e81e3151222347c34aa39da208142a98979208a160c551897512e6131c4bb4aa38aa625e454b89910412305a427c20513ae23bc4b289851396246c91b8381109d210609c8a35069a210418e4aa1840a41f454fc2e922ad2a6eac08a9711ca25ec4b181170d0e0a3c83e4a97840a48dc2188ac29527154c1028965133a272c91b9581051e10c479f4841827228d4985817303c6049c2f385e907d20fc42ee85bd00d62a2c0bb836f0aa614d40b88007001a188c312883917aa3b0c0168a91108229444e78d6112512a4647788ff11ba2fa4484484182720c8c0ae877b09a249fc420891b1d9e272a420cbdb125e210449840438b561c840214a8b827227d451aced1027205cc19d8341146a248428c84630df614045424a878c421822542c011029a29c4542890711de23fc478868712f22c52542ca7d13e227044f28687022e420253ec205025a42cc6db8def1d12246a538c011029a29b44f38a51139e1a1c6128b14946b004419d814d02720d0476883e102ee05cc38c8b8f06de330451a8553006a1e5c5308a6d13ce29444e78687022e2c52530c7af13e227044f28687022e41b4816851b210128f6245942c8f2f00440a68901120e23bc47f88f10e6a1a1c35291cd23b614443cb4a3587c2177409c952d0e3128b68638def1bc928964f889eb13c21c8458e89e2942f177420b8735040a0c3409690c72146230c6db4a058e422c72500c5530c1127d62ee860e931b02fc70545a182720c8c4938a5f14ba168434181d492f330946d188fe929b177409c860e9293154c307492b840a329c2dc892b151a40f2496c9cf13820c3439a492b840a348465382ed151a449a492c5dd0bc6195420a8463036a235a490c3e907c2179c2f186e50dc606741b241778ce205da485c2052a8911e62f385e30dca0edc23c488f8a322b1223cc5e7001a178c37286e3033a0c548f380cd07d60a820bbc17302ee11e409c85cb0bc6223c485862b122b1bec360490b8bce178c31386e50dc60edc0ce953c91f3179c2f185d505921b941cb836c911f11e409c85cb11621b02446c88f111a263246fcc030c1922c62f195108a33179c2f18189030e1bb223cc1770bba178c23c85190ca111e60bb8173116205a423191b111be11e40da48f584da428246fc4b12631236606382a288f31f94985446388f2118c53648d7840a45648e4907f11870ba46f248b18bba22840bb81730022001c98588b3029a46ec2f182050bba182425886510fca22c40f883e107c6095a23cc47914e61a8c4f348b3877a54023f2c3c10fc906e619b81b8916300342ee8519019922b6601862c9157004400686d50dae06aa454c0312721229648a8985021e239a446c88f111a2452450c4bf0c11223e450806d111d228645380711249226645d82d5117d22564f78a1105aa2752449c00d0b96001c3e7809c9073179c2f181891071223e462888d965601dc459487985922ca241acb2b1d6920ae459803311cd202e10282cf0096095a32fd2c9050d13fe16382a082ef05cc3c0866d02e60f143c0817702720fc42ee85e309fe029444644ff82ee04e427f8a7b0cbe0fa41f881730f0218cc2f485e70bba202c4cb85bd00d62082405c177027213fc53d865f02e61e0431985092aca28ea284c071104113fe0b983c50f0220ac2e5801110f2114c4478485098613fc6248dc489ff05dc32f880b10be103c43c888f014a224c0b987811092121422981fb0272025c28486330b96126427f889500d6035c52488350b56215a44ac4530bc6081475d489387d20fc41028a6901ae01ac0388281132513fe29d854109fe2942447c173078a1e040bb813907e217742f1888d853e146432a48799016217c32f81fb02ee04e404b85090b9612642f380110bc621e4519853b0c521b542728a370b4620fc2c784ff146121e609c95649073061c375480b8cbe05cc3c0863310164e5c534480b8cbe05cc3c081770a76202c31993970272559451c480b8cbe05dc09c809702e61e041f483f10c66202c2299397106b178c6278a769017114c0fd84990bc6168c2c88839101653dc2c884990bd2179c2ee9397132a16f4035845a8cbf05dc0b983c50f0220ac1f483f10c66172c24c85e90bce178c2ee88cd11a620d445985bd0f9e18a446286d511a2168c2c8887910be197a43cc13911aa025c24c8e3f114621861a38286906b234c31984990bc6177413282b90c5a2c1425784b710aa195446388c124e24b6c052818290571304430450982e61e0433485088f5f04b43d7450982ee142400885e70daa13940b981390f02172c9a38341295914260bb81390bce1a641a0828682ef05cc3c08633078a004436183190cda2184443867d0a124ddc0a180a5090a211c1b6882b0dfa05dc2ee8499040a12dc3068257005a20d466985e30c5520d641a887911a6229c46b88c711821c8c0fb85a117ea16ac29c8cb890f33a744968a7d1492289c2d08bf50e3e230a284c1730f020f1433688610bba178c43c84af096e559432a860d05860a7c0f1850890f305cc3c08887078a19b42f18879111a0db437e8628911b) (q (ReplayFast.packedGroup 6 0x25e470247b3800e05dc1b7810302e60b2c39380bf063e1554021955d0b6e0154006809908ce3b442b0858308ca223452187af0f660c3c3c8c91d130e277c4f288bb095604442cd80330f211ece7bb92531ee51c9e081817700220034248858323090c7e0b9872724c2010caae84630b6e05dc1b7855f09ce0b2c08184671da2001c00682050132015437f82f70f5e29c43d990a3063e40ba3d9c7b3125529c646e88e700da228a495cf4d24ae3d223d9c01902aa41ec699906e8f5f290c7bd8edf02aa3db2393c173020617741e287268b6f0b2c76884768b4715742ee859288ef05dc1b785570bce157460d869b008605ccaae84770e6a1d242db87b288ef179c34d8a6d13ce24a452889cf02360e6e3438b148597040c768817706de010c0b985e70bc6177428c81870ce60f141b682ab059615742ad85571a72105434d8477062e07c478680a5018e1c643198a3d0c8a18b491a806b140a168c2db874913ce29445348e99073516de102892d12562a342db45a38bba05dc1b7855b0aae105467f8a510f661d2223bc1e3092251fc0e742cb82e61464165817706de11dc2a9855902e614641e280430ce60db415581870312040c76881e3017e031c18b87191982191453880970af2168c3d78993141209644d745a393ce261c4ee899f13de27ac45d89e506ea0e842d1858f095a33ea521c90111e2280654b87348cc307ec330447782e614643398839030e040c0bb836f040a0b2c0f18a010abe1a4423b4a01878a17742aa87278e321914304447782e60f140bb836f0abe073c03584770e47191438c447782e60f140218317017e02941b682ab02ee0dbc38c86331bda11dc65a839b0cc307e4451447794d22414096872687371c8c3308cb5244222e42b488be8597010c0b98011171e07deaae814c8207010c0b981f703ce0b2c081836d15261c62081c2cb02ee0dbc500817303ee079c021942d07d619cc455839b000e15642ae800d0bc609fc91a86290c060164081847701990e6e0bb836f140215540b98673059622ac1b08205073600d417e4673873220e2165c17303ee079ca16851924c21bfc003817706de010c2f1836d059603b491a86730c590b2e00682cb05820332500c1731402290c37d92609487290c50085e702e607dc0f3804302ee0dbc38c8a9306da1bf434c86970aa631d2521ca010bce05cc0fb81e70086290c38c8a9306da0e5c1c78698948717740b981f703ce010c47c8aa30c1528062ee817303ee079c02181e3062e105c768817706de14d42f186c31402118c5508a43154619445a481b52392340486b4aa38bce178c31182cd08721b92521c46314da279c5398a4306560eac2d88d7e954328040b981f703ce010c00685e315422a8c724862c954707dc00381731402146402181e7154203b4a168177246a0dba550c5e70bc610e41b686ff0dc92a6e4f889e313ee24744c389e10e4216c424d83f89403081417e8a00952f0c34545c30b1ef529c64dd8a1304b2265a500ca710bba05dc1b78a0114c3156c3044a0183ee05cc0f385dd0086078c18b8719151620e420b8ed102ee0dbc500879794c21e5a538c17303ee079c38c939317ad29865308a70952700342f185dd0536394a545c5e30bba22ac1cc836d05362d120fbc17706de05cc0fb8b8f151604f451a4a8b82e607dc5c783c50086004452ac319029916e615185b9149623f44d38687022e2a8414a8fae8b7308142dc85c310822a8427888e385d6411a420c20508e611b49678fe08d2b25e474488ee83ef21040b985191da205dc1b780430bce178c102955d146a07c443d839d07be0f8c1e086e503ee238c52a869505f129560bb836f0aaa3b44a91850091c70dbc51a85e7040a0bdc471855914431a6c54248e3800e178c2ee865b082e0dbc006855f11ae28840da86230c0639e43108e0b00b22814050888d1dbe0a3c47141f78a6a156c2ab8749144629444948a73148626bc0fb859b093a16c431d91f8946b17740088973829a4c4c2ae8164908305cc28c8ed102ee0dbc02185e70bc621040ce86e52aba0dbc4a685dd082e00442f18205029a118c0f886910aaa0f8c1e0892d0cb625e44b981b520aa40ac546907692e70dbc2aa8979000e15641028011029a003431186031cf218847059045140a02844468a8d1ec525362ae816908c52106008800d035646144b6814d0aba118a021c17700861bd4021834712991bc66e488af1bce2392021c139008605cc1f0801102860cec2ee860f0272010c0b983e100220fa48f381430672548c19d81ef02ee0dbc1f885e70bc608142ee86f10aa64b9442089210dda161c4b992af0c4219441508a93036a2a844bc8a318bda411a4b9c0070aa600342f18205089a173405f80c700a62a4c54d897315852106021817307c200440a1813906762102502d581140e264412c89aa92ef275c47789d913962e0448d404382ee2a2c0218035109f154c1b74043840a0bf4021484195561c62021ca8b146a3b440b8813907e20f840bb8173069a0dbc2a98841008626144278187138609644ce8aad053d010e551947f02ee28d4545817302720dbc42080070aa614d47688171001a178c3618aa50a32062441c8aaf013a18b458f804311fe29745188a4114aa07e450240438a6a3a6454b897b12ea25dc4b7804312e12abe310930a92e7) (ReplayFast.packedGroup 6 0x5ce6c68380821f081476c82e91dad01be0b88097000e015408185e90bce17743618177069a01bc2db82d107d20d042de847902e628a447b89df124623044e2806d021e06e47b341738206025c361817102ee0d34037800700aa16dc1a085e70bd20b442ee83e90b7a11e40b9890711aa24bc16589d7056e3a820b9c103012e001c02a86c302e205dc1a6806f0b6e0c8c1a085e70bd20b442ee83e90b7a11e42d285450b3a197c53888ef05aa23cc0ce89031dce243445581730d06242232fc2050066229c45c810f03723d9c136903c83730c2c18681b88b4b23c445d891d1382043c445459d8b4a151439086610b3a228c46e84ab070116961028f1b04da3b6a2cec30b061a513a23cc00700aa08144c38997131622944c288e710563bcc77a82eb0616210a037c00700aa19844bd896712d6239445789130e420cdc01984ab070201bc4b0438187020adc03680e910b63b6a037c6230c4a25f44b7859d070a1bdc0379406869b025c2ee93b285972354497806f00da28ec312899682ef4c6404bc043002200342f1854d06de12f425b87af012e05dc1a682cb035618b45bb8286859705dc04b80430a9a0dbc25e87af0bc600341fb84b70bce081416591e70dda4ddc75d80cc859715341b783eb07d20b2c32f434d812e09de0e48673039d05de02185e30a9a0dbc25b84bd189e010c2a6836f096e12f42f1862d00860fdc2f185dd0a9a0dbc25e865108f2025c3d785e90bce0e5c2de82c9050d025e02185e3001a15341b784b7097a001c04d8629111e001c00680430a9a0dbc25b809d04ee12f42f1862901360e5403587af012e1a540bb813f0cc212641fb8103078a1b541b6834d124a07bc05280cd0fca18cc4958973104229ec4828a490b4a28e24b9c66111aa228c46388c50b4b15242d28856925723444108a76924b0f142f185dd03c61cb432a871891af0acc15f88b48f6704e43cb80428f5f04e4021854d06de12dc25e8797916235c234ac0430a9a0dbc25b84bd040a22c417e447792f21a5448d42cb8a9a06de217836e82ef010c2a6836f084a14c20b9c909167a23720b2c5e70bc607ac5c7887b1d89050e1e082a08207010c0a3831c808705cc0bb804306de050c2ae955d0f5e06dc08181730bce00442f18185029a3c94a348477091651ba0a1c173008655743d7810302ee0dbc00882050f660bf40b2855b0aa64c4c0a182cb07be4b943cb47b382e6010c0db955d0f5e040c0bb836f0bce00442f182050f66235c37e91e705ee1a6c2ab8185029a122c792946e91af179c00882050d2e1a642ab82f707be050a0b2c173008606dcaae810302ee0dbc0b287b3946a11de2f185dd1e4a33e40f641658f5e06dc08181730bce178c23b81650dca1bac9bb848b0b0d05962ee817300865574081817706de00441db946902ca050a23bc103158a177420a87af02ee0dbc3d9855f02ca11da3d9c5010f5f06dc081817706de010c0b985e70022001c00685e3040a177427081f309f21554aae814d02863c94a3483df0782194c23186e525ca196c3118621014255e44468f890bda3e8a0dbc17706de010c0b98331036d1c8e10282fd120223bc47b88fd080e170a2cdc337267e2fc20e2ca5d125e23544cb859b038916de2ee9560866300442ee955d12e506de0b9817706de040ca3485e30bce3c9437281ed07be0f8c1de86ed059600440db93630ac21c8cabc92af0b6e0cc49728007001a081404d8281111a3dfc7bd94931f1d16de7928007001a08144a684630ab2155434892e5261a0a0444687ae866300440db93630596178c2f3817302063c94a3486ed0ac207b41de86e502ee0dbc2db888f06611c8e79281ed077a0f040f5836f001a178c69e844d1d0e18840da83310b6f16dc88b4331840a118c34883308b6f461c8e490d723b20d649db4331929a118c496855512f2418a0dbc2cb02e6040c79285e703da0ef42f194690dda0f041ef86e502ee0dbc29a80430bd20044003800d040a161c24792dd189a13e42aa82f925ca118c49288d7036e188c31080a10b6e1c9c39183308e4f278c4cf863b13ed1c8e70281b1151516de848949715350b2e2f185e702e6040c79294690dda07ac0bb836f0bd200442ee8279154e4b72081c173020614641e2871902e6040c28c83c500860b2c1ca836d059220e4311817706de17742db85590c1916de0b981030a320f1402182cb072a0db416488390c464d1a081c2cb02ee0dbc02181730bce004410287b3020615642a993d70d3616dcaae814d150a2e3c23145b782ee0dbc08185530bce156402182cb040a1ecc9eb869b02e6079c0f183170b6e2a14660871908c5040e3d9804302e6004408181e514a9040e16580430f66001c08181730bba105439380bf00aa300c0f3860d0e462a8a3d9c5dd02ee0dbc2ad84151da211dc2ae855b0bef17740b242cb82ee0dbc2ee82cb0f6615742fb47b3802205cc16581e500862952165c17706de1774165842908290c7e2f382050f650b2e165817706de010c2f38205063e156c2ac85530b6e1ece17e82f70dfa1a5a2dbc04302e61c9c0f383171da2179c34d8796863f16dc00682cb020605cc39380bf1da205dc1b7804300220814aae831f0aaa1ecc0d5836105ee1ebc5388791006a24ac53e8929132601b446647af800e0154006809914861ebc3c8892b925a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177425a836f01e203f40f592e303de4ddc292852707be1b9497292af092a0fd405040fd800e010c0378047096a03c41b78097001a178c2ee85830312124c93a85271e1a05dc96f81650ca5025e07e8007008601bc0238097096a03c41b7837d0bc614640478f0d24f6149c93a40fd800e010c0378047012e12d4078836f06fa004400691850a4e500424840f186de154407e409780de011c1be809724c20f14adc80430022003441c9185027e179c2f186eb000e177438c865516aa0b4c3a882550871033e0878a9108ee179c34b80f1019e32840de8926819f08145d78ecf04d6246c498892f0d0e1bca04bc047019e01bc1e2804315d20df4003810316aa0b4c3a88255012d040e067804700de0f14adc85e30bba0c02067c5e306fa179c37680cf02060dba2cec1392631040e03784c1097e177408184390a5b04e43044103898212fc2ee82cf0c19033e03780470bc6179c37683b72b72010c57480070b96033c07ec0ff01fa0b3c3a840cf86fa146400380470086178c2f386ed076e2ba42a585cb10f6149c2a78535001a11440b881030bba1b0c32d84a91d86028406787510c460fb40da847720fe0c3482a44a98bc6177432d80430a96141410284530c4222f40da82fd08ee3eb48398d4d20d50df602385e70bc607bc9bb83b70dd90c0632a8780857b0c2c67f89cb05aa281a13bc97704ee0dfc1be893084ef08142d08baf2b0233fc175830b057903d61f484a8808f010c07a80470bba1b52078c0f1130905ce10283970321033e47881f91449011e2ee804301ea15342a7860900de05cc075804301ea154401680bf0bc6153c2a585350a0a179c008800d040a00d417e827708ee033c02386210c4a3fbc22886e512ee15841a790451f0e03c418088ff124e297c52e868310e60ca491f4301840a09b45d740f191ce26641808990819f05cc003804301ea15443a885e304aa179c07886e50c5e0edc06740f18bc601bc05f8205008603d42a5817301e202f42ee865b006a1544003875104aa0bf4075827708ee040c37f836d03d214b470287268a5b0814518907c82e701bc2ee804301ea1534003854f001a4c645c3860f0b6e248444781658c46188405040f580de0dbc25f84c101ea03cc0b94097802200341b684390ce606aa037c59d008601bc2a8836f027e025c00685dd0c120a1c259866d08261f9429680cd02c91676021806f027e2dea281c0e3196a1d845138a59147220243a242cb917232d44ea4177a4c2179c2f18f2528d21b92037c0970086179c2f1820500de05dc1c885030272153c165869106de2c5c37283c50e324ddc423836c8a07025c003805502ee0e3e2ee95532ac505de0378097008617742818519071e493c0bb859d06de1b56629878082ef0f142a78176871f025c021887d071e167434ac1391ae116762ee86710c110e3e021806f071e21f41cc80970d1e073c003800d0b3a559404e459d8bba188c304450380de2b141c7c06f012e001c02a80430bce178c1028839071e152c1b785030d3204e49a186e5078a4ddc38c884704ae381a13dc54b04f5140e9ed8042871f001c02a80430bce081434e92e507d60fa412b838e80df025c003800d00de026c04c8625038b21e40e244fb8272237a1c0c2c90c19043e2f382050d2e0bf2037c205021e01bc17e427b899e13ea037c10f012e001c02a8381040a177403786910c1d01be021806f021e2c5c04b800700aa0e042f3800d0bc61b9437583c526ee2ca413d869710fa4a3c25984b9089909ee2a7871906de191c42441c5800e0712087c10f0b3a001c04b81c580aa05ce10285dd263204e404a410f80de010c2f3800d0bc6043c2a5836f096612e4226928f0a0605cc34c86fd23ce1bb49bb9393019905ce02185e3001a152c1b784b90966113494785e70d1e1bac37183b704f61c6432380cc821f00d4087817304ca040c04b87910652001c2ce80550bce178c10281c507c20edc1e282570dca18844468f8710b90716037800d03de07141b784b3019a19a427f41c580de010c0f6812702e609940878103012e1e442a784770652370c0ad877b24fe09940e281b9209d197e25985a586de153c307459d87e205cc13280970ad2010c6b8800700aa12a62ee956282e7025c2ee84a902e60b24166860c8953025c08189870ad2081417e84a88ad3010c2f186fb006a4aa4315854b264512a64c5882b000e015410288a5130a3bd46e98ef282e7025c0038055008617a42f385e3040a17742de8b7907be0fa437f82570dca05cc1c7cd7113e905ce02180350e32381c43e410f80de025c00380550cc2040c2f485e7040a177436188f111ee228c46e810f11ce05cc477832506fa0e3c2de8b7907d21bfc479825712120e7c472871f0dee0aec90f438f85560b2416082cd11ca30ac254890482e708141c781bb0501043e47b88a30956237400380550cc201b4087838111ca37241938172870308141a081bb04ad043e45188dd00da0adc47b84ab000e015433088ef021e3724472838125920f841f4813903de479c48380a511e61c8407287470ad10e061f591e705aa23ca037c007012e01bc02a838124c2010c23cc54f027224521c0c0430a9e0dbc09c80970bc60f1438c88ab1c0e19b41a6cc030c550b2e021854f0272081417e869105ee1a4c93083df249e05de38c8c3f0a55) (ReplayFast.packedGroup 6 0x16cc192837b1af64ca40ef4103808e06e4102810305aa099a081c04703720594037800d01a2025c081893d134e26841d484d1056a0c7c0eb8323064a06342de42b5812e260c15582b5057210e44b189b704aa2d52268c047134e0594a168043040a1774239847107ea104c268913a863f260c102837b04cf0bf42de41d7808e24f42d981f50d863184a4f89be8207011c0dc816500de50b404b80430bba0a541d3810304ce252c49c82ad03ae24dc116917b08de45cc1fa841283af025c023893902ca1b0c1678439064604e41a3834112b623842de872103f20dec3ee92b103ae527c4af4267852a011c0dc816500de003406880970bba02b44c78267063e10e409c930b04aa2284080431f852a059410282cf22fe25c42de822d04124492133c047002217745aa82d3087204e412a860f12e20134116814911fa04a485741038b762512037c00d008e034402185dd020601bc1338165037213045aa83f506de152c2a7860f04aa0c7c2de82d5128a26842ddc0ad1405099e081800d008e034404b85fb0b7617a44c1893d134e267c2d983a903ea0dd410283591f923f1c6ea81df060a099c6c145e986b20a3c7e445bb93420a3c10286ba80df040c006804701a2025c10285bb00de17a4312898f04b2269a312c625132a09644db4625840a18e44cf82d505fa26722f4ca11134218e450145bb80861a542ee8043008e05941fa86088207011c04b85e3020618b400680d1000e08149a180a12aee05944468f5f0bda3d62081c103008e010c00885bb06de152c2a88149293e1c9c312836507c2063497285e88c4b0e1c1c585e988ee38122ddc4b9293e06d2081c00d008e010c00885dd0b76040c3c28933060315440a4957e820716ec2298301069e003402380d10086141400885fb02ca12ec2f4836f08ca152c2a8808f0a9e043c08145e9801a03442ee84130bf60814312838d06ca0f840c685e90b79189689f8d4d228d17a617591ae8b7b26744e480ad128116ee006804701a2025c00385e30c5a4d0c05095770b750c0604b80470bd20fac1c583010b7917a60218047012e0d941f185e88bf7081403745e98a9a4b9421085bc8207052423b81028b7b0034068800701422a242ddc165111a3d72081d05520564bfc7d640978086040c04b83f58a9a12fc1b741b99286278c056899e812f025c08181b901f2010c2ee83f50b4313ec30443f58c46010c04b8103037203e41b785510a96153c046810f12ee043c23b85e70d36081481f82eb20c906e62ee81b907ea300c23c83e1027254b427f43f5812e040c0dc920307ea03bc02185dd0b4913ee2a7836e87eb0fd415141b9820613ec04b8103011a011c02185dd103e0dbc2a5854f0aa206e430785510a962e8416584770a5b413c28cc28f20c506e61328d91134626ac4dd88eb0222413c77b803712c6300c0dc833b133d13ee2ee8b55037911e62ee852d1805040e04b8043000e00342ee81030a9e15442a6805508f2183c3048c030c4618941f0809b037f1c640df44a98a9e27d223cc0430596040a1fac5e70bc6177439680490e22188c32842cb8bba314a081c09704ca011c02185050bce00342f185dd0206188c165824507ea0a0c39683c317960ed437d846707ee1bb461f860d0ac22a6411b8479095228742dd84d18bda46f2254c5bb0bda45f223cc20508f228742dd912088f308142dd913a87eb010c2f185dd0caa194c1fb83f3110212bc458437d851e3f6a18ac28f1fe50b2e02181030c46177416583f708f21822165c047001a032c15181650206188c18a81b5040a3f8c04b806b0df6406417582fd05950c56081862306de0c5431384c2862b040c1b78623085e12dc18a83e10e310c560218c030f2e4c2a166c8991171091606f80ca83af075c384895b0d46250a081c36f0ce2040c04b41bf8bce178c37182450dc9040e2f187cf0c51025e02385e7001a178c2ee80970c4a189c16681bf02060dbc39280cb0caa012439641bf820606fa180c65900850b36081809708420b342ee86250c190b3610280970c4e179c2f18b7705921b9414083df0e3106fe3ed8096837b13ec98c4103812e18940818042812f025c31182cd164e2de41ef85e30bce408437241739ffe05962fd894b118e029c4d340978086025c1b781038a9e153498c40979162179c2f485dd0bc618a41cb85bd012e010a067c945117e029c4d0409785920fc46b8828680df40642f68fe2808f010c00385e300de011c04b957701e212ec06780fd82e618a2067c5e300de001c0218047012e03c425d95770c59025e037809706de12ec25f84c10f664c6204bc06b01fa025c0238043000e00342ee85cb0a6a152c2a78551020605c42c081892afe049c0f280cf01423b0c016875107da11dc0b288ab17aa05dc0ac890711ba23bc34f88fe82ef1dec99e927f10ee06fc48d892f1e22249a0b2c25511f1033e2ee804301fa025c08185812afe01ac0378091012e040c0c480430aa2152c102803505fa11dc2c081710a9e14d4023806f0d86049c0b28b550c4200b454881590ef6134493f80ce82cb01bc023810303ca56e4021854d01fa50b404b81890bba104c2a885e30caa18ac3c084a88207010c2a6854f01fa011c04b83150bce00342f185dd03d64ddc29286e50b0e2a1c22640fd808e025c18a806f0086179c003800d0bc6)) (q (ReplayFast.packedGroup 6 0x1f522fdc2c7163117a62aa8e6a8b77041456d45b98756391a2b4c0131bad14b62f8952c879f123476043c987920f3a26ac61b2a4d1346082814a85af0d6416b44a9861e45aa220c2e91fc50fd61e083bb02910f6600385dd00aa03b43248608873700b40198037240616dc457437d86820bda0e6c1f911c223dc47f92c3121a073447d437b86520cdc4f8431fa5b60bda18ac3591716098a170c5dd1bfd0a1e17b869a82070a54102810280931bec024409786b2065a021c043012e15a213dc023288d09de4c288e7022e26420fcc1f503f223820acc27b18461a044eb40e5801a178c2ee836f00da011c13b406d890a0b841224047876a315a021c043008e0394165806c81cb05641b740478086011c03680e50e220a1c165836e8603138cabf4287850e0fc444342878b965404008800d0bc6221c1a38149050e30fc298428787ee15341fa836f0a62032c25e829f26dd039602180e50a9a0dbc2f1800d07ee12f42ee806d008e4bdc32a92db110d09ee3458c2284ef194c259865a82b301b404b85e30bba19a432880f5895e18b2072c0c500d901de259931880db01dc036833b01ca010c5c485dd1d52183a072c07700da0cec0218b89050d01de0368e1100ee0f8c18c407781ca178c2f3806d06da0ecc37286ed07760e7403b80431712025c0238007040a17743b480f525ca073c2c1858102b218b404f84c107ea21f430792c901d6124c5ce81bf0b72170c4d58a41129e210413b80ad1f5909de1768a9e837f0c544ce41598bba056207acb890bba09ec07a81598cb22a1a07ac007001a02843b48b890bba11dc07a836f0a9a183c964802d00aa03c4052831d0a6a0044003800d024e13d42bc81590ef24ca40c6893d06fa30720c6c5b503c103d62f18007001a0284037827681cb01b41ef831880ef08148e2406d812e001c006806d01ca01dc04e80a1096a03d4249947925ca2b141ef81be81eb010c0368007012e00340728077013a12d41b785510a9e0fdc5fe80f500ee010c03683f7000e025c00680e5013a12d41b7855117fa153c0c6838f00da001c04b800d01ca01dc04e80ed0022011c02184b506de15440a4854f0a9602841fb8505040a4b949278b2d0e320ad4561831f069e0d945d782e92b0208145d79045060236dc175894313be48fc70985a918d10d964c889ab129e279447f8a5d14c60dec15683a906c90c7e0088149001a06b42b0831f132226ac4f288ff14ba298c683837b055a0d96351872118790c7e1028cff175e15e40aa801d2606411215ac011029225044e089cb11de04a467f418d80ee010c03683f7000e025c00680e5013a12d41b7855117fa153c2ee83e12ac503b606082a280ef010c04b806d01ca03b403b93750bc6081417e827727b611dc2a8818d06dd09de102888d056901de076804300da039404b820504ee0dbc2a5855105fa11dc15a852d00ed0c0610282fd138e27841cd8a3a80ef260c48b807713490ad67b585ed1ec909de2f1818c84cf177432f83f71651072610282c304ae0f8415040ed81ca025c2f180ec831b12cc3164103851a4492076cd0f0c5d039603680470022003425780e501da07242328441241903b6072804300da12bc1b785510a9e0fdc00385dd011e0154ab18047001a0f841f893bf020503960088047008601b4257836f0aa205242a7854b0a6a001c04b800d040a1b0c17e847701ca05c40d1924f034a1b6c220849308ca03b413b843881cb010c03683f7095e0dbc00880470aa205242548007001a177407284650f0a063402a80f1154e14ca0c6c4af00860fdc232844106de153c2f385e30b6e4c641f083e90c420d9437540e5808612bc1b7854f0a960fdc04b85e70022001c00685e30bba026407283e107d20d94304862108c21bac24784d5255d040e230936481cb12bc2ee85b701d618249b28b130c423a32036c097008e010c2f38011001a178c10285dd00da0a8c39580cb07be0f841da83c300920be437683f500de0dbc43e854f060216049728a8706de154423b80110292153c1fa8e051286278c4e089f713be27944f889e103ea16cc38e868718d101be260928880db025c023800d040a03440378171020606341338983127a269c4cf88b503ea0ea42d984a1056e077c3cd93290e8e03940368917063e0ad44ce837b064a1f746f982eb1bb10c7e008814904da0c7a133c103008e0034068826686fb096449c4315938609644c242b58722242a0c6c10300de003402380d1008600440c681a3056a099e13382b8856b0fd4102899f13420b544ce83912aa60be20ebc28f1ffd0636006804701a201bc081817100220d840c6832302720c540eb890b02920c7c15a82678bda099a15ac00d008e03440088149063e025c4c1893d134e267c15a89bb11d616cc390826b19490c7e1028fdb057233d47da4315831a04e4006804701a2040c10283151fca0ae434289ba862b063409c810300de003402380d1012e0b4c4c1893d134e267c15a89bb1b7a0dec2d98721068e329447542d385d6099a0ebc00d008e034404b899d139225044e0898513ae0ae40fa83a90b660ab43909595265209ac3ee418d820601bc0b8800d008e034404b818d08720b3c16981d704ce0ae417589d5139227041ec8964857308141be8fe284cf0c5480c41d7930624f44d3899f133a258c4db81f50752) (q (ReplayFast.packedGroup 6 0x2043538a491476475c8ee4a499fae11bc8884a3b973615d48e9498f8bce00440f5813f09c9065602182ff0bc617744c781951486291c32d8a3b140626845da8931141a45e4481c04305fe0a344814a478022178c2ee82a307ea33ca51dc1951486263c2f185dd1476196c5124a43808600449bb8a41a63e052251dc04306b20d6c88990fb1fb20a3c23889a6944b010c1ac835b2231016e2f185dd0546219c96d805b0ca1255e02182ff1406178c2ee89a10cb62ed405689039fa640345cd901c832b263c02182ff0022001c00681950316240c2c58a0c87bb0f744ee490380860bfc5018011001a07ac0038c1d12062684056856112ae0c744ee812907ae2e6c7de49579406268405680430bc617747e28ff702520a3c4ee8b0b2039240e2b0804305fe07ac4338a3113ba0f5c05b87dba5ca247a0caca2503d6263c0ca88d1120628c400885e70ac21394271854b00860d641ad91131fb243ec18589e3128610dc05489e10fb622ea481c8d103d6010c1ac835b1fb243ec185831d037123461ac804306b6424a0cac1eb131e240c9888931148e255c05488d1032a02b44d941958bc61774151819525ea56e20cad2db10ce010c17f8205058e016c14f81951bbd240e4c780430b16240a350c6a1135d28c644e8458920707ac481895702520c744f54a25931e07ac4ebc9c90086163417f8011000e00344ea8a0d183a275c51285770aea432c38f900a944b28942b9901703a6434a512d01103a6433a4ebc04305fe163450689c913ae424c97f8fd893af275c7e8871f2119275e2b8908b25fe3f3a4eac9c900860d641ad8bad21263f64aa0802320752726021858d05fe43cc50689c786b2529a4c7c043001a178c228898f0b1126666d3830b0d662d2a4cbc1b502ca3bba4c7c5e3001a11344c78932932b1bc4771499198b2278a4c7c925130a262e021888e930b177462684130bc60034228804305fe0044003820513f6062c501898505fa24ac4e184071412133c503831d022e38144ee498580860bfc2f3801109f21384503854f063a1a5c4ee8ac51c0a09de088891e84b309dc14182590af225f650381171385088e111836e92f329cc2038a2e92ef001c2ee86090c1e19240e480ed00a925ce2ee8a8692df12c44274961934e26bc20389a2929f1574530494b80861c4a4a2c575141924e62f38011001a178c54a84e49263010c2c5492f9406293c3638a4c9257081417e804305fe23ec493c5c3138524962f3801103e61494491c185029524861dc8714923704249e587de922b0d7416d491388fe0dba488c4c101992436083925e92170c34948490980863b5212dc25b02a12416a3d81aa90e30dbc2a7855510e123ee1ac835b221d23e605f805491ef3d240aa906e9123042444848e7a44a458a472c0430be64b52470c93311bf185c03387c10899237602185f3127d23562f986711ae922f603292d6916331040318be101960b1465d48ab8a4e0dba453cbe50a52176420b408b86be022a3b4c5f327b21da2448c0670afe2242452cfa900363ba2045c5750115228638b829f0cb5223e1ad94268e3f0d6c97f42ef85de3482369c6d30042006478e46d39f06007476e44218842104a314c4870c362f5c71586671d7e2c24369862908ba1c7c7114793851e47cc92242f585ea0db237bc0eb197d070e37b87930385222e19b815c910f1b04725854f02991e3e1648e9483830704a25878e9103005c113822904ca0b7c94c487987ca122c5f0858890e745b42b8916490d311cc63994e090bb13c46d0485b861a0d6c8fb484780ce04243c248438a1e5082420c511026920e62b09268905700940614809827e07b23f0c3b51d491f5629c93368f930d1c025816c8f670d0471947af8b66077a048c0911c891e5e2d981dc8f23018c068478197ae1dec23392948ef7184c70c45cd88c21732061c40101851dde14689108b8b026404d82650b891bb6238829524cd0feea61873f0fe6103405683fa8dab2e54334c585035913762878d4a89b7447489b84db0be2489489944db89b644c408490e089b7438489b810509b634142f884dd227e447c8209099061a0a3c11a866923de2b2226ec5f1223a041426d8d050bae002c186942124ca08d426e828f283913763e987771ce6389414790470dda1cfa26dc6d50c2e17cc00891310016004c2f584dd09b64f443b4c4150e3f10a41b746d58e3e517481f85f3086a1b5489b8513061e33c489a8747227251c443488630ecf1dd43a8cac902651c7e21a871f226a1b542f9874722721d4423384891fba44dc3b0c35f26a11d462f98747227215d421a86d5082e14141af87e1226d1d1e00980112a6d1c7e5d885f327d610d436a8d4322722a9c7ee869f207d1c6618581348e13006c9e646f3852a5212376c11302520b6234fd32d06b21a7c3e646e5803a3c2236ac00b0da912a618584a88db70edc06446d5a2661d9c89746bb9b721db4ab9469f8f6e53820ebc69f03ae3faa34fc28d052a459a34ad57102a119be33793468d17002c0a646738c6a4a0a160c2c1058a4fc2334c13324da08d21bcc3af0f910b4e0838e1e81730de405c42b985a60ae21ebc65f07ad0f762d691c0865b0cb41ee40b1803202c226ac5d909a9197e093949682b3139c0ac46598a7a38e20c6c3b103190476273811c8c7317c462946258802) (ReplayFast.packedGroup 6 0x10c17f89dd09520242095c04305fe28641418045012a162c5069179176a18dc50184b31421025600685e3117a11fc25d80cc8123429c02dc28f040a427c847958d0e76008c815404580860bfc0088007001a011404881eb1316062c60e818513ba04a402d82a313421d3414a828d2b0d016e022804305fe001c00680111316062c048812b03d630740c289dd0252016c1fb89fb012a11f41b7854f03de268496d83d9073636a478341ef80860bfc4c58007001a0114008818b012207ac60e818513ba04a4411830d214d0616048831c8257024404a804500b6010c17f85e70022001c006818503f207bc262893909c21584ac4896f1316062c5048c1d13fe04ac4fd853d0b5e128c84490a71f7238a414683150ffa167c41b412b8022001c006812b031507be021858903de0044022818501220bfc18e845b11a228344ee8a0907ae1cd43a5830d0aea437222dcda70d6624020f7c011008a0614048809500b6010c17f8007001a1774980841505463784389831d08c6400c0f7818b1342369c41141ef8546024402288d1144a0a543504091808a0044491805b09020fdc2ee8dff0902016c0228011012205240f783e307c20fdc1b7898d0a9e116a240c05b008a0044048814903de0f8c1f083f7000e081412b8055096a0dbc293854f016f14b424a409180b60fdc0228007012212d4259805516520cec96483e32a01024602d83f7016e0dbc49285270a9e024419d89f4812302542f1800d00b6010c2c4844f06de153c2a583f706061414022846705fe179c102831907be0f8c22d80911c1608dc17b869b1256281422ed2630465116e0228007040a177402a87b0816f011400892db07ea07bc71b4095808a025493b848100b624c402280b70962001c25a8055012a08148fe86f1094a49dc518845b08ba14144cc44a580860bfc79b8f1717363cba240d2db00220fd471b445d80b6025415180b7090212c425a828312620114233804305fe28c422d830b13ba195c47d40b7812a0a8c02d86490bba02dc1fb85a0816f11744e4804300b60254a468045002217742488185082a30d418e8de11332118c8604095808a016c008809508ba272405b89231156124222ec05b0086179c0088abf253a124205bc09500b6010c17f80b7061605e422e849106de148c4ea445d80860bfc05b830b02f2179c0088abf13a905e618e89dc825728240958c1c816f24c402182ff11a22684506828d1f7a3ecc2bb8fc4812b016c49880450086179c00885cb096a12c404a80b7148605e461b931f08b614c455f89991391116e003805500860bfc008800d11a2371c1eec18b13f600cc45f4179929602de02d84b31262010c17f85e70bc61774329849702f22f9418e80b707ae27744cf85b3094905e64e4893100860bfc4c589a1051e240a05bc04305fe0d6422e4095808a016c25a80070962015425982050bba07bc1f083e30129011602d80110bc617740bc937724ee07ac022813f257e02dc2f484970966194a05bc17926ee016c0f5813f24ee02dc22d83dd06de253488343dd808600342f193d108fa15841ee90f721f6129487c829507dd0f7602182ff051a223c4d0417987ba05e402d85dd05460da4324894f06dd0f760bc80b700b6010c22d888f00860bfc4d080cf051a12d40ba8939141a0dbc87a85510aae0f7222dc0b700b6010c17f8fd91f920d6c4d0828f1fa611f40ba836f127228342a885571fa20f7650484c7140d05e605b805b00860bfc2f38011000e003449883dd1316307450689a103ea16a41d681791f9e3f640ef8fc91baa15c42b39329051e4aac7e98abf08b617a41fb8fcd093212d425989fb0fc622fc508841d1d3905e61ee804305fe262c02d8179019d16ce1ad828d1fb10f764c583dc894b010ca53445b890217a21eec2a30c66016c324804312620bfc2f18205141a28441ee84530b2212940bc88bf272e217c406845b0a1301ac75d43dd80860bfc02d89ff095e17a20bcc4b50bd102de02d804305fe0d640bc89310bd212d41ee80b7123e1424067886725c9142602182ff06b205e402d89310bd212d42598a11095e27fc1ee845d0c6602dc48f88bf0a124ce44c4445d854611721eec05b02f217a425980110bc617749bb927703d60114329813f257e125a0bcc35900860bfc02d85e7002205e40f9836f08fa0da422e417986b2016c02182ff0bce17742c485b3141a0dbc29a85510aae156c2ae8a09140e105450984c7092a18cc1ee80b7123e4b9c0bc869b0d0e46a21eec35900860bfc9bb81eb008a286409383dc8bd317741b784910aa2156c20a45b3808600342f1858927a111760eb89a082f3270c4a0817913a50c7e1028867063d016e4c5805a832b25e431d896080b7065400685e300b61134228845d02eb010c2f380110b1207cc1b7405b8086162c021819513ae016c0ba87130aa2376c1b7417580863afa02dc19513ae154402182ff141a280c008800d000e263c60e85b31432255c1d882a325b6016c31989dd0bd2227c3ce817502d517a602182ff141a179c008870d25021b1418686a3142a43cc50985e909c505d609388670762010c17f879702ea1f6a4ebc1950022263c2f384e513ae054419e800d00860bfc0038c1d186a0c641df8956931f07ac02182ff126228340ca898f26ee286450185dd027e04f420b8a0913ba)))) (q (q (ReplayFast.packedGroup 6 0x55745048abf064604e419c90e51426127c0ad89c280f7010c17f805b172a286402785dd0bc601b432d8045091624c450685a7134221241b78535075e194c319807b061a0c14116928112d2226c30192bd0d6a284a03dc04305fe016c5ca8a19009e17742f1806d0cb601142458931141a169c4d080bf117e0ac44248633014a00441bc89c90d4621c4509406d80b60f04036812703d901b602182ff00b601140638a03017a22fc25080a50022001c006806d02d25574459818b027225a450982bb115101b602182ff00b601140638a03017a2e5450c804f0c660294008800d13ba34f4036836f262627ec03d8a090e1e204c0c1407b80860bfc02d8b95030a2862036c04305fe016c5ca8a19075601140638a03017a22fc25081fb0b62013c2f185dd0ca21c7431980a5001a12f425c89fb089a27fc4988a0d0b22215c3ea8547141204fc479405b80860bfc02d8a191d7e010c17f805b143200440068007183a013c02289a101a2032440f848b0c8a0fcc498931f0e2e284429a8a0d13ba0f841f182b30b5201b432f812907a61544479406d80860bfc4ee89a1075a013c3198045014a0044003800d040a07843cc879b0efa1f1c14c8305045a25a44058257164a062a02dc011001a010c17f80450e06016c03689dd063a01ec068881f06de03cc504814b0aba127a079c04f008a0dbc02182ff091624c4506852521cd01ee008800d00860bfc0038c1d008a029402d806d13ba0c74093818d0f321df43ce83b10e3a07d40278205077630d414d83192a0205041f48139067225a40c58a1313861524445832d1c9e00c44c4891f117e0234140406d801a010c17f8703009e01142f185dd0d4e1a8c5048a130a9e01b41b7405b8022003402182ff000e30741d885b5009e18cc02280a5040a4a0444f879d031a077c093831d13ba04a418583d311e644a42a88095048a0a0c3e4819712d2082c1078320809f011402182ff0022013c504805b00f61c4c50c812b01e627740a886a7218104ae02182ff0e2628640278a090256127c35381392aba2772095c0430e2601ec17f8a03008a04ac0f491b114322ed431a84ff142104ae021871305fe01ec501805b21ae07b41e08bb481db086410d929880f7010c17f804f141201ec4ee871314321a9c2d6871d025603b402280a51bc227ec29c817512260dbc49881b3093212d425984af141a268445f8a1113fe09dc0fd82bf0b224cba0bac04305fe277402d804f0bce00442ae8555029a13841eb90dd21a216244a2412b80860e741d58715143103b602182ff00f6284c09588f3009e28244ee86a5065614ec022801101da054406380bf134222fc0fd817503660ac40ad891302f2270a0d9c04f00860bfc2f3801112622afc23e89c882f3155c60d4175840a44a4147915882b71c8417582e525d903b602182ff009e282403d89dd0d4a0cac233805b040a0f5c85190b321ae43746fe828f0f6a1ee44d0884b242e03b431f82db117e0b941aa412b80860bfc0278a0913ba1a9429d805b002208140a9814d07ae428c85990d721ba37f43dc85ed242e4eb42cd407b80b6010c17f804f141201140088007001a081403d80c7017e0ef418e89a1117e1c5409e82b11432062c38e83af0632540409c833912d2014c509849f138600c40d982e51e4d01ee027807b010300446b2831c80f7010c17f804f141200440068007183a16bc02d8045014a179c2ee839d07c20efc1dd81e11432268440f80c90f3a227c18e814b02ea202c2728a0d00f6156c2ae860e80f7011402189130f7a2724040839b051e143c03d91150aee474202dc04305fe049c02d830b02f103ce00680d107761caa02dc127009e01142f38011001a178c02d80f309ca04ac2268d3d09760dbc0ba89848257013c00885e7024e016c079804305fe28240228007001a244c0f9818b025a05e2079c045009e010c17f8a09000e00442f195390e69016e021804f0bce004455f89c8809f010c17f805b134201142ee812b06de013c26084bf01e6035e0e4860c809f010c17f804f1406016c4d0925b143201140528011000e003469e80cb117e07a43f2813f09fe25a40c58a11006218d474e404f82560dbc24c804305fe016c4d0925b14321c7402280a50022001c006891307ee12d425984af11b2162c4fd88bf142227fc60e8a0d03f60afc2c885b502b623cc13b932f01ae15143af8a13265204e40c68127009d09de2f182050a11056e0fd8547006617249248b0e8257010c17f805b134215442a7854d12ee010c17f80110aa2016c4d0925b143204ac4ee81850bce17742a5957f09c626142c5412b80860bfc02d89a107762f0c095872a80b70114052804305fe0044003800d0bc60a0c02d931f17862864068881f0192307404a83f70a6a15442a5854f0316281c509833702560f7c18e8127197a14940c6848f0b121e64227877d2b6609dc0ad412b8a9e0fdc048c5dd2a02183a02dc283008a010c17f809111e6154402d809510120dbc1e2812a812b207c1b7405b80860bfc04888f313ba0a0c022800d061608b402d8969027e0d1c40580c88123010c17f89dd050601140088153012205240f48715143206141b780950256162c186847d941a0e6e02181ef051e478c2bb911683df0a3c8ea418580860bfc292854f0b12284c50686a3220e46e42ba91aa8123) (q (ReplayFast.packedGroup 6 0x179c008822282bf116c7858f0718563c1c022817103063c4c4b3899f13ce250c28a83330516553432c40f1800e01642ee86f10c1e183425980f0819f001c02c80cf0de2177459484b3063a183c078c20506de1ae40c182fd1be9033e2ee8095082a010c2f184b5240604045aa83e3092a1c5c32940958bba02542d282e1012b0f4404a8007008a010c008800d040a1774067836f096612bc25a805508f2182404e813904ae0f8c1f581f106ce134a067c54b0a9e14d42e5831d012a001c02281710086179c008800d040a033c2db802d00aa0f64078806b036621ec0f883df05ee1a6c38081cd230a11dc0c58bd502ee057c54841cd8bce1a6c022801103122fbc04784e30a66281420281cd03b709642bc89ab022e26720e6cdb70af2277c4f0837b094617020d9c0430bba153c06785b70c1201ec00380950b960154078806b04a60f64016854b063a179c008820502d20d3c0d983df05ee1a6c38081cd26be2fbc27182b506ca056467f9581286253920e6c54b0a9e14d402281710086004400681a508ee062c5ea81cd02ee057e1bd815e836701140218011000e00341b685d507160694050818b8f2a148c6f84169808a004400681a3078e06ca067c54b0a9e14d42e5831d012a010c2ee83e107e24b6c0c2834103e21c5c12a81010c12062c0c180e70cce152c2a785e70d36172c24a80cf0a460ad2073c9a311d600cc45a40cf85720b540674095863a039c2ee816906de153c04a956283ab36bc47841b3838e0db204ac16906de15442a780e7012a0a0c02180070bba23e430481db036601ec1e341b387be0dbc2a88bfd005a08141dc82f706de152c2a8854f0a6a029402281710086179c008800d0d36073c38081a508ee06cc262857f08ca07341bd815f03aa1de40949329275627da0edc16906de1544003805901ce094c5fe88f9005a152c2a78535014a01140218011001a1c5c1b6837103b60e1c1c6838b034a11dc0d984c50afe11945ea81e1039b23fc0ac81cc83c301140b8837b03aa20bc094891c83b705a41b78551000e010c38b88f9012a0a0c0228011260e06cc0ef857f264e123a0eac011000e00344ad894112a2257408b85fe8367010c00880070bc614cca9c858481cf01140088007001a0fa40c280e702d20dbc2a8818d91f22ff426940e7827206cc07388f1030a23cc4fa834105aa23ba073c1390bba039c30741839b52378c78340e7830a04e41f483e1012a0a0c02185e70bba0d04304805b173e0dbc29a854b0d361c04073818b030636da0c5c3e9008604e42f3869b0e02061419189f113ba27044fb89e513e60dcc34386c70b3207520c1c04312fa060c4e089db13b20c2c18686c721b9060e16a811713c9039e07389dd1386281c08b8e0481cf010c6e0835b216a055482d40958306268c04a80e7036623ac18e899f04ce062c1a08185133a0b544d0418b8086081412b83e307d60b3c1b388b5134200cc6e0415d830a0ecc18b40e78306268c052804502e2001c01680e711f223ac49e854702520c744cf4129875204a40ed8e6681cf001c2a8836f096a062a04ac50508ce025450e82370cae060c4d185dd036623ac07384b50b49039e01b8547064e029445a84ab0576039c3b1877d061605720c1c0950a0a119c00380c10306195c50e823700ae06cc6e48da88307060c2b080c1012a14142338045008606340d980d70de237049338f2f0afe494479840d7840a0b0c4bb813904ad025604a818d01ae02540c181e10916001c00885e32a7203040d98f2d03921bc20f0c56108ce010c2c281df22ee534c8b741df8a461ef20c1c0c7008a00440c19306812b035c02189a3012a0c744cf81b311d6077c3de848d0a9e1c4c4dd89bf0d46416485981551e69077e8548f2d025200cc49e80bf116906ce2a887bd0a61025606b8043012a15440d987bd2a7e268204ac0d70086001c10288f917fa23ac04a893d03be42a48bb911f1f1a04a4136929083bf010c00880070bc654e429185851366056e439916281af056c01680d7014a01140b88043000e06344d089a3036623ac47c8547012a24f431c8921137e4eac3cc87f7083d061602181848367029402281710086001c2a8836f012a12cc25784b503ce06740c389b700ae22d41b389b3122e1b7c1a385d506e220d20c6c007018201540c5c3d100ad056e0ad81698b96120c298415b863a010c00880070bc60dbc2a881692a72148c0ad85850306268c475899f1b5200dc0198963116a0b3c964818587c20fa41b341838086031c67b416986de152c2a8854f0bce08140b440d7863a035a0bad56706dd035e1a7815b01ae154429840d7869e056c0bc817506de121425984b50616001c02a85dd01ae267a0bac34f02b605e42a7854b02ea25dc4cf417582ea030405f88eb025224f20bcc04306b643220bac5e7000e081402a8169871e25dc4ce869b0b85056e02280430022001c2f195390f7a148c2c28551063a4c1c06380bf11f2268c475899f116a00cc6d4414b8086178c2ee8e96808b010c447804482570e4c08740f3829a22cc4fa407b8c8a1c4a036c80b0c1d016e00684b31221013e2d781f503c21e64994877d0fba0b9c2254045809e011402182ff0bce00442f182050bba016c5ca8a1900da2684424865b075e0dbc24580bf0a6a24c445f8a0d03f60ac403d89dd1786) (ReplayFast.packedGroup 6 0x181c23180770ab60144a71407794ca279c021807714121b2c8c7830b21b901de53285a713ce0eac02281710086061c22d8cf712a642cc0ee89af051e33a2038c4b1008a010c008800d040a06ac5b6818507d6095c218836e809f00cc1fb870313ce12c46f0836f08c6156c2a9890114a2013c49481111b6e4162027c04503260624504845b1b16254a019c04502e20254019804f00ee0d1c405831d01e204745bb815f025e288c4668a731466264c253871d00e205dc0ce819312a624a46ae859f07f20f2429a80a5014e039411c4177868e202c4668a3300e21c7425381fb14ca169c4748382825f2ddc2f385dd068e202c20a801102ee27dc51f8a2f11b6266c251853900e204bc2728a00825f01140b8819d0326257c49a85af025e36c41fc417796ee17741a3880b082a01140bb86a70e9206340c9888d15163e3a0c6c6a716ee08dc02285e70022139439a818d151622340c380e482ef16b438e89df117627844c384a303f601c4474817682bf01dc019834702bd063639a86a715160c2c10290a311ea435a08ec03300ee0d1c08e815f82d60c740198077068e202c02780950086179c00885350aba07cc2ab84631be2306c3a48a23119a29cc5368a51139e299425581fb0e3a34ec2c785a70fd90476078803300ee0d1c40585dd012a10540228007001a178c5ba92e9030e064c91380c9089e49d40b540f1863a00cc03b83471016013c04a80430bce001c006811d01e24bec69c816b1d0a2dec34d853508c61c043a48a6f14da273c2858b6e823b0c740198077068e202c02780950086179c00884af06de14d42ae81f30aae118c6f88c1b0e92299434d8a23119a29cc5048a511d3212ac4fc40f1809e179c04a85dd063a00cc03b83471016105400880f102be139c08e84e10e6a06342cb81e10396230445d84a30d4e0eac74f81b283c31cd44fb830d039b0c2c86041cb8bce177420a801109ce138439a811d039a27744fd83ab039507360fd811d094e165c38e85ad107e227c2f385dd082a004427384e10e6a0e940e589df06b616e20e5c5ad0e3a30ec3fb84a703f6165c0e584630365072e728802d084506ce38e85ad107e227c5ec870b29b643020c6c04f0bce02542ee831d082a004427384e10e6a04740198077068e202c02185e31436278446289ff147e12ac35381fb13f21d2451b836f0b0a244c1b489a50616208a0afc03300ee0d1c027815f1d0a298a0afc31d006601dc1a3815f02ef3a144f2415f81e202540198077068e1a9c3a4816a81e3013c04a831d006601dc1a3880b13ce29cc504838301af233451184ab146601140b88205023a165c06b899305924a9c14085bf072e273c4948be914dd035e38e81fb008601c415b83751f363e2c7ce8707060d01de4fa8b7b0065013e019804f00ee03062ae89f480ef00cc02780cf07c2001c1b781cb02d9013e019804f07e6157402185dd00f61822027c033068e172c0b54033818200cc1dc80ce8067030404a85dd009e01dc25a84150bc60dbc0198495008e503a019c0c102ba02541a78033009e081403b82cf04ae03c40038bfd11f2116c0b484632146243c7bd40c18066013c1028077059e095c078804500860044003800d0bc6035c18e80c106da057c47c81ad034637c441883990c5d05a618e845b040a155435c82fd02ed057e16781f128860a7c0b440c181ae01dc25a8033009e081416782570bba025420a8045063a03041ec8609078e079c333849481830c741ef80d700ee12d41b78033009e081407885dd012a105430185550d720be40af80c125be116c0bbc2b519fe37bc52889e50d4e298a0afc0450bc617741e3865303ce125206bc077096a0dbc019804f040a0b3c12b80f10bba0254022804300220034a468f0d0346033c1ef83bf08b601ec389860902be155435c8bef05f233fc50282b513ca0c346f740cf80861c5a03bc033009e001c02a92c907c6010c1f58367113a0b4415580d70e2e01dc0dd80ce80ef001c02a8011001a01dc0c182d507b901de330899f13be23c44ee89f7117627bc255832f07420dcc31b927c8067013c04a8043000e0f8409c833b030a0d0438b84630b3a17ec03b8055019e00cc0c18f5506b62772019c0e702ee277c4788033117505de330818d1202228c48388f3056205da0c6c89900660ac45118a2913f605de1b992ee819f001c02a89c1138a23bc45c8033030501de0278077012a04e419d804307c2061438b846306820fc41028255020202fc22d902f21ba428c17480ce82bf01140218011000e003447c848b0cd101de09c807681e317740bb95670bba179c04a804f01e20cec1a0815f00221394022857f09c21054102849106de13e40c681831be906360c283e9008a0044003800d031903c60bb8011012a179c27280450afe013c2ee8415000e16dc02a8609096a03c20bbc04f012a001c2f181390c0605dc25784b500aa22b20afc095009e178c016815f0272180c0bb8c0301e9057e00880950bce1394022857f0bba105430484b301e3199c24740cf86b6270a027c31d012a033c07880bf08b607e406084b5014a001c02c85dd082a01140b88043040a183c0af81d502ee062c39a8c2b0e960c34194853d1c6a431c86e90a30a1a0c241ad823d12d6258c49b841b050a1b9c027880f0aca13bc748418b92ea240401b8a2282ef))) (q (ReplayFast.packedGroup 6 0x4ac42cb867313c218844f741598cfa00cc022817100860044003800d0102054423180f108b64374859835b142623cc50489dd183a280c5f885ab061249340ee414b80862eea079c0f306dd0506098830f0e99029e019800d01a208144e087270372029a098c9bf13761a8c4cf411d861e03d617489c081e703d4079804307be1c040208033008a004400682050bba047413c85530a96222427c84d102624a842c281ad07660ee422d84632146431c461902e826303cc07a8045023a152c26883df07c60f840208033002200340e781a30fc20ecc1dc80d108b6118c07f81651f85047602183df0e020f8402085e7040a0a1a07ac04307be1c041f080410bce08141b780f5077a01041e2813108c600cc2ee811d00860f7c1e08765008a0dbc0f283b703ce03cc38083e3000e00342af8055111213e407f860912e64a8431185850142377c01985dd082e15e427a8077142e1cd44f1899f13c210dc0f7413180860f7c38083e10082179c102887d050d047602183df06de010438083e307c2081412b85e713ea03d62a9828681e7010c1ef870100820dbc078c5e70aae1d0a074c55906dd02fe2ae836e816f01140218011001a0ee436a40a788823eb2038c5dd0066104c0c189911e15010673c82050d2200cc02280430bce004400685e30e020f7c1f58399071a0e5c0d5836f0a9e15742aa84e108ee1614226862102961c5415081b5037e238c83e4033808a004401980710272029c02080b7017e178c25980f4817f029c0208007017e010c2ee8623072e1c04074836f096a01540de40e980e200cc008854f0d7902fe39280a7008201c409c8033008a004405bc36f0a9e07dc26840a79bc201c2020c0710aba00cc02280430022001c00685e3008204fc1b784b3095e12d4053809b03461c94316838d01e1029e038855d06de12bc25985e3014e0e5431640a780e204e469c855d06de12bc25985e3040a177431680a707020a02053c0710aba01041b784b3095e02dc019813f017e12d424c8141027201ac0b7802d059a010c0fd80a7291a03cc15f8665089203a2079ca5914fe289c4ac8a390e3a16d447440a78a0604744ac80a7136d02fe038855d00820dbc25a84af09661264019813f024e0114021800d0bc608142ee838b03260d9c4a38cf7073a0f8c1dc8653103e125c294860d1e0600b49f981cf00d6047452c8a7f144e29dc4ac89b711a614fc2c7871d0b4e07d428e404180e215741b780f3000e02fc25a8057095e12cc24c8033005a01c4093804502e200442f187250c5a02dc1cc8d0f0f1e01ac1ce81e5186a05441df8041023a29a453f8a2712b226dc46985390e3a16b4053819f0dcd047646b866510be103c40680e9118223243a288c481e7001c05f84b500ae12bc259800d0bc6081404d87250c5a0e5c09840bfa63a01c205bc4af096601c402185e30e4a1a3cab7407182ee01c400380bf00b2095408e80330bba02fc21580710b96011407981e3016d02e60ac80b9139505d65548faf051a415a079c0f30066001c03880bf00b208141ec8237023a17742158467008a179c008800d09a20524282854b0a4a0c0ca80896d07be068c69c869b039e023450281bf08ba170a05fc0f302ea01c4019801116aa02fc0a489f5067616da079c11d0b9601c401980450022001c07985510a4e01540c685b7067605240f182cb0929063603889f481e701c40198045002205dc07984d082ef047403885f7006505d60389318825f2b5c0d6411d80e217740ba411187c60fac1b340f196f20f8c1b3407189620dbc1fb8033008a00442ad931309a20794a80803300224c4c2a9820500e20ce409582f680f7010c1c3836680e30fdc0088033262601142ad85bb09a2079403d8071030a25b203dd2db063101c62a985e70d3600cc02283f70ab613440f280112626010c9858b9f2aba0fa4380804f809e02e403d807100a2147c4ba40b982b2308c3418a5c80e3179c34d807100f7179c34d8a09093e23cc4be908080e3010c102835b04224572028c04306b64792027c9cf1386272c4ce854313b627640ac83a10b3202e2019c31d00660fdc02185dd00a208dc02781110ab2118c03d860a809f00cc6f08051009e00cc1fb80710222313407884310239044635f803280e300cc258807106de10c4019407180a227c4027803309620fdc0228171008601c4478836f0aa631344f2811d0d662e544fb812f13ba057c4f58df103120cfc48e811106ee07020afc6cb098e4772097c0450086179c0ce81871676288208ec2052166428c11e8f12812b116c8604071806612c437a4051806612c41b7803307ee01c44b38607012a118c86089f7009e27c42ad805111e21acc0f880bf018e22ec4cf82b10c0a27bc31b84ad1d550256258804307e6014438b4071809e00cc25883f7008601c45ca836f012a430462680f18ed203961858734812b118c3538607130101c6027803309620fdc0218de106de156c35990c108c61a9438b897b00a308141f083e300e1013e01984b107ee010c102804f14e60fcc6f0871700f61c4c1f083e300a225d4038c43104ad014611b9346809f00cc1fb8703009e3784231404f80660fdc0288975009e12c403886f500ed01c6532804500860044006820503562cec5b689cf07120e344c98a6f04121b148af4051809e00cc1fb870300e2) (q (ReplayFast.packedGroup 6 0x11b44974077840a01dc2f6903e80ef19f40278041040a0bf403b809114be1a244e54091809e19f403b8095040a0bf427882ef009e025409c80910d8102562f3801109f61382048c0330bba15642a784131bca464a03bc1390635013e03b831d008a02441b78077028e078c0208033008617745ca88b32aba291c0c283391292179c34c804e80ef02440208033008a010c2f380110bc608142ee8077024e078c0a6836f0a961a5c5ca82fd148e02e432d8095030e02a40a5805102620d6c8c6828f23c102a6021905721063ebc42d9080812b08142f3869705fa02e423b817480ef0254048807706de01140c493410082010c5ca80a910fa11dc07940a98bce1a6401985dd082e118c54285530e4604a40ac812d141229b453780a7939e1a0c0284095812201dc1b78535008a06249a080410086081417e810f0cfa13e443e8b9508c60254860830b0319025647889f113e627dc4ee891d06f6080a03bc041008a010c2f38011001a081403b82fd0d2e0dbc2a98095167606aa04ad553166901de04880410bce00cc0228043002208142ee836f172a035c053841709ca118c0c38077012a43042a980e5256a03d407940a78a6a179c34c8033008600442ee8b9501ae105c2728463150a06a4391809506f629b45378a731252273c532868310c902361028395011a064204ac0330bba105c2f386990e46285c0ac40918082011402185e70022003404881a5035a33dc0c2838b166a0d9c34c83b907660524053836f01ae0252053c0330bba178c32d800d01a204c40538141061a16f408182951bf102460208033008a010c2f3800d0bc608142b080a910fa3aa41b7869705fa02e408e817908ee064c0d985250b0a11345d981b9077602420dcc20505fa076a0d9c31d023905e618185dd00661414022804320ae420c1ad930923ee41e43078faf0a4a1fa43c8411d815221f402082050bce1a5c17e80b920ca0104054887d002205242f38697040a0bf405c804508ee064c0a5820505fa01441ad811c829725f4479411d8086081486d811d22b903ce2f382050d2e0bf402180f31b6e27c44f989dd13ee270434186c7210503ce2f386970086415c82d835b165d02a60208045040a1344054814b063a116c0bc846301e640bc7bd90a3069e067e010818385d255520bcc045008600440068b7303461c5c1ef81ce82970114268831d0295057e10282fd0066177420b89651b9e170a0a5c0410152011426880330bba105c008800d040a116c0a581a3030a2dcc231836f218e40bc851855305d2555c6f2414b8bba179c22d8041015201142688033082e010c1028193038e03cc427871707c20bdc34c812b02f2249a095c033040a26446f284d9194d04a601985dd082e081451640f38bba116c02284d10066105c020804308c60dbc86390dd0aa60d6c49789fb080e2822054c04509a2179c00882050d2e138417e80a9063a116c079812908c643446f790d90fb2272a094c0450326081417e80330086004400685e30daa3afc22680d1011e0ad40b292cf194d02a602284d1063a0114268804308b603cc0e7819307be0e5405440f3840a0bf40228011001a068c5428b7308c502a6054871708c5035e01985e7002217742a583008153010c10290dd21463dec1ad826d1311010607980cf008200cc02280430bc6177405481290306035c282836f0a9a1544209812b03c6291c32d814b200646648dc91b106b621a20a5c0330bba178c32d81d7026104ae2ee80330bce011400882052afe138c0c4812b0296179c34d84771b6e27c44f289c10d0e4192095c9f5025611dc827412b840a04ac1be414b82560bdc1a089f481af067c094804108c6060c00885e709c200cc2ee8417015203cc0a5804500860dbc0f880d703661a6c0dc8189218201dc07289dd13ee27940af89ea80ef01dc53941b9808604ac0198045002200342f182050bba06ac2c282f7089a0d04310860a8367010c380934f07322a1206bc463008603c42ad87010182168c3a48399072e012c59f8a0913ce2944539897301ad067e0948a3506dd060e094801110fa060c968814c830704a4020887d08c64304094804110fa118c01985dd082e010c44480f3029608141b781830aa605640bb8de5061644a4175918a831b00cc2ee841700861cd48c7835b1411060e01985dd082e00441b7855309f2155c0a6815902ee379401985dd082e081470282d505d2460c5044177a18e0c2c8ba41598066177420b82051382264483782e9228504a6079804106320cec094836f0aa627d2094c0430bce0fa419c869b0e0102a6079814b0082011402185e7002200340d183990e020dbc0ac887d0d3602a419c83188153010c0068011008a052c0d183990e02179c34d81590aa2153429a867d006605dc0548183031a04a452586a3149d04a601985e30bba04a405280ad02620a7c98282a2831b256c351895e82530e7c02281710f5e4934094418394261a8c50c4129808a05c40c18907025200b41c7418386561ada054c043001a0044022814b03460e64380867d006605c44f188f113e227744fb89430b620dec0548e751cfe1e62054c9430066278c05280a9037256e445d417780220524021800d008a052c0d183990e0207e4019867d22d607344f188f113e227744fb89e513be16c43908bf1074a12744368877107e) (ReplayFast.packedGroup 6 0x34019804100964bdc026809105460594053c94b036a3ffa048c033008a010c0088007001a178c2ee86510caa219c1e183670e5a068c97481ce809700cc02084c300962ca2038c67100810146027809100a2010425c84c1097a172c999866d001a00cc065804305461c4c0b28fff001a00cc2f1844d0bba104c151872703ae269c0ec830d2005014604a80710546013c01980430e2606d40b980410bba12fc98c813900a101c60278041006601145f08cc30e5601c407783df2741025601980430bc61774aa440918022013c02085cb04b50146405860c809f01042e5804f00a20fc40b74077801a00cc2f18041096e113420c9187203647248ea828d08de4a32028c04503ca078c14f804f040a3c0c01985dd027e105c09e804100862e5403b805101223fd47f88ff71fda1c140da8a4f097a0652048c04503c604f409f804f040a3c0c0f2829f00862e5403b805101220232028c0510122025414689bf1c02267a04ac2051ea22d1c8ac40918066177420b8041001a178c0da8727052a12f425c89bf134e26bc4b0844d08e21a9c8df40518066177420b804100a206d439384bd061a4024147896080a30814777901b1fc608f41868966809f00cc2ee813f008a079409e81e30082033c027829f00ee014423181fd085e06d43068237011a00cc2ee8417040a024489f8eaf20d50246019830d13210236021820520aa44948c48081804601b6174835b2aa90146019804100a219c40da40518086081483f918723c6406c8ac80230e79013e02080fb000e094c9cd4047896e18b2020c04f0102023404880330bba01b420b8051009e011402185e7002200342f1820516f6011c04a8b8f06de1c5c0f985570ab603c402083b9016e306c49681a3089a170c5d98991061a281204ac06d0122013c5bd846306de01060368091009e2dec02085570ab603c460d80b902520564185918a808f01b42f38091009e2dec02880410086004496d831f02d63a141e686990ab63afc0608463008e063415e815881230c740278081011b058c1b74081809e1bd42ee804f06de15742c940778066011402185e30bba0794450406d9c76013a028c04f1c76013c37a804f017e00cc022800d00da01440f380d080a301b41dd83c300a101b602780cf00a20cf4aae808080a3118c0208045088e01dc036804f0bce02345048a6d01223ac434b8a510d020142048ca6d0bce1a64053408d808a111c027874906dd01de01985dd082e29345378a2b13e60234541406d80ee01b4038408d880e1a940bb4077830a013c019800d019a202c060836e80e3023c01983b502861caa036c071011e061402780410066011402185e7000e00342f185dd00ee0574046865b08c60ed471983670d320e2c1c4806d033a02f4228836f258a155c91a80b9111a3e8a036c0330bba01c40c2804f001a01b4065408d806601140218b9516e633dc3c84077806601140f18c3517c101c605f804f8082178c102804f027202340388603011e095c303807717fa2de43154077809e13ec04880330bba013c03886030bc60234023865500ee01141dc83b7076606d4268845b06de1ae486a4091811a013c09c80710c06178c02085d50c55023e021811080e3023403b804f008200cc006808f06de153c2aa8091012a034403840958122001c02c804500860ed467b807b03260392048c00700b201140218187033a2cec07240718022013c1b7854f011a04e44b6814d0aaa0254003808f00b21774019841310f6116c03886f1031607540808735058a30ac0dd8a16811f03a4027408d80ee013c047809106de0044022800d035a06ac0198043000e178c2ee85590aaa015402c808d0d72180c5ca86510fca06e4079409186de0044022800d011e06ac02780410bce153c272809102720814ad085590aaa177401984130a9e179c102869d063a02a42e18991095204aa054c31d0bba00cc20989cb11de24b46f288f719fd0246008854f008a00340d6813903ed023e027813909f6023c1b78331008a023c0c48007009e0dbc2aa855900ee010406b80a925be02f465987e500aa1bc404840a98082013c03b808f008a06241b780d7000e15542ac80330086081405480590d72180c17e8b9508ee03ce0da907c81530104027807709f6023c022818906de178c09c80a90c060d32054c5550ab2081405480e58bce081434e84770122057c82b823d2091035e01985dd0086178c06b8b950cb5035e00385550ab204e4019820525be02f4549805504ae1bc404880a98d720bf2048c5e70d3a11dc77f408f809e13ec02284d1011e010c1b78555012a1c5c0b4408f808a003400881a3006601042f183df0122032c046808f039d02461f18045009e13ec26880330086001c2f185dd01220efc1e1836f08b6156438986550c06382c02c8165132902461f18045009e13ec26880330bba105c2f1809107760a8c328804f0c06001c22d86011c160164378807081230f8c0068011008a068c02080330bc602440b28bef01fe023e047862e8123013c02280910afe0dbc2a784d102d102461e380330bba178c32d83e3073a15840278041008a05c40218011000e00340488ff1203a401c806835b125e11ac60e8a190f5e1e7444f928124660c7480984d1099e0252048c033009e01040218007036a180c30080591c161bc47788eeb1dda))))) (q (q (q (ReplayFast.packedGroup 6 0x75626d8568834b3e1400f904080c306946a08061287203bea8391aa802303ac008406181de0694030861d039e091c1ed41cf90861f4c6fb41cd88024fec07d414f83a2053a0e5c56108ce494a0e4c2e91d5906960d280650392072c7ca857d0f0a0f940838f9729263dc20e5c1c9034a03bca32861d00ca1cfc4218f9a8393008439d87bb04da508a0e2c5ed235106fe2f691b4834b06947ad80212a0e400a0d2c1910ffa3e6a077c0ef034a07140b8801d0f1618a430e84010be603946f58aa703d60a8c0df85ed1e81071607786290be6100430e80e5027a358c8d741bf8f1637ac2f9861d080201046cf8551019a4f7c18e82552802118436e86d90dc218bc1e3827e834b03bc0d28aa70c52187420080e5037d07062f69000837f075c2f68c2d1f3106962f980ee832300840dd40ef837e100430e81a501ca03bc0e0819100ca199c24584d483833fe43fe9198837f100430e81a501ca17b491291cc837b00847c841bb84da50a20dcc2df2996170a0dac26d248906cea14820d0eed06960d281a9804641720d2c1a50be2541c8e441a5a44a46620cac5f113f9064e13693fe832317b48e3418d8bda465a0c5c30d29e906162ec85d71a562a020b4d45702d2441a0bcc023030505de0b990ee82eb11c414b8c4a82e74384883830d286e209c81b416d8cce18aa0b5c7eb1bd22d9a0b4d4370ad9059623384190085057e61b842082bb19dc02d4159861e34da0a5c30f29ad051e1b78425008d050e011873a82830a3c617413f847a00743cf413d8e5e4ffc8f7820d2b2104e640c92f882630ba416c412d8e7e5122003c007116104ae00388968253001c11740c3800e030a08ec0072409044600385d0821f001c1e54103800e4cd203fc00700fd04060038e4081ff001c8ff40fd800e2da207dc007278503d6003940481e7001c99840f1800e3052077c007253d03a6003833481cf001c76340e5800e4b5206bc0071881033e0038b02802b001c00a40cd800e17aa060c50f260502fe0118826817711b415440b98512564204ac0c51bba14b2027c863009d024687f809121de0254262858d221215c488380b921fa223c91940b9a20e0c348848571017602e205ec2111a6d02ee88482ff06b6331c6858283011d02e6883830d2212440ca3985050a262b548444095a1de024487f90e1220202e487e90ef2202441c88490e1061a001c20185ed220a19dca028095220502e68848007080617b488286770ba2173c88194db211102de6cf850503fd0256147809481570a0c054c2650f01029e1418237264e2aac38186b10d550136294804c812b08d423686630f49013e918804e808f011c20a4091a20e0244877809521c243f405385ed2209029e26280352b1e139c1a793a8812b001c49f910080ef114c03b404b8a52012a048c091220a17b4870409187fe01ea047d31f264d023620c80c480f7001ca7c407784ca1dea038c30d298901be0138251173a2aec5e38ab9017655da02dc0070889014600d8eb6809f47ec8f7840b276a08ca026c6770097041c91d404783be104a022d1ed08da110a021c52d1c561ac43544041800e20aa019c01729b900c657380548023155c2a98054801b14a408384de800f00340208031096e001c25d80550022172c573403180e200cc2f1800d008210bc01884c2801b0104006866d012a00360208033008a00342f185dd00e2014430684bf096e010c15180cb03ce2d243164043801a00cc02080710bba014430684bf009e011c0218963019a287c026804a80a301c402780410392014425f806e80a3011c4db8011006601140b88043001a01ec45a80cd03e21c5449e8165036a3ae44df404780a2010400682830066033402d804680df01042ee84c1059e182409c92c880a300cc14180411bb6075a027c0110082172c0b68e5110c1013638981b4809700440218eef1e663d4c38f8f0e802301043388011008f178c02085dd097e08143068609059e04e412b803181f201bc02084bb0bc603f2008c095009a012c020849900660114021800d0bc6198466182a3036a011c0e284b7084a10bc22680111ffe059401881e5118e22bc45a88db1146234c27b82af0b620ebc199885524fa4ac41b8870d06ce0d4c45f4031806600c44d38963143e3d1c2378f4a806300cc05588fd12e200c41468f328023025401980451986010402582a3009a06d402381c5084a10bc0088205180601ec1f682c90c0e0fa40c2833b0502052444a82cd00d6074403b8821011a04c418680ab13c5011e0198095008a330c151804d036a012c02780510546010c00382050bba011c02a86091dde3ccc7a98139051a0d6c12b808f1341011e02085e3008d01ee020800707c20f8c8dd92c8809b010c38a83c50099014610280950066011466182a3036a01447f1807b1eba09b40eb898280f7224c0204051806602540228cc3054606d40258051051a0232028c2a30082178c02380e6809f012c02085e3009e011c378404f8096010432680950066011466182a3009e07940268996809f0a8c0198043040a1c540da8eef1e663c8c7a9835b051a26846de807b13390136025804300222902025c0410066001c2f185dd009e01440b0804b096e12e425d8057009a194432a83c310490136020804b0976013c019800d01960a8c0b284b9014d012e027805100e2) (q (ReplayFast.packedGroup 6 0x503410e82e90e5e000405e92ad0ed604940d79297021e074438c90c0811b493c2738ed10a0a1604201806301f6039c08e8017011a0ba43978001017a4ab43b58125218206bc1858e77252d0236811879f29222d4411b808d0a31011e10180c10022493c27381f7281a072410e82e9008e1aec15d4047808e42da10ed40d1dee08f415c41c9a81a131409385cf047207248cc41f78b02100c07d821d01ce047400b905d03ee42da10ec42d04ed004610e80230042005c101940d1ed217b40089430800f078c003421d84760af411e82bf05d230bc39d87a10fa2486410e42bf817a419a15ecef705d20aee7568f4285731cec3d4902920cd0ade18691a2856b0ffc00a42b386161cbca4491ef05570844119425788da0a3c32b423b840608ec05e85ed20ce0ba4a448f9b236a095c86042a9869e360211dc73b0f521eec136823b04c2084416a823284af4bcc12b423b84da08ea14cd05d07fe17cc2f6807b20c9004601a801109f908ee39d8d370f4230b4116821c840b0a0c0e8879083e3081455540ef80860392060c0ef281a080c077802100460304a1c840301f63da20dfc1bf238505a611d905e81df03bc0b481770086080c0f8828983fe19e420180f52a0e46c20f8c4030e761ea414480fb1e7608f4ac881f085131cec3dd8f9304da49140f8428180ba0052133caf1087d05a60b488dd01dd011e2f985d3008d03be0bb80c101dd05a60b48f39047a1cec3d49029233105a6060820304ce10b40b482778be6011a135c6e3293e1baa133c1770182080c8c9840301f63e4482e81b1031a0ba48cc830d05b21f443b7937f006906fe2f983ff00f6476a060c17703de05dc133857304d6506406084e7006a06fa135c26702ee03f61ac826b031a17cca3e872901f909ae2b980352b1a139c97040fd81fa465a133c043098a1cec2f687d12342099c16d834f2b1d099e174905e80b719d402d425b97ae33bc3bd4259827a465212bc4fd0069080e10181e103aa080a117c28d061a08ba12ac2892a5d080e0d9820284770ba475691a28473417483085cf204508be10c831084471854954952b08a619745e7407788de199c2f8828d24721ed43ff825f00ee10ea106c65d27c5012630a867500910816349803484073ea40e4900283ff11b40b541fd8bda42fa0fcc0f5217902f639791ef061a02f481441f785d252220f8c909233d07be10c821b064107860118fa883ab086410992008397008c82f41c5885a17cc67e41bb8ffa468a0c9c30324e505a60e283ff00c103f639f85f328f903962f691a080c317cc03d404381ca010c0308eca80870394021930f00c303f403084da80870184a2380e500c205a40f080e500c21e140338fc701ca1e1403380610326438c146857d0cf2139428290eb061a54bc1f38a0f0f561e9c23390e908321c6c021419380c203943c2828d00ce19e42be8be5292242120b4c6790c3a0752072c193226201860308583285a51e40dd819301c901860e5806500c2064c30e81ef0afa4c3c228925508ce05a487e41ef80c2064c88041cb839635040c98061039651fc88041cb8326072ca1694790b0606ec7fe81930396160ca169479037606447ca40e581ca07120e5c06103de3df20ddc1090c3d06e62f980fc8327064ca3f81b88127035c049810e837306e487081b9032606ec95094010396441a0ddc1bb037250dc0dc819303ee3f2c397828d03e2440c2f892a10cce119c91c41f188e607c20fbc1dd2542119c7e581f1851e50a40e7873f0eee1cbca7a826b0752214c11d875727c60d5405941dda1fa18a488141958a0a16ea0c9c193288e07740ca942d08ce1fac2878193226d07760ee8193032a50b4244912c83bb064c0dc8195285a160c033846703ba07c47ac41dd832a50b40c981dd090e44b20f8d447051a073ca4881d128ba48320eec2a303260654a16858308ce0394262944705fa4fb428081dd051a1cfc3998cad103a4a142e184c90166141406a8d9f1e3907767f281dd1f4a0bb41478cac836b0a340cb9543039d06560dc90e1032706d40f88193285a119c2c18a3d032a04140fb8f971ee20a3c0fc41f7804207da0cac46700ca48340e881e300fe005c0fb81951ee107de136873b0fd61eec28892452179065618585112699064e0f881b5285a12247c88021036a07c4a168489147a064c8ca40e58c3a10040ca80e483e306e47be81b9080209b401087330f6e49142f6910301e644120ddc1b90c3a554487e41b583e250b423381bb036a51940fb41f98616144432b41f78fd6143c7cd41f183723df40ddc1f1285a06d423380210fd6143c01081bb200507c60dc81ef8802008413681bb0e761eec9228fd301e617b47ea41b583de07c431481d728ce06d4a488fb8836b550439d8f71217a1eec0da41f19f223fe485b80212a8107be0dc81ef020a07c47ad807f002e06ca0f8c583285a119c033861d080200840f881910bda239480041f1820a3fe40e781d1241907be7e590fd1efa18a4010873b22061ea4a779106839f0a343ac41b983c20194030861d039e0d640f081ef00c2131430e8461280207649c0856103723a420f7c1ef00c2511a0f7c0612a0e44da0f6cf270036412a0f4c47310d249cc55841cf839e44da0f0c0611fba077e3fe913683bb3f7c3148fe283b7206c3f8850f1b4907662738035175d) (ReplayFast.packedGroup 6 0xc294804b27b24f842ef82cf0afe0b4c1b7418b801a458a066c6170199057630b815c8187062c46e80c32266077c7ed8fe929b63ed4083807f1f8e48947f341df83be44e214cc61702ba07f213cc76106560fba0efc4c5223a0a5c0ef8109020e518c870827929fd077e03f81df21c1030e0c588dd01860a6408381092366459c8319103217a008ca7f42999ffe0a6403f91028533459c3fe91b081872374061810705320e2e1c590048533030c083810911ba131414c838d052e09e4aa394590702422213cd4370e7209e21c6d0ef1ba20e048274299820e45b48619069052e008ca4840c38316030c14c438b9fd6536c7dc429980fe0d4a061c18b00fe0e2c0c588dd0186223ca7087b9242e1cf414c82da8187030c0ea83388717062c46e916d00fe44243fe91b88707008c1c0c2e919b50de61ac94bc831700341c183790702451c7f091210316452a1bec00d0be60df21c1c8dd001a0e048a38fe12242453438f909b019e05dc912914a870300340e5800d02d2458a1bed0b9009a03921bdc35b29790de67c98021225d0dde84d801121550dd6831801b1e7d003646e800c86e30bb489342eba07a0bac82b4369803e418a1b2cf9b003e419a1aad04f003e3e2a123c247226d0d4e8018fcb03ae1d547f5425d851a09721a6c4a903a6307a19fc4710de50ce688e80211f150cde3729096866b008c8344331a5963c62194cf45003641a2193ce031e55028ea0680a2864733441329502801b0ca400641e183c23f72006c323064e01bc00640e9851a0d6c12e400d864e00340748331250e2bdc1968333a212216c8834331864e003400b80e922da0bbc57b90ef06b615dc72186ed240e459c3c184671c190bbe1778f2a864f0ca4193432d851a0d64663826306061eec486878903a206043ad832b8ac2119c453427ba88a09ec7b4432981d214a46cf4327801a005c07486d3019e05dc11787fd226e00747a1422f9ace4472074c0e91f7208bc03780e906472294006431b9eb60064774422f81d200347f58fdd04ae400a074c0e9045e003418d90c1063f005c186950304ca15ea18dd0a701d308bc03780e8860f3d1400c8f9c81d303a41179505250e0032112d28b1dbe007c78040e9a2da08bc037822f01d23d0c006801b20cd03a618782251e56003400d830701d240da183c00d05df00647c5422f801a08bc13c42e5861a084c10d931b205109e684b80232045095e185821304364c6ca51422f801a095c117871f227108be38f822f237108960e9835d0449095e6e8800c844b15dca1a4111861a540a006c00d044a044421a823b84763ee2112c00d022217d41778fb882eb1ea43dd94b28223237412b811103ae5242088c3ff0bea044442c867705c9003646e8435001a08ec006822504ae1cec42890bd218205d4861400d84ae089439d87a90bea0c1c97e846716ce15840068279186d0c1ea9790c0860350a4170cd5b0eed089612b811106161cec3d4948905be0a3411294288223237408842398e8249aa094c3ff0cee04a2088c5f304720b84088804d04ae3ee47ff94db20090be689c885b226d08e62f982e102220be412b804d2a8208e484f42f9809a095c05e90c12a8e46c2088c2e107fe0442170c5cf05c10bbe97e8deb186d0b860fe82ef04ae070418582e10e761ea4a9042ef85ca07f60fe9096814f0c4c6c280a7294507060e08fdc85cb095c39d87a906161e7c11a823705060314555932708521b041f0871685c353d48ef92d322b10b4e2ad892281d300a4074425791ba04ec21a90a70be64bf46f58256827745b425494d680df04ec1ff802700de0052168c42511a90b061f582c0859f0b4c45342cd8afe246a095c40302550b2e30a952a858b150478842bf85861eca15ec4b526890046103801085770ce44bf41f583ea1b9a023c6772476148c02342b984064472088c67702210a66174904e84ef0a545634259a2664d4489b4257986e08ee29485f327b2124c97e4239a14a428c7da835b08e24d4210ec0a904c1080e2f6916883ef119c70b41158e620982089c115264213240898e3c83df1fbc8fd87730ea10726289830b291234fc08b8da0837f387416b418581f63be20a3c0eb282a0f841f4957d19de4fc20a1c5810239001e97b8006821f109c20840fd83de0f6a077c7cb1bed01861368320802303bc011801100c207bc0bb810920c102362f880cc80c303bc011808d00c2004400981ef02ee0414811830b0a22095c2f6906301e650c2077c01107b605dc08280bd05664302046c08d00460a62060d06105d23ab48d5408d802202340bb81050212004c10180c10be203cc0778cc1091a55fa077d0b70b865222060c2590be603042f694fb217d0306a4482e9027a418a046c06100220234060890901de008ca2c949320c503be46e8909012e0a3c8ca40c184060044030808d0182008c00e919328b23cf4a4994a9234d03062f691930be646a4a5d873b0f76541c2f691eb037d02360f780fc80c303bc008801301e601840608043021e004c079919d020e0232060c0430182010c087c17702124672060d2251bee41cc0a187d0811b4754a4990cc80c3010c0088061002603cc8cf828f2346143c1868235245a1e9c1a7818529f5018600980612321011e2f9814680230304008924f09ce3b4428285810806080c0318047011a))) (q (ReplayFast.packedGroup 6 0x1314899946321c20d6489b830f0a360572045d1332262022c1919137023a0c3c08c90e106b2057670d82a70c76331a08ec02f28ba057488e4119a07e07bca0591ed08ce50b4897408b805e022c899810704d5022e899808b005d030e08c87a28127146c061408ba26244e4191913706b6030c382808b28b900be01791328113024c08e40458cee13e46d6402f84b205ac044802f059a0a5433c82811b8a14144348045069e1c0c9e942cd83c207fa140c5610b021bb41ac817684b30224236816b22723f741ad825884d7425c89c94db2239076600b82810da506ee30a86791b8a06ec271416b805e100c0b58017002a017413d416b811200bc236816b2272447470791f4819b224420180cc828b448414781448287100c0a141bb84d61bec9ed411d880615fc08e414586b649748a54093880615fc0494089a25e0514020827b0111051605180888127024c16681450a4a244a017c02f226501fe021912e805f44c4017846d064632ac89c81d91a9100be03f802f02ee06ec890402f805e01048708f83288a1cfc1bc8fdd00ca0c8c168407fa25e01fc00b8089a23a010c1478d45227100be899802f08da0c8c05187ea805f0224897832b1e3a3f74870829508e60de41ac94e10f6a47ec3ab802e865710040328015002e438439d87bb23d64472044d12f01120caa199c35b01850cae89890970a220caca168467281644dc18781ef207d0cae89890970a2244e41ad80c3226d0226044832a865b010c88e432b880a01fc00b832b254208eca3c845f09290cae015807e847744e41bd8fdc811308ec20080d7002e022423387eb064744c4152c50f226d022620080d7002e078c03382a519860a0c0448d69032d08ee200823a822b15cc00c8f4f2486363c3c387bb02290c7e23782ff851a0662017c02f0811066600c819885d70bac794402f805e02ca175c01b20990b960d8831485a70c2c9fa851103dd0b4630b9420859f185c03289131266113214cc57129b909261368dfa83f707ec01c4095849200440e28435012a0a6416791b90ae217cca6e42cf817a092214cc01d017a3d0a13cc6110d9d092621a8095045e17cc0e2800d049221cca6e42498be6092205ec2e50179095e232877a847700ac06b41c5801a44c40e2801d001a03048b2415f82be1dea0e2c435012a003479e41c180de025489780952346025482f82e9038200448d2830d1d7a1f2c6cf842d10c61414a0186ad233e1ac429641c1812a458a0d0c05b038102de1ad818a812b01bc0e281a1012a09ec11d8257016e44e212bc27b0476367c5ce850508ce32ac05e91b8847709ec00680c1226102561ff809501e200342f98d9f085a2e7429785cb0a9e15443048bfd0cce124a0e2c1a100de367c28285f3001a08ec00883ff226e0c3403d913519e240fa04ac09500de05da0d0c5f3012a43bc0e2916b001a45941ff904f05d20924439916d06b64ee416d90a70f9a03c43db81a11f1509261ff807b04050716037911c8377452c912914683170c2c1914095812a07140dd8ffb2952062a0e2c09522c5043e3a09498812b07140378095295200348d3823b235a2e742338805235502560378095038a00348d6913122ca46ac172810e812b2e741248d9f085a37ac1ff825701e6025212bc4930be60ffc03d82d0849300346cf8b9d0be610b429785cb0926153c296423ba2ca077e0089130801b173c00641b986b6486a0c5d1a311ce467a0aed133244a44da039c1b100e5011e1f882a0801b0034023848d11ba04ee5eb8ebf1c55011e02390c1008e04ec006830b11ba05740738017037105760ae91b0808f04ec186804711ba062c14790bc8317364c861404782760c34006818b01ce005c02381b9a9ce06e20c5c13b11ba0c34447922d29ca0a3c12b818a808f17cc02381dc827745ac853800d11ba077c0738017027507ce17582e906e1077e46e8713061e0c744e382ff1a22459c382916c83bb3b449ed924e8373535c8d9418ba266440c1ac950719a2099400b950282bb524ca6d911a81cb1c149ac404d849218c2023c109008e0032025c617296900362e780e500960034314804d1fa60394025804d1f6600347e481b929b63f62072c04b001a18a40b8835281871c1470d404b82ba012c072800d0186062c19990ee831715fc0338cd5059d057602580e5001a18a40eb8171111e05740c5832d22d5062e3fe916d04f2459a0aed0a70ffa4302061c04d2111012e072804b22d61c7c8dc404b801a18a4026804b080a030a026c00d0c5215fc4488109009a211426f847b10650136026800c8187049c18e81eb018503960dc800c81870a8c0eb834d21de030c0ee400d801a03947fd41298b0227f2087c35d2a11039600688dd0316468c42d91a481870c7ca73404d8a462382025c04b0c520034897800d009618a409480e48097013406180050006005c006815d228e45640ef909f0096175c2ec8891021d077e00691470f0a052c8ad410f800a14a449181f306de1dfc015847b021d057602681df0bda05748d741df809a00348cf404d83be0b4c11d81c1053217cc02642d383be030c0028003024e0b4c3c2838a85a7077c0068ffa83bf030c0ef82d3000a000c3c29139002e0dea169c00d225d077e06181df06fa0a642f9804a83bf077c14b80c3002e52420efc18b0bda05748b4404b800a) (q (ReplayFast.packedGroup 6 0x8841428225048746c41cc91b2844b17d41128242850b1cf412a91b8844b003466082251579090e80282991ff50896001800d079e3304003937884431cec3dd87a90e7e214c14792452b22065c31e82350bde09bc134835b1d4e090a0b5c73b0fa200348d6835b249646aa046c61b011904a6201816a803300641108f691a5e04a2110d2a50253201c943873b006a04a403881750442089467084fd0d7214b48d84225921246c2110c1bd0cce46c2094d2870006001400480f3044204a43c283a929960e2c112412988a600d41d281290376357c1c642218cea185454e86fb255206f41109524803300641039287022f3e747b48dbb1b7e0d6c0cb955524160a1414582e305ce49ba00cc019022e081c33e85ef080619dc07a873b0f520b141d7d1b323d20e8618691b8858b1cec3e8873f110a0d6c96081970d9a55541848305050a0a3c28c82e71d26332208bc0190742081c33e883b10ea17bc00c873b0fa2045c834839920cd08b683092bb20cd045e39f8885045a045c39f886b235a46e4275850f061a3ab474086ac845b00043b5873f110a2074a8d822d235a4aec8dc422d8e761f441ad92c1032e1b341d741fb858a1ab208bc73b0fa200043a7835b2582065c366955506120c14116828505ce045c0fd8cc8875f55541848305050a0b9c66443a1840e19f441e87fb23260e848c883af20ba13ac39d87d10e7e207473d919b29ca492c9b38c290b5614821d0c3a123350ebe8c991910272466a1d6c003000a1e121d4c61d080219d401a86fb01e6532c15d93e727e60532003c1e307fe0f3c2468006874b48d427e439f8be637ac1cf43a18e761f441ad873d032e492c8048283051e545c8e4439f91be1f04210439b8212160448481ba87330c34960413b891604ea041c0830e6d031612880c486ff11bc238919486370c2c9174307a18202dc8dc425d84ba0c6c80282e18e6e1ccc1ad92170f6e339212ec25d06b63e7418382e11e890dae2b8835b04c237ec68187bb0f72206c1b584cb26ce1b3c2cb853706fe33b437c43958ae20d6c16d8dfb0fa21f3490387b710fe043421f94510d9e126c14287c2871f09f49d186130cce4d4a042c08502e90e3687f919f244a468a1c5c2df1d590316062921115550df62b983d51c850de613e95050f5a540a112d0c1044a539c8d8432384e6089a17cd1ab2a5e3ff2170c2e127dd0b961ac825c825f018c097407580ea52ba0afc5f502bd068e08281a2859b0414166415d801a05720f2c2e5227106f630a9510834b06f40d24095840e02520e7c4350381023633b808c82d719dc07a414f83ca0db201ecfdd007705ac898911d007644b414b83ff007a03cc17c40b188e20a34a5e94e70e7609540e788511b16190201ec03b007a44b2057c30d24523af201ec03d008607040518255226d01fe697881d28d900f601d912d007a44e40b58baf25f236d440e84670e7e2e74051403da25e00ec191912c807705ac898911d007611bc89b828d1a1900ee03f82f88073141418180010e9e1ccc94280d50072101c01e803b045a054c0a780ae80730c0c00c80010e9e03540cc80b1045a0744a948038811b100c046416b82d6100c1bc867901e90de617c911c86e34274006909886a7100c07a415f9bd6057a1a8c26528ed0d361ac811485d70bb417540bb8176400a0b2c86302c9033633b80cc811711bc045432d88de30a2041c787242e020a10bc7bb0fa20b6c10b826086570d6c14ac73b24161f44ac541938ac22412041cd2b06ba15d4041819305b9088e28994708327064c0c0420d8c2a11c414a822304ca362462a87b508a6212c10695108553185415443238c520a5a12fc0d50332097c05782690ee10c5600e8f3885d713c438442e580423e72168c02f227d068e0f181a2859b3b44927858103c6050c2929372856b15cc01a84e71b66132c2298817297e4aa2154c6ff26950a9e015914e84e315dca57845304e10a5e01591328503518421e4271800a002c1af8c5d1a6205fa135c02f227909661ad91b28477055496641ed81320e449f841c581d60094a0a405381d6009402941a185d2245206dc51b2a3e1e32015c633005500ce2f9804a805705ac08e803303820cb401540d98ae60b92019c033023a00ac0e280a301b23c6c77282551e4d036639d872f0f7621443ab80db08e20a54a5e8d89016606641a880d881b718540d040d981b6036423893e304e21efc33241c580560cb48974033805604740f68033038a05dc2f9835907fe51f43a087d323d60b6c03d81f283db05740219122838b17cc553912e806700ac08e80a300c605c42f98aa702ba00cc15a945d29ce4472019c5f3154e44bc1ff807b223a0a3ca738033032e0aa40fe416b805e0516006912c805700ac0a291391fba0d7488e82971c1e48b20a2c11d028a52940e0402b805643820aec1c52289051689c80a30289046e2ba94c1052a1eec3dc83151036485c265811b122900ae017802b02d6057400b82eb0da6047c0e28571019e425c1ad93b903d905ae21a81c12259057689c8145a99a4472015c02f0056051420080a304f603c41354145a276410c0e0801b1e41047e820801b1e3d00ae11d802b028a4532015c11d09122e74015810504d500ae08e8063056a10cc015411d805e44b208cd213023d022e9ce8af116cd00be017808b0212) (ReplayFast.packedGroup 6 0xe1c1c882df04fa00a402e80b302d6541485c81a300ee43fa050c107020100e605580070ade09449d1856f06820bec16f802900724e3402f80a105ca229403b40a186620c047e5403980524e8c16f856f06820bec1c3827d07220174050845302ea02e40d1803882eb390c03b92071c9a49e201cc331007102e6014837881670174a1240ab8156545400340ab800e02ac9d1856f04fa18540b7834105f617e41c9862a8157001c2b78237071e02ac831828f2b221e943db9451065202e2055c0b3003602aa059c029016654741ad8f4482df1854769416ba5363cea096c0290645045e2b9818081b3185caa88ffe81ab0c0480240b3871e3cfa058c453021901361b68275009902be01482512a69023e188828f06e901fe7c8801f20b9018e03180c903c65052032c30b0a22044a003c001004e0944325953126d2099416f800700ca3e5c14780af1f3501961908dfb069e0194185867f0f260da2032c065003e1464057836480cb0c0439d817522063ffc9d090bc800f00041289531000e019203bc3592aa9001e0f8800680cf009c03382e080cb0004032944100cf094444040658002009c019c73b05c21ea43e8924723710026aaa8c992415001e01382512a624da417d8345155500060048001000e00349438edd1e7200cc00283ad1e7607fc4848f3e800f002400092871dba3cf400380339dee564c39d91ef0fa2491c7a140079dba3bdc943800500663ce40038f3b0c523cfc7a1828f29ce09549128f091dd2019478c4007a50e3bdc76e80331e72001400180071e7e0a3ca7380b11e123ba403280d91e3101960f18f43061a331c1a793a107be0fa418c8694800f3bdc9438c431e823d0c17684f104aa07247378ee91e12001c78c403380061cfc0198f3b0c3a210c7a140338e761eecac991ef0e7e1fcc6cb8d9b00663cfc096924523da47a422a845704de09a4283850d06120c143f340338e761f4439f886b103a365c36186331e860c34756850f2052492c357823505ce0b8c157835725b23182004c0010011006634581aa80134a1c7a2835b0e761f449258f428003002400080190c520034943803303ae1cec39794910f521eec3ab8231046a0904186830900ca400c17c8f9b20ce3a7c75182eb27de09bc12f400980020064943873b0fa20024033806506023ea4416900280cf1cec3d4800d05f2019403382ed02d655541a780b280cb400412a91b4807340dc0b5910480134a1c39d87d10012468482f82b7290d002600692870e761f4401c87bb0e7e17cca3e94dd0ac2002439d87a900ca14646be906680cb1cec3e887a900ca0c34a438b8304690196883807f236900e68d49061105a46aa004c48d178a2f5c677825680030064004928700720194000816f011e0bb4033cfa904aa419a000c84700ce50b42c1807708ce00047b482ff1f51000639d87d1290e0bb41859555069e0004a2d81b51ff90196943806520ba035481b950720cd03564238a3d285a160c830851908ce063c0cb8d6f20450196032816b02dd023eaaa8ead06b2441a032c065108e28f42c1807700ff0bb439d94892aaa0d3c65b90bd217602cc0ba4077908e18747cc919723524a9442191b480734a1c03b872f0eae1cec3e8808f01aa0bb49969487291201fc87f8f7d211243f47e580392739035682f8f6920ba0c7c7d4407f8e5e1d5c04782ed2aaa0d3c00081dd01a900061768ead0e5e1d5c000876b00fe13c42b0941b024a06bc0d381d120060a342e3877681ab37347fe8f95033244348ce40b3800a000c000876b00fe13c40c9408f9f3240048d0919701aa0a3423780b280ef4a1c39d87a90fa201dc047811702d6390c81b408f800a023c0b7816b20be4174144903682df4414a8391b4811f023c0b5905f1ed241841a6903682d71cec3e882ed265a3ab4883408f9f3246848d4834d220901de943808f0cfe01dc39d87d10f52491c8334077a50e1cec3e88221250e1cec3e8810503c601dc943873b0fa21ea408bd2472369023e04782cd249e4dac768408fa50e1cfc40e808f20ca4174833822d0d1a3ab2047d2870e761f441038117011e0bb4a448220822f0014943873b0fa2081c0f1808f00ef0bb4a43955506060d3c22381492742154403b408f8e7e21ac40e9197235220ec43a91b5061a3ab428781fb257501de1f4816e80134a1c00c8009011e1cec3d48077075d023e09d8285011d00269438019001202ae39d87d100ee46dc83483a1290d01de39d87bb040e0d6c16294512aaa17bc1768518801302ac39d87d100ee023c004867f1c8606542f8811702d50656201822101ae223c925910682d71cec3e8873f103a05ac0dc81f7236e41a488481951b5507de39d87bb0e7e22141ad857103ee30a2047d0051f52023c80040778e7a01dc8cd40aba342469482f808f86b62a3a004c5f100121cec3e8873f100e216408b867b044a0884047888f032e02ac90542258e761ea439f886b0616029ca6b91b88443430485f882d2045023e00281e30b76052426b808f077604ba0dcccff25f2430a0b5d1ad235206e48304117a63a14b45a98aaa8033006408b867507fe204208bc019250e19f40b58117250e1cec721807107fe097418380d7220d05ae103862902d63e747cb835b051e49747cd416b8c521cec3e882210485045e9438207022e1cec3e8867d02d6)))) (q (q (ReplayFast.packedGroup 6 0x27a018c01307fe003c2008025016602ec04c81ad0356071c031927509224e1c257805700aa00c404e83470592053a031c0130166003c04c81ab038e011c02481ad017622dc0418403004a01ac05284851a5a079c1b79433135a560404d809d01820db41648062818307240fd80c0813718cc2f288211372188433593c906d9026605d81710092100c0078401004a01ac06380c90b0a062436189190132026c31381c31379031e024808308060ffc200927509fa16140c789ac81770ffc20080aa81670ffc20080ab0092009402380b307fe003c2f084010bb6032493a80bb013a031c32983b9043e015c02a83470ba9031e9ca932681770ffc200800f019212bc24840b382e20ffc00785e10802176c03582bd076e06740c388b70132026c4da8919071212bc2ca836709220294059865313721b5c75a8385137902ce2f285e1272a18843714049804a01241ff800f08020f0415e80c70e5a309c248404987fe100402480ab81f203ac248404980260ffc2008025009249d49c38057006211d49c7815080930124023864f0106100c007840105360a7412280b30b0a02ec1b681c9015502ee2f282a8815750cc009816703f6077405540b3a866020c009800f035a04bc0e680b30872059c0fd80ab82920302024c047004a100400783ff0806020c024829d0c9217841228587267650cc0558099158a18aa055c4030bca1004313827f2a7a04dc9e490f3017501264338491095e3a0a023c3ff080202ac24b8047267612bc247404787fe1004055800f008e4e7c247404787fe1004055849708060534063804701d602940418013001e01ac13f83b5035a1614247818f009212cc28088cb196a296a0a6c3ff0802125c075800f004a123c2e584af09624cec69680308157020c0a6800f004a03ac90780cb07820a841608cc30155053615183ff0802125c7f5916303ae0dfc4d440c1880617941ff869b02e902ee20195810a02295a050c1f31399011e1f080468107028407581f108060ffc029816102c602ec06081e30a56020c20183ff080244bc8c8919d23460044287858d21ce299a041c40303c610042ed8091002605345ca858d21ce299c53c89ed0d4e091c8d580832371053620183ff0d860044074913722620d642b992328183100c00983ff0a560542029c0eb0026014c5fe938b029a089405dc1c50631028601e84010142072c0b440a1807a068c1ff8401018208c40f08ff9200a028405d423187fe02f41239199065a46e2060c40328720302110c5e504420a1a116c40309f90896009816106760532110c5e50d360e4c34b41fb86920d2c02941f188060ffc299831d03e207ec0f88403063a42ec20183ff0a6608820f8d0c108060c741ff8533061607c44f44221a16e143c18689e883f7100c1ff831313d2146c289919283e3100c86091ab07fe14448cc40b38166077619e833b00a502ce1d9802507fa0db41c480b2839b03ac0078387039238cc36d836c83930d0c1a08052838b003c1dd83bd019106e631481c0817740147ff80bb1ff506d639b8d2b2b320c3c3468d36834f3fac0d1c001002200f20cac01b10b9064e02f8d12831f139c01a95808317000402141858cf2138c43e8dc482eb14ccac0873514a50116083804482df211c8b2416d80020c2c01e82ab05b105960009138825b09b448541118bb2175c32140e9800244b4008919a81ab007c00440ab87e20b0c0e2405d81d6009402e857706be02aa061c5f529b902e60c28faa816f143c95d84dd1a92059440a40b183aa06ca055c5c5035e05fc8a8878704ca200c14040a198521cfc39d8467100e1eec058825a810b00040bb407186a60472000c0b9000100e624581cc80673d1478494db1e7d001e2ba87891036030c0bf40018002417c01c8007274600cc00082df001a0ffc2f9807b00d6081c834839520c100ce01c800727460bcc13e856f0002192c03880330cea185437d803501420b2c9f285f927e653ec15d9505029a408a019c0710002001c014806b006501c6003827d0ade00e4038816f0bf20b2a038c001000e01c482e4033a0d200cc8304071807219dc20184c5005241a41ad818b28b204047d4823902d500ce01c867d040e0e5464c836a800300cc000827d00520442019d1a300024e8c16f803307fe00e42f9807b03820214a8280710052081c035839500ee02aa038c00100660ffc01c85f300f6070400d8070810b00a41ff80390be601ec006927905c246b2000c03303820002038c00d00523cf405b8af706fa3c62019c007005209f408891a30072001c0748029049e00cc30a86fb006a4e8c2b7827d0c5618bc11b82510bf2114c9f2816f29f64fcc06a80390cea021403882bb06ea05343cf90d6811f00a41278273025a08ac12582f480e30c34038811104ca023a074c0390066028400340d59e7223b48ca40a18c321bec13e816c8067001ca8a80a1000e035400d80290065035603582071e8a3cf4a6a83948143001c0148175014203a400d80d482eb00a405b801b0065035617080d481d33ba40748f44816f3d1405b8f0882d711bc3f9880704ce2b4a067c01f241101fe94381c100fd00e601c80b98c4a001a050c403014102ae88480cf218500e6003802900724e8c2b7827d05be2c341a082fb072202ac128816b1a3201dc02f90fe81574e8c2b7834105f6) (q (ReplayFast.packedGroup 6 0x12c0038127021601dc03d830b00860a9c8aa835b05ba1f2c8f78863014e454a03dc07720a6012c891407780024592031c01b0616351c11d94e50f3e145c73a83a3047e17f201ac04b006a0ba4084802300ee43ba025c2e90046001ca648d36806b0ba40119489000f001c01a800128c65164a2b8063020e00441c191ac806b001c031810722c900661ac8005008d001e00380630032012c00081c1014604140bb8035052e44bc2f8950a806b041400081770382025401a404b80c6041400c818b111e00040038629052e012c81b943705d206cc1248fcb08663df2025c0190002001c31482970162036403180190002001c314829703160414447922523d61ee490b82db05d2419a01ad40d0022417c1c091a48033024488e8063209e0414877800700f6006431485f1006900660028e430f120d648b3804b22c615cc9208f8b003245aa025d1670be6004c0258feb02361a7c8b694ed22d10246031904f020a43bc00382e906b2018419082db1f1609943e687d30f6e098c2f9815f28fa075c21991628107382495b40078106018c082809121de020c04880070133081c6e8904f06b2060a003c0830122026488e80830122018c08290ef0122001c005861d000a390c0ed916a8137331416d40078122413c048916d000a390c1ac80070e7502660418099010602448b18063020a43bc048800506b215cc721949b0f121cec827945f0995026688e80918002018c08281730002024481f801107b603b4834409186b20004082810702f200f40178091225e062c2c483e4812300041ac81790ae6023e9199136810f00048b0408380c6041487e905d22c20004074912d034206a470e407f800a339a03dc005021d018e031806b8002429a031d097214e02f4860405b812a02f4863403f810e00fa00cc05b22da10d4262818f0031016e426916107fe15cc1af827701ca3fac441888502021e24903874104e100d6a3e91628033458c9d1801905be39bc87740298c4a00048b093a305be45ac0069165005239b48b1806b21de0d6472182db0ae639bc3c492070f9a060421f93b9087a13a427687b70dd2098a018c3e107e20a7ca08401f806a0064021803128fe45ac2878f8b098a063c00f8da0806300d40184043806a05bc00c4035806a0004021890903bd010e0008011008600d40ae839b04d500d602680110002010c361912f1e3a073c074802f0be200d489b404d8022000489b800100221b0c30a802d009a03a401785f1006b0c3428780b7009e139c3e580351d7a1a3489a404d8002010c008912f0346016c2f99135226e028c000873b29ba1f442b081b5249635bc84b4019a2c600c400c85610b02063c03d401980fe01349e780191ba25454193404d80fe0d841b1806300323744193827d049a0132031d16300fe0d3c04190a706c600c401a84e700c64594699808f1ba1018e01a84f900c5020e018800f064e1cfc00c920b032e201c13282832552114c69a817d08ce2f847f5407f9f16007c03f80830033413c8b482ed00621cfc39b95551a6e20743b6834f06060244927818f22ca506c09284c902a606bc28280191a66429a00cc10500310246280931702120612041d3cf069e482c13282cb255212e4232407fa2c616040c78561006201ee8b284cb102e1edc400843f087a119c236845304b6459a00fc01f209d00c60359161001a0ffc041807b22d2063c04881c100fe45948278f2b05da1aec8538105032a14140184091a2c2020c1ff807b22d201ac7c5904f22d6007c1768159073e429a041c5f322c101ae8b0947f22c60254035911d07fe064a035d16128fe0704006810522ca413c79590a71c5a45aa031c6150df604ac9e79315293e1f3c088405782f2416202ac155024236e2029d11d121e3e2a024c3510c95003e00780f0808f094491140318e6e1db469b93490245009607d800faa2a00c402386330106100c1ff806b005a009405280eb241e003c8538533063a1cd452289e9119e1284071875f2562012453a86471d3a29aa024c3ab061e4a0a007c04700620094907829d053617842ed805302c605841b686f7001e4c8c328400f804a011c018920f00a605840b1800f01d6032c5e68cc30106004c5ca8091110e0dbc14e829b06da1bf437b84030bca100425b858709fa552c61c82bf0d3900960238025009203dc129866f00ae15640db4049809200c402385e10bb6015432a83c3053d015633380468093020c01880470bc2176c32d865110ce0b1c22c829f076a0f8420183ff05ee0124299873513d2282c16a89d080930f04201801307fe0fd40a881630a5500c60188063009200c402a816301be011a048c403045a0884ac082fd0141018e1ff800f0802009424884b5095e4c32024c4010bb600c40488049008e18cc041840307fe01ac0168533063a1cd44d88063014a03ac04c406387fe100c39a8533214e3fac0e981eb12a901560098053271e248a018c3ff080202ac0188049008e18cc041800f00d600b402a80a5019234b40f38063062e026620183ff0a661cd446789e9056203841d387c50ebd018e20180c1286613f202ac049008e100c009800f0802015403183b90e221b52031c3ff080217842ed86530966124202ac3ff080249d40248047004a018c02a821f264d015602b834700a9018e1ff840124ea1784012827f0f9e) (ReplayFast.packedGroup 6 0xbc0088013061600cc02582b300be00940f2405f8252004c02f80110669017e00881b329ce4072025c35b0096535a00dc01b00160ae4795805b80ce54c4325916d05be099400f8051864243ba01ac5ed00a200ba00dd1630016004c33b812900b619dc8b191671e5611b41aa80251fd6075c03d833f0eba1d0487780b529c2514402f916d069e07442c080348017004c005801b02520124701867700b700fc8b34049800204fc017401b8026002c00d800122d201247018051800200c48b6806522cd01260009169005a24248b6803100020e3c177403186b60004547904e80370ae4185801b00a204fc017830b1212027c6c992c106b60a0c3e88cd1240e02a200dc13f0076397c72e90490616006c69b94fd00c5002e009800b22c60c2c0188049047a17b466b907480934524821801b291500c60098129013a536c8cf401380b642e4853800103fa0284009808d214e0004017833707b60292009c05b002642f485c8049004e015404680c5121200c2024c08d03f9004e050863300b60124035802f0432086c109929900d2004c86740698042005c02a8069010235040ea90b4814f458c02c916c8103069c7e240498102029c02480011fd5029e319802f214e06cc7dc40818c6600940408027005e408c1748f7100b601840fe90b9014b03348444081804a016c02a80e71eea43fca15826d001600ba02dc06b014a429c84b805b0806004401185ed010219dc01f81f88103020486d40a5a14e407c008903106b603b414a405ba14e1314000805b06e1028600690b6813f000484185ed209902768978011234902668b091f71ff10256006818c812300040a2408b804a09ea041c22f004a0ce203fc00d22c100fe2368b67007e1faa03ec11900ca45b201fc5050ac200fa002c005017101ee002816a80f300140454077800a06ea039c00503b1019600281fe80bb00140f44041800a010202cc005261d01560028102809f00140804043800a03fa012c005004900fe00284e4802b001400a4035800a06b200cc315023d004e1bb800b8002458a003c07d087900160058019000e00148b380130a2200d400c84c5000e049c00f810a807300dc8774035a2da0ccc8b54013801645ac0058019002645b40029167000e144c1994013801600648b085f3000e004c3a3916b22d217b488e806f00520bbc0da4013801645840e091631e56004c003800b003245ac25480950a264ee42668815103a4ab443187d3295604cc35682d9065e055c3428e8106e60bc44374013801600648b18573003e43ba002c00b00321314003800522c218a401a815b0026144c8b5403580160064002916103720c9c31480c322c5001600c800b209e001c0028511006a004c8b6803902260b8201cc4a9000d004e00c800b209e001c00980f3095233c48b440358016413c88e8081001600d401bc01f22d900d600c84c52a1e001a005c035006e1ea40058035000240fc01b8007003200443d3871b006a41a41119066806f00d4003830b006e08d4147800b8016000481f905d20c606e4a06873a806f00d4003830b0fa20b6400080370465002e003830b000200e411a823300161f4416c8037842240fa005c2370506001c00c85110616001400587f10eea102ca0588410266106423381d1015a054c01b80d100b23ba201cc0070032144418587a90f4e1fc43ba881b242e102ca05951910824dec26682d90a7e12742d4858f0d1a020a01ac0070616006401c8511006a1ea48f78766806b000401c8035005e001c00c830b0a2207bc2068467257100d600c800705a60c2c28881ef081a12742628127021600d429f806507f605c4098803f0f961f4421192ad23de206c3fa8841046a133499485a92b2900e6003830b000202fc01c403f800e0c2c9634039800e00f48968297037233047178f1c806b001c18580190a224dec92b8815103a119c95691ef0fa604d411a820502d9006600c8007008604240068039007e00d481c81a929f900d601a803f807200640008145008500e601c87d1009e1cea01cc043021200640008039007e40cc6fb904a809f006401f800706161f2c3e691ef0f6e08cc11b8019000200f40218109000e049c002800b0146051c13d403f8032001c185803f009e015416b87cb0f9a47bc3db82330416508a02ac30b042a083ca1191f10465013e003830b285606fc104879e807f00e40218109206d00e601a801900860004006811d0212001c2f8803929fa05da01cc019000e0c2c00080430212091c28d804f01de50da00cc0770032514c81e8039064e01fa01cc64b2a62099416f83208033010c03b8109001a00fc00c811d1e3600e4484912a807300f486f8007024e0d7402a916300720f9441c8f8080ab0d7401e857724d201747c0401980320c9c03f80548033006402ac10921dd00fe00d8007008601dc0848005223a43bc7368e69007e3e2c02a822b00e6089c0698237040101ce0848005001607b202ac265285500fe00d8007008601dc03d800500e606c439982df05da0b8c17380550ea608ac114916909ce099411b86770336033c03c803f0d360e5c2cb80dd083a1e3c279839d199220a203dc00d20a2003488f8109001a43c41ac80051c86488c68482511e5901de0218109013200d481a404b84323342021c04300f601dc00381270216513405e907a8087))) (q (ReplayFast.packedGroup 6 0x1a004c57319522b940c0817f2a1a3934a2a85370b3e1ba2001c001000600248278027000203547c5400380020054001400980020052003c00522ca1edc400887f04c2098c086843f0da21b3c13284530c761bbca89916680070004177920b00023e2c00182ef1e5600148b18e6922ca490c08a87d1110643bc0cb955505ba007c8b6815b04f204e2001c00500023e2c7368e6922ca185c00a800f000e005c1778f2b2486002439f8197241655543e88003127609bc13482dd10860e9c19287d6802f000402d400f8002005430b80010c52459c037955105de003a00ac35b06b200e2009d11d000a44c401e8013225e062c89c835b0c2e00543149255226644dc2b0828f07dd00560028013225e062c89c835b007a001c08e80330ac24edc84b805510f2005c0bd4013802610d478e81c1000e00541528e591caa4c0c3f58da116a2158c2b584690a7e1fe200ac0131e3a022c01e4013807600f40168015010a0d642b98e590032005c0098043011e001a00cc3590e6e53f46c794cf2832505c04b87870936165c29b85ab051607d408b4015805a00542f880a3003e07dc89c4015886a00bc00381c1002a0d6c1ac808500563c8c0268164802b00bc00383ff007a10d40e08073032e0a3c017800707fe00f421a81c100e61cdc90b924b22b1004e00086d2801f52f47f5400b840e03f48778dd10e76002c10b400d8432086c6fd400b86b600da003d161010e44b40058011000d002e043912d22c2004473d800b004a0c5414a400b800200f407480191ff1001e7c88e7b033e4172002c007000200340029160800f002c0028007001a466c7c8912d22c204b48cc400b800a001c006912d22c24664186804b004a3ce4759905c800b003c0058005007a00043128feb0002001c8b68e691cda3e2c1ad80470f761f44130826325820b6c13282ad04de0a4416f83250456332400b80310bdd002e0038013000245b4005812922d20e3c03382ef0061004e007911d000e00f4201912f227244dc1ad830d2496535c66887d1002e01cc90380e7004a021403a8f82800b001416780450025003e0078015080617b407a8677017a46d200cc1d50e7900562f691690cee100c07a800e800f001c0008909001a003c8b04007802a19e420180f5000a0064008826d003e43bc01085ed22d20114827807706de06c42b0857d0ce2458c0de8453000d006600a80111f1635048b1801f02ee19e400c81a706a6459c1068202803300348b08403010601f407a9166802b19e400680708027016409d8013001e00340c6811c8027003c0068086801f002c017800f002600547958005003a17b48b4867722ce00fc8b1808907b643ba00ac00b005e00440078015236605047a240158806002c009800f00e60cac0174013801600bc0098011002a075c802835b24ba400a00ac00b005e02c4009c00f001600bc0098feb22ce359c0eb8c2d06f63e2c6a0916c80273fac007800b005e458c6b38079006a19dc8b4400f80260054005802f000a459c0eb8c2d1f160104007916302ee374403e401580260014005802f0022075c00a888f245a0c0c186900300ba46c200ac00b002600bc05e8005001e400c0c88f9a8027002c01780130022009400a888f017a243c7cd4015801600bc009801101ce005c14a813d04b1004e012800b005e00147c5904f05d20924030835b21de050c8b6400b800a100c000800b004e192ca98801504ca0b7c00980d700a1004e325826500023fac8b3947719960d5420c80ae80170004103840322ce39a47368f2b001645b41ad8013009e3e2c1779243032e555490587d100620ab4149826f258217bc1928cc8802700048b691671fd60c9c1bd400b80023cac8b3867900163fac0eb847303323e2c6a09163064e01e2005c6790d860004201804f014e0bbc01f40058026002c00c80230122001404a94fd001a033487e4005800a006a019c03d07ca00ba011c0190016004c019800100a6008c30b84610fbe062c185805f111e47dc8024033801600640098053031600942e680490065008e011803c80a7015c029805f81da0aca029c18b0002014a02bc001031607941598053807a04ec01740198016006402b805f22da211c877835900a5017e1ad805280af004c03f800b00ae017c8b3835b012645aa02fc435014e45b47f5884721de1b248b340578032004c201805722da19e42f8953280af0d6c25492c10fa2011e39d8017008e0bba00cc019004a002c009805f007a37446a0916d06b6052c02b405f8c4a002a00cc00b0c4a002c6a0916d003200f4051806d209d0066005807f0032008e2e6802e80330064005801d0bda45a41ed80cd21dd006600586251a8245b41ad8f1b02f23bd2005c019001601fa00cc00b00260c2c02f8019000a0034a6b80e8800b00440068403003a008c002871f20e1012e0068e7b0131006602f80010016003401e802500320034000800b00260c2c39d94e729ae1f4402594872081017e009830b0002002c006801b0e76539c3e892c10096521c6e5904080970004006804b0022450409482d0809700348e781292395006e000800d0349002e00580130036017c000804b005e242489c8001009600bc2f8830b06b64b04916831b0f961f443e68283046e47ec43192070f6e036c10e914a80970c2c0258011017e027a02fc0010252) (q (ReplayFast.packedGroup 1 0x2c000c013000a0004001862522c64e8c16f8e6d22ca005416d809b0fa21f343c492071036001c00f90ef00120ad40149168800f00148b1916d02b6) (ReplayFast.packedGroup 0 0xc00080bd000a00040068294800b00141ad91b8800b000c00880008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40419 : (runProg 6 (evenMask 217) (s40419,get4 s40419 0) p40419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h25 h34 h50 h67 h74 h83 h85 h89 h98 h110 h111 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s40419 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3665,(R (R Z7134 u34 34) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4520,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2671 116),(R (R Z6182 u74 74) u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z276,Z3870,(R (R Z7290 u74 74) u123 123),Z276⟩,⟨(R Z1142 u85 85),Z4720,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2009,Z5390,Z2009,Z2009⟩,⟨Z2958,(R (R Z6442 u83 83) u123 123),Z2958,Z2958⟩⟩,⟨⟨Z404,Z4098,(R (R Z7446 u34 34) u98 98),Z404⟩,⟨(R Z1359 u74 74),Z4899,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),Z5649,(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩,⟨(R Z3207 u110 110),(R (R Z6762 u74 74) u123 123),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4310,(R (R Z7616 u83 83) u123 123),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5067,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z5865,Z2340,Z2340⟩,⟨Z3437,(R Z6946 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7175 u74 74) u83 83),(R u1 Z41 1)⟩,⟨Z926,Z4562,Z926,Z926⟩,⟨(R Z1843 u52 52),Z5225,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u118 Z2774 118),(R Z6243 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z298,Z3886,Z7317,Z298⟩,⟨(R (R Z1196 u83 83) u85 85),Z4744,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),Z5436,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R (R (R Z6562 u34 34) u98 98) u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z481 u9 9),Z4148,(R Z7493 u83 83),(R Z481 u9 9)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z4917,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2214,Z5692,Z2214,Z2214⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6798,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z664,Z4378,(R (R Z7745 u34 34) u98 98),Z664⟩,⟨(R u32 Z1574 32),Z5100,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6020,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3495,(R Z7032 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3763,(R Z7206 u74 74),Z178⟩,⟨Z997,Z4622,Z997,Z997⟩,⟨Z1899,Z5267,Z1899,Z1899⟩,⟨(R (R Z2813 u51 51) u53 53),Z6316,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4010,(R (R (R Z7360 u34 34) u98 98) u123 123),Z336⟩,⟨(R u96 Z1229 96),Z4774,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z5537,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),(R Z6624 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z548,Z4202,Z7536,Z548⟩,⟨(R u96 Z1450 96),Z4975,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z5743,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R (R Z6845 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z694,Z4422,Z7775,Z694⟩,⟨(R u96 Z1606 96),Z5137,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2465 48),Z6065,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3531,Z7064,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3832,(R (R (R Z7250 u34 34) u74 74) u98 98),(R u65 Z227 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4668,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1960 118),Z5328,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2862 u52 52) u54 54),Z6392,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z374,Z4054,(R (R Z7401 u34 34) u98 98),Z374⟩,⟨(R u25 Z1309 25),Z4839,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2133,Z5574,Z2133,Z2133⟩,⟨Z3150,(R Z6731 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z599,Z4254,(R (R (R Z7588 u34 34) u83 83) u98 98),Z599⟩,⟨Z1502,Z5045,Z1502,Z1502⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨Z3393,(R Z6899 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z749,Z4478,Z7850,Z749⟩,⟨(R u96 Z1644 96),Z5171,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2516 113),(R (R Z6130 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,Z7087,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7143 u123 123),(R u65 Z23 65)⟩,⟨Z894,Z4530,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5201,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R (R Z6195 u34 34) u74 74) u98 98),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z284,Z3874,(R (R Z7297 u34 34) u98 98),Z284⟩,⟨Z1155,Z4732,Z1155,Z1155⟩,⟨Z2016,Z5396,Z2016,Z2016⟩,⟨(R u50 Z2964 50),(R (R Z6536 u34 34) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u65 Z450 65),Z4114,(R (R Z7452 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u25 Z1371 25),Z4905,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2197,Z5657,Z2197,Z2197⟩,⟨Z3233,(R (R Z6769 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z648,Z4326,(R Z7629 u83 83),Z648⟩,⟨(R u96 Z1547 96),Z5071,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5872,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3447,(R Z6957 u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z7181 u74 74),(R u65 Z67 65)⟩,⟨(R Z933 u114 114),Z4578,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u116 Z1852 116),Z5231,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z6255 u34 34) u98 98),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z309,Z3980,(R Z7323 u83 83),Z309⟩,⟨(R (R Z1200 u83 83) u85 85),Z4754,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),Z5505,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6566 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4166,(R (R Z7499 u83 83) u123 123),Z518⟩,⟨(R u32 Z1419 32),Z4926,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6805,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z668,Z4392,(R (R Z7751 u34 34) u98 98),Z668⟩,⟨(R u32 Z1578 32),Z5113,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z6030,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z182,Z3783,(R Z7212 u74 74),Z182⟩,⟨Z1027,Z4634,Z1027,Z1027⟩,⟨Z1907,Z5280,Z1907,Z1907⟩,⟨Z2823,Z6336,Z2823,Z2823⟩⟩,⟨⟨(R Z347 u67 67),Z4022,Z7369,(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z4782,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5541,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z6652,Z3115,Z3115⟩⟩,⟨⟨(R Z559 u67 67),Z4214,Z7543,(R Z559 u67 67)⟩,⟨(R u96 Z1457 96),Z4984,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z5749,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,(R Z6854 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4438,(R Z7792 u123 123),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1627 32),Z5144,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),Z6092,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3543,(R Z7069 u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3856,(R (R (R Z7256 u34 34) u74 74) u98 98),(R Z244 u85 85)⟩,⟨(R u21 Z1098 21),Z4678,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1978,Z5339,Z1978,Z1978⟩,⟨(R u118 Z2869 118),(R (R (R Z6409 u34 34) u83 83) u98 98),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z379,Z4064,Z7407,Z379⟩,⟨(R u25 Z1315 25),Z4858,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2139,Z5580,Z2139,Z2139⟩,⟨Z3155,(R (R Z6738 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z612 u74 74),Z4270,(R (R (R Z7594 u34 34) u83 83) u98 98),(R Z612 u74 74)⟩,⟨(R Z1515 u89 89),Z5055,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2305,Z5816,Z2305,Z2305⟩,⟨Z3399,(R (R (R Z6907 u34 34) u74 74) u98 98),Z3399,Z3399⟩⟩,⟨⟨Z767,Z4492,Z767,Z767⟩,⟨(R u96 Z1648 96),Z5176,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2520 113),Z6140,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,Z7094,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,Z7151,(R u65 Z31 65)⟩,⟨(R u50 Z898 50),Z4538,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1813 u67 67),Z5206,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6208 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z289,Z3878,(R Z7305 u123 123),Z289⟩,⟨(R u21 Z1162 21),Z4736,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2025 u111 111),Z5402,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2985,(R (R Z6544 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z472,Z4124,(R Z7466 u123 123),Z472⟩,⟨Z1378,Z4909,Z1378,Z1378⟩,⟨Z2204,Z5662,Z2204,Z2204⟩,⟨Z3252,Z6776,Z3252,Z3252⟩⟩,⟨⟨Z653,Z4342,(R (R Z7733 u34 34) u98 98),Z653⟩,⟨(R u96 Z1557 96),Z5080,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z5958,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,(R (R Z6992 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7187 u74 74),Z158⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4594,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z5242,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6285 u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3988,(R Z7329 u83 83),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4763,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z5522,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z6572,Z3052,Z3052⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4182,(R (R Z7524 u34 34) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z4935,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5712,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3320,(R Z6811 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z676,Z4400,(R (R (R Z7764 u34 34) u98 98) u123 123),Z676⟩,⟨(R u32 Z1582 32),Z5120,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z6039,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3514,(R (R Z7051 u74 74) u123 123),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3824,(R (R Z7218 u74 74) u83 83),Z187⟩,⟨(R u116 Z1031 116),Z4650,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1923,Z5294,Z1923,Z1923⟩,⟨Z2834,Z6346,Z2834,Z2834⟩⟩,⟨⟨(R Z352 u67 67),Z4030,(R Z7381 u123 123),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z4795,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2112,Z5558,Z2112,Z2112⟩,⟨(R (R Z3131 u53 53) u57 57),Z6700,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4228,Z7549,(R Z564 u67 67)⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5001,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u112 Z2275 112),Z5766,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,(R Z6879 u123 123),Z3352,Z3352⟩⟩,⟨⟨Z724,Z4448,Z7799,Z724⟩,⟨(R u32 Z1634 32),Z5153,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2484 112),(R Z6104 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,Z7075,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z263,Z3860,(R Z7264 u74 74),Z263⟩,⟨(R Z1121 u54 54),Z4688,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1993,Z5361,Z1993,Z1993⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6414 u83 83),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z385,Z4074,(R Z7414 u83 83),Z385⟩,⟨Z1333,Z4863,Z1333,Z1333⟩,⟨Z2146,Z5586,Z2146,Z2146⟩,⟨(R Z3179 u54 54),Z6747,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z618,Z4282,(R Z7598 u83 83),Z618⟩,⟨Z1519,Z5059,Z1519,Z1519⟩,⟨Z2312,Z5837,Z2312,Z2312⟩,⟨Z3424,(R (R Z6922 u34 34) u98 98),Z3424,Z3424⟩⟩,⟨⟨(R Z775 u111 111),Z4502,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1652 96),Z5183,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6156,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3649,(R Z7103 u83 83),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3703,Z7167,(R u1 Z36 1)⟩,⟨(R u50 Z902 50),Z4550,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1818,Z5216,Z1818,Z1818⟩,⟨(R u113 Z2718 113),Z6236,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z294,Z3882,Z7311,Z294⟩,⟨Z1173,Z4740,Z1173,Z1173⟩,⟨Z2030,Z5411,Z2030,Z2030⟩,⟨(R Z2994 u114 114),(R (R Z6557 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z477,Z4136,Z7485,Z477⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z4913,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2208,Z5684,Z2208,Z2208⟩,⟨(R (R Z3262 u111 111) u123 123),(R (R Z6783 u34 34) u98 98),(R (R Z3262 u111 111) u123 123),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨Z658,Z4362,(R (R (R Z7739 u34 34) u98 98) u123 123),Z658⟩,⟨(R u96 Z1561 96),Z5087,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R (R Z6998 u34 34) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3759,(R Z7193 u74 74),(R Z162 u3 3)⟩,⟨Z990,Z4606,Z990,Z990⟩,⟨(R (R Z1893 u5 5) u33 33),Z5263,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2797,Z6293,Z2797,Z2797⟩⟩,⟨⟨Z329,Z3998,(R (R Z7354 u34 34) u98 98),Z329⟩,⟨(R u32 Z1216 32),Z4769,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z5529,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3092 116),Z6600,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z541,Z4194,(R (R Z7530 u34 34) u98 98),Z541⟩,⟨(R u96 Z1440 96),Z4950,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z5731,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3324,(R (R Z6839 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4408,(R (R (R Z7768 u34 34) u98 98) u123 123),Z680⟩,⟨(R u96 Z1602 96),Z5131,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),(R Z6052 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3522,(R (R Z7058 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3828,(R (R (R Z7225 u74 74) u83 83) u123 123),(R Z191 u67 67)⟩,⟨(R u21 Z1044 21),Z4658,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1948 u54 54),Z5306,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2838,(R (R Z6363 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨Z359,Z4044,(R Z7395 u123 123),Z359⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4816,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2122,Z5564,Z2122,Z2122⟩,⟨Z3137,Z6717,Z3137,Z3137⟩⟩,⟨⟨Z587,Z4238,(R Z7562 u123 123),Z587⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5017,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u112 Z2285 112),Z5784,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨Z740,Z4462,(R Z7828 u123 123),Z740⟩,⟨(R u32 Z1639 32),Z5163,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2512 113),Z6115,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7081,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3864,(R Z7275 u74 74),(R Z268 u5 5)⟩,⟨Z1138,Z4708,Z1138,Z1138⟩,⟨Z2002,Z5374,Z2002,Z2002⟩,⟨(R u113 Z2936 113),(R Z6422 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z392,Z4084,(R (R Z7421 u83 83) u123 123),Z392⟩,⟨(R Z1355 u89 89),Z4881,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z5602,Z2165,Z2165⟩,⟨(R Z3184 u54 54),(R Z6755 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z634,Z4298,(R Z7605 u83 83),Z634⟩,⟨(R u32 Z1523 32),Z5063,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,Z5858,Z2318,Z2318⟩,⟨Z3432,Z6928,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4512,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5188,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2661 116),Z6166,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3656,(R (R Z7128 u34 34) u98 98),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R (R (R Z7135 u34 34) u98 98) u123 123),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4522,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5197,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2672 116),(R (R Z6184 u74 74) u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z277,Z3871,(R Z7291 u74 74),Z277⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨Z2010,Z5391,Z2010,Z2010⟩,⟨Z2959,(R (R Z6444 u83 83) u123 123),Z2959,Z2959⟩⟩,⟨⟨Z405,Z4102,(R (R Z7449 u34 34) u98 98),Z405⟩,⟨Z1360,Z4900,Z1360,Z1360⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),Z5652,(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3211,Z6764,Z3211,Z3211⟩⟩,⟨⟨Z645,Z4314,(R Z7617 u83 83),Z645⟩,⟨(R u32 Z1534 32),Z5068,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z5868,Z2341,Z2341⟩,⟨Z3439,(R (R Z6949 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R (R Z7178 u34 34) u74 74) u98 98),(R u1 Z43 1)⟩,⟨Z930,Z4566,Z930,Z930⟩,⟨(R (R Z1844 u34 34) u52 52),Z5226,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u118 Z2775 118),(R Z6244 u83 83),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z299,Z3974,(R Z7318 u123 123),Z299⟩,⟨(R (R Z1197 u83 83) u85 85),Z4745,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z5453,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R (R (R Z6563 u34 34) u98 98) u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z483 u9 9),Z4150,(R Z7494 u83 83),(R Z483 u9 9)⟩,⟨Z1413,Z4920,Z1413,Z1413⟩,⟨Z2217,Z5697,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6802,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z665,Z4382,(R (R (R Z7746 u34 34) u98 98) u123 123),Z665⟩,⟨(R u32 Z1575 32),Z5107,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z6022 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7034 u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z179,Z3764,(R Z7207 u74 74),Z179⟩,⟨(R Z1011 u52 52),Z4626,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1901,Z5269,Z1901,Z1901⟩,⟨Z2818,Z6320,Z2818,Z2818⟩⟩,⟨⟨Z340,Z4012,(R (R Z7361 u34 34) u98 98),Z340⟩,⟨(R u96 Z1232 96),Z4777,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2079,Z5538,Z2079,Z2079⟩,⟨Z3105,Z6628,Z3105,Z3105⟩⟩,⟨⟨Z550,Z4206,(R Z7537 u123 123),Z550⟩,⟨(R u96 Z1451 96),Z4977,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z5744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3331,(R (R (R Z6846 u34 34) u98 98) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z695,Z4426,Z7778,Z695⟩,⟨(R u96 Z1607 96),Z5139,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),Z6066,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3533,(R Z7066 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3852,(R (R (R Z7253 u34 34) u74 74) u98 98),(R u65 Z231 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4670,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1966 118),Z5330,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2865 u52 52),(R Z6393 u123 123),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z375,Z4056,Z7402,Z375⟩,⟨(R u25 Z1310 25),Z4847,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2134,Z5575,Z2134,Z2134⟩,⟨Z3152,Z6732,Z3152,Z3152⟩⟩,⟨⟨Z600,Z4258,(R (R (R Z7589 u34 34) u83 83) u98 98),Z600⟩,⟨Z1508,Z5046,Z1508,Z1508⟩,⟨Z2300,Z5810,Z2300,Z2300⟩,⟨Z3394,(R Z6901 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z761,Z4482,(R Z7851 u123 123),Z761⟩,⟨(R u96 Z1645 96),Z5172,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2517 113),Z6134,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,Z7091,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7145,(R u65 Z28 65)⟩,⟨Z895,Z4532,Z895,Z895⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5202,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z286,Z3875,Z7299,Z286⟩,⟨(R u21 Z1159 21),Z4733,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2019,Z5397,Z2019,Z2019⟩,⟨Z2965,(R (R Z6538 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4116,Z7453,(R (R Z455 u74 74) u89 89)⟩,⟨(R u25 Z1374 25),Z4906,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2199,Z5658,Z2199,Z2199⟩,⟨Z3234,Z6770,Z3234,Z3234⟩⟩,⟨⟨Z650,Z4330,(R (R Z7630 u83 83) u123 123),Z650⟩,⟨(R u96 Z1548 96),Z5072,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5954,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3451,(R (R (R Z6961 u34 34) u83 83) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3719,(R Z7184 u74 74),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z934 u114 114),Z4582,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1853,Z5233,Z1853,Z1853⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6262,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z310,Z3982,(R Z7324 u83 83),Z310⟩,⟨Z1201,Z4757,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z5508,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6568 u34 34) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4168,(R Z7500 u83 83),Z519⟩,⟨(R u32 Z1420 32),Z4929,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5705,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6808 u34 34) u83 83) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z669,Z4394,(R (R (R Z7752 u34 34) u98 98) u123 123),Z669⟩,⟨(R u32 Z1579 32),Z5114,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z6032,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,(R Z7044 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3820,(R (R Z7213 u74 74) u123 123),Z184⟩,⟨(R u116 Z1028 116),Z4638,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1919,Z5288,Z1919,Z1919⟩,⟨Z2829,Z6338,Z2829,Z2829⟩⟩,⟨⟨(R Z348 u67 67),Z4024,Z7370,(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z4785,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5543,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z6692,Z3121,Z3121⟩⟩,⟨⟨(R Z560 u67 67),Z4222,(R Z7544 u123 123),(R Z560 u67 67)⟩,⟨(R u96 Z1458 96),Z4996,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z5751,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4442,Z7793,(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),Z5145,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z6098,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,(R (R Z7072 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z247,Z3857,(R Z7261 u74 74),Z247⟩,⟨(R u21 Z1100 21),Z4680,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1988,Z5353,Z1988,Z1988⟩,⟨(R u118 Z2870 118),(R (R (R Z6410 u34 34) u83 83) u98 98),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z380,Z4066,(R Z7409 u123 123),Z380⟩,⟨(R u25 Z1316 25),Z4860,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2140,Z5582,Z2140,Z2140⟩,⟨Z3156,Z6739,Z3156,Z3156⟩⟩,⟨⟨(R Z614 u74 74),Z4274,(R (R (R (R Z7595 u34 34) u83 83) u98 98) u123 123),(R Z614 u74 74)⟩,⟨(R Z1516 u85 85),Z5056,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2306,Z5819,Z2306,Z2306⟩,⟨Z3412,(R Z6914 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R Z772 u111 111),Z4494,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1649 96),Z5177,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 Z2521 113) u114 114),Z6144,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3644,(R (R (R Z7097 u34 34) u83 83) u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,Z7154,(R u65 Z32 65)⟩,⟨(R u50 Z899 50),Z4542,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1814 u67 67),Z5208,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6223 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z291,Z3879,Z7306,Z291⟩,⟨(R u21 Z1163 21),Z4737,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2027 u111 111),Z5404,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2988,(R (R Z6553 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z473,Z4126,Z7467,Z473⟩,⟨Z1380,Z4910,Z1380,Z1380⟩,⟨Z2205,Z5671,Z2205,Z2205⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z6777 u123 123),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨Z654,Z4346,(R (R Z7734 u34 34) u98 98),Z654⟩,⟨(R u96 Z1558 96),Z5081,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R Z5964 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,(R (R Z6993 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R Z7188 u74 74),Z159⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4598,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1866 u98 98),Z5248,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2787,(R Z6286 u123 123),Z2787,Z2787⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3990,(R (R Z7330 u83 83) u123 123),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z4764,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z5524,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,Z6586,Z3075,Z3075⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4184,(R (R Z7527 u34 34) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z4936,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5720,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3321,(R Z6814 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z677,Z4402,(R (R Z7765 u34 34) u98 98),Z677⟩,⟨(R u96 Z1599 96),Z5122,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z6040,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,Z7053,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3825,(R (R Z7220 u74 74) u83 83),(R Z188 u67 67)⟩,⟨(R u116 Z1034 116),Z4652,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨Z2835,Z6348,Z2835,Z2835⟩⟩,⟨⟨Z353,Z4034,Z7382,Z353⟩,⟨(R u96 Z1247 96),Z4798,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,Z5560,Z2113,Z2113⟩,⟨Z3132,Z6708,Z3132,Z3132⟩⟩,⟨⟨Z565,Z4230,(R Z7550 u123 123),Z565⟩,⟨(R u25 Z1473 25),Z5007,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2279 112),Z5770,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,Z6880,Z3375,Z3375⟩⟩,⟨⟨Z735,Z4450,(R Z7801 u123 123),Z735⟩,⟨(R u32 Z1636 32),Z5155,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),Z6106,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,Z7078,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z264,Z3861,(R Z7268 u74 74),Z264⟩,⟨Z1133,Z4690,Z1133,Z1133⟩,⟨Z1996,Z5362,Z1996,Z1996⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6416 u83 83),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z386,Z4078,(R Z7415 u83 83),Z386⟩,⟨Z1348,Z4864,Z1348,Z1348⟩,⟨(R Z2157 u34 34),Z5591,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3180 u54 54),(R Z6750 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z621,Z4286,(R Z7601 u83 83),Z621⟩,⟨(R u32 Z1520 32),Z5060,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z5848,Z2313,Z2313⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨Z777,Z4506,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5184,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6159,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3651,(R Z7104 u83 83),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7168 u123 123),(R u1 Z37 1)⟩,⟨(R u50 Z903 50),Z4554,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1825,Z5217,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z6237,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z295,Z3883,Z7312,Z295⟩,⟨Z1184,Z4741,Z1184,Z1184⟩,⟨(R u48 Z2032 48),Z5413,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2996 u114 114),(R (R Z6558 u34 34) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z478,Z4138,(R Z7488 u123 123),Z478⟩,⟨(R (R Z1409 u89 89) u123 123),Z4914,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2209,Z5685,Z2209,Z2209⟩,⟨Z3264,(R Z6793 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z659,Z4366,(R (R Z7740 u34 34) u98 98),Z659⟩,⟨Z1570,Z5089,Z1570,Z1570⟩,⟨(R u48 Z2361 48),(R (R Z5991 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,(R (R (R Z6999 u34 34) u98 98) u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3760,(R Z7201 u74 74),(R Z163 u3 3)⟩,⟨Z991,Z4610,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5264,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2807,(R Z6298 u83 83),Z2807,Z2807⟩⟩,⟨⟨Z330,Z4002,(R (R Z7355 u34 34) u98 98),Z330⟩,⟨(R u32 Z1218 32),Z4770,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z5530,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3093 116),Z6614,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z542,Z4196,Z7531,Z542⟩,⟨(R u96 Z1444 96),Z4953,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z5733,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3325,(R (R Z6840 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z681,Z4410,Z7769,Z681⟩,⟨(R u96 Z1603 96),Z5132,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2460 48),(R (R Z6061 u34 34) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3524,Z7059,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3829,(R (R Z7226 u74 74) u83 83),(R Z192 u67 67)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4660,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5308,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2839,Z6365,Z2839,Z2839⟩⟩,⟨⟨Z360,Z4046,Z7396,Z360⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4818,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2125,Z5565,Z2125,Z2125⟩,⟨Z3141,(R Z6718 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z588,Z4242,Z7563,Z588⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5019,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u112 Z2286 112),Z5785,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3388,(R (R Z6891 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z745,Z4466,(R Z7830 u123 123),Z745⟩,⟨(R u32 Z1640 32),Z5164,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2513 113),(R Z6118 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z7082 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3866,(R (R Z7276 u74 74) u123 123),(R Z270 u5 5)⟩,⟨(R u118 Z1139 118),Z4710,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2004,Z5376,Z2004,Z2004⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z6434 u83 83),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z398,Z4086,(R Z7422 u83 83),Z398⟩,⟨(R (R Z1356 u74 74) u89 89),Z4885,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5603,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u118 Z3189 118),(R Z6756 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4302,(R Z7608 u83 83),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5064,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,Z5859,Z2319,Z2319⟩,⟨Z3433,(R Z6930 u123 123),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4514,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5189,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2662 116),Z6168,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3658,(R (R Z7129 u34 34) u98 98),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R (R Z7136 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5198,Z1765,Z1765⟩,⟨(R u116 Z2673 116),(R (R (R Z6193 u34 34) u74 74) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z281,Z3872,Z7293,Z281⟩,⟨(R u21 Z1149 21),Z4726,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2013,Z5393,Z2013,Z2013⟩,⟨(R u50 Z2961 50),(R Z6448 u83 83),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u65 Z443 65),Z4106,(R (R Z7450 u34 34) u98 98),(R u65 Z443 65)⟩,⟨(R u25 Z1362 25),Z4903,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2189,Z5655,Z2189,Z2189⟩,⟨Z3222,Z6765,Z3222,Z3222⟩⟩,⟨⟨Z646,Z4318,(R Z7627 u83 83),Z646⟩,⟨(R u32 Z1535 32),Z5069,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5870,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3445,Z6950,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7179 u74 74),(R u65 Z62 65)⟩,⟨(R Z931 u114 114),Z4568,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1850 116),Z5227,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 Z2776 118),(R (R Z6253 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z300,Z3976,Z7319,Z300⟩,⟨(R Z1198 u85 85),Z4749,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z5459,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R (R (R Z6564 u34 34) u98 98) u123 123),Z3009,Z3009⟩⟩,⟨⟨(R Z484 u9 9),Z4154,(R Z7497 u83 83),(R Z484 u9 9)⟩,⟨(R u32 Z1414 32),Z4922,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z5702,Z2219,Z2219⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6803,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z666,Z4386,(R (R Z7747 u34 34) u98 98),Z666⟩,⟨(R u32 Z1576 32),Z5108,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),Z6026,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7039 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z180,Z3780,(R Z7208 u74 74),Z180⟩,⟨(R Z1014 u52 52),Z4628,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1905,Z5273,Z1905,Z1905⟩,⟨Z2821,Z6324,Z2821,Z2821⟩⟩,⟨⟨Z341,Z4014,Z7363,Z341⟩,⟨(R u96 Z1235 96),Z4778,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z5539,Z2083,Z2083⟩,⟨Z3108,Z6640,Z3108,Z3108⟩⟩,⟨⟨Z551,Z4210,Z7539,Z551⟩,⟨(R u96 Z1452 96),Z4979,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z5745,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,(R (R Z6847 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z697,Z4430,Z7781,Z697⟩,⟨(R u96 Z1608 96),Z5141,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),Z6076,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,Z7067,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R (R (R Z7254 u34 34) u74 74) u98 98),(R u65 Z233 65)⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨(R (R Z1972 u98 98) u110 110),Z5333,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6395 u123 123),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z377,Z4058,Z7403,Z377⟩,⟨(R u25 Z1312 25),Z4848,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2135,Z5576,Z2135,Z2135⟩,⟨Z3153,Z6734,Z3153,Z3153⟩⟩,⟨⟨Z601,Z4262,(R (R (R Z7590 u34 34) u83 83) u98 98),Z601⟩,⟨(R (R Z1513 u85 85) u89 89),Z5052,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2301,Z5813,Z2301,Z2301⟩,⟨Z3395,(R Z6903 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z762,Z4486,(R Z7852 u123 123),Z762⟩,⟨(R u96 Z1646 96),Z5173,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),Z6136,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z7092,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,Z7148,(R u65 Z29 65)⟩,⟨(R u50 Z896 50),Z4534,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5203,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6198 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z287,Z3876,Z7300,Z287⟩,⟨(R u21 Z1160 21),Z4734,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2022,Z5399,Z2022,Z2022⟩,⟨(R u50 Z2966 50),(R (R Z6541 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z470,Z4118,Z7454,Z470⟩,⟨(R u25 Z1375 25),Z4907,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2200,Z5659,Z2200,Z2200⟩,⟨Z3235,Z6771,Z3235,Z3235⟩⟩,⟨⟨Z651,Z4334,(R Z7631 u83 83),Z651⟩,⟨(R u96 Z1549 96),Z5076,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2347 u111 111),Z5955,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,(R Z6962 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7185 u74 74),Z141⟩,⟨Z941,Z4584,Z941,Z941⟩,⟨(R u116 Z1854 116),Z5236,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6280,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z320,Z3984,(R Z7325 u83 83),Z320⟩,⟨(R u32 Z1203 32),Z4760,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z5514,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6569,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4174,(R (R Z7522 u34 34) u98 98),Z522⟩,⟨(R u32 Z1424 32),Z4930,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u111 111),Z5706,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,(R Z6809 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z670,Z4396,(R (R Z7753 u34 34) u98 98),Z670⟩,⟨(R u32 Z1580 32),Z5115,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R Z6034 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,(R Z7049 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z185,Z3821,(R Z7214 u74 74),Z185⟩,⟨Z1029,Z4642,Z1029,Z1029⟩,⟨Z1920,Z5291,Z1920,Z1920⟩,⟨Z2832,Z6340,Z2832,Z2832⟩⟩,⟨⟨(R Z349 u67 67),Z4026,(R Z7375 u123 123),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z4789,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5547,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6694 u123 123),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4224,Z7545,(R Z562 u67 67)⟩,⟨Z1463,Z4998,Z1463,Z1463⟩,⟨(R u112 Z2273 112),Z5752,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,(R Z6867 u123 123),Z3341,Z3341⟩⟩,⟨⟨(R Z721 u110 110),Z4444,(R Z7794 u123 123),(R Z721 u110 110)⟩,⟨(R u32 Z1630 32),Z5146,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2482 112),Z6100,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,Z7073,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z261,Z3858,(R Z7262 u74 74),Z261⟩,⟨(R u21 Z1101 21),Z4682,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1989,Z5356,Z1989,Z1989⟩,⟨(R u116 Z2872 116),(R (R (R Z6411 u34 34) u83 83) u98 98),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z382,Z4068,Z7410,Z382⟩,⟨(R u25 Z1317 25),Z4861,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2142,Z5583,Z2142,Z2142⟩,⟨Z3157,Z6740,Z3157,Z3157⟩⟩,⟨⟨Z616,Z4276,(R (R (R Z7596 u34 34) u83 83) u98 98),Z616⟩,⟨(R (R Z1517 u85 85) u89 89),Z5057,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2308,Z5833,Z2308,Z2308⟩,⟨Z3417,(R (R Z6915 u74 74) u123 123),Z3417,Z3417⟩⟩,⟨⟨(R Z773 u111 111),Z4496,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1650 96),Z5179,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6153,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3645,(R Z7098 u83 83),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3699,(R Z7156 u123 123),(R (R u65 Z34 65) u67 67)⟩,⟨Z900,Z4546,Z900,Z900⟩,⟨(R Z1815 u67 67),Z5211,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6224 u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z292,Z3880,(R Z7307 u83 83),Z292⟩,⟨(R u21 Z1164 21),Z4738,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2028 u111 111),Z5406,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2991,(R (R Z6554 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨Z474,Z4130,Z7470,Z474⟩,⟨Z1385,Z4911,Z1385,Z1385⟩,⟨Z2206,Z5679,Z2206,Z2206⟩,⟨(R Z3259 u123 123),Z6778,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z656,Z4354,(R (R Z7737 u34 34) u98 98),Z656⟩,⟨(R u96 Z1559 96),Z5083,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z5966,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R (R Z6994 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3756,(R (R Z7189 u74 74) u83 83),Z160⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4600,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z5259,Z1871,Z1871⟩,⟨Z2795,(R Z6287 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3994,(R Z7331 u83 83),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4766,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z5525,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3077 u52 52),Z6588,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4186,(R (R Z7528 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z4938,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨Z3322,(R (R Z6816 u83 83) u123 123),Z3322,Z3322⟩⟩,⟨⟨Z678,Z4404,(R (R (R Z7766 u34 34) u98 98) u123 123),Z678⟩,⟨(R u96 Z1600 96),Z5126,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z6044,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3519,Z7054,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3826,(R (R Z7223 u74 74) u83 83),(R Z189 u67 67)⟩,⟨(R u116 Z1035 116),Z4654,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1928,Z5304,Z1928,Z1928⟩,⟨Z2836,(R (R Z6361 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z354,Z4038,Z7392,Z354⟩,⟨(R u25 Z1255 25),Z4799,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2116,Z5561,Z2116,Z2116⟩,⟨Z3134,(R Z6712 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z567,Z4232,Z7551,Z567⟩,⟨Z1476,Z5011,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z5772,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3380,(R Z6883 u123 123),Z3380,Z3380⟩⟩,⟨⟨Z737,Z4454,(R Z7813 u123 123),Z737⟩,⟨(R u32 Z1637 32),Z5158,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6111,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z266,Z3862,(R Z7269 u74 74),Z266⟩,⟨(R u118 Z1134 118),Z4692,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1999,Z5368,Z1999,Z1999⟩,⟨(R u113 Z2924 113),(R Z6418 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z389,Z4080,(R Z7416 u83 83),Z389⟩,⟨Z1351,Z4866,Z1351,Z1351⟩,⟨Z2159,Z5597,Z2159,Z2159⟩,⟨Z3181,(R (R Z6751 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z622,Z4290,(R (R Z7603 u83 83) u123 123),Z622⟩,⟨(R u32 Z1521 32),Z5061,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z5849,Z2314,Z2314⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4508,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5185,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2613 113),Z6160,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3652,(R (R Z7105 u83 83) u123 123),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,Z7169,(R u1 Z38 1)⟩,⟨(R Z904 u17 17),Z4556,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1827,Z5222,Z1827,Z1827⟩,⟨(R u113 Z2724 113),Z6240,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z296,Z3884,Z7313,Z296⟩,⟨Z1194,Z4742,Z1194,Z1194⟩,⟨(R u48 Z2035 48),Z5414,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2997 u114 114),(R (R Z6560 u34 34) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z479,Z4142,(R (R (R Z7491 u34 34) u83 83) u98 98),Z479⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z4915,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2211,Z5689,Z2211,Z2211⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6796 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z660,Z4370,(R (R Z7741 u34 34) u98 98),Z660⟩,⟨Z1572,Z5091,Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z5998,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R (R Z7000 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3761,(R (R Z7202 u74 74) u83 83),(R Z164 u3 3)⟩,⟨Z992,Z4616,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5265,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6300 u83 83),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4004,(R (R Z7358 u34 34) u98 98),Z334⟩,⟨(R u32 Z1219 32),Z4771,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z5531,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3094,Z6616,Z3094,Z3094⟩⟩,⟨⟨Z544,Z4198,Z7532,Z544⟩,⟨(R u96 Z1445 96),Z4957,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z5737,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,(R (R Z6841 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z692,Z4416,Z7773,Z692⟩,⟨(R u96 Z1604 96),Z5134,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2462 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,Z7060,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,(R (R (R Z7248 u34 34) u74 74) u98 98),(R u65 Z221 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4662,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u118 Z1953 118),Z5309,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2840,Z6389,Z2840,Z2840⟩⟩,⟨⟨Z365,Z4050,(R Z7397 u123 123),Z365⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4822,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2128,Z5568,Z2128,Z2128⟩,⟨Z3143,(R (R Z6721 u34 34) u98 98),Z3143,Z3143⟩⟩,⟨⟨Z590,Z4246,Z7565,Z590⟩,⟨(R u25 Z1485 25),Z5032,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2287 112),Z5788,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3390,Z6897,Z3390,Z3390⟩⟩,⟨⟨Z747,Z4470,(R Z7832 u123 123),Z747⟩,⟨(R u32 Z1642 32),Z5165,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2514 113),(R Z6120 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R Z7085 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3868,(R Z7287 u74 74),(R Z272 u5 5)⟩,⟨(R u118 Z1140 118),Z4714,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2006,Z5378,Z2006,Z2006⟩,⟨Z2946,(R Z6436 u83 83),Z2946,Z2946⟩⟩,⟨⟨Z401,Z4090,(R (R Z7444 u34 34) u98 98),Z401⟩,⟨(R (R Z1357 u74 74) u89 89),Z4887,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u110 110),Z5624,(R (R (R Z2184 u74 74) u98 98) u110 110),(R (R (R Z2184 u74 74) u98 98) u110 110)⟩,⟨Z3191,(R Z6760 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4306,(R Z7609 u83 83),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5065,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z5861,Z2338,Z2338⟩,⟨Z3434,(R (R Z6936 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4516,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5191,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2663 116),(R Z6172 u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3660,(R (R Z7130 u34 34) u98 98),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7141,(R u65 Z22 65)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨Z1770,Z5200,Z1770,Z1770⟩,⟨(R u116 Z2674 116),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z283,Z3873,(R Z7294 u83 83),Z283⟩,⟨(R u21 Z1151 21),Z4730,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2015,Z5395,Z2015,Z2015⟩,⟨Z2962,(R (R Z6534 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z4110,(R (R (R Z7451 u34 34) u98 98) u123 123),(R u65 Z447 65)⟩,⟨Z1369,Z4904,Z1369,Z1369⟩,⟨Z2191,Z5656,Z2191,Z2191⟩,⟨Z3223,(R Z6766 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z647,Z4322,(R (R Z7628 u83 83) u123 123),Z647⟩,⟨(R u96 Z1546 96),Z5070,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z5871,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R Z7180 u74 74),(R u65 Z64 65)⟩,⟨(R Z932 u114 114),Z4574,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1851,Z5228,Z1851,Z1851⟩,⟨(R u118 Z2780 118),(R (R Z6254 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z308,Z3978,(R (R (R Z7322 u34 34) u83 83) u98 98),Z308⟩,⟨(R Z1199 u83 83),Z4751,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2045 48),Z5492,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R (R Z6565 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4162,(R Z7498 u83 83),Z512⟩,⟨(R u32 Z1418 32),Z4923,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,Z5703,Z2224,Z2224⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6804 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z667,Z4390,(R (R Z7750 u34 34) u98 98),Z667⟩,⟨(R u32 Z1577 32),Z5111,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z6029,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,(R (R Z7040 u74 74) u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z181,Z3782,(R Z7211 u74 74),Z181⟩,⟨(R Z1015 u52 52),Z4630,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1906,Z5275,Z1906,Z1906⟩,⟨Z2822,Z6334,Z2822,Z2822⟩⟩,⟨⟨Z346,Z4018,(R Z7368 u123 123),Z346⟩,⟨(R u96 Z1236 96),Z4779,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z5540,Z2084,Z2084⟩,⟨Z3109,(R Z6648 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z557,Z4212,Z7542,Z557⟩,⟨(R u96 Z1456 96),Z4980,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z5746,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,Z6852,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4434,Z7791,Z705⟩,⟨Z1624,Z5143,Z1624,Z1624⟩,⟨(R u48 Z2469 48),Z6086,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3540,Z7068,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3855,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),(R u65 Z238 65)⟩,⟨(R u21 Z1096 21),Z4676,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,Z5338,Z1977,Z1977⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6397,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z378,Z4062,Z7404,Z378⟩,⟨(R u25 Z1313 25),Z4854,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2136,Z5577,Z2136,Z2136⟩,⟨Z3154,(R Z6735 u83 83),Z3154,Z3154⟩⟩,⟨⟨Z611,Z4266,(R (R (R Z7593 u34 34) u83 83) u98 98),Z611⟩,⟨(R (R Z1514 u85 85) u89 89),Z5053,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2303,Z5815,Z2303,Z2303⟩,⟨Z3397,(R (R Z6904 u74 74) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z764,Z4490,Z764,Z764⟩,⟨(R u96 Z1647 96),Z5174,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2519 113),Z6138,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z7093 u123 123),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7150 u123 123),(R u65 Z30 65)⟩,⟨Z897,Z4536,Z897,Z897⟩,⟨Z1796,Z5204,Z1796,Z1796⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6202 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z288,Z3877,Z7303,Z288⟩,⟨(R u21 Z1161 21),Z4735,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2024 u111 111),Z5401,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2984,(R (R Z6542 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z471,Z4122,Z7460,Z471⟩,⟨(R u25 Z1376 25),Z4908,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨Z3236,Z6775,Z3236,Z3236⟩⟩,⟨⟨Z652,Z4338,(R (R Z7632 u83 83) u123 123),Z652⟩,⟨(R u96 Z1556 96),Z5077,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z5956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,(R (R Z6969 u83 83) u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z154,Z3733,(R (R Z7186 u74 74) u123 123),Z154⟩,⟨(R (R Z957 u3 3) u17 17),Z4586,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1863 116),Z5240,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6284,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3986,(R Z7328 u83 83),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z4761,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5521,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6570,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4178,(R (R Z7523 u34 34) u98 98),Z531⟩,⟨(R u32 Z1425 32),Z4932,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5707,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3319,(R Z6810 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4398,(R (R Z7763 u34 34) u98 98),Z671⟩,⟨(R u32 Z1581 32),Z5116,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R Z6036 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,(R Z7050 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R (R (R (R Z7217 u34 34) u74 74) u83 83) u98 98),Z186⟩,⟨(R u116 Z1030 116),Z4646,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1922,Z5293,Z1922,Z1922⟩,⟨Z2833,(R Z6344 u123 123),Z2833,Z2833⟩⟩,⟨⟨(R Z351 u67 67),Z4028,Z7376,(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z4791,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z5549,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6696 u123 123),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4226,Z7548,(R Z563 u67 67)⟩,⟨Z1466,Z5000,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z5764,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4446,Z7795,(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5147,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2483 112),(R Z6102 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,Z7074,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z262,Z3859,(R (R Z7263 u74 74) u123 123),Z262⟩,⟨(R u21 Z1103 21),Z4686,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1990,Z5359,Z1990,Z1990⟩,⟨(R u116 Z2873 116),(R (R (R Z6412 u34 34) u83 83) u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z383,Z4070,(R (R (R Z7413 u34 34) u83 83) u98 98),Z383⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨Z2143,Z5585,Z2143,Z2143⟩,⟨Z3158,Z6744,Z3158,Z3158⟩⟩,⟨⟨(R Z617 u74 74),Z4278,(R Z7597 u83 83),(R Z617 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5058,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2311,Z5834,Z2311,Z2311⟩,⟨Z3418,(R Z6919 u83 83),Z3418,Z3418⟩⟩,⟨⟨(R Z774 u111 111),Z4498,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1651 96),Z5182,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z6154,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,⟨Z3647,(R Z7099 u83 83),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z7157,Z35⟩,⟨(R u50 Z901 50),Z4548,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1817 u67 67),Z5215,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6230 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z293,Z3881,(R (R Z7310 u34 34) u98 98),Z293⟩,⟨Z1167,Z4739,Z1167,Z1167⟩,⟨(R Z2029 u111 111),Z5407,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2993 u114 114),(R (R Z6556 u34 34) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z475,Z4134,(R Z7484 u123 123),Z475⟩,⟨(R (R Z1407 u83 83) u89 89),Z4912,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2207,Z5683,Z2207,Z2207⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z6780 u83 83),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨Z657,Z4358,(R (R Z7738 u34 34) u98 98),Z657⟩,⟨(R u96 Z1560 96),Z5086,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R Z5989 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R (R Z6997 u34 34) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3758,(R (R (R Z7192 u34 34) u74 74) u98 98),Z161⟩,⟨Z989,Z4602,Z989,Z989⟩,⟨Z1873,Z5261,Z1873,Z1873⟩,⟨Z2796,(R Z6288 u123 123),Z2796,Z2796⟩⟩,⟨⟨Z328,Z3996,(R (R Z7353 u34 34) u98 98),Z328⟩,⟨(R u32 Z1215 32),Z4768,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z5526,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u52 52),(R Z6596 u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z539,Z4190,(R (R (R Z7529 u34 34) u98 98) u123 123),Z539⟩,⟨(R u32 Z1432 32),Z4948,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z5727,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3323,(R Z6817 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z679,Z4406,(R (R Z7767 u34 34) u98 98),Z679⟩,⟨(R u96 Z1601 96),Z5130,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),(R Z6050 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3521,(R Z7055 u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3827,(R (R Z7224 u74 74) u83 83),(R Z190 u67 67)⟩,⟨(R Z1036 u83 83),Z4656,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1933,Z5305,Z1933,Z1933⟩,⟨Z2837,(R (R Z6362 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z356,Z4042,(R Z7393 u123 123),Z356⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4805,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2121,Z5563,Z2121,Z2121⟩,⟨Z3135,(R Z6714 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z574,Z4234,Z7561,Z574⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5014,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u112 Z2281 112),Z5775,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨Z739,Z4458,(R Z7817 u123 123),Z739⟩,⟨(R u32 Z1638 32),Z5160,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2511 113),Z6112,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R Z7080 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z267,Z3863,(R Z7274 u74 74),Z267⟩,⟨(R u118 Z1137 118),Z4694,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2001,Z5372,Z2001,Z2001⟩,⟨(R u113 Z2927 113),(R Z6420 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z391,Z4082,(R Z7419 u83 83),Z391⟩,⟨(R (R Z1354 u74 74) u89 89),Z4875,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2162 u34 34),Z5601,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3182 u54 54),(R (R (R Z6754 u34 34) u74 74) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z628,Z4294,(R Z7604 u83 83),Z628⟩,⟨(R u32 Z1522 32),Z5062,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z5852,Z2315,Z2315⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4510,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5186,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2659 116),(R Z6164 u123 123),(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3654,(R Z7106 u83 83),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7174 u74 74),(R u1 Z40 1)⟩,⟨Z920,Z4558,Z920,Z920⟩,⟨(R (R Z1842 u34 34) u52 52),Z5223,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u118 Z2764 118),(R Z6242 u83 83),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z297,Z3885,Z7316,Z297⟩,⟨(R (R Z1195 u83 83) u85 85),Z4743,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),Z5417,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z6561 u34 34) u98 98) u123 123),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z480 u9 9),Z4146,(R Z7492 u83 83),(R Z480 u9 9)⟩,⟨(R (R Z1411 u83 83) u123 123),Z4916,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2212,Z5691,Z2212,Z2212⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6797,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z663,Z4374,(R (R Z7744 u34 34) u98 98),Z663⟩,⟨(R u32 Z1573 32),Z5097,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z6014,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R Z7007 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3762,(R (R (R Z7205 u34 34) u74 74) u98 98),(R Z165 u3 3)⟩,⟨Z995,Z4618,Z995,Z995⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5266,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6310 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z335,Z4006,(R (R Z7359 u34 34) u98 98),Z335⟩,⟨(R u32 Z1221 32),Z4773,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z5534,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3098 116),(R Z6622 u123 123),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z545,Z4200,Z7535,Z545⟩,⟨(R u96 Z1446 96),Z4971,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z5742,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3327,(R (R Z6844 u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z693,Z4418,(R Z7774 u123 123),Z693⟩,⟨(R u96 Z1605 96),Z5136,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2464 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3528,Z7061,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3831,(R (R (R Z7249 u34 34) u74 74) u98 98),(R u65 Z225 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4666,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z5312,Z1954,Z1954⟩,⟨(R (R Z2861 u52 52) u54 54),Z6391,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z366,Z4052,(R Z7398 u83 83),Z366⟩,⟨Z1307,Z4824,Z1307,Z1307⟩,⟨Z2131,Z5570,Z2131,Z2131⟩,⟨Z3147,(R Z6729 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z591,Z4250,(R Z7566 u123 123),Z591⟩,⟨(R u21 Z1486 21),Z5043,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2292,Z5795,Z2292,Z2292⟩,⟨Z3392,Z6898,Z3392,Z3392⟩⟩,⟨⟨Z748,Z4474,(R Z7849 u123 123),Z748⟩,⟨(R u96 Z1643 96),Z5168,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R (R Z6129 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7086,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z275,Z3869,(R (R Z7288 u74 74) u123 123),Z275⟩,⟨(R u118 Z1141 118),Z4718,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2007,Z5380,Z2007,Z2007⟩,⟨(R u50 Z2957 50),(R Z6440 u83 83),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z403,Z4094,(R (R Z7445 u34 34) u98 98),Z403⟩,⟨(R (R Z1358 u74 74) u89 89),Z4892,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5636,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u118 Z3193 118),(R Z6761 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4308,(R Z7611 u83 83),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z5862,Z2339,Z2339⟩,⟨Z3436,(R Z6944 u123 123),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4518,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5192,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2664 116),(R Z6177 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3663,(R (R Z7133 u34 34) u98 98),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40419 ok40419)
