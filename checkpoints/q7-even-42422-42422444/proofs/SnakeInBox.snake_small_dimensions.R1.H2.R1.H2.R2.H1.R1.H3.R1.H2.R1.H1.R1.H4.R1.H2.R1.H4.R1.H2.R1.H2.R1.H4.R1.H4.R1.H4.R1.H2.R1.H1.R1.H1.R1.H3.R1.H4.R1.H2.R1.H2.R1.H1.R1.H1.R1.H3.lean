import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31919 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 1135014319085289502) (lf 1597579) (lf 1597579)) (node (lf 12685058197) (lf 9297996778346138517550) (lf 12685058197) (lf 12685058197)) (node (lf 5436465169) (lf 1071947979437228070) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 7748380189865518874644) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46182978224149) (lf 7600977371862391160848) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001528610971) (lf 9150566947541339553850) (lf 138001528610971) (lf 138001528610971)) (node (lf 65427317907539) (lf 1157562556476244038) (lf 65427317907539) (lf 65427317907539)) (node (lf 139654621749430) (lf 7748542322750639390746) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 8117414157133615890572) (lf 8043681221830785957916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105533) (lf 9298276037806919712880) (lf 2105533) (lf 2105533)) (node (lf 138003407855771) (lf 7305658327697637818380) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889967) (lf 9002902918560800620594) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 368653) (lf 7527172394363048755240) (lf 368653) (lf 368653)) (node (lf 129206509478091) (lf 137449758998542) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105565) (lf 891803990382395406) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 9076843034835289964626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 954876383787122766) (lf 13624369291) (lf 13624369291)) (node (lf 12416639155) (lf 8855419035764380090414) (lf 12416639155) (lf 12416639155)) (node (lf 16174948497) (lf 945853789087875122) (lf 16174948497) (lf 16174948497)) (node (lf 7584161841) (lf 8560181044298291658772) (lf 7584161841) (lf 7584161841))) (node (node (lf 14362787992) (lf 8043492068447412797464) (lf 14362787992) (lf 14362787992)) (node (lf 4094009373) (lf 9298113886230101524552) (lf 4094009373) (lf 4094009373)) (node (lf 16577716439) (lf 1157560358258262098) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812360920) (lf 7453286337776762372134) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 8043537107742221467678) (lf 270353) (lf 270353)) (node (lf 5637734469) (lf 725164211797442572) (lf 5637734469) (lf 5637734469)) (node (lf 8389369933) (lf 7748515293456293724172) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7748524331441874059332) (lf 2105597) (lf 2105597))) (node (node (lf 104465417232550) (lf 9298113868637915480104) (lf 104465417232550) (lf 104465417232550)) (node (lf 5167996997) (lf 747686059164614682) (lf 5167996997) (lf 5167996997)) (node (lf 2007269) (lf 1125997771565187086) (lf 2007269) (lf 2007269)) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 6641530507245635469328) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 9298239976024551850036) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045651) (lf 945863684692525124) (lf 64327672045651) (lf 64327672045651)) (node (lf 65978550091828) (lf 6567788572444494970906) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 49481915809819) (lf 7822131141761518780444) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341807) (lf 9298239989218691383372) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 1157562559563251828) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 8781541983078813581350) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29689901285415) (lf 7379535385880762466334) (lf 29689901285415) (lf 29689901285415)) (node (lf 963883583378350274) (lf 1098955282677243916) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604055) (lf 9076707888363561631756) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 9076843027138708570180) (lf 3408153) (lf 3408153))) (node (node (lf 11879702697) (lf 9371729710346070769708) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769868) (lf 1157540563290570778) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789159081) (lf 945866977925742606) (lf 132506789159081) (lf 132506789159081)) (lf 3449251))) (node (node (node (lf 1187857) (lf 9297870661063897497616) (lf 1187857) (lf 1187857)) (node (lf 4094124059) (lf 9298059835337991585850) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771141) (lf 945864778902454305) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 9224173762259030786074) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 33537051025429) (lf 7600842270470639566876) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 9298239993616737894484) (lf 17114325167) (lf 17114325167)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245789) (lf 9224416963235979001894) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416524455) (lf 8043735266125826129950) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 141300398063630) (lf 13490512069) (lf 13490512069)) (node (lf 778329) (lf 1098959680723648526) (lf 778329) (lf 778329)) (node (lf 3506473) (lf 9003056051943247773766) (lf 3506473) (lf 3506473))) (node (node (lf 102266796671155) (lf 8855401020266358947884) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 1157522971909570598) (lf 114912858300615) (lf 114912858300615)) (node (lf 8322416684) (lf 1126030756914511886) (lf 8322416684) (lf 8322416684)) (lf 3506559)))) (node (node (node (node (lf 581671) (lf 954870335063883822) (lf 581671) (lf 581671)) (node (lf 1499191) (lf 8855355985369596788782) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 1098969577201500198) (lf 7583965257) (lf 7583965257)) (node (lf 131407411798191) (lf 7305712375291212873748) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117110136348821) (lf 8855364976076177129488) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150620029082) (lf 9298239979323086733370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415315) (lf 1157552661139882058) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 8560235090792355086362) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52231030431771) (lf 8043735265026314502172) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 10805583886) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675162) (lf 9002758782482003574796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824383) (lf 8560199075189475590194) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1433647) (lf 8043681228427855724584) (lf 1433647) (lf 1433647)) (node (lf 129206375243915) (lf 801729254290505748) (lf 129206375243915) (lf 129206375243915)) (node (lf 1777825) (lf 1071947978161569806) (lf 1777825) (lf 1777825)) (node (lf 3490121) (lf 9076897078030818508882) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143965709) (lf 1144027568137027662) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322675) (lf 9298239972726016966702) (lf 135802505322675) (lf 135802505322675)) (node (lf 5772050515) (lf 1071954575231434785) (lf 5772050515) (lf 5772050515)) (node (lf 132506789224625) (lf 9224263830953043476500) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774804) (lf 9371864807339775852568) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107373) (lf 9298239987019668127816) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1157559260223012968) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 9224173768856100552742) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 9371720695450234617886) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 1157532865769537548) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353243) (lf 9224254819355742208012) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 9224263857341322543172) (lf 3449251) (lf 3449251))) (node (node (lf 1071961176731410598) (lf 9150566937645734903848) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448837) (lf 1157522971104264218) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642281) (lf 1044942872669356046) (lf 66528037642281) (lf 66528037642281)) (lf 3473761))) (node (node (node (lf 918820095555379338) (lf 7600761199080276983824) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639157) (lf 8855337975369133785142) (lf 12416639157) (lf 12416639157)) (node (lf 48933972254741) (lf 1157552660737228868) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 7748380193164053757978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073885339) (lf 9150296715071022415900) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 693631310173945868) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 7748542329347709157414) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12215189671) (lf 7896044219945569435678) (lf 12215189671) (lf 12215189671)) (node (lf 1646665) (lf 1157562552583929868) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 9003056020057410568204) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 9076897070334237114436) (lf 3522841) (lf 3522841))) (node (node (lf 11879686289) (lf 9297996777246626889772) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139655) (lf 1157552657918656538) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992018976014504) (lf 1107996566926999566) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375485))) (node (node (node (lf 82209907429036952849072140) (lf 7527046280379342618640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254906427) (lf 9298077849736501100602) (lf 8254906427) (lf 8254906427)) (node (lf 121510330671253) (lf 1044943972181000225) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440148023) (lf 8560172040397571784730) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280084) (lf 8043591149838238384156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 8855419057754612645974) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 9002677717688710758412) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606779068) (lf 7305793456577180106802) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1515689) (lf 9298140884738121613342) (lf 1515689) (lf 1515689)) (node (lf 128107132035269) (lf 141300800765966) (lf 128107132035269) (lf 128107132035269)) (node (lf 761937) (lf 801725399422943246) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 9076870049835984470086) (lf 3391797) (lf 3391797))) (node (node (lf 1482805) (lf 9298140892434703007788) (lf 1482805) (lf 1482805)) (node (lf 131405532717255) (lf 1157532867514368038) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 6125012668180596998164) (lf 69826572574799) (lf 69826572574799)) (lf 981891930814890000)))) (node (node (node (node (lf 13490266265) (lf 954870335869190202) (lf 13490266265) (lf 13490266265)) (node (lf 34638307680295) (lf 8855364992568851546158) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448521) (lf 1125991177113255974) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913600174) (lf 9002812830075578630164) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 116560313385109) (lf 9371927853336512643088) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548349) (lf 8855355999663247949896) (lf 1548349) (lf 1548349)) (node (lf 122609976631495) (lf 1157560357721391178) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295481) (lf 8781695098869074690074) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613844549646) (lf 9150566931048665137180) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1614019) (lf 141300800765985) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 7453286323483111211020) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 9224281861844227407922) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3154436111) (lf 9150503887250951602216) (lf 3154436111) (lf 3154436111)) (node (lf 8634058124478226456770) (lf 909815645347594260) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925349) (lf 882803388063301646) (lf 1925349) (lf 1925349)) (lf 3490127))) (node (node (node (lf 41784394874893) (lf 1144046259834699888) (lf 41784394874893) (lf 41784394874893)) (node (lf 12819292327) (lf 8043618184630142189620) (lf 12819292327) (lf 12819292327)) (node (lf 981902380739748034) (lf 1157562555134066738) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011328954544) (lf 8781596016378737475604) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1777817) (lf 6346391615862070296604) (lf 1777817) (lf 1777817)) (node (lf 12685058205) (lf 9372081006510169096264) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1099009158747635745) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 8560172046994641551398) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15369412781) (lf 9297942726354516951070) (lf 15369412781) (lf 15369412781)) (node (lf 1026937276964839618) (lf 1157536164304470028) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14832738461) (lf 8781541968785162420236) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 9076707919149887209540) (lf 3383707) (lf 3383707))) (node (node (lf 3288719377) (lf 9372026945722454507560) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 1157532866709061658) (lf 121509793849541) (lf 121509793849541)) (node (lf 65978214719528) (lf 1126007667169984526) (lf 65978214719528) (lf 65978214719528)) (lf 3375473))) (node (node (node (lf 2080514063) (lf 8855139796094808195088) (lf 2080514063) (lf 2080514063)) (node (lf 12416622761) (lf 9150512902146787754038) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 1157555959272161348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 9224119719063502241818) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120409073868939) (lf 8043537106642709839900) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 9371927887421373104206) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 891789696731037708) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9076707902657212792870) (lf 2072701) (lf 2072701))) (node (node (lf 10920940896786848227366) (lf 9297996769550045495326) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729796874311) (lf 84671052595214) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587355) (lf 9224470992137856385036) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 9076707920249398837318) (lf 3490077) (lf 3490077))) (node (node (lf 16174686353) (lf 7822338316140471222316) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 1098962979258638362) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 1098993765584617486) (lf 16040943819) (lf 16040943819)) (lf 3473789))) (node (node (node (lf 14026940557) (lf 9297933711458680799248) (lf 14026940557) (lf 14026940557)) (node (lf 67623924949019) (lf 9371873833230728282170) (lf 67623924949019) (lf 67623924949019)) (node (lf 8117540287063797563540) (lf 1071965573770756166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 567519531733008438) (lf 9224254827052323602458) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 103914386186381) (lf 7600896313666168111132) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564861) (lf 9298239994716249522262) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 6567734521552385032204) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663455) (lf 8781532982476628590642) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3892690988) (lf 9298275992726942973982) (lf 3892690988) (lf 3892690988)) (node (lf 8560262142083443769540) (lf 130852689133582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 106390194915959185433296928) (lf 945840589646282766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506491) (lf 9224480031222948347974) (lf 3506491) (lf 3506491))) (node (node (lf 12416622771) (lf 9372062976718496792620) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728646) (lf 1157533967026012198) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69276749652046) (lf 8559982885914686996500) (lf 69276749652046) (lf 69276749652046)) (lf 878304192388087836)))) (node (node (node (node (lf 13423149208) (lf 927853686511222860) (lf 13423149208) (lf 13423149208)) (node (lf 11437260579666835947558) (lf 9150539919346505515054) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16174948557) (lf 891810593559330866) (lf 16174948557) (lf 16174948557)) (node (lf 7584211049) (lf 9002893894868871446548) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905049) (lf 5829873772398985314328) (lf 14429905049) (lf 14429905049)) (node (lf 8389107771) (lf 8855365006862502707272) (lf 8389107771) (lf 8389107771)) (node (lf 14430134471) (lf 1157552661676752978) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445145505848) (lf 9076897047244492931098) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 9372026939125384740892) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 137449759055994) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 9002812825677532119052) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 8781695112063214223410) (lf 1056893) (lf 1056893))) (node (node (lf 61026049777679) (lf 9150512894450206359592) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058124478159274122) (lf 1157559254585868308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443580645) (lf 1044932977064558606) (lf 16443580645) (lf 16443580645)) (lf 3359063))) (node (node (node (lf 95118293049483) (lf 9297843639466133225488) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515577) (lf 9371864822732938641460) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 1157533969039278148) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 9076843000750429503508) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 6862900449926877265948) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 8855419052257054507084) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 1157560360137310318) (lf 5973286937) (lf 5973286937)) (node (lf 68177976049722) (lf 9224254833649393369126) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 15302295724) (lf 8855247890182446678046) (lf 15302295724) (lf 15302295724)) (node (lf 5839069255) (lf 1044923633632083980) (lf 5839069255) (lf 5839069255)) (node (lf 6376087631) (lf 7748542315054057996300) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9002956971651933814852) (lf 3457297) (lf 3457297))) (node (node (lf 3288670225) (lf 7527055302971760164908) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 1157533966220705818) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 1071965570347876366) (lf 136904835899561) (lf 136904835899561)) (lf 3539313))) (node (node (node (lf 43433863553039) (lf 6862900443329807499280) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 9372080996614564446262) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785941) (lf 1157560357318737988) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 8560090975604278968346) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 981886983818403978) (lf 9371720694350722990108) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 9298276019115222040654) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 1071933684510212108) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615677) (lf 9002956955159259398182) (lf 8389615677) (lf 8389615677))) (node (node (lf 1384615) (lf 8043699237328807100446) (lf 1384615) (lf 1384615)) (node (lf 12101532535098593321028) (lf 91268122460174) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14967038111) (lf 891794094777597966) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 9002956972751445442630) (lf 3490079) (lf 3490079))) (node (node (lf 3624304691) (lf 9298077842039919706156) (lf 3624304691) (lf 3624304691)) (node (lf 61028197556239) (lf 1157560354500165658) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389533741) (lf 1099005860212703246) (lf 8389533741) (lf 8389533741)) (lf 3383707))) (node (node (node (lf 46731190542357) (lf 7600896307069098344464) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 8855401027962940342330) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834291348) (lf 1107994367903711265) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204444672183) (lf 8781541976481743814682) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6936696433977169445004) (lf 8855274910680699322396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2105535) (lf 9298239996915272777818) (lf 2105535) (lf 2105535)) (node (lf 138003676356819) (lf 9076491715581447454732) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634747966) (lf 7453376416366379712562) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1417261) (lf 9150404808059149271080) (lf 1417261) (lf 1417261)) (node (lf 5235114059) (lf 134149076582414) (lf 5235114059) (lf 5235114059)) (node (lf 2105567) (lf 1107970178647539726) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 9076870052035007725642) (lf 3440961) (lf 3440961))) (node (node (lf 16443154611) (lf 9150404811357684154414) (lf 16443154611) (lf 16443154611)) (node (lf 1071978770998051014) (lf 1157540564095877158) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140203907735787) (lf 6567788569145960087572) (lf 140203907735787) (lf 140203907735787)) (lf 878304192522305566))))) (node (node (node (node (node (lf 1589386) (lf 954870334661230632) (lf 1589386) (lf 1589386)) (node (lf 16443220149) (lf 9371783754641110941742) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 1157555957258895398) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 9002758786880050085908) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46182978256917) (lf 8043699229632225706000) (lf 46182978256917) (lf 46182978256917)) (node (lf 138001260109979) (lf 9298140900131284402234) (lf 138001260109979) (lf 138001260109979)) (node (lf 65426781003847) (lf 945866983227408458) (lf 65426781003847) (lf 65426781003847)) (node (lf 136356019486902) (lf 8560199061995336056858) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 9372063014101892137072) (lf 1515697) (lf 1515697)) (node (lf 138003407790235) (lf 7748380185467472363532) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889951) (lf 9076689894855773044786) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11879686285) (lf 7600959370658021179432) (lf 11879686285) (lf 11879686285)) (node (lf 113813212455051) (lf 141304022384654) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810593) (lf 909818389160312846) (lf 1810593) (lf 1810593)) (node (lf 3375433) (lf 9224416987425234813010) (lf 3375433) (lf 3375433)))) (node (node (node (lf 111061010317451) (lf 963883583041880142) (lf 111061010317451) (lf 111061010317451)) (node (lf 12416639143) (lf 9298140893534214635566) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 1157540564901183538) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 8781541973183208931348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117659959279768) (lf 8855148807692109463576) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107757) (lf 8855401035659521736776) (lf 8389107757) (lf 8389107757)) (node (lf 16577650887) (lf 1157562557281550418) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 7748434242956652068902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319071) (lf 6862963501421172195358) (lf 1319071) (lf 1319071)) (node (lf 5637767237) (lf 747686058225090572) (lf 5637767237) (lf 5637767237)) (node (lf 8389369885) (lf 8560172032700990390284) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 8560181070686570725444) (lf 2105593) (lf 2105593))) (node (node (lf 1071961176731410598) (lf 8855401018067335692328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 42336231399437) (lf 747682209196195866) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876165) (lf 891820483057057806) (lf 1876165) (lf 1876165)) (lf 3375457))) (node (node (node (lf 112711552868493) (lf 6715317483540607893520) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 9372026952319524274228) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158341) (lf 945863682545041476) (lf 64327135158341) (lf 64327135158341)) (node (lf 68177573347380) (lf 7231871359099246788634) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 87421711769739) (lf 7895918118056491204636) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 1126035157578367094) (lf 14564384921) (lf 14564384921)) (node (lf 138004481663163) (lf 9002902911963730853926) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100617059377319) (lf 7527109338470707314718) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263121064130) (lf 1157559254048997388) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376054815) (lf 9002956940865608237068) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 9224416979728653418564) (lf 3424537) (lf 3424537))) (node (node (lf 11879702673) (lf 9371765739143089799212) (lf 11879702673) (lf 11879702673)) (node (lf 990904631520952460) (lf 1044919782924886042) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835670185) (lf 1044946171204288526) (lf 136904835670185) (lf 136904835670185)) (lf 3473785))) (node (node (node (lf 26939175854093) (lf 6420241635954756255760) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624059232283) (lf 9371846811632964010042) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307415701) (lf 945864784204152902) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7305793443383040573466) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 8043564128240474112028) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 9372026969911710318676) (lf 17114325151) (lf 17114325151)) (node (lf 67626341195803) (lf 7305577262904345001996) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245757) (lf 9003083055948826001446) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637749927) (lf 8043744273325080887326) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 108862456250382) (lf 14027399367) (lf 14027399367)) (node (lf 778321) (lf 1107966880112607246) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 9076843028238220197958) (lf 3522857) (lf 3522857))) (node (node (lf 12215287987) (lf 9150548925446248644652) (lf 12215287987) (lf 12215287987)) (node (lf 131405666967755) (lf 882796790993436705) (lf 131405666967755) (lf 131405666967755)) (node (lf 7516815404) (lf 1108019656671526926) (lf 7516815404) (lf 7516815404)) (lf 3539327)))) (node (node (node (node (lf 11342651537) (lf 981891932828155950) (lf 11342651537) (lf 11342651537)) (node (lf 31339772796967) (lf 9298077843139431333934) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 1157559255793827878) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 7748434233061047418900) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 98966516727957) (lf 9298086833846011674640) (lf 98966516727957) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 9372026955618059157562) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384979) (lf 1157555959674814538) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393817) (lf 9002956948562189631514) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10551816850933027127310) (lf 8043744272225569259548) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2105521) (lf 88520619204628) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029609626) (lf 9224119711366920847372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310388927) (lf 8781560004074392862770) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288719399) (lf 9298059825442386935848) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 1157532866306408468) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 1098969576328445966) (lf 2105553) (lf 2105553)) (node (lf 3539273) (lf 9224471030620763357266) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217707533) (lf 981901280086278228) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388647) (lf 9372026949020989390894) (lf 12282388647) (lf 12282388647)) (node (lf 6040485971) (lf 1157555958064201778) (lf 6040485971) (lf 6040485971)) (node (lf 1153054011731804368) (lf 7748542319452104507412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261056277933719577) (lf 9372026936926361485336) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107357) (lf 9372026963314640552008) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1157560359734657128) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 7305793449980110340134) (lf 2056315) (lf 2056315))) (node (node (lf 12148121769) (lf 6862972508620426952734) (lf 12148121769) (lf 12148121769)) (node (lf 954875284611965122) (lf 891801246301208588) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023))) (node (node (lf 130854635823270) (lf 9298140890235679752232) (lf 130854635823270) (lf 130854635823270)) (node (lf 5167947789) (lf 882790193923629082) (lf 5167947789) (lf 5167947789)) (node (lf 62129453998121) (lf 1071964470836232206) (lf 62129453998121) (lf 62129453998121)) (lf 3490145))) (node (node (node (lf 918828891648401546) (lf 7822122127965194256400) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639145) (lf 9150485880549023481910) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045637) (lf 1071964470836232225) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 8560036932408750424090) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 102815008776331) (lf 9297870667660967264284) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 8855392031758801862734) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 747674506507698188) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034554964132026) (lf 8560199068592405823526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12215238823) (lf 8043618172535514284062) (lf 12215238823) (lf 12215238823)) (node (lf 44535120453701) (lf 88520618311694) (lf 44535120453701) (lf 44535120453701)) (node (lf 4649007398023202455582) (lf 9224416948942327840780) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3375389) (lf 7748542346939895201862) (lf 3375389) (lf 3375389))) (node (node (lf 16174686381) (lf 7527172396562072010796) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806795) (lf 1071941381091762202) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117020815994978472) (lf 1126010965704917006) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391869))) (node (node (node (lf 10035389090458612408334) (lf 7600833256674315042832) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67624193450011) (lf 9371864826031473524794) (lf 67624193450011) (lf 67624193450011)) (node (lf 134705007206549) (lf 1044943976006484038) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975031351) (lf 8781532969282489057306) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 9298140915524447191126) (lf 1056831) (lf 1056831)) (node (lf 67626072629275) (lf 9076464693983683182604) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609204125884) (lf 7453367409167124955186) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15637881001) (lf 9371927861033094037534) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 115459526115342) (lf 14027399365) (lf 14027399365)) (node (lf 729169) (lf 882790193923571726) (lf 729169) (lf 729169)) (node (lf 3359031) (lf 9224444002425929318470) (lf 3359031) (lf 3359031))) (node (node (lf 64324987412501) (lf 9371927868729675431980) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491851) (lf 891803990382395425) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 7231817312605183361044) (lf 69826572574767) (lf 69826572574767)) (lf 927848735823216664)))) (node (node (node (node (lf 11275534480) (lf 981891933633462330) (lf 11275534480) (lf 11275534480)) (node (lf 65425170161715) (lf 9150512897748741242926) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948559) (lf 882803388063301665) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 7305793440084505690132) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 116560313417877) (lf 9298239956233342550032) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124085) (lf 9150503904843137646664) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 1126010968322555978) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950943320) (lf 9003056027753991962650) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12819095707) (lf 9298140883638609985564) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 141302814277665) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 7748434228663000907788) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 8560235103986494619698) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7449468967) (lf 9298077839840896450600) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 1157540562887917588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876163) (lf 891810587452260366) (lf 1876163) (lf 1876163)) (lf 3539279))) (node (node (node (lf 86321394720907) (lf 1144052856904466556) (lf 86321394720907) (lf 86321394720907)) (node (lf 16577454263) (lf 7527172400960118521908) (lf 16577454263) (lf 16577454263)) (node (lf 117661972979906) (lf 891820483057057825) (lf 117661972979906) (lf 117661972979906)) (node (lf 2007157) (lf 9076743921558627172372) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 6420178592157042720796) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 8855365009061525962828) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1099009161767583854) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 8781532975879558823974) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12081004712) (lf 9371729702649489375262) (lf 12081004712) (lf 12081004712)) (node (lf 1630279) (lf 945844441829752844) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 9002902897670079692812) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 9224281871739832057924) (lf 3375377) (lf 3375377))) (node (node (lf 7583703087) (lf 9298275998224501112872) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 891797393312587802) (lf 112713566560397) (lf 112713566560397)) (node (lf 61579698176040) (lf 909835981346619406) (lf 61579698176040) (lf 61579698176040)) (lf 3457393))) (node (node (node (lf 3154255887) (lf 9297861653864642740240) (lf 3154255887) (lf 3154255887)) (node (lf 12416622745) (lf 9150666024534118629430) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 1098986072023400516) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 7231925402294775332890) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 837756402579759242) (lf 6862963500321660567580) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325103) (lf 9150666037728258162766) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278219) (lf 909804095508955148) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615733) (lf 9224281855247157641254) (lf 8389615733) (lf 8389615733))) (node (node (lf 1333122668064800809) (lf 9371783745845017919518) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 57730333745221) (lf 141297579147278) (lf 57730333745221) (lf 57730333745221)) (node (lf 14967070879) (lf 693635708220506126) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 9224281872839343685702) (lf 3522845) (lf 3522845))) (node (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 1098966830100152346) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 1108000964973576206) (lf 16846250187) (lf 16846250187)) (lf 3506557))) (node (node (node (lf 936845490254913676) (lf 7527055287578597376016) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8254873627) (lf 8043735281518988918842) (lf 8254873627) (lf 8254873627)) (node (lf 9003002018649834406036) (lf 1157555959406379078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 65978684325942) (lf 7453376403172240179226) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 121506572230797) (lf 7822257242551085383708) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 9372026971011221946454) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 7305604284502109274124) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243663423) (lf 9002893911361545863218) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 376876) (lf 9372080983420424912926) (lf 376876) (lf 376876)) (node (lf 1663051) (lf 141303216979982) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1044919782924828686) (lf 1827037) (lf 1827037)) (node (lf 3522875) (lf 9002956974950468698186) (lf 3522875) (lf 3522875))) (node (node (lf 12685058227) (lf 9372080991117006307372) (lf 12685058227) (lf 12685058227)) (node (lf 1071971074416656582) (lf 909818394999078950) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 69276749652014) (lf 8781343814799604269076) (lf 69276749652014) (lf 69276749652014)) (lf 981891931620196380)))) (node (node (node (node (lf 109962438312080) (lf 954875284275494988) (lf 109962438312080) (lf 109962438312080)) (node (lf 11437512784544570728498) (lf 9371900848231422787630) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027432081) (lf 1157533967831318578) (lf 14027432081) (lf 14027432081)) (node (lf 7584211025) (lf 9076680871163843870740) (lf 7584211025) (lf 7584211025))) (node (node (lf 14429905055) (lf 6862891440528599253016) (lf 14429905055) (lf 14429905055)) (node (lf 4094074925) (lf 9150512912042392404040) (lf 4094074925) (lf 4094074925)) (node (lf 16577650899) (lf 1157555960211685458) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955257345633878072) (lf 9224470999834437779482) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 9372062967922403770396) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 76968028651532) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 9224173754562449391628) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 9003083062545895768114) (lf 1056889) (lf 1056889))) (node (node (lf 91277957943850287122137102) (lf 9298086847040151207976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 1107974028952256532) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 1071954575231434766) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 112710479093899) (lf 5829873768000938803216) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 8855364995867386429492) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 909834887673495620) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 9003083046053221351444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 7379409283991684235292) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 9150566957436944203852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901657) (lf 1126030759531855982) (lf 8120901657) (lf 8120901657)) (node (lf 69277487677498) (lf 7453376409769309945894) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 1044912088021794828) (lf 5839118407) (lf 5839118407)) (node (lf 8523604059) (lf 8560199054298754662412) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9076743947946906239044) (lf 3490065) (lf 3490065))) (node (node (lf 7583703081) (lf 7600842279266732589100) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 909815645750247450) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108474212521) (lf 1098987168514752526) (lf 128108474212521) (lf 128108474212521)) (lf 3375481))) (node (node (node (lf 3154370575) (lf 7526983229984559317008) (lf 3154370575) (lf 3154370575)) (node (lf 16711622809) (lf 7527172404258653405242) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319301) (lf 1157562556342026308) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748852) (lf 8781451904489196240922) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981886983952621706) (lf 6715398554930970476572) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 9372062995410194464846) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905995) (lf 1098955282677088268) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389566557) (lf 9224317884044176670758) (lf 8389566557) (lf 8389566557))) (node (node (lf 15637749927) (lf 8043708244528061857822) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614661) (lf 141298384551950) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587343) (lf 909808493555515406) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 9076743949046417866822) (lf 3522847) (lf 3522847))) (node (node (lf 3892740147) (lf 9371864818334892130348) (lf 3892740147) (lf 3892740147)) (node (lf 61028197523471) (lf 1125988427864424474) (lf 61028197523471) (lf 61028197523471)) (node (lf 7583932461) (lf 1108013059601661966) (lf 7583932461) (lf 7583932461)) (lf 3408255))) (node (node (node (lf 46732801155093) (lf 8043618164838932889616) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 9298122885732774887482) (lf 138001394393243) (lf 138001394393243)) (node (lf 1761367) (lf 1107994368642302022) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 9002902905366661087258) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117288054694580748428) (lf 9150422815860589019164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548473) (lf 9372026973210245202010) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 9224065668171392303116) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 7748524321546269409330) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288702989) (lf 8043618178033072422952) (lf 3288702989) (lf 3288702989)) (node (lf 6040420427) (lf 141303619682318) (lf 6040420427) (lf 6040420427)) (node (lf 1826977) (lf 1125984577425457166) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 9224471026222716846154) (lf 3473729) (lf 3473729))) (node (node (lf 134702322573461) (lf 7600896323561772761134) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 1157552658723962918) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 7231871355800711905300) (lf 132507192090831) (lf 132507192090831)) (lf 927848736225869854))))) (node (node (node (node (node (lf 319503) (lf 954870334929666092) (lf 319503) (lf 319503)) (node (lf 16443154581) (lf 7600977388355065577518) (lf 16443154581) (lf 16443154581)) (node (lf 7583965261) (lf 1098969576328445985) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 9224119715764967358484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339658901) (lf 9371864802941729341456) (lf 99516339658901) (lf 99516339658901)) (node (lf 855787295844221082) (lf 9371927876426256826426) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12618104422856315822150) (lf 1157540566511796298) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139654554370230) (lf 9002920919765170602010) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 34636696870927) (lf 9371864809538799108124) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 9372081028500401651824) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 8560036924712169029644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889919) (lf 9224263847445717893170) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12684992653) (lf 7822320299542938452008) (lf 12684992653) (lf 12684992653)) (node (lf 129207314784459) (lf 725164212334313492) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777873) (lf 945847186716147726) (lf 1777873) (lf 1777873)) (node (lf 3424585) (lf 9003083080138081812562) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 981897981551394894) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 9371927869829187059758) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033618231379) (lf 1044932977064558625) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192074417) (lf 9002902902068126203924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14362787998) (lf 9297870665461944008728) (lf 14362787998) (lf 14362787998)) (node (lf 8389107741) (lf 9150548940839411433544) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 1071984265468428392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 8560090982201348735014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 8043555122140730982430) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 1157516373094875148) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 8781532961585907662860) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 8781541999571487998020) (lf 2105585) (lf 2105585))) (node (node (lf 130853696299174) (lf 9150548923247225389096) (lf 130853696299174) (lf 130853696299174)) (node (lf 6241755211) (lf 1157516374034399258) (lf 6241755211) (lf 6241755211)) (node (lf 1908841) (lf 909834881834975246) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 6862891436130552741904) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 9372080995515052818484) (lf 8120639529) (lf 8120639529)) (node (lf 46734814781461) (lf 1157540566109143108) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 7305658335394219212826) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 102815008792731) (lf 8043492070646436053020) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 1157562559697469558) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663447770) (lf 9076689888258703278118) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 100067236446375) (lf 7600896314765679738910) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661167575234) (lf 1157560353560641548) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604047) (lf 9076743917160580661260) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 9003083072441500418116) (lf 3473689) (lf 3473689))) (node (node (lf 16174686383) (lf 7527109346167288709164) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989720716) (lf 1044923634571608090) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117024664621449416) (lf 1071967769371164686) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506553))) (node (node (node (lf 44531361898509) (lf 6641602564839673528336) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341811) (lf 8043699252721969889338) (lf 4228341811) (lf 4228341811)) (node (lf 134704738771093) (lf 945864782056669254) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827109511255) (lf 7453367395972985421850) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025421) (lf 8855220867485170778140) (lf 33537051025421) (lf 33537051025421)) (node (lf 9371806279240076607646) (lf 9298276022413756923988) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694859) (lf 7453151215494289850380) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 9076870032243798425638) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1450153) (lf 8855419026968287068190) (lf 1450153) (lf 1450153)) (node (lf 14564270279) (lf 141300532297742) (lf 14564270279) (lf 14564270279)) (node (lf 778273) (lf 1125981278890524686) (lf 778273) (lf 778273)) (node (lf 3359023) (lf 9224416980828165046342) (lf 3359023) (lf 3359023))) (node (node (lf 12483723443) (lf 9298122878036193493036) (lf 12483723443) (lf 12483723443)) (node (lf 131405666967751) (lf 882796797234806822) (lf 131405666967751) (lf 131405666967751)) (node (lf 8322121772) (lf 1126034055449444366) (lf 8322121772) (lf 8322121772)) (lf 878288798419763216)))) (node (node (node (node (lf 13490135185) (lf 927848737836482614) (lf 13490135185) (lf 13490135185)) (node (lf 65424767508531) (lf 9371864819434403758126) (lf 65424767508531) (lf 65424767508531)) (node (lf 7583965201) (lf 1107976778603741222) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374734) (lf 8560090972305744085012) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 116558702772373) (lf 9298113855443775946768) (lf 116558702772373) (lf 116558702772373)) (node (lf 1126003273486450842) (lf 9298276008120105762874) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804250415303) (lf 1098989370558283850) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 9076743924857162055706) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960966121102983182) (lf 8855401011470265925660) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105505) (lf 88521021857818) (lf 2105505) (lf 2105505)) (node (lf 9224362949183415074970) (lf 7231925394598193938444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106334) (lf 9002920932959310135346) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288719375) (lf 9371846801737359360040) (lf 3288719375) (lf 3288719375)) (node (lf 120410416439435) (lf 891801246838079508) (lf 120410416439435) (lf 120410416439435)) (node (lf 1712289) (lf 1107976775717404686) (lf 1712289) (lf 1712289)) (node (lf 3359055) (lf 9003083092232709718120) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217805837) (lf 1117009268907638868) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 9372062977818008420398) (lf 135801968418983) (lf 135801968418983)) (node (lf 6040502355) (lf 1157559256599134258) (lf 6040502355) (lf 6040502355)) (node (lf 1153054011731804336) (lf 8781559987581718446100) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10330573028833030774804) (lf 9372080980121890029592) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 9298276015816687157320) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1126027460996972648) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 7453367402570055188518) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15369347241) (lf 8043564129339985739806) (lf 15369347241) (lf 15369347241)) (node (lf 1026932878649893058) (lf 1157533965281181708) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353237) (lf 7748524300655548481548) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 8560199085085080240196) (lf 3514795) (lf 3514795))) (node (node (lf 3288719405) (lf 9371927866530652176424) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 882794047985975322) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 1098986069003108366) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))) (node (node (node (lf 918828892453707914) (lf 7895909104260166680592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639129) (lf 9371864823832450269238) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 1071964474259128388) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 8781397861293667696666) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120407194820747) (lf 9371657643955939688476) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 9150548944137946316878) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 801717702841450508) (lf 14564270233) (lf 14564270233)) (node (lf 1135045110511911098) (lf 8781559997477323096102) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1384489) (lf 8855274911780210950174) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 84664610144270) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070935) (lf 9003083041655174840332) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 8781560015069509140550) (lf 3391773) (lf 3391773))) (node (node (lf 11879653521) (lf 7896107278036934131756) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139599) (lf 1071945232335880218) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117024664621220008) (lf 1044950569250865166) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3416479))) (node (node (node (lf 10035389090458612408332) (lf 7822194185559232315408) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3959840795) (lf 8043708259921224646714) (lf 3959840795) (lf 3959840795)) (node (lf 134704470204565) (lf 1044943973859000390) (lf 134704470204565) (lf 134704470204565)) (node (lf 69277286588502) (lf 9002893898167406329882) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 85837127663781805736230924) (lf 7379535384781250838556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9371927891819419615318) (lf 466993) (lf 466993)) (node (lf 104576584825608357357961242) (lf 9224038646573628030988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 7748515314347014651954) (lf 2089087) (lf 2089087))) (node (node (lf 1908905) (lf 9298239963929923944478) (lf 1908905) (lf 1908905)) (node (lf 14564270277) (lf 141301337702414) (lf 14564270277) (lf 14564270277)) (node (lf 1056857) (lf 891797393312530446) (lf 1056857) (lf 1056857)) (node (lf 3359035) (lf 9076897071433748742214) (lf 3359035) (lf 3359035))) (node (node (lf 64325524299797) (lf 9298239971626505338924) (lf 64325524299797) (lf 64325524299797)) (node (lf 131406606491847) (lf 891803996489564198) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856700463) (lf 7305604288900155785236) (lf 62129856700463) (lf 62129856700463)) (lf 954870333587488792)))) (node (node (node (node (lf 13423018128) (lf 927851487487967304) (lf 13423018128) (lf 13423018128)) (node (lf 65424633258023) (lf 9298086850338686091310) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448465) (lf 882803392157089842) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696787118) (lf 7453367392674450538516) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12282224793) (lf 9372026932528314974224) (lf 12282224793) (lf 12282224793)) (node (lf 4094124077) (lf 9298077857433082495048) (lf 4094124077) (lf 4094124077)) (node (lf 14967038163) (lf 1157562556744679498) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445950943288) (lf 9003083049351756234778) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966841503) (lf 9371927859933582409756) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 141303619682337) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 8560090967907697573900) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 9002956961756329164850) (lf 2105473) (lf 2105473))) (node (node (lf 7449600047) (lf 9371864816135868874792) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 1157552657516003348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925315) (lf 909824986230177806) (lf 1925315) (lf 1925315)) (lf 3391829))) (node (node (node (lf 95117487743115) (lf 5756068777307456864272) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388711) (lf 8855355988668131672116) (lf 16577388711) (lf 16577388711)) (node (lf 119860996235458) (lf 891820489163980868) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867093) (lf 9224317874148572020756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 6641539521041959993372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 8855392030659290234956) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 1099009159620100206) (lf 5973385241) (lf 5973385241)) (node (lf 69277555056730) (lf 9002893904764476096550) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 15302230184) (lf 6862999530218191224862) (lf 15302230184) (lf 15302230184)) (node (lf 47834058006599) (lf 1157540562351046668) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298154428528259072156) (lf 9076689873965052117004) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408145) (lf 8560235113882099269700) (lf 3408145) (lf 3408145))) (node (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 891801247240732698) (lf 121509793849485) (lf 121509793849485)) (node (lf 65977744687144) (lf 945864778902454286) (lf 65977744687144) (lf 65977744687144)) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 9371648630159615164432) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 9298239977124063477814) (lf 16711622837) (lf 16711622837)) (node (lf 119311307530389) (lf 1157559257807093828) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 7305712378589747757082) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981871590655615114) (lf 8043555121041219354652) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325087) (lf 9298239990318203011150) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278171) (lf 945832893064790028) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084797) (lf 8560235097389424853030) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11879653543) (lf 8043681222930297585694) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095364) (lf 91262015512590) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967038159) (lf 747678904554258446) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 8560235114981610897478) (lf 3359007) (lf 3359007))) (node (node (lf 32439284441139) (lf 8043699245025388494892) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330891) (lf 1157559254988521498) (lf 61029271330891) (lf 61029271330891)) (node (lf 137454927306954) (lf 1126015363751493646) (lf 137454927306954) (lf 137454927306954)) (lf 3539325))) (node (node (node (lf 1220629) (lf 8043564121643404345360) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 8855392020763685584954) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 1098987171535028294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69277219209270) (lf 7748524308352129875994) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 103914386137229) (lf 7896044218846057807900) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564849) (lf 9372081014206750490710) (lf 1564849) (lf 1564849)) (node (lf 138003542139083) (lf 7748326142271943819276) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227999) (lf 9076680887656518287410) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 475180) (lf 7379517376979811090472) (lf 475180) (lf 475180)) (node (lf 50033081294923) (lf 134148203487246) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 1071941381091704846) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 9076743951245441122378) (lf 3375425) (lf 3375425))) (node (node (lf 103915996995733) (lf 7600869301964008489006) (lf 103915996995733) (lf 103915996995733)) (node (lf 1071978771065200842) (lf 1157536166049300518) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 61580100878382) (lf 9002704743684521541652) (lf 61580100878382) (lf 61580100878382)) (lf 1116999920441557020)))) (node (node (node (node (lf 10403029131) (lf 981896882039767116) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570728486) (lf 9150548926545760272430) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948553) (lf 1157536166854606898) (lf 16174948553) (lf 16174948553)) (node (lf 7584210993) (lf 7453376399873705295892) (lf 7584210993) (lf 7584210993))) (node (node (lf 12215107736) (lf 8043483061248158040088) (lf 12215107736) (lf 12215107736)) (node (lf 4094074909) (lf 8855392028460266979400) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 1098993766457311314) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554793) (lf 7231925408891845099558) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 9372080982320913285148) (lf 270365) (lf 270365)) (node (lf 46184589230149) (lf 141296639524876) (lf 46184589230149) (lf 46184589230149)) (node (lf 8389369941) (lf 7305793435686459179020) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 9224471013028577312818) (lf 1056881) (lf 1056881))) (node (node (lf 131403519221927) (lf 8855392010868080934952) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448843) (lf 1157560354097512468) (lf 5436448843) (lf 5436448843)) (node (lf 1908965) (lf 1098976173398310926) (lf 1908965) (lf 1908965)) (lf 3473755))) (node (node (node (lf 112711552835723) (lf 6346382602065745772560) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 8855419039062914973748) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610195) (lf 1157536168062566468) (lf 64327403610195) (lf 64327403610195)) (node (lf 68177774944340) (lf 9076870022348193775636) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 31887850700827) (lf 7526983236581629083676) (lf 31887850700827) (lf 31887850700827)) (node (lf 1564735) (lf 9298140910026889052236) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 1157562559160598638) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 7748524314949199642662) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 30239724216359) (lf 8043600158137004769310) (lf 30239724216359) (lf 30239724216359)) (node (lf 47284235075655) (lf 1157552656979132428) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087583) (lf 8781559983183671934988) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 9224317900536851087428) (lf 3522833) (lf 3522833))) (node (node (lf 7583703057) (lf 8855220876281263800364) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 1157536165243994138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 1107994367903711246) (lf 136905372803273) (lf 136905372803273)) (lf 3408249))) (node (node (node (lf 5301985295) (lf 8043492064049366286352) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 909835987185123398) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982617780) (lf 9002812833374113513498) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 9372081009808703979598) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195859) (lf 1107962482066046988) (lf 67626341195859) (lf 67626341195859)) (node (lf 8389566525) (lf 8781695105466144456742) (lf 8389566525) (lf 8389566525))) (node (node (lf 11879653543) (lf 8855364983772758523934) (lf 11879653543) (lf 11879653543)) (node (lf 119310502125765) (lf 97867339808782) (lf 119310502125765) (lf 119310502125765)) (node (lf 14966972575) (lf 945837291111350286) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 9224317901636362715206) (lf 3424553) (lf 3424553))) (node (node (lf 3892756531) (lf 8855364991469339918380) (lf 3892756531) (lf 3892756531)) (node (lf 100949364644900102929465358) (lf 1157562553523453978) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389238829) (lf 1126027458379579406) (lf 8389238829) (lf 8389238829)) (lf 3441023))) (node (node (node (lf 46732801187861) (lf 9297996761853464100880) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 9371909862027747311674) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426915254355) (lf 1157560357452955718) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 9076689881661633511450) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615939732) (lf 9297996768450533867548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548465) (lf 9298276025712291807322) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 6567788564747913576460) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186097745982) (lf 8560181060790966075442) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 401453) (lf 9297996775047603634216) (lf 401453) (lf 401453)) (node (lf 6040436811) (lf 135250735710222) (lf 6040436811) (lf 6040436811)) (node (lf 1810649) (lf 801731996492808206) (lf 1810649) (lf 1810649)) (node (lf 3506497) (lf 8781695129655400267858) (lf 3506497) (lf 3506497))) (node (node (lf 12416622741) (lf 8043618181331607306286) (lf 12416622741) (lf 12416622741)) (node (lf 5436465225) (lf 1071947978161569825) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090799) (lf 7305658332095684329492) (lf 132507192090799) (lf 132507192090799)) (lf 981891931754414110))))) (node (node (node (node (node (lf 581647) (lf 927848737299611694) (lf 581647) (lf 581647)) (node (lf 9002857885867424759956) (lf 7822338317239982850094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448785) (lf 1098969579348983846) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 7231925398996240449556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 8043708236831480463376) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004373065261234) (lf 9150666026733141884986) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119311441748167) (lf 1044946175029739594) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9076707896060143026202) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 8043708243428550230044) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 9372081032898448162936) (lf 2105529) (lf 2105529)) (node (lf 8191345281055680184474) (lf 8781397853597086302220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824415) (lf 7748542335944778924082) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103365905588364) (lf 7896107275837910876200) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410282221707) (lf 747686058761961492) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 1044926379994693646) (lf 2105561) (lf 2105561)) (node (lf 3457353) (lf 9076870056433054236754) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 1117005970372755534) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292339) (lf 9150666020136072118318) (lf 12819292339) (lf 12819292339)) (node (lf 49483795300435) (lf 1157552659529269298) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507191877809) (lf 9076689878363098628116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 8043618169236979400728) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8855419050058031251528) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 1157555961688080488) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 9002812839971183280166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 9297933719155262193694) (lf 1319065) (lf 1319065)) (node (lf 125907840344261) (lf 882794047046451212) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 9002893890470824935436) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479))) (node (node (lf 130854635831471) (lf 8855419032465845207080) (lf 130854635831471) (lf 130854635831471)) (node (lf 5167996941) (lf 801729254693158938) (lf 5167996941) (lf 5167996941)) (node (lf 66528037642313) (lf 945863679390810126) (lf 66528037642313) (lf 66528037642313)) (lf 3440993))) (node (node (node (lf 774704907479523466) (lf 7526974222785304559632) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639513) (lf 8043618185729653817398) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158293) (lf 1044942876494856260) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 7453232287984164061210) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558603) (lf 8855148809891132719132) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 9372062994310682837068) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 666609712007069708) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663447738) (lf 9224263840848648126502) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 11678318759) (lf 7822257243650597011486) (lf 11678318759) (lf 11678318759)) (node (lf 117661570228418) (lf 1125988426924900364) (lf 117661570228418) (lf 117661570228418)) (node (lf 6375989279) (lf 8781695091172493295628) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 9224444001326417690692) (lf 3490073) (lf 3490073))) (node (node (lf 11879686313) (lf 8043618180232095678508) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 1044919784603189274) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 1098989367538040846) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539321))) (node (node (node (lf 10035389081661512728588) (lf 6862963493724590800912) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4228341787) (lf 9150503897146556252218) (lf 4228341787) (lf 4228341787)) (node (lf 134705007206597) (lf 1157540566243360838) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511223) (lf 7748515301152875118618) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127537679366701088780) (lf 6862999529118679597084) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516153) (lf 9372081013107238862932) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 8781316788803793485836) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975676) (lf 9224443984833743274022) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15637815465) (lf 9150566932148176764958) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 111061479538702) (lf 15638012103) (lf 15638012103)) (node (lf 761945) (lf 747682203089190926) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 9003083073541012045894) (lf 3457327) (lf 3457327))) (node (node (lf 12483739827) (lf 8855419034664868462636) (lf 12483739827) (lf 12483739827)) (node (lf 122609439695047) (lf 882796795087323174) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 1126035154961088526) (lf 1957999) (lf 1957999)) (lf 927848735286345744)))) (node (node (node (node (lf 13490266257) (lf 1144021519950659638) (lf 13490266257) (lf 13490266257)) (node (lf 65424767508519) (lf 8043708253324154880046) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448525) (lf 1157560355305472038) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374702) (lf 8781451901190661357588) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087519273109) (lf 9298140877041540218896) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1126004372998078618) (lf 9372062984415078187066) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384967) (lf 1157559258209747018) (lf 14564384967) (lf 14564384967)) (node (lf 66528440295513) (lf 9224317877447106904090) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613844549658) (lf 8855419025868775440412) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 9445588753034933305504) (lf 141300398063649) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956382669815962) (lf 7305712370893166362636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 9076707909254282559538) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7449485359) (lf 8855355982071061905448) (lf 7449485359) (lf 7449485359)) (node (lf 129207314768011) (lf 1157533965818052628) (lf 129207314768011) (lf 129207314768011)) (node (lf 9445732885817342951584) (lf 1125991174495322126) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457359))) (node (node (node (lf 41784394776589) (lf 1135039060579942512) (lf 41784394776589) (lf 41784394776589)) (node (lf 16577388723) (lf 9372080992216517935150) (lf 16577388723) (lf 16577388723)) (node (lf 120410953392339) (lf 1157560356110778418) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731607728) (lf 9002920916466635718676) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1253525) (lf 6198817663272125448220) (lf 1253525) (lf 1253525)) (node (lf 12685058221) (lf 9372062992111659581512) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 1157562558757945448) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 7748515307749944885286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15369412777) (lf 8855220868584682405918) (lf 15369412777) (lf 15369412777)) (node (lf 1026937276696404162) (lf 909815644810723340) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14832803997) (lf 8560181039900245147660) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 9002920942854914785348) (lf 3547567) (lf 3547567))) (node (node (lf 3288719401) (lf 9298239969427482083368) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 882790198017556506) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719560) (lf 1107993268392067086) (lf 65978214719560) (lf 65978214719560)) (lf 3539297))) (node (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 7896134305132256542774) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 1071964472111644740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 9002758790178584969242) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 6862945485923151052828) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9371909873022863589454) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 882782497342078988) (lf 16711884953) (lf 16711884953)) (node (lf 1144052309766652090) (lf 9002920926362240368678) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1333096279248805926) (lf 9150422816960100646942) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 57729259987013) (lf 88521021014030) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070927) (lf 9076897039547911536652) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9002920943954426413126) (lf 3473693) (lf 3473693))) (node (node (lf 16174686377) (lf 7600977387255553949740) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534087) (lf 1157555956453589018) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846282987) (lf 1071972167417741326) (lf 16846282987) (lf 16846282987)) (lf 3441021))) (node (node (node (lf 11879456909) (lf 8043555114444149587984) (lf 11879456909) (lf 11879456909)) (node (lf 8254873651) (lf 8855364999165921312826) (lf 8254873651) (lf 8254873651)) (node (lf 9003002018649834406084) (lf 1157552660871446598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69277286588470) (lf 9076680874462378754074) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 9150666042126304673878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357895706) (lf 6125012663782550487052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243729007) (lf 8560172053591711318066) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3959808045) (lf 9372026940224896368670) (lf 3959808045) (lf 3959808045)) (node (lf 15638012101) (lf 141302814277646) (lf 15638012101) (lf 15638012101)) (node (lf 729121) (lf 909811792090447886) (lf 729121) (lf 729121)) (node (lf 3391803) (lf 9224471024023693590598) (lf 3391803) (lf 3391803))) (node (node (lf 11363716799950966136852) (lf 9372026947921477763116) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8781650092566125297862) (lf 891803994342080550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438094895) (lf 7748326146669990330388) (lf 69826438094895) (lf 69826438094895)) (lf 878288799225069596)))) (node (node (node (node (lf 13423149200) (lf 981894683016511560) (lf 13423149200) (lf 13423149200)) (node (lf 65425170161703) (lf 8855392014166615818286) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432137) (lf 1157532868319674418) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385))) (node (node (lf 14429708441) (lf 9372080975723843518480) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 9371864833728054919240) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 1044950573076250706) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 9076870025646728658970) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581619609754) (lf 9298239962830412316700) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1728707) (lf 141303753916449) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 8781451896792614846476) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 9224317890641246437426) (lf 1056895) (lf 1056895))) (node (node (lf 7449468943) (lf 8855364989270316662824) (lf 7449468943) (lf 7449468943)) (node (lf 8634058123378647646346) (lf 1071945231933227028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15705342146) (lf 945853783786012686) (lf 15705342146) (lf 15705342146)) (lf 3424597))) (node (node (node (lf 112709673787531) (lf 6346364587667236257808) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925158) (lf 9150503893848021368884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119861130453186) (lf 891820487016497220) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727597867061) (lf 8781695095570539806740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 6715326497336932417564) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 8855401037858544992332) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157559260625666158) (lf 8120901705) (lf 8120901705)) (node (lf 69277555056698) (lf 9076680881059448520742) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 15302295720) (lf 8043591150937750011934) (lf 15302295720) (lf 15302295720)) (node (lf 5302198343) (lf 1044912086343491596) (lf 5302198343) (lf 5302198343)) (node (lf 6376087639) (lf 9224263826554996965388) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 8781596042767016542276) (lf 3440913) (lf 3440913))) (node (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 891797397272313882) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 1044943972181000206) (lf 136904835899593) (lf 136904835899593)) (lf 3506545))) (node (node (node (lf 43432789811215) (lf 6346391609265000529936) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 121510330785989) (lf 1107993271278157892) (lf 121510330785989) (lf 121510330785989)) (node (lf 134705544077493) (lf 7748434236359582302234) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952629915) (lf 9297933718055750565916) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 9372026966613175435342) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 1044912086343335948) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615709) (lf 8781596026274342125606) (lf 8389615709) (lf 8389615709))) (node (node (lf 12416524455) (lf 7600977379558972555294) (lf 12416524455) (lf 12416524455)) (node (lf 12101532535098593321030) (lf 91270269943822) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114587351) (lf 882786895388639246) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 8781596043866528170054) (lf 3408159) (lf 3408159))) (node (node (lf 31889461510195) (lf 9150503889449974857772) (lf 31889461510195) (lf 31889461510195)) (node (lf 52232104534031) (lf 1107974029354909722) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389533773) (lf 1071984262045827086) (lf 8389533773) (lf 8389533773)) (lf 3359103))) (node (node (node (lf 29139004497941) (lf 7527109330774125920272) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002017000365523092) (lf 1157559257941311558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672215) (lf 8560181047596826542106) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572181645) (lf 8043618171436002656284) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564833) (lf 9150666044325327929434) (lf 1564833) (lf 1564833)) (node (lf 122610245066955) (lf 8559982881516640485388) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826975227967) (lf 9224254840246463135794) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 475182) (lf 8855256902879259574312) (lf 475182) (lf 475182)) (node (lf 49483258363979) (lf 134151224066062) (lf 49483258363979) (lf 49483258363979)) (node (lf 1827025) (lf 1098962979258581006) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 9224317903835385970762) (lf 3408193) (lf 3408193))) (node (node (lf 12148170901) (lf 7896026214343152943150) (lf 12148170901) (lf 12148170901)) (node (lf 1071978771065200838) (lf 945847192018108454) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69276682272814) (lf 9076491719979493965844) (lf 69276682272814) (lf 69276682272814)) (lf 878297595452440606)))) (node (node (node (node (lf 13624254603) (lf 1144026468625399884) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 9371909855430677545006) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 945853783786012705) (lf 14027399313) (lf 14027399313)) (node (lf 7584161873) (lf 7748524305053594992660) (lf 7584161873) (lf 7584161873))) (node (node (lf 14362591384) (lf 6862900447727854010392) (lf 14362591384) (lf 14362591384)) (node (lf 8389107765) (lf 9150539933640156676168) (lf 8389107765) (lf 8389107765)) (node (lf 14967038151) (lf 1157559258746617938) (lf 14967038151) (lf 14967038151)) (node (lf 136905775456473) (lf 7305712385186817523750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270361) (lf 6862945487022662680606) (lf 270361) (lf 270361)) (node (lf 5100863557) (lf 693631310643806220) (lf 5100863557) (lf 5100863557)) (node (lf 6241820701) (lf 7453367388276404027404) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 7453376426261984362564) (lf 2105599) (lf 2105599))) (node (node (lf 131404458746023) (lf 9150539916047970631720) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132458688581) (lf 747682203089248282) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 1107983372787269646) (lf 16443547845) (lf 16443547845)) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 6420169578360718196752) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639449) (lf 9150666023434607001652) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 945863679390810145) (lf 51132995625029) (lf 51132995625029)) (node (lf 68177774944308) (lf 9224470996535902896148) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 49481915793435) (lf 7600770212876601507868) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341815) (lf 9150666036628746534988) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 1157560360539963508) (lf 14564384969) (lf 14564384969)) (node (lf 140204578791611) (lf 8560181054193896308774) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 3691372583) (lf 9297978755151535980574) (lf 3691372583) (lf 3691372583)) (node (lf 118211393167559) (lf 1157555955514064908) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054863) (lf 9002920912068589207564) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 8781695121958818873412) (lf 3375385) (lf 3375385))) (node (node (lf 11879702701) (lf 9297942734051098345516) (lf 11879702701) (lf 11879702701)) (node (lf 936861435992506508) (lf 945844442769276954) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803241) (lf 1126008766681628686) (lf 136905372803241) (lf 136905372803241)) (lf 3424633))) (node (node (node (lf 43433863667727) (lf 8855148803294062952464) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124083) (lf 8855337977568157040698) (lf 4094124083) (lf 4094124083)) (node (lf 134704470319253) (lf 1157536168196784198) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027413064843444) (lf 9076599809669085937690) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 15944730714125) (lf 7527055294175667142684) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 9150666041026793046100) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905947) (lf 1125976880843964428) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 9003056034351061729318) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289447) (lf 9298086841542593069086) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 107762944606222) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587295) (lf 1071938082556772366) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 8781695123058330501190) (lf 3457321) (lf 3457321))) (node (node (lf 102816619602099) (lf 9371873825534146887724) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 801732003941990438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8322416716) (lf 1099009158747635726) (lf 8322416716) (lf 8322416716)) (lf 3473791))) (node (node (node (lf 46181367611413) (lf 9371783738148436525072) (lf 46181367611413) (lf 46181367611413)) (node (lf 138001528610995) (lf 8855419042361449857082) (lf 138001528610995) (lf 138001528610995)) (node (lf 65426915254343) (lf 1126008769299300422) (lf 65426915254343) (lf 65426915254343)) (node (lf 139654621749462) (lf 9224263834251578359834) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 8117414157133615939724) (lf 9371783744745506291740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 9372063002007264231514) (lf 1548449) (lf 1548449)) (node (lf 120410684874907) (lf 7231871351402665394188) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711701987074490430) (lf 8781541989675883348018) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 499757) (lf 9371783751342576058408) (lf 499757) (lf 499757)) (node (lf 120410416455883) (lf 141303753916430) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 882796790993436686) (lf 1810641) (lf 1810641)) (node (lf 3522881) (lf 9003056058540317540434) (lf 3522881) (lf 3522881))) (node (node (lf 16443187381) (lf 8855274920576303972398) (lf 16443187381) (lf 16443187381)) (node (lf 7583965263) (lf 1071947981584711718) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 7453232284685629177876) (lf 140203907735759) (lf 140203907735759)) (lf 1080971123556745246))))))
set_option maxRecDepth 524288 in
private def p31919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa284bcc6f19120f446535095846a1a0254bc2a501d92636392871f131a169c54b498d8e4a1c7c4c68aaa8e7342443d1472b8e561ce2849c72f0f4142463ec87548f9f033400147978f9e1e5a83ec0ad20fa03b2847c2090ce942360ac8a6aa1131c8c38f867f210f11ec2144ac78e461c7c563507f8e461c8410285a10cb5418e00e9048958f128c33f4ac3815e02824cac3390641241639287210e3e24144ca8b04952f16b44d84a6b8b4204da506cc59074232424c6c5a9131926562ed89f2920b1c9438f85d7115317744f7488586de0cb240fc72f0e7907be38f872115921c945619087110a07bc39187250262171c391871f158e1c9456181ef132a16a44548fa7103e309c38f830105f232bc143826f14d5207e391871f158e1c9456181ef132a16a44428131103e165c2e78ca7209e062483148a9910a04c4391871f158e1c9456181ef132a16a440f8721159222a448286d3195e2a5c5068ff906160be40d34a978e461c7c5638725158607bc4ca85a903122a5c2e78ca720c7064c0a38bfa952f1c7c40f859694731b1c4edc25d02e92416391888502621c940f785c69153221409887230e3e2b1c3928ac303de41fa442c7230e3e2b1c3928ac303de26542d48721159228e409b86370b42167465441ef8e3e1c8c563872115921c9456181ef152e169c2ec89db025604b451c863720c61da639187210cb507be38f872115921c9456190890e3e0044454800f110a1c8c5638721159218dc38f9083103e1604186830103de01d403b8905207e03f20f7c7230e3e2b1c25d82410e422b2414f8121015a07bc3b48740a11712ec0565089947204ac843c5d913b542162ce87250e46056c2e3508386020c2c38f872515861c8456485d9030e276a840c4ad0d3541fe4ca85a90b8e32a283ec74d0f9a1d0283dc72b0f6541e601a8002a0ef0c2c18080030256005c01a8186a0eb1c9439185c700221712839c7250e4632a482cc16d0b99295e34d83590f861e1e3da8786949b01d423c49c38e5e1d8a407c71f0e4a295c3908a590bae29342ec89c3101e00f482c507186160c040c3506f803e000a836c021000541ae03687370e521d0c055403d807a000a834c4eb1909419e08f80ac8f971f343e55065889e40843de50638b8a32a23e7c7c10f9d1d263978748973b2e743448b94a0c31d3439387410159417e660826f1859417681f828aa0b702bc04e50598e3e1c9452b872114b20c2c18085d9030e270a82bc28303cd415664083d119793e9e2d08fa695771c943918abb0bae2bda829c7230e3e19fa828c499068d413e0bc8172a09b0b54065811691af413414c829511ad413646982a311f9412e38d84ad0a6e15c21a3c313068d40b62bc871f2059412617c8579022d031e0638002a08f007402550458ae21bec80d87a2a087049415582d1061d41060df8186a07f00740014b29898a11ca318c725083a18c2593cb2716520c3a81ec5790af60c3a81dc7250c6140e61bf83f0a06f1ddc17750358c3217d2818c4112062163a819c311065d407680e82eea0630d741f8502f8626000a816c3f107ee1744307502b8baa165a814d01b0e95409e39787aea04b1ca43df50238ae21d343e687a4a0431f343ca47ab8e5a1eac2b8501f8aea0fc280ec77520371f643eb47698f9a1da280cc4cb0d4d405e2cd832ea02b0bd41788186a02709fc808c22503cd403e2e186a8a01b168c1dd500b8e12183a804c26d1d39401e1688284a00b07f40ab8136a00707dc0455001844a0c3a7ffc52b08f13ff61528ff49ff71c04342476d8fb21db27fcc5cf0b2d3fde18983408dff1c5c37f4ff58e32148c17780ed0eee3fce3e6874c9fe31c7431182ef0f661ed43bd4fef8e321c742f04fed8ae21e6c3ec87a29fd716842cb47998fb21e623c6c7d90f193fa610281389fcf1c94390871f15ba17ac56a4a0b8e423e945054fe5832205da7f1c3c706f92bbe392872315dd3e867d085cf0e3e04ec392830b05f23f7e0d0860e9fbb0f4c1be4a538e4a1c8c2d585ad14a52bbe2d585ad15dd3e8e392871f0c193e86390871f1f421b147d087210e3e13447d18fdd1fbe1b1c7f08c9b18a23f642d08cb6942f186450b4fe184ba3e627efc5810af23e8c28383151f42165a7eec5810af23e8c28383151f423f6e2d185969fb3110c2154fd788f610b27eac61f0b5d3f4e31d842a9fa309b47df4fcf832605ca7e6c44306453f2e1c380029f930a143634fc7997e110c62c4fa39f421c8438f84fd1f461b1a7e2ccb907a231f27e1c3a706f53f0606f80829f7f08540ee4fbd83d6076a7ddc17902e93ee61cd837a9f6f19ac5164fa98cd22b6a7d3c7230e4207e432d4fa58e4a1c847d48fa49f4709747cc83170b2e322c268837b0742168c6284fa18e421c7c2e98fa30d923e9c268813b05f20c2c0d1837b1f6e064c7d04fb79f5205ca7dac3a106f53ece391871f092e19fa7d8c26d03b93ebe19283ba9f5b1c8c38f8fab893619fa7d4c7250e42176c2ee8a289f4f16445de8c8b032605dc0b9826d02f230740f38135041205340a04fa5937e175c4de4fa384ba3e6412e81771f4306445b94f9f81be00c24fac7230e4227d4509863714293e7624c84369f37176c2ee8af89f33064c0bb4f978326329a7cacc9b03262fe27c9c409037616ac3114f918b16161c7c7c33f06e1) (ReplayFast.packedGroup 6 0x2a403187270f2a1c8438f8725160a148c01d87231606162c2c0830b06021b0c1e28319064a168c57186350966114403c88ab0022061c09a46c383de00ec1858301030e2412256c3a1164d101e2d1832e877b162c2c0830b060200840c3810d878242a2054c71f0e4a00ec1858301021a0564054818713dd043601d858b061a0c2c039801681531c7c392803b0b160c341858073112a009c59290a31639018e38f8725023a1c8c581874100c622ac032c4bb048e02aa031c7bd00761c7c391872516061c543618af3095a018c44a810d015e002c00689b10b9a091459e8b950d32037c03240638e3e1c8c3928b030d862bcc03182450e6a26c2031c71f0e4a018c52186c315e61ddc08e87210e3e1c9458282a50e2a02a417787a50e6a018438f87251062005c001871f0e461c9458184ad0e422c14291811d00761c542c585790ed225bc2a18571080e10048418ad7077a0e0c1b083f08ed31c9438f8579061a025440782bf209a2a2a39ac30d0e3e1c8c3928b03095a1e943908b050a460474418871500222aac20585712096150c57d896f0f9e4122361c71f0e4a1ddc3908b05054a04743918b030e2a025c04c896f101e08f416382ef0e3e1c940318a430076162c186830b0ed202a6392871f037206dc4d8812b13dd018e38f87250076162c186830b00e6225438f87250e462c0c03184b7155612b45798741015222ac12087770e422c14152811d0e2a025c04c896f101e0b1c17781b9002226c2031c71f0e4a1c8c5818741015222ac1208721160a18dc0f487bd0e6a047401d88310e2a1a6c361807d15c6000c031810d112a22a45a1877900d922a601d87250e3e101c205908315560c941de47798e4a1c7c18582f9036228ac84681a0821b002c006898c80c70c3438f87250e462c0c3a080a911561b0c1208721160a18dc38a87bd0d2e1ddc3ab82a5023a00ec2c5830b01be01945798097013225bc40782c702160bbc031876880cb1e943ab87210e3e1c945828523023a00ec3918b030e2a162c186830b0cd2203c04a896f0a8615c408680650ed301cc44a46c38e3e1c8c3928b030e422c1431b8741015222ac0f480af173216843b440a98482047425d8077015100ee390871f0e4a2c143918b03004a1b0c455811f0976091c01d8a4320c21c7c39288311152000a10cc11f0a4601dc54b403b8e3e1c94180803b0b020c344188779214e2e74001801d01fa246400f8633215a25bc01282190456203a5cec03b0e3e1c944188b9d00061c7c3928581061a0c0400e801f01fa427448c4b9d80761c7c39288310b020c341808003003a007c07e8ba512311d365e4868917b11d0e5ce8b988e531c8c38f822d0d0100ee38f87230e4a2c0c36188ab048e12ec08f80250e422c1441880752172000c05687410e861c9c394874d0e6e2a5c48c8039006600ec4f7889503de06dc203806ca16f1d143afc7b50ebd1de685b871f0e4a1b0c41880130ef2168483c8134a0fb047c83e47798e3e1c9485b89b1060e0c043bc8206a1731c8438f8725160a148c28e891901122b8a3bcc0750e3e1c94856896f0e462c0c36188ab048e12ec08f8721160a20c438a830105f202a40018743003a1ca4142877915160a6416182ef037206d444a803513dd42de0ac90a6a16b1c8c38f8680a1671c8c390845b0cb142c617780ab0ef242be3e08742a0c32464291807720c22a5a856c71f0e4a418c4188002a1571de41775063861a418a853c7250e3e20c400187250e3e0c3418582f9003a429c0d09049145625bc02a8895006e00d4854c90503dd429e390871f0e4a2c142c0857906020be400e801f16b63e84145850b17062a2c3588afaa14b166c2e250a38e4a1c7c18582f90322068451550a18e4a1c7c2c5902d0c25427e08f80ad00da1cb63a187c10e6d1b0e392871f1062000c361801d003e22a448c872d20fe4272396c7210e3e1c945828723160618d431b8ae3010e290a361c0250e4a1c7c41885810af20c34185830105f2000c00e801f1152412448c896f174a0864407809915e6150c39680b7016a2bec545850b050a3e84361822b03422d6c515860f0e63065c601472d8e421c7c3928b05054a148c08e871506020be4075874b0ea21cc439687550fa6043c36f82c30d560a2c54542198e421c7c3928b05054a148c08e87150b0215e4163821901d61d2c3a887310e5a1d543e9810f0dbe14f4355850b15f50866163871f0e461c94581823d0e422c1415285230e2a16042bc830105f202dc05a8afb1516142c14286ab1f42074c36f82190f921dae3ec876aa13b1c8438f8725160a0a94291830d209225bc3918b030e2a16042bc830105f22f545bd80b7016a041457d8a8b0a160a143558fa103a61b7c60587c904561cc4407876b047a08625d2c71f0e4a0c34824896f0e422c1441887231606161c2c08579060e0c0431986350c6e2b8c5218473040e427405284370456077c2858a8b1f4202d45d2509d8e3e1c94186904912de162c2bc842f09322bec1f880b715ae2d4c5de83d3177122a6390871f0e4a2c1401d8039115207ba811d02301d50ef6392871f0b161604186830b06020ef41c3802107062bec03980ff20922b5c44a891912de015c05b8b52a1371eb43a35099869e31642418c449f2f426484d834f1f2e2fea84dcbf1032631ca84ccc510326)) (q (ReplayFast.packedGroup 6 0x16a4654406180ca0204390871f0e462c1c01d830d0b0e1604180810d02022474030836106ce11e43498ae719522e645a1807d0b52009c52289b7025627ca030c7210e3e0c042c0830d021a040448e803b00c21c8c58388331562005c2d3816d01521d02086c03b081a06f4090806506661c8438f8723160e0094036873d0f021e2c0868ab10b4e12dc1ab410d80ca0204390871f0e462c1c01d85870b020d841b3847915ce15a43498ca90b5226dc008810c8d271c8438f8723160e02042c3858108f22b9c2b484470f06311462486891f6631622b4cb9917161d0c2218fb3172506a61d9801f00910196390871f0e462c1c01d80650b4e16a455889b70376004400788ad112e047c12384bb081a41ac38f872100761c8c58380650b4e2ac42d489b7001e225c00888ad0b16161c2d28371061a16041808025035201d4080891d004e01dc4f9812b148906a601287210e3e1c8c58380811066029c48e88a9005227cc564812b064a29140488ae70c722e62053c30d0b020c0405480fe80cb1c8438f8723160e029c3a380a7037601941b780410e3e1c842b48897024206a43d6873b00d601b434987b90f021d8c0a9816d136d1a4e012803b0e421c7c38a858b0b02188c4bf8693187106a638f87210ad2225c053806506de01040dd8723160e00ec38a87610f6e188c2f381a90276058c4db856b848a05422b4c7210e3e20cc186858b061601cc2b4892920f227ca2b4c7210e3e20cc202c0370005010604087210e3e1c8c583803b061a162c2c38581061615ac2b4840d080a225c5648073001e00340218041004a26dc45689f3123a0914150907d00f223fa032c0a7037600ec390871f0e2a0c342c585870af20c2c5b7837118de25fc0328623081a0ffc202889715ba2b2403983b307e1019605381bb0e421c7c3918b070f661ee43da87810ec601944568011136e26c6122815280cb1d1458987210e3e1c8c0328b06837700ec390871f037606f44db800f112d029e04087210e3e1c8c583803b0e2a2ac420484b7014e22b4057890519522dbc6378b950f060d643c487ad0f6e25fc3118f93037a26dc005889692ff1c8438f858b0af2179c1ed83f715b91e0e04087210e3e161c2c08319089a1e0a482c7230e4a41620d4c58b0af20c2c17c81a8814f1c8438f8833014e0054001858b06160c3403987210e3e00dc01a8905159123fe03a878388f22b9a0d4c3f703521e0a3dfc1a9145d1e0e390871f15ba00ec51785ed0e421c7c56e8725145e184c02c8b728eab1edc34ac7ad0e7502560de840d00d1020604085a10e461c9404a87550d2a05b400947558102168483a4695801e171a086c71f0e4222b4419830d0b0e1604180903f01fa247403c8ae708e212640019063013d025639180810b421c942e24081860241fc2c0830d0102040407e801d11fd020604a871f0e42247408e8723160e00ec2c585870102091c25d86950b4e16a455889b706e2003c0868897004a06f4206906a8d2b1c8438f8723160e020425d824713de2472349c3ab078a2b22040c0950e421c7c48e811d20fe18cc3918b0700761c542c58587115a02041b8800d0022043444b89b7004a06f420685a9048a01b4349873b09321eb457a87c52101020683f871f0e4225fc2d08723160e00ec55885a70cb210e40408b948d271c8438f85870b0211c448c8ae6812b1c7c390891d023a41fc3198723160e00ec38a8319112a1a5455884090b4e12dc5ca8c9913620d6417382ed047a091412387830f121e1452c89b7115a1f643d687c100161d543e28737112e026404a869300da2bd44b980df0902043a34ac71f0e422474390871f0e462c1c34a8747848a091c4db801111591a561b0889520fe18cc390871f0e462c1c01d87150d2a22b425d8a2b0b5226dc0078897037a10343a386970f7e2b241928ae700f22e4c4f58b8e8f7f0474014906a8e8f00ec20681bd0e421c7c3918b07097604743df87c50f821eb439b874700da02b4014807915920c945734a2b8e421c7c3918b070d2a22b425d89ef823a18cc38a869b0f8a1eb43a380aa8d2b0d8444a811d0b4218cc390871f0e462c1c01d8715001a004444b89b7037a10342d48c9918de27ac34a87bf0cb21f041928737159200a403649eb8e421c7c2c385790cc6120c2528af4936310242d384b714ad25fe2d087230e4207a432d49298e421c7c01d85db159124665ca8c49088a326248ac5990b2d23fe390871f1066000a46cc5a11fd10436086902e9157126404f48a980761c8438f85d9004e24723bbc3130eed22562cf90b2906310e432c47cf8fa61d463d687508f2b167c2cb46c38d86245447f80bb11991b0e3618953016e2a123bccbcf0c322f223bbc36106591da618985968e832cf45e480df17291cd619283c48e5f0c4c7ce4387870e09cc1368c30877b1cbc3ad438797ba09bc5d4410d877a0c2c17c9071021a42a41c3838307123e8c0d3858106020c3407f803b0e421c7c39a891d0bb2236239ac30d2092162c185807300761c8438f87350bb2225c5178add004e016458e473580761c7c4ef89c1125227ac2f680b7179d04362c5858102191c9e01d87230e3e2a3c2d4897e8d8702e405a896a88a309cc0ba432f86260d84197406386c2005201dc30100761604186871f0e4a018c48c80ff106202a61de800280c7) (ReplayFast.packedGroup 6 0x1e8c2b842ef8efa0bba3bdc77b05dd043e08d810e8217046c085406b824201aa088c11b02212b9e2e98a4a8ad3153c2b447398e3e1ce2571c72320310ae639082b88e7704a439d430d82520c3204ac12101292b76188901695b720cc7f340fd824a03f2196c311065901ce094807281f7049407d40f9824a03e207fc12501fd0e5618a83948c5f1c94317462d8e4a18b2315c7250c550cae188832a86630c441984433862e10ca218c31708610d16189834486870c4c1a14435862e10d221bc317086d0e4618a839087330c541cc4393862a0e4a1cbc315072d1bae39086ea8d531c8c35447138e3e1c4a353c7230d4d1a9639186a48d471c8c35146a18e461a8208bc123022d1c4638f87108e1f1c7c387470d8e3e1c32374c7210dd11b9e39086e68dcb1c84372410d862204321a0c3130c220d0430b83490b5d1d763e0875c95af1b443664acf8c2e0f1c308477f85de15c4813877e959b0e846bf4ac98cea10b437684d1155d1f5e37684d109b61b3c37e825d0fae05d43ec817f0eeb1dd41774abd85de1e043bf4ab18dda1b3a557c5cf0d961b442f08aab8c2e183a407c6170c210fe6272837c87e7186475f41ab87f215dc1f941a5834a0bd40d54623901e20cc31147658fb21d92553c3a1187129ee391871f0d02082453d4aa5800e2da254dc00717052a5e273837c93df13441be480f901e1c8c38f89ee95171bbc30c803a94fb001c5b94a7b83ba26dc2164a718e421c7c363498d8e461c7c4c64a6f8da632a2534cc7318fa31bc6408a590dde00ea525c7210e3e292a194c58b0b0e0ca41b8498d845e1a024bac975131929462c58587064e0dc2407c7230e3e29447d4880e94a319943358a5094b318646394a578d1219ca4c1c7251306295c2d685a91531295e392872315a616ac54d497592ea261a529c4ff0731293e390871f09fa1b124bac66b12e927be4f78ace934b269465c49838e4a1c8c4c14a4b8a061b12524cc81149633124d4cc6f1956120c64c49898e4626224d3ca4f149231ca4c4c9a71352169c4c449a38e4a1c8450885d914291cc60c88730930f1c8c4d18986949f0f641ed8c5e9497120c65149a598e6120c64d49a38e46268c57789a494930f4c645498793462a942d48986948b29148348bc0948b13a42728bbc935b1c8c38f803b15fe16a44d64a438e4a1c8401d8af90d5e29fa517c4d1085928ae36986b893771c8438f89bb136e29f43568a7a943f1bbc35d4a1d99221bbc8544a13979232244fcc4eb06f926ee390871f137629da4fbc4e90859269e3928723154e2bdc2d689a693e72b6c50985eb15a527be52786671599268e39289a293d708ac05249cf831205da4dac3c70312184a4d7c7250e461c844d749a393462bbc551498d8e461c7c01d898d136a16ac55749998bd605da4bcc8330e4a1c7c53785eb14e125de10481dc92eb1c94391897514a629242d48a4a92eb1c94391897712f2169c4ba49978d5a0df24c1c9971332169c4c149b58e461c7c4c689b48bef1bbc2fb46238e461c7c31189cf0cce19944fb49cf8e3e1c8c311880f0cd2287a4d2c5a7134926f665f8ca1112a31624ddcaeb0d5e2bb24d7cb01135e16b455449b78d661ac4020497f84e605da494c3a1176124764de85e9137523fe38f88ff13bd24160c8817291ff162c1b9858107821c944e789dd137617ac43a48ad8d5a2722454c5d914d122261cd8378910b0d3c18f488183022cfa43ac3a7167d21ce4e386af13d120ce2f785ed00751efe5e7827319791ece439888100be216a3c5c15918051e260028bf48f071d8c42e805f10e91d8e02b805912590346390871f0d8e0344362475b83ee024a3a3c4eb06f51d0e55e8ab90bb227523a0d0630e4a1c84508895d15aa01544448037006a2acc2ee89dc815b047403c824301591cf632885968e77072403947398aa21c4a349c5570949188e4fc8fb714390ae615c86e88ad3103c81c4405882e149c2c743578e3a188a186c41f00e506ee39082550c921a92080c125020106660f8830e821b166c44240a9897e1554208858e814f046c1fd805f010315c439c811080fb043c27690930eb5019618b845f08690186392872306be4292020c06100ea1c8438f8723160e00ec03e81bb0082003c00689b7115a16a412289b1023e12ec85b80ac808301f40328361008206ec03080750e421c7c3918b070076225c04085a9136e004445682470976427c01287210e3e20cc2c58581014e0f1448e80291591020638f8721112e048403e806506c201040dd806100ea1c8c583803b0e2a02042f386230f661ee43da87810e8a1d8c4d889b7002222b4123908a8103019403e836700c202040ac80af002502066538b6f0e421c7c18582f901022fea03ec06506661c8438f8723160e00ec38a830b05f22ac420485a7096e0d5c3c487ad0f6e24145b7807d112e005c0de81590c462fec2f3808183321efa03ec9050e421c7c5588833061a162c1858073010202a403e408180ca1c8438f8833021a0d1203ec03b0e421c7c3918b070b4e02042c38581189211bc03e8ae6821b1264032407d8e421c7c419831b080a2b22030c06501021c8438f8723160e20cc01d8725061a162c1858061112e01cc03e8ab10b4e41cc05490590d2502a62d18405065901f604087210e3e1c8c583803b06c20d9c0078693136e))) (q (q (ReplayFast.packedGroup 6 0x2f145e4837307360e8473485a320620cc23dec7bd0f961b7a865c19d02aa051a818c32d08d240c2864c3b90661431e0ac90c583d204ca861c159026543062e79057160e087c112859703e604bc187819d028d42fe23d8347078e0d145778379074e0e841b08d22a17b062485dc159028d42e60f481daa16f10a40ec843903d2197a859c02f00b20de2555caab0cd942b633685b10dda185c2ed90a7964a183284ec14b028e082433a86ed0c2a183c209909ca14b19cc1048149029a16d42d883490bb6428e59283428acb19d43398717058a1a4413a876d0ede1dd43ed85650df942760e7903a94a705d40b9825d0312294a849c3a1088a0c8a529ca530296423e376908ea11719bc555c5b10dda2aaa841d03f1a652b260ba817304ba062456490818412052a83ec483202e3bf283ac3a120e70c8c212837aa0e31f641be8b8f88f62e3a7f1c4e71fc60d0a835c4d10d993f565778fd51a292b3e0b983790bc606245675069856e1baa831c3a7074240fc6915061888e10a282cc209029641360c48172a09708240bb8189029541261e38342901f05cc2f18189101d40e621c832aa04f1114214501984a60c3a80bc22b0295403e11581e69feb0e841bc4fd58456415a5cfc31100051e5618887948d9709b41e4c1db02ea07a4600429b8b9e0c4c7f5405d80ba0a6c1e486cb1c9a139c1bd842b07360e8421c8b271d651b2e2e786cb0fb239045cf8fd508513fa615481869fab1f6421c8fd51c9e1a2422386731bd208247f3c1f703c53f562d081f90cc21b442f28c0182f204e25d1c44308512e7e3ec83a11c862e561888fda8d97120c5ca837b09ce1b2c7224b9589060e843658e4516ab3aac27385a317290f2614d83c918023934273826d0fb20dec1be80c102ee11f42408fe687930a6c3558fe90fb210a42168b9f1746136c2698fd51c8a0f247278689087a110c339866d1c86084c2d186fd16aa2bca1e4c29b1fd21f64214842d09b6134c7ea8e4508722e8c5cf85cf0b423fd41bc83c91ffa1f5c343868f0d22196432f85710da207a42f281d902fe084c55e47d78d5619cc3368213041a1f5a7fec62102fa178a7fac3a106ea2bcc7214fd588722e8c5cf85cf0d560c4c7f58e4f0d1210f422186730cda390c10984070dfa0d243f08fd50f553fa6241847d09021b2c7228bef09ce09b41bd837d018205dc7f3c3a517630b2c05346cb88f6173c1898feb068a0d1c1a483c706fa0de427384251686393a14dc29b0d9610a421c8fe715de3b045d8837907a636227f3cd071f5206041bc81731b1201640174fb7815e02327cec7ab0fc13a9e1a4834296ab1f841e487aa8ecf09743e6429b8d960a6c3b38f9d17620de41e98d7d16aa415c3448c09841219ca5aacd7d1b162bd60fc8b068ecf173c1898aef1fd61d9c1bd837909a20f1c1a18349180a1a247538d0905062b5c5cc4767874e0e847ed8cfe8537173c3658429085a136c2698af517620de460481dd03b605d40bb8213041a07a414d817902fa1d9c1e983cd17de2fac7db8abd087a15c23b3cb5916aa066c3b3877a9f6f3b0c2d0813898130de412e825f04ca10b426984db09a23edc1e983c916b22d546044fb7885a134c26d84d117de2fac6c083cd18131b3436787cd0da21bb410685df0cda1884347877e976310a421c842d06ea0e841cd8bb1067a0d24003832b1afd2bd621684d3085210e42e7831315de3fac7d48379078e0d0c1a48c050d1234240c08b9902ea0a6412e826515e9301633685af0dda185c3064af58d5630246848d8b180a06040b98af5031208345644fa987360e9c1d08cff164f168c19846cb88f6120c3658ec115de2c9c6834b8f878e0d1a365c4830d962e3c7cece9f160e07a40fc81f71d8637f47c9c6891a0b111c32046cb8d96076c0ba81e902f206042418b8f1a0204e45d2c593207d1b2e12e85cf09062e3c5d28ec30d122ec41bd84d1084a18f432086d103aa1b2c376866e97630e9c1d08d011d562ea6188903e974b16845ca84d1084a1b343688b991a0240fc1888eab173b0e841914b9983020e9c2f24b9586f610ac1cd83a108720cc47554b8f8b9e11ec1898feb068e0d141e3834906fa0de421283a715de34245a1c6890c7a175c2d74b27874e0d1c592c3c706f12c1e14181e495e70cf41bc834907360cb202ec05d1d7e001c6c3405d95e61f647258b0700ba05ca579c47b09063afc1a383c715e62a5c7254b138c76076a583c18115de3412582c01d01de0362577c313207d01761898d8700ba2bba57dc3a706f12bd60b9818d206e1f2c36f85e495e70c4c577c379074e40fc6824aed87420c7a575c28320ae08243e64aaf8dda19b2529c5cf155e18542688fe28fb3139c21647cd8cea10b437684d10d9d1f062688ad680fb046c03e47b5855e06623d7c11d1fe91eb608e8ffc8f53008452940ad896a02b23c0c723201d1a6e38d869a8d331c6c34c40eb823a03aa074c11d01d1039e08e80e681db047407646fb8e2e1bea37ec7170df91be638b86f880cf048403346978e361a5a036c12100d901a609080688157047c05546df8e321b7a3b9c7810ee51d4e3c087528f3f1eb43cf47918f5a1e423acc7ad0eb11e3e3da878e8ecf1ed43b347858f821e123b7c7cd0edd1e6e3ec879a8ae31ebc2b847a78f5215c23d2c7a70ae11e8e3d285708efb) (ReplayFast.packedGroup 6 0x3f541898df106f60de426d84d3078e0d0c1a4901918da06048528689207e353280cc6ab079a3f546f887d916771684564cac9167537c61d383a11be13f5623d8347078e0df41bc84e71d270e9c1d08e6b1be32bbc6924c6d9ffa3fbc0b981750bc617940c482c10c3e0a640a3814d0b6a2f46344868f0d2232c43bf43cd879a18845e5c379078e0d841a14b3b9ffa05cc0ba8189029608243398687216e179414c85648c430e6c5e38b26879b11ec23e8345068e0d241e38379074e2d0c0738fef02e605d40c482c1028e05342da85b30d22188459d83cd15de35321e6c47d08f60d1c1e3837901ce3fbc0ba817305820d141a48189028e05342da86910b66188459d839b164e0d6c236846707992cee12e837d09ce2f2c869900f04be396a073c5a302f2039c0a68134879b0dcc0ba83f5078e0df4268825d0ab6157436480d70dc62bbc08040a7831a173c05387d9213a06240b98177030209741e68bb90d122cec5648e7b000e35da59dc5cf17721a240bc83d715922cec1d0837b09a22f44000859301b21b34299813905621baa5e8d083000e40fc66d4bb98ce642b45a0c209029a052259dcf27000e36b2564c1790b422ce21ebc17916750f362e7909d031205dc12e817302fe05f43ec83130536429438d86890d1e1a441eb8bd11aee3f6c73683a106f60de426d84d3079a1dfc80782651cb90f5e14d825d02fe06040be891907ae0e841bd837909b6134c577900f1a322d0466d826520b10f5e14d83d692330c4c212c5cf1fb5039e1cd85db065a0d242d940a7890611f42408ac901ce24645ca80a706f6139c21283231cc5029e1d283a11e4e30dc73184e706fa10ac2238e13014e3ba4109c22b1fcd029e13681dd018205dc10980a6972b173c5ca4b438b460e6c593832d08720d245a14919a196173c3ca867112320e841bd84e7176a2ee46f849198b42398c3658ee90feb07e4112c22b03c5039e8658ac9090211f4241847b0b9e246463680e706f60de421283c7101e05e40c082251a661a248638640844b40fc2c98b3881cf198c1d383a507420e7468e8f27187230d461b8c330ae21a24112903f0ea63ba407384471d25039e2c98d1d0166384c073900501de1a8c3fa4c6d8906173c18885a318da0dec1bc8425078e40fc4078179030204e469981e91f1b1a243204e9383d61902636c5a306220e6c1d38b27065a10e41a48b432105246686585cf0ce231b41bd837909a20f1c7d18919024e048c04f491984f62462636c5cf0ce21e5486583a1187230d46f84ac988f60a6c1a2834706920f1c1be837909ce10941d383a116862b241b08e6c95930d841ebcaef1a4d06360c683d71ebe120c6368f8d0852110c79f85a3159131b6241866318d937c684681590406051c0a48d4985b20c3a636c5a1085210e45648f3f088a38dc10290050122197c26786a695932bcc1e98dd687af06341eb87d91d222b2457781551a8e051c635c18120990f5e23d8347078e0df41bc84e7074e0f5c7484ac9a176069c16c866982b205221ebcaef1a8d063686583d70cd2063463587d9159239da635c4230cc6120c4d48c6b20323bf2634c3a11f992f1e21c842884f309e40f2466987ae063433484830fb22b260038d728cd339dc59b82818b461b2a0c6c3d7031a19a41eb8ac902f210a459d828106f20e8479180071b510a065e3844305023c8a5e3cf6107a6376259dc5a31673056409a418d890611f42408c6d18d210f48688ba906f634bc26983791b6e06041e681730bc61e9c0c6907b06ad19a61eb85cf0f2a19a459b84830fb239a45648179085223642228df0966f3c8c73b8b038742294e273837a8cd3173c3ca83d7087a19a2140c3d31b5109ee13d82809233173c36786cd0e121b8c187467183fe055c53546698b9e3fac00087950b42432c2118ac902f24274214842d11b204d409c8189033e134448c8157040605dc187825d0246036a21ec4831e46434483943d78b9e0c4c14d83d7219e0f1c1a3847b16710f5e1eb843d0ce20604529443d88f60d1c7ea8b2487af0a6c33487d916062f0c7498bc7159205f40bf83d7085210b4109820d087a110426d877f1ae60f348694b038cd20a6c1898b0302fa06040bf83d7042608346a48429085a10e421e844109b640c41bc8aef16762cdc66b9059879a1dfa818c39b164e418a581cac90cd30a6c865847b068a0d1c31883c707da42fc1bc90590cc6176c81882090cd219ac0a581490c16055c3518b02a0b30f1c1bc905920630f1c54b8e93206237c486ac1eb03b141f62d181389a932bbc6a4501988f641f4115900f033e02840f182792031089682b8b07043e08940f9830e85030a0418750d1874e0e846978ba91e45433626780909673173c860467186262bbc59c43d78fb205fc0be829b0626432c2e790d117863a4c5e390611be2435c1a186310c1a1bb40ee8d7304ca43341e683d70ce21a2c34690d4a19b0de41d090cca1af0f1c1f6903106f143460bf818102fa0a6c86585cf21a20d0c3188aef0c1a2cec59b8d490dda077466b82650ce21a2c34690d3079a0f5c86ac77f09a60e941bd50d386f20df41d2839d09b61dfa868c3c721a20de2860c7d91d26165c21485a3088639a259ccb3d1672430468a50d186260e6c83185a30eed433e1bc837d0742139c866cfdb1cd13f561d38fd4a063)) (q (ReplayFast.packedGroup 6 0x1844722862504f546562e790ce96770d040c48b3b232a467400490bb233546760c490bb23313fb67f684eca3373abc8aa8ed4a3333af40c88db4a32b0d0459d8b9506823d5c0038dcea327145c3bf51478b46463a59dd14723262cec8c484830fb23a448aa8e6aa31339e45818f249677464c8a39195167601740c89188967706346f8837b09b6134c59d51979e4a424c7115195a326451c3105193a28e0f3c02e8191079e01748c4c0091b71451e5ca80a700ba06448a38009230735b45818da2a28f45145ca80a700ba0644004911d99a2368c1d0909306f63564268911d160a451c6c9512b8412085482b8d98a24b0e6c5938439062210a4241903f19a10d060c48341222e449489590f30b9e06248c1819120c6369a8c1d1170b3a3abc1d08ff5159e0f1c0bc86110686170409a512583120d0488b901d21e644940c89182a30f104c1a15183a1e63f547498379078e0d0c1a48aed1b553a4e3ec8e92a24b418c759501d8b3a2aba5e5c313078e0df48c584e71ad52abe1898ff88683460c1a08bcb20c63cda48cd01d0df90d060c485cf0536246409d8191230e44946e68dd11fea1a241e383410c2a11ec5575187a30e37345a18dd092330a6c2e7891923120e847fa83c706860d1c3088615069211ec30b86ed063a19b484e85df0c6a3b628c4ceaf1e6a453c79c5183a3120f348c1518f827207940bc89da879b0f340c65189814e460e02e8191031246248c78bcb20c639ac7ea87d89797460c5e5519183f2078a8c7c29b231e46441d08ff5078e0d0c1bd834909ce0c742218d76a32335ac838c4e720e1463e14d85cf230e41cc6b98b431aed46260c8918920c636ac1899145231740fc6675189831246245e58191231546366eb8b431bbd462e1d38313207e33628c4c5cf2306461e2d18379159e0f1c0bc83430c2204d48c2c1cf0c61460e2d190eca2f30e84755907322f2391213dc59d160a09ec0b581fd83fa04da0ffc1ff14d5460621c84d1085545fe18890731c8a40fc8bec59d02da04341b78017026a45ee20d873aa2f30c441d39177a07e34028bac44d173900be0c0802ea2e716740b683670b9145c66848cff08860c748b7c42922db0d2423d8344a2d30de42ed85f4a27744ec8b48172a2d70e841998619222616c41a484b706860d541e386f50be145a62ed91390be9459e1e385ef1d4f0d1c23d86748d1f1a3c75385aea2cb0d248894ea59d4a392a8b1c4391739458629686eaa2bf0f9487f515d8d9a1b1c16e8738a2b71b3c36282ad0dd5456615986eaa2af093c3525155869e2bb28a9c347068a0f1c1a483790bb616ba8a8c77706c20e6c851514f8d12422e0a3814b029a0824845514d841207628a5c6ed041219ba7dcc4d11f7145261368fbca28f09747df51458b9e06041d38acea2870e848a0c37b227f134421a843906451246248858ea27b12641a2513b86f244e61e39050a26f134421b513588b210d2602c6891809203e1e3880ea26711ec21b513180ee419a897c37b07360cc2896c0091e4144ae76b91298322373a27cc4f309f2163a893d0091c853a961368ea4a24b3abc0c88da6a247116c21951218b9e2452852c3330742445487790a50d1e0d5288fc3d106f144761418b04a237104c31751198d12429288ac17302ea062412e814b041219d437685ef0bd644541be510d89ce0dec273839b2219437686e8378a22f058c0a3508f86f605cc0ba85e509a2062412e86d10296423c364511589a21b2436885e0a22718642d9415f833a057c0a3511181aa0494079858e95bb0dbc56e510f89ce10aa886c331221710e4215510986920c72883c3a11b55441675583d121b1440e30c85f306f605dc2ef86ed09a2097436886c8a203091c3bf50ff86b60d0a87ec35f068543ee2ef85f321f31b4437686c8a1ef064c0b985db21a617d287ac66b0be543ce2cd835f06860f1c8768378a1e3065c0b950ef89b60f541be43558c32063c3c3817d02fe0e941aa4787832a1bdc2f9418f8c3205d40b985e10bc60b040c7852105320d561ce877f0f4e1a443c383550b5d43960b9848321ca3b02876c39b0eed43ae1e8833ca1d30de42f685e2a1cf1a242d750e5832e3602871c36706851d663ac82eea1c3085c107877ea1bf0d9c1a250dd873604323c7c78f0f4d436e1af8344a1b33fd486bceab000e35fa869c3750859434621c83308edf1dbc81b50cf8622166c2cb50c7815e006285fc4e71c8542de10481e6a11b0d841a24ad783020e9c56b8c0989a20dea59dc0b30d562cec83a86891ffa31b460450759ece22147a24c6d82fe19cc33682090e2e0b2437e814b02921f6c3f18189029a1dbc0bb85b104ea176410681d5157a18fc6584c0982e6178c63681890b4e30240a54b3b81661aac59d4df187423c94564c0071b55188624190751e490f3e0c680a7079a168c83986211cf2120c57983cf1be20dec269908d1cf2120c5644df187360dd45938439084d18860c690730622029c1e68df10c420dec26d84d3159242362d190b30bc631b42d385ab21192b263558ac895af05d42f2825d15ad2b262d18ac8a16705e459c508d862216d41a48bc7080d37c62418df0a0e7139c1bd842b073610e45934df1a07e34c46dc8181074e42cc0b943cd879a3f543ec8df11cd6418e1d0905986f240c61e3901986860d245764df1879a) (ReplayFast.packedGroup 6 0x165c59a814702964274097847b172a05bc5df81e5086e1344360837d078e18525dfc209177e0e845e0d13706f52efe0ee8eee972b05d4567825d074207946918eef09b609b47344b359d623afc7fa83d31b0d1f5e85d8eb11dbe0e847fa83c70c2a18441a383430dda185c23d83490bbe19b431a831c8f23163c89a82068c4318448c283428a23173c30a860f0d9e1b1c1f284f320760bf437544db862e40fa1ebc5cf062e3faa1a0c5cf062e3f6a10bc2151b31083e1298249022e027202ec34100ba083c10b8bb31ef90a6e15781bf061d085e107805d042e3b5c0028dce842f083c02e834102e605dc12e817907ae3cdc1d0837b09a2056409a81330b2216840f486cd1f0a1b448bc420f86822ecc26d805d06822e540b9817702fa05fc12e829b029a050400280090412085c10a820f0a220e847fa837b063e0f1c29c834907fa0d0c1ef8c6118ca1e44177429b80ba2e5426d834102ee09740b981790b9e04d4099829b0b4207a489683a106f6134436686d10c4245e43e0c0091eb118860048f548a23079c776429b853605fc0be81790b9e04cc3b386ed0c420e847fa837b078e134429c834706861b3423d83490da20acc375866d0cea0c742ef85110e3608f41048217042a079c25983ff183e1dfa310cf351e721a248a9847b0cd9136e1a08bb3172a01741a084db029a05cc0ac86208c7f418c79a46219daa3abc1d08ff5078e18844428ebc8c43173c14d83471db211ec81e44db972a01741a0817302ee05e412e85cf026a04cc2d081e909b6432c0a38149033e082412486210ece1bb431f866f0d123ce46e88f590ee30f4c7fa47678d9e1b1c29491588c7f1bb43058ea68c433cd464b8c9907420c3c1bd82b320d5136e76a8ed91d5e1a241d0863f0f820dea21fd1190d1211ec8a943cf966a2ccc187415f97822efc18740a78b9e067c805405d8682029c1e7805d02be05cc0bf817d02f204d409c8005029a050410a86211b560e847fa8323063e0dec221843b087e0ff426d8cb1196a4382310c1f9040a3bc48498e0e82bf0f3c02e8173030200240bb825d02be05fc2c88fd50fb23a4c1bd837909a2136c0028770879f168c02e800920e600140b981771b7205e40c0825d026a053485681410412079c68b8aef1cb501765d9805c84f7167413d418d855e31347599117029206fc0c643cd8b3a31c46398ec102b6445c09a8137029206fc157818d8492352202ec05d079e06341e6817302ee05e40be818104ba057c59c825d0c4216442d08767041205240a6812f03c21f5c1d0834f20ea312e34485b48faf312c6278f451de237c434487d706f51d9e2c8876682bf3c948c491971a620e846048b04814f057c00480a69827195436640a786822ecc0534bb782da167409a415f8682057c5d9c59d0edb05cc2b2c17902da04d20afcb9502be173c1a086ab176e15940b98177228a05e40be817f04ba2f2c1bd84d109ce304c0a68141000a085c10a820f04ea1db488e8bb29827304c09a81330b2607a436686d1182a420c73d4c158886190a609cf231a3a3c9c7318689160a04cc70981e91a092f2e0bc83a10bba176c7918f270d1216c431f8aeb829a43122b2c34102be2e545db86ab02e605dc8a2817d02fe09740028565029a05041048217042a083c575837906f60f1c273834304ea0d240f3876d063e3054609877495d70e842ed8bcb06860d240f385b31ddd15960bf85cf0aca0de41bd83c709a2136c273834708f61dc612e86ab0d9e1b3437686d10cea177c10b821507fe09d41ef87910ee115960bf817d02f245142e783a10bba2f2c1a3847b0aca43148bf45658fb2097435581d315d642dc2b24aeb8fb22bac734517fa2fe466610a81d8a2ff3bcc77791798d1218fa5dbc5a1053609ec0a6817302ee05040bc825d0412085446c81e71c12424c7744bb397662edc3ba50ad842a050281ec6892159407620c903a84f7413c09a415f8b9e0d041b980a70b3a09ec81e901d02be056c842819f029245fc09b8135233207c41579041061e165c2c1858d024a04a40009178a2ff42140ad859d122a000409b81350ce20abc820830f0b061634092812922f30eec02450f3830205ca80ed01d22f23aac0bb837b228a424c12e84d109ce34046fe8b051c8940f613d859d0cc645fc879815f02b642140cf8149026e04d41578249207a0c3c09381230b122fc6252809e84f716742e7911722fe2abc5f88bed22f23aac7fa83c70c220dec8a290930c4a13442738d011bfa09ec722517fa1e645fa8d3c3a707423432701c4431c0546961d383a119fd466609b813504920abc103830f024e160c092858908de02328b8c1f304f13ea67d49170a32b04dc59dc1e903b1029e053805c868346541a091991675467e0e5862ea33306248cc8009222e001c6c251998312445c8cc519583122cec88b8341232a467c0038009222e36228cfcec1032236e28cdc1f9231d46560c48b3b222e46548cd800909061f642e7919f1c860e848498acf1bd205e446c84292347110c727519f800e45142e7818923420f1c7d186110c4a332c6bf8b570742424c1bd919f1aa94686003919d9fea35fa8cdc341167646540c4919b233a460c8a2911ca33f134413d519da22e36028cdd195228a062488b85cf032242845f68eab22f234047fa909306f60f1c6fe84d109ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4e488b81e90f3e08540eb46e1830205d2276c3d70b3a1694053805d08461aac13686e106f20dec0d98179030205bc09a814d02b61f220d9c53902e617942f1851703660ffc276835720f61e72370c39b074e0e8408686e092ef0b640df81a6831b16746288eb302b604d40c681368faf167487e90db06be1554196840f07e91b8669284db1cd512468ae82dd0dc21baa1ebc49107ad1e6e4bb814a8c3f07dc0f2449187420dec89f805c87af029c02e861f02ee05d40c481790f3612446268c511de20f5c75981911b5512460c48491014e01742d187d7027204d41bd81e904a21344575814b15c610d415381df08ba116c1034aeb886a10e422d8f8d1dc606446ef479b82ea06040bb81890f36349426d8e6b1fa207748408eb28f3705d40bc85a3217204e230fc491014e017412e879b0c3e3bc45ca81e503ce3d140f482090d1219cc320847b087210ca30fc4910fae187a555caab02e5187e1bd84d10b460974053805d0c3e05cc0bc813915c710d421b845708b611ec8ac86c90dda19b433a86890412079c78d461f86f20dec29c84d11ffa0974053805d02de0b047f785e50bc61b4428b82990c3e1b243768435086e116c23d8bd10cd91f5e24880a700ba0e6c0738b43164e05cc22d8189196e32cc78d83d71dc606448c6479b814e0174136879b1cd6140426d84371b56349423d8181074e05cc84781911d651e6e13680a700ba168c3eb8ffd06f20dec1e384d10a721e6c555817315c6414473c83d31ae92b8e0c086ab09b610d421b845b08f635343448c6c95570dec268816f2266423a3cdcffd04ca097c136825d08461e6c0bc818102de04d40a687c9a15a1e7e72684db1a0d1e6e26886ab1fde179436885170d9213b4376879b0f3e1f2436f86890cde08541068bfd05dd1f5e1cd83a716862c9c22d8d4d09b63a52248c0a700ba12448a18f3e87af051c0a5815707ad1b862b98712892312442d180a7194a329c02e817302ee05e40c0825d026a04e46a3825109b63a441368f1903ce375c1eb80051db912462d180a7194a329c02e8189092205d40bc8181026a04e46a3825109b63a443658f191bae064476e86e1029512460c485a3014e3294653825d02de124474886cb1e32451c0f381f10dc23b740c88dd68dc3051c1ebc15507ad1246053805d0a02136c21b8dd71a8e11ec0c883a7211e3b7221fc5a302f204e40f4839b0bba2c9c21c864287af45c480043418b460c5c22d840706ba0d6c57184f90cb210c43708490814f017418b85cf014e16742cb40a787ae01741a080a702e605dc21f85cf02e605dc12e8aab062e3fac3eb8acf800a36b2555c1790d122aac268837b0bb617742d88aeb22f110fe12e85cf087e1f5e1d0837b09a21b3c36686ed0da21f5c2ef4aab8d122aaa3ebc437086a11ec21c866d0b4e0c7221fc3170b9e3fac12e8341087e45c40f381e504921d9c38f870910b61a2475a8c5321960c3a21fc3170b9e3fac12e914506821f5c344843f15561344280837d06f6449c2ed8bcb17720cd42d74aab8d9e1b3437686d10cda18f423d8439086110fe21f8c968faf349c77984db04da39b2310c501086d029e05383d700ba0d042e7817302ee05f412e819907423fd41bd84d10a721b3436885df07fe0d5c3d8878d001200141ef4199800a36a2053c3d700ba173c18b8feb014e0e847fa817706f6451412e84d10d9a06648b8862083330f1c2e783a104ba1b3436885df0c2e18440cc83d3166a36641368d7283330e842e7825d0d9a1b442f28179033234bc68a826d19ee1404397419989b63a940cc825d062e173c7f587d70ece430a3ebc60b2031066677e826d1ced029e02e83410b9e0f5c75890cb02ee451469184db1cd206640cf8709014e1854209903a83333124623825d04da3bbc8b8819903c90f5e02e83d70fad216e376866f0cda082423d81e70d8210da310d161086914460048ee887af450c1eb81910682188428887918012368a288c3170b9e3fac1eb819103120d046d686890a2209740ba915308f62aac09e86728c430d048a2885b1b223f446b543d787ae06242e7862107423fd41bd83c709a2185421b84350dda11ec21c909d0cda0c743448349069e0d0c761462186820f5c0c485cf0c4235fc84586891b591886310834107ae06242e780070f2232d48a78f268f230d0485d8eb50d12144412e8c4e8a2314448a581e68c430d041eb91450312173c310879119620e847fa8acf06f60f1c0bc84d10c2a184438486170bbe1b443668c1f050a0bf415382ab207604cc20c8421029a013c2d9834f1a2d307e85d8c1e9963216c6588d051afd216e26d8cce8f2306241a083d70c4245142e7879107423fd41bd83c707a6017c02c84d10c2a184438387090c2e177c36886cd1a2e136c08b828505fa40ec20c842110b5345e699914f1a011e468a285cf0f2232c465a8d058296422c104868903ba3bca65ac0071d5532c6893908b0d1239b41368ef28f23136c0038d1c8c4345141a085cf2176325c1d08ff5159e0dec1e3817909a23e8c30a8611068e0d0c3108707090e18c420e813305fa0c0c1848790992f33fc75a84db0d12390c8048c4f82ea12648a94c1f89b6332a5cac5a123351f5e02e8b950fad2efe0e38186972b0d040c891431b512cd626d8cd68faf01742e7834103120f5c3eb9145062e) (ReplayFast.packedGroup 6 0x99421e83d106ea2cdc619818f085910f61be84e7201e394a132c05d02e643a41d0911508f60d1c1a283c706920df423f84e71cd1083602e820d04ca1e1c0bb916904da0f4459b8e630742440a132c79f041b0174877843d02fa05fc3c3817722d20974132826d078e0f2c1a3847b085210b428984d106ea43ec881871d0bd239a45e18675087608343bf443d80ba05cc0ba9115031243a4136847b028e0e841a2814d22ca39a211ec3f3073a10f402e83cd047a1e7c85e916907a211f48818db688fb0e847748af5179508f6059805d0d561e6c0be817f08fa05dc8b4825d078e0d1c23d90d306f6440c26890fb0e3a17a433a866d04120afc11e905704ea30943b7447d8f360604189805d079a06243c68146887b0fcc1ce847d087a42cc3cf443d80ba16843cf878722d20f445e59103087a3c8c5d18f608f3f01741e68173222a43a424183a11b4511f61f9805d079a0e7423e879b02f206043c3813522d205341e383430692444c5778cd68f3701741e68173222a0624874847b028e0e841a2814d0692444c6d4447d80ba179c331859108fa1e1c0bb916904ba0f1c1a3847b085a1f3426882090d9e052c2ab82e10e251e1e0c4816f0f3511f602e859115ae0c4c1e6817321d20e848c543f380ba0e741f9878708fa1ec402e819302e645a41e885a10f3e2f2c8818b368f63064c0bb825d02e605e409a814d028208243d8837b2206139c0f38e588f63064c0b985db21ea43da3cfc313032605cc8b483c70b2216841a3847b218210b41ba910288fb1e1c3cf83c707a211f47258e431c8a216c30c83a10f6230042f1447da1de139c3ec837b08fa0e845f18be706aa3ac242dce411c8607dc8498de88f6316841a3834308f60d243ec8e4b1c9e186487347878f0e1e7c1e383d1163e216c2d087b11796294c722485b82f204d409c86cb029a07a472581d903b618642d8816f0cce17ca3d8c5a1068e11ec3ec84292346390a3cfcff5217e0df21f9c3f300ba0f341ce879f032605cc0c0916907a21ec488e47c98b26000a3d8c05d032605cc8b483c702ee09740c08179079a0c4c3d88591068e11ec3e48a2f0d9d1f2623d86ed0be619d430c912a8f3f01743cf90d907a23a7c7558b0703ee424c6fe479f80ba0f341998313233a1e7c58f817903021ec609a878d829a1e34001479f80ba0f3418987b087e701741ce879f07e61e1e0c9919902e642b40f48179029a04ca1f9c05d21de1f2442d814d15560f441e58ebf1d562fac5f783f3163e444c2d883a10bbe1e1c0be817f06a61a448c9837a955743bc8d08aea90b70f3442d47c980ba0f342c8859315ae46741e891768f3f01741ce87c9029a1e7c189833300ba43bc1e68aab15d62c7c0bc8181027207a40ed816f00062b3400e910319ad2c7e87781731fde43a41d0837517c63ac458dc42d08fa0d52575cff506f22f8c5f38eb10c32444c2d884b706a92aae2d0919d078e0d1c1a1847b069210a48898eb108863b7a3e4c05d0f92064c8cc817303d205e409947c980ba0f341ce87c910b704d40bc8173159a43a23e4c31300ba0f341ce87b18b22168456b919d078e0d1c23d8429087240fc7d445658ab60fba1ebc34906890e761ce805d0b4615941eb479f832642b21ebc31100060f5c1e685a30bce05cc0c4819321d2445c1cd832d06920d7c6c290e520e643ac72243d7879a168c00e856502e606240c990e9222e0e9c665439d873a01741e685a30622000c1eb8179030204e409a814d0f1a1e7c8398dcd1b2e18642d881f90d1237423cfcd691ae607e430c85b10d1235da3c6c01d19ae333430c85b115ea1a2466d43d78622000c1ce805d07ae05cc87483cd0f1a37346cb8b43228e07e46e8478d8b460e6c1968349164e10e41e69073085210ac6b9837508fd0f5e02e8173032600741eb439d86220e7400144ed8dbe1f2c81b447f8c3216bc33285f0873b01741ce8173032611fa1cec39d079a06041ff8cd688ff01741ce85a30d960c647f7817321d20e6c1d38b2708720f5c67a8cf7163e43bc2148483031f11f40c743d780ba05cc87483a71fde0f3418c847f19aa335c6658b1b06660f5a23fc3a7224a33521cec5a30d960f34355801d1ae22d345a88d7321de18641ff81750bc6178412f839b074a0e745a18b270dbe10e43e9842908fa1eaa1ffc5a302f2039c09c910303d205bc0ed43d780ba43bc0c7847d22290f361ec8197036745a40b9418d8872134421a405d80ba0f5c2ce856502e9029e0ad814880bb097427683d70b3a1694053805d0f9206cc130818d000a441c1bc837b09a214e426b816d026a05e40b98fef0bca178c0c586d10c2e0ffc1ab86c90b8e1ec437686870f1a216c337866d07be30a423f90e0831b1e7c3e483d70b3a029c02e83cd031a0e847fa83d302da04d40bc8aab1b1125de0c080308f3f0f5c053859d02da0d9c8b981350686072c88d41b387ae1694053805d08461aac3cf81b3000a35d426d8cd88f3f25dc2d284230d5606cc3cf49778b3a056c88b814912ee04d23e4c3d70b4a029c02e83730fae1f24086839b06f6134418b8003086a0c940598373004600dc0b680168f93108c35581b30f9239e4571c0071ae91f2626d87c8836706041d3837903660dea3e4ccd9000e34c23cec45b164d13b61eb859d014e0174276817502ee1b2c0bc81810312)) (q (ReplayFast.packedGroup 6 0x26244f3812b1479046e204803b0d561c9439187210e2a16042bc8b01096e19742828af9136e14ec5228a890166177c2f084030a2a0a8448b80c5023625b2150c11d054200b4811411b82360b3c44949eda122043a449c10f077a15c2417cc8f0742315232ec7210e4a102441785970b4a0d244d7865d0d56162c2c0830b06020be42ea8a5515120a2c5e584db030e0f044f68893158129563908725081220bc2cb86ab0baa16941a4865d0b0215e44db8af90a16177c2f0913d069226bc449c4db0e421c8c3928b010076162c18582f9214201cc0d08893028600ac52a86671689197639087250d560d24391871f0b16161c2c085791f6619fc32e8a89136e2be44d685df20662b8418d878b136b30e47ee823c8cbb1c8c38f868106160c0417c828b050e077c09c84db030d102620489b50b4e18642ec86d30bae2a3c35786ad15761aac18082f90cba1aac391858b0b0215e45338bab077622542824a8f8d56162c2c0857906020be40f783bb15763e9c44a82870a0a2a3a55dc91b196d26d620485a70d560d2439187210b1616042bc89b50c32176c56283bb20662aec2828afd09ca27c464d4abb8872162c2c087210e462b141dd88950c7a27c465b4a2d981600145bd49f18e4a1c7c1bc837b078e26dc4e78612936b18642f2839b07420cb4628891b945a1376392871f02e626d41be44098b4e1aac1a485a50e461c842c5858106020be4204878b187a0eec189834509ba2b1418d8ae5135a2bf44db8a8d0c7a323c32ecfa7050d137635587230e42176436985d713ae323c0f786ad157626b483b865c88132c442d384090d560d24391871f0e2a162c2c0857917c6176436b86d90da6175c5e88c8f13e207bc44a9033078232142828439004a011457f891b09d2137407584291fe612ac3d14be38b4e1aac1a487230e4216042bc9033087218f464788950a0a2bf44db832d073617940bc81391f4e07a40ed8c1c97a31ab43698c8f112a3214885903297970d2489e4bc384de05da4f7c7210e3e27bc36249b386921c8c39089af0b56169c4d94b8b93f631142238b8a97731c943918a9f130a2ece2d48a9c975f050c34049ad8b0215e4217850493574224651497d8d12323a393c97d0e4e26dc4d6497d8e4a1c8c39089ab136e1ab45448a8d0b5225f24d5c72114862eac2d489ab0d5e25ea5d5c7230e422bf43578a80951f1c8c38f8aff136e2a3a531c9b70e421c7c53186ad14c12e4e0038b6c96c3329c1a78c7295cf0c2c17c81a094e30c0417c8a7115ce0a125a8c6890cd92d3618a800296871c9438f83e90c192cde5bd800718ed2cd60a38c0e963f161c2c0842f08dd2c6e221842695eb05dc419837c85db0c4c2c5830b05d92bae3e587a295af10e41904acd8cea30724f9d16d0b691e363c687250e461c7c4f94aab8bd228a2516c9b702e919be344866e944f32642218ca893f7110c2268b92923b24744fd49ff89460d1a48ec7250e3e247450149df89460d124eec3670b89270665086ef194524762f489fe90b732bc3778caa8faf09bc7df47cda02e300a3d8d09b01551e7e1ec83d116c91e760cb819316b51db6392871f0ed91e6e268825d0d911e3641987250e461c7c51385e914591e2e6448c5f069e30f23c3cc8118b60d3c657476f8bd228223b6c76d123a27023b6c8330e4a1c7c4ee85eb13bd1a3e004878a8ceb09bc0ee463f8c161c4a176d03f00e5048609087a70f4a1cac857806b05da419a2f8c073039a006207dc0fb01fe0ac4048447f8a5e0aac07f447d8a4a142a21ec2b5030d0fce0e2862e84f70b7c08b42178c32178a106c21700ba0f341069105032606cc1e88da2847b2d7c5b0858e841b085c0c7805d22760f34106421784f62ecc02e827b03660f642d1817302ee05e412e8135029a08f40a0820903ce085c0739102847b09ec02e81b307b2063c11e91031b0d0e76280843484f709ec02e819703260d5402e818f04f643741ce43d58dda17c21cec197032608f41bc835587a2360213dc373031e01742f387d7032e064c2d1823d06f243a42f6883302f204d409c814d04a209ea1a0c6890b6109ee3318b571b0e0d042d886891b1508f61cd879d1b162d0c6c3418f831e08f4132c15b222e062413d423d831e167402e8265047a3fd41e383d106aa064c3b64355a0323af2132c05d079a063c2ce839d047a0e847fa909306f60f4426884e704ca05cc0bb817904ba43ec2ec9063027207a460a83551bda236473d435582e606040bb825d223a34045828dfc84cb08f402e8ff507a20f340c990311b0108f60c7859d0eda01741e6839d041b064c6bf418f873a01740c7823d04ca0e847fa83d1041a440c1aa420d9fea0f441e6820d1b690d5631f8f5484cb08f402e839d031e3cd46218c3f0c3242f42fa9103078e0f441ea83550d1e3c8211ec05d073a063c1e68265074208f48818dcc84cb0f346d3423d83263612106d167031242020c7c39d07e608f402e83cd041a063c132843d06f20f448c1443d874211f48b48189087911f61d090ef07a20dd459b8c33186e2c6a21ec37d09ce405c7294265841a063c02e83cd04ca45a41e3834708f61f6421e91031ae510f61d08e6917562ebc85242658312051c0a5814d0412459c1bc85db07420df42f884e70e2e39a45d5916a831f0174877817302ea3fbc874825d0742) (ReplayFast.packedGroup 6 0x26045194351827a169439287210b16161c2c0835107fe22541dd83710baa26ee2ed85dd1551175639287211522176454a43ff8e461c8432c843907fe42d411a908918ce00245fc43ff827a1a441a887230e4219647d383fe89bb120c21443ff8872169439287210b16161c2bc89bb07de13742ea861907fe2b5454c85dd06e20c9455945d59936269421443ff8b0e16041e88c1b07fe41fc23844dd8b0215e418082f90a0a0a1c2ea8a6907a213724ddc7250e3e16042bc830105f226ec1e386131f4606242e78505050e05dc4de89b713e228262ed8a42937b328c5248428937717542e789ee8bab15e42c384a50e4a1c8418082f9050e0de42ed85dd06fa2bc454489b7149113762bc8587094a26944dd8cbc86a31a441a88317112a165c0b9818909ba26f48a18c5089bb1c9438f85cf1236184c2048b2486a31c8c390865908721a4409e87250e3e175448d817302ea13740c4825d09a2184c36483c719020de419e840906a229222eac7230e42196421c8691027a26f464d817504ba1754628892987420c722eac7230e42196421c871f0622165c2ea8929085526f60b989ab831242ec3ce4981825626024bec1e903b208ac60e479b8312064c4de478d8cca0cf2348caa518bd04f6392871f0b1615e4062813d0d22173c1f8860c8d23031418582f90192162c2bc83ef0d22069c3c64691818a083653e8c72827b1a44062c349018a26ac1a4813d0e4a1c7c2e7860f068a11ec7d183c7031208343cd897d190904f609e8a0906920d0c1e38ff522a2314209ec0c906921864824813d206a16c40c4814d028e064c5638c0e94130d240648c8b2092186481a85b10312064c0a689bd828e2fd2106caaf01920d244de813d00ba322a09ec61920920d1481a85b108f606240a68673028e04f45fa8ff5041926f65578fb3137a186465c49bd86263ecc06483490b62165c0a685cf1972412481a818903262cd24dac73116e526b60c4879b8e421c7c0bb879b06f925f6390871f02ee1e6c216492989a21b22064c929019203141a489ab0b1615e44be8342935732541a183c706f226261cd8777081125f61fa87250e3e0c2c17c85cf1fbd24a61a480c9068a245e36c81d782b2046e04c814881931a4438f8721019213440eb86c50b9e1c8c34086c904ba16941a4858b0b02245c4c6811b046a24a45d483c1065924a67cb8176922f1c8c38f8fab03ad224e0cb8a108d23031425bca9b19010d4644a89aa83af169c01d80c5069216940eb8787198a40cc34486650872330444a8429194508f60ee8c2c83af1c8406484d10e3e1b2412e85a700761c8c36285cf11261a24333823d18ee196c0f48fa703ae306a11ec5cf11260d441a785a70d22162c2bc80c9096e0d242c38581122e001c196823c922f00ec29d8715073624345888c8b0bbe3ff42f186f70a2e0a8c3bf490d800e0de41e88b729127162c2bc83ef0b4e00ec064853b096e031439287210e2a2c5c6488c7d19723f141a88ad50a2e17d43d582cd0fc21bea36cc1590031046e390871f0b0215e4180811a8cbb0c2c17c81a30e4a31546058cb70742064c504411b8a0e401c36440c98b4e0d242c585870b0215e408d85df07360cb406483a106fa0f1c1a189b4819316941a4839b065a1c943908af90f1630f418d8ae1068a11ec21780c91909046e06283490b4a162c2bc811b0736177419684090cba1b641a185970b9e0fd2417c3a102e60df426e883318a11b663c583a118720df426e83d118a11976390871f0b2a28e2204cc950742316a08dc37b018a32542d383490b16160408d83bb206610e42048c8f112a10ac642440988721c8c38f86330d1218dc64886810cfe11ec20484271909102639287210e3e0c1c180842f08ba1b2451e81df040d046e2d383490b4a1c94391872115720cb43c58c3d068a11ec0648c851f6610bc32c897d192103263918721084e2c6c21c882e818b0d2439187210d56102401d811b0d5a1b4c06280c90cba1b641bd882f8cb2323a36cc7250b1616041dd8ab900761c8c38f8439135a19fc55b86650646316232ed0330db2197421c8319112a20bc23d842706f63212417c03b0e4a1c8c38f8ae90cca19fc21589bc8db31aac2c085790a0a225432ec37b191d032639287230b1616042bc8af7157e142c1e08ba90775031608d86d3081200ec35786ab06921c94391839b018a2a1c196830105f20a1c7d3882e818b046c204803b0d5a1aac2c0857906020be406280b30a160a2c52140c5869210241cd811b065a00ec0628545019200ec4cb8c3c819316941a4839b065a0a841d083ab0f162bbc59840c586920e6c08d832d0542197425b84030dae1c543d180c51fe6032232ecb0f07422c42150c929177903263558349081200ec08d86ad0dae1b6406486d30b4a1c8c39082a107421e2c6478659135a0d12150c03b0e4a1c8c390871f187a31541d3865901d626b433f890d0cca2832064c39b0e4a243c19680eb07560e9c61e40c582361b5c25b871508061df484887ab0b5a1774369840900761ab41a482a10236102401d86ad0e4a197406280c912ca0b3c087465d8736046c369840900761ab435786ab06921c94391872114860cb4506866514f226b432c8a7506363152150c7c50fc200ec35585810af2198c34b82e704821bfc2f382a10a0a0c5c81542a18e4a))) (q (q (ReplayFast.packedGroup 6 0x164439287230e421c7c2c585870b020ea42d185a10b3a31241b8846f194e289c550860f02fa2b94570834b15ce0d5c0ac813b0f7226844e1856a879f1c8c38f909487531644392871f0b4a0ea41e7860d0c1e0f1c57385a5032a01f42c585870b02168c2d0846f06e2110428dc1591365110602087230e421c7c5568aa10f1a16a47e38baf13150f3e0ca80ed00fa1c842c585870b02168c2d08c5108de0dc465b8b6108862a821d4c5a50b221c94390871f0b16161c1e7860f1452168c1d485df06e23e5c4dd43cf95ce0ea62d2858b0b0e168c1b88159135d065603e859101da326c5a18b9318cd03b603e80ed07521de41d4807d032a18642ce8c98832b03b41d4807d0b42327c355819502f2164439287210b0e16042bc830b060e0c0417c85df073606041e7801f0b460e5c026846f188a142407789fb15c10ea62d080ed032a1d5c22086190bbe1ea438f87230cfe11ec53d803b0de61bc403e87210e461c9458085870b02168c2378ae102fa05fc1d48c55182e18e45c581f714810ea628d84b30e2a110c1d4831b162a1dfc12285b28f531d5c07684410c3200ec377807d0e4a1c842c385810b42168c2378fc715c11d5e07684410c3200ec37786d30eae168465f47578c3200ec35687568883167422045e180821c943908aab1429110607687230e3e110431983410dde32ac33f847b14f6263461344418b4232a20cac0ed032a11040ca848103de164c2c585810b3641bc1e2419580fa03b40ca859d193218642f087798da6168464f474d81de024a0cac1950e9a03b43ab86ad0bc91d5e38f87231fae19fa3a6c0ed0e3e1c8c0ca867f08f616441cd8a2f0d561c84185830105f20e5c010801f0516061c43989b71159065607686ab00fa1644390830b06020be40ca839b09021bbc4e0874d072e008400f828b17b2061c27488728e9b1aac0ca84810dde16042bc85090e9a32fc369859d195618642f0474d8b26167c62c83ab207e2d12240c03b0bae01020cac1950dde1674220c5a1068300ec020861914dd065610b8cab0bca16643698cbe81db01f42c887210e3e03b43628341032a33121a0c71f0e4619fc23d80ed00fa1c7c39085910d8a328c2d185a118b62e8c66040ed91a603b20cacca30e4a1c8c2c385810b4616842ce8c5b08de330465784430c321a2456f40ed923a1ea4268807d0b221c8438f85810af2142436380ed04ba01f40bb819716d903b612e84410b4209742f3859d01da2f243bc8bd50e9a0d042d7814d06921c843918725160210b47e9847b147e077c4ba40ed885a05dc2158175018202fc2408197032a147c0bf818102221d5c7f980ed088a111c2d18c5488832f642d08cbf0882166c7ec8c58888332ac30c803b018202fc2158175059e1524223844102fe060437d902901d9247603e85910e421c7c2c0857906020be44698fc90a11234e2c9906c8f53134403e87230e3e19fc23d8657085a328a32bc591131a29c2290c59114950d465c18b7f0dde00ec02086190da62dbc2cc8b7a841b1ab44a9407d8b22293c2c9830b06020be403e8fa30f5241441458351070e069c106897912390d461a8807d8b22293c21185930e4a1c842c585810af20c0417c899b0932195c14380030042007c1c1838d070e40b408b904101fe42a403e85a30b3a0e1c18082f9050e1c9439089ad151229fc7c889ab0d5a1e1a03ec9c51392234c4e389230a4214ec35680b7059e01f24d6c38706020be414387211153176c45449ab870e0c0417c82870e4a1c8452f8a610bae296a4cdc593130610da32bc5a30932195a4c1c38d000526060108b4c8caf164452785930b16160418082f90cae08ac0f3828b09fe40fc01083c5072d195e392858b15ce40b21a8c591149e164c2c5857906160c0417c87a920a2045c14581e503ce0d4404c85a30cae000c00f8073002616ec00a4657825e161c2c5837100310d462c385810866027c32b80870b4611e2194c5e70b1616042bc837307de0d4419483d1201a168c5538a328653179c1b983510b1615e41f786190b4a1c94391872115aa2b4c31a8637159628ec194812f13052436392858b0af20c2c17c83f5034e18644d58a1091ff0c2c180818711fe268c0c08197167d224e1858301030e0f64440886900b226e2348c6dd0efd039e392871f0d220d4407383ff0c1a173c54d87250e3e184c18582f9034242cc48d43ff8b1615e41f840e787fe0d44348858b0af2224c1f887250e3e18342e780e71901224e1a886910e4a1c7c449860d0b9e27c46404893964a1a42347c7250e3e0e9c0738b490b9e26b430740e781ce246a1a8c58b0af20fbc1a883ff0d221c9418582f9121a1a3c52c8c7316ca069c1ec88928d1f26044de87230e4228e42eb8ad90b521a3c4cd4a398e4a1c8c38f8ad30d1232e433f847b15e528ce392872114b231cc5608ab30da620cc8819054921b2434639837907b22d924dec3d316e50d461a88b3693030f444d5903487ff1a441a8813d0b4a1c8c2c585870b020eec1b8898108f60ffc62a83a103de2a4c3329053197d0ffe2c585810776161c2d2837107fe26ec390871f105e13440ba825d136e1b242044981827a162c2c083bb0b0e16941b883510d222cdc1ff83a1187226044ddc7250e4226ea4c0c82f06ea0cf21ffc7250e461c845488a951526175431b85a91396) (ReplayFast.packedGroup 6 0x15e4211850502ee09741378727183a050c0f34351a10a0a820bec7250e4200ec51486ad144103b6251823680fb2a0c05a8912801f01f4076800f0e3e1644392872102fa1b1c64a860f031205dc0b9827303022ef45d28b3085431e245b4417d8e3e164412e8725001e273c30740ed8b4603b403e85910e3e1c94007860d078e27bc204817d06a21c84240899705422be42ed891a85430e840be807d09d6139415084db18890d4603e85930b0215e481f850a86531c94390874282fb03b4068859b0e3e1644392800f0c1a0f1c1d3868f167903b638f85910e4a429c00740d186160c1c18082f9074e12b2007c58b00fa15e41fa85930966000c007859101a1003e007817d01da01f409781590b42146c18582f9034604b41e5852106a21e7419483d913ea28b2290c17d0b460d2403e8c8b18a221d418f451b8b0e162c0be80ed0b76168c56383708967003c03e85930046000a007c0ed0b0e05f42dd858b0b4600440078371025e04b42d083cb00fa16042bc8301009e411c1fa80fd012241442374329943a3252151c22b013905f603e817d191603b40a6858b0af2168c2ce8c890c3216cc220878a848b162c2bc830b05f20fd40d3876c82fb16740be41b58bd20de20bec5a101da01f42c585810b464034097817d194e32a462483a1048a07bc28d81b5054505f6076812f0b1601f42c0900d025a168c259832918a20e8428d85210b4e05f2290c7230e422b142ec89d6865312cc2c5807d0af20ca228dc7250e461c845608abf0c6e28d2259c58b00fa160480685a301da32dc30c81590cb90ca6194844187ea0d0a1e5c07d0b16160419383ba85470a8c42d43a9a04a1e921bbc4430641065689c837c81db01f42ce85a10b4603b40ca8c890c320ddc1bfcc89191e30f439287230e42162c2c38581160226bc344837119223ecc642846f08862b821bbc07d0b4630f42c58581201a1684647859d191218641bb85910e421c7c2ee86d3192a1b1c12e879b02e10dde392872306fe2afc4c786350b5a0c720cac58b00fa1604806859d0b42168c07685910e4a1c8c390871f032a32a462483a103de09140da8cab0dde32bc36282a315822afc1d48665163e2ada151c71f0e42164436284d10bd20dda122c07d0b3a425c1bc41b58e3e1c8c33f847b0b46167462485a11f6632645138428832b16842d1807d0e4a1c8c39085810af218640ca83a118aa0ca41228b010d1228347d981b5188a316c28284e515f109161d085a30b42315403e85910e421c7c2ee86d308121b14268882e836b1c7c39085910d8a1344391867f1f6611ec2168c44832b186401d858b00fa1604806859d0b42168c39287230e3e1c542c3837f157e263c12285ad15220dc40ca8b1508822ad4259851d036a32fc34b867f0f8a3e44559854507961eaa0dac2450dde1bdc10b82a3036a13b2220cc5508720c720cac7250e462afc2c385810d120ea431a846f1f660c7462c40ed80fa164439187210e3e162c2c08c8b01da329c0ca8cb90cfe168c2d0900d18a232dc1d0837f0da632f436286c7163e09741d485d902e90ea63928723157e18d455a437f8e4a1c8c3908ac1132616a4562434b803a03bc02641958b4603b4653807d19161c9439187210b16160462883bb0742168465b8689158a264455f85d90b56275c18e81310c7628da0bec5d5139503b62cd8c510e4a1c8c2e6834900fa2bb4645407d82fa0654076807d0b221c8438f85870b020c0417c85a30b421674096846f06960dfc36286c70a42195c2688285075231447ec8cb687531c9438f85870af20be45a1860f094a2b9c08b89ea869705f4180830b0b0201f40c385790d560d2c5d2850886ff162c2c38cbd18b633046578b4308860dc43c38bb8869716040be85a30b0e01f42d0846f025a16740ca80ed0b221c9438f858b06960dfc5a1860f06e230e463b8c6f15ce110c369851b17710dfe39287230e42314465b8ca708861b4c5708ae50b5226821a5c58102fa168c2c3807d0b4211bc096859d032a03b42c887250e3e162c19983710696183c6288cb7194e2d842218bb88697161c2c5817d06020c2c2d1859d06660dc40ca8187003e16441cb839b025a168403e857915ce0f3c252834b0da632fc6548483130d0d2e0be81790bc905f62d1859102fa2d0c0768195069616846288ba3196d0d2e076859102fa2d0c0ca807d0e461c7c2c3858106160be423d867f19722dcc0d385a30b421674628846f196e329c221868921761cc450c417d81da1644392871f02fa31cc307818902e6164c0c0906f165905f60ca80ed0b221c94391871f0696183c0be867f131a29c423d8c2b14f632f20bec0ed0b221c9438f834b0c1e01f40be81950b0e15e425289a506fe27842eb89d30752166c2cc8c511f9a32da1d4c72313c61c944f08ca714a2169c4e6437f8e4a162c2c385d90b4616741b88c5116c22a8a1a5c17d032a01f4392858b0b0e160457383cf209a0d2c24185d90b4616842ce837108de3f1c4d4909915390d2e0be904d0bb21c942bc858700fa164457383cf094a177455b803b0e421c7c1a5860d06fe1b1457480070d5a2e0a1a5c0ed0b2641bc440417d81da01f42c887250e3e05f41d4834b0c1d0ea6390830105f20ea44c68a7118560a1c65e826f13910ea639085870af212944d289e4869741340bec0ed00fa)) (q (ReplayFast.packedGroup 6 0x312020c03b00c226dc2f380c506160be40448041034603241c08a0b02f205c2020c08900c213442f387230e3e04f484a8040827b00ec18582f9034e05f2020c0410c32421442d4089807601043778061136e1c94390830105f206240c985eb15120a1c80b898d181d0186030898d0111032656d85e08113018400780c5062a165c01d80890dde031418a87250e423e9c65f86d301922be41c780028193179c062872106160be430c85eb0bd2216c84281a3142a0e2c51140898bce031438f830b05f207bc1c0838515a220cc5128fa7034642141a040618076018436980410dde0c0417c82870e461c7c515826f070e30bc33f868108f6022430c85eb184e003c39287230b8e053401d826f041205048428be0811300ec0628315001e290c27f859718460e1458d8427027a305a030c30105f20a1c01d800f0e461c8438f80610cfe032432d81e9011230bc0a1c26f03b5022638f87230cfe179c0628315001e0c2c18382f915161bbc0f78089046e068c31180e78702165a044c0c5062a003c38f8597070a2a141379085184d018600787230e42022406486590cb610e40f4803b0286018413780e680c3161c2bc8c2f182e2a2c44a8061184d050e01d800f0e4a1c8c073826f185e2a2c3778c27090244242e2406180c21292073c03b143e076c61740c9807632fc82f8a1e81131c8c38f86810412022482f823c81131c8c38f868106020be414385e7001e1c842c085790616196432d8439079e068c7d6809b01920224284838713f9022606283150b020c0401080d3011240fc08040c99f5a179c8448f94807712dc01d82a1195d00ee064803b1f4e3304344898d198900ee06480c501ce174465e86190076003c391872118622b1c66286890cce330459d865a8193031407385d1197a186406440e7818a034618a800f0b2d03262d78349209240d40cb8b82818b050c0ca80d101ce162c2c080c507760f041cd8aef048a0de2062c0e7032a0344062800f131103160ca80d1018a03241bf82ec818b0654062837f01a206541a482ed863e316a122cbdd078e41cc8288ca281930654068800f0e4a1c8c1a480c90b8a32ba0cac0e7001e2abc0738313000616d4390871f0b1616042bc830b06020be41fa81a720a209147d08507032a1b2414287cd03de17ac2f48a050bae1782122c30b05f2069c073814306022bbc1768187048a0e9c7d28875032e2c720cac0e70b1615e41fa905106160be40d385b50e421c7c2c083011f42141c01186c9050a065401c87cd00460be42bc81170616069c2c583f503de12b43a084b2832b1604073858b0af20fd48288507068e128c2da8143032a110427385208b6b177c073858b028615e41fa85b5068e4144251818f16fd177e073800f155d16d6073858b028615e41fa85b5068e4144251818f1971176e223842a8bab152416790448b770b3c37e45b587b22222062c0d101ce003c39287230b8a2a4c0628cae8b6711ec830456b9206256405a8a64848b0c2c18081870b1615e417c83f5034e15ac58e8b73030209122b5c58b0b020f040a1889311fd14860a1818f1941146e45889250172248a259c90d16b642145b744ad82861c9441983d90bd212b45a9892f11ca0dd405a8af4895b1c94419876e88830c2c17c81a70b1615e41fa814316a62f3c1ec819713461db2204c0eb012a1cac3a743cb829a16d2194c5b5168219ca150c00f0e4a1c8c4ee41ef890207ba0cac7250e4206544ea89e90bae279a0cac1790e4a1c847cd832881a31c8c392800f01a217141b380e6827b003c86840d185420654007813d0d56039c068840907960d8453144098b1616041e0837f81ce003c3bb40d1832a050c39287210b161604185830107760dfc068818703de1ab44ec8ac106f217a44f8888086ff162c2c083bb054206544db800f027a1aac390817506fe05342d988a90797039c189830105f241721bfc2a1032a134435580e706260c0417c905d0e4d06560a186ab01ce16042bc837f032a14121bfc14306f60dfc1e5814287ff0df41e38fd7068d0f2e1a8882f04ba28221bfc3cb01ce003c876435182ea177435c42a181ce003c15083c7068e11ec1a8837f07fe0e6c19884390812109c64c4409a0a2039a1ffc35107970dec0a1437f86a2050c7da8c4886a3050c27284eb136e32645e486e109b62cf2150c14306f20df450983a709ca2cf426d8c9881cf039c09d81430e4a1c7c2c5857906160be41f881a10c260dfc09d830b05f20684392872105420d421bfc1430f3e269c5b940e787fe003c073837f17f610241e5800f01ce050c7fa8c488813003c0738c6f02860f4c5b743cb8622003c0738c6f02860c2c18082f9167242ec0c3903f16de069c5e483d313f23e8c2e78cae86ff42140a1800f0e4a1c8c2e2834906de2bb45f44351942a0de42eb8a1085431e744da4143801e0a840a180e70795050e2c5857902860d4461e836108810d461a8837f191d0d461a88c89001e04f4391872110620c821bfc3190286322c1a88c890c32003c09e86330642444c2d78635029a0dfa0a1c2a102860f2e8428c8882871c9438f81430c1e173c64a800f027a0a840a58209028e05342da83cb19221ca456643cb801e082415087230e421a24647897d0cb5050e189800f06a232242cb8aaf0c12050c8288c84828732540c482a10b02) (q (ReplayFast.packedGroup 6 0x150e094812505d602dc165884511ba103430088f885d704a40918859081a10044a685ff1289098e0918125024e226c05b889e84370b9c17584e309b2046425d87ab0f8a086a033c6ab0af60bdc01d870f0cc6160c17f86e90252048c08c858d0612049c033903b0dfe098c4a5887b1506229c5408a7f0e320a9412384bb037a150c40f8749157a0414135c09501be419a131c12902460464131826b024202d44b3896910ba16fc4b246ff82520464092812711ee244c488884f113a243c131826b0b7f1c6412384bb037a2af42a1c7c704371b4c34b40678d5615ec17b803b0e1e198c388858305fe1ba409181250b4a019c138826304d616fc10d8911016a259a10dc1210cc604a408c81250e36091c25d86990f761f0c3e3876b20f62af437f80890ef602d42a38543109e241c485821b0362182c33e88da8ef7179c094812310ba1e240d889650c0224b237fc5e70252048c36b80b510ba1e2420089650bfe256a36bc5e70252049442787890802243c2ff89068b7f160c17f86ab0dd2048c09284a90dae244a254c0b50a4625a2090c123024a049c45080b51139022638d824709760ea434c40678bce04a40918119024a049c4a5887b150623dc4538a810e32148c12384bb0d321f0c3e2907b0f1229fc2ff8a6d0a8e10043d5403b8b060bfc35586e90252048c08c81250b1a0c2409386c30e2e022448e894b10f62a0c47b88a70a92148c3bd84a9036e06f40dc81b110e629fc4bd803b233e40ec2df85c10c062a0452e8a6d0976102c02b87a702421cac06f80668953049447b858305fe1aac3748a830a460a94091894b0a920b3c09388a7025221ec38b81190b1a0c242548abd0fc61f1c37f866312b229fc81d85a512ea2a042de8a5d081612e43bf49758b060bfc35586e91506049c45384bb0da61a6a4acc119157a1ee409388a7025221ec2c48305081a1e243bf85a509761a9c54044a98246252c2a482cf024e229c094887b0e2e16241828119048608ec123823f12f6291c5408a31124a29fc20689590d4e119c331867b14e61bfc53b84a91f3925662d285c306ae29743db84b90f5524962c683090b7e40ea3bdc58305fe1aac3748123024a1b0c044891d0b1a0c242f3862f14fe17ac01d830905ee069a3acc06b0e561dea088c23b0eb20442491c4a3046a028a044c123024a1acc3578088923b048c09286ad008301044a8491b97760e9c590490d89064182481c27703c923fe0cb85f48bc31c3c8908712808b01142f0446784aa193c354446188c2119c0b848e5868a10441a348d3872e103c1cc48ad8b46117419848ab8872024a454c4ff086d09260f2824903cd22561d983929127174c8ad435d86ba40ca1c7c40f051a10dc1c7843491131114215488188aa122c21848758ba20e62203c311080d216e0948125009103b6182812305ee049c04e80ed013d20ce380860c906311ec04f482f8246049c11a809c8f9b16342c190cf07891efe094812700251ed6091812711551ea636985e48f3f043c848874a8f3b419c85790aa8f370a9436f46bf8d7e1c42339c4150ce50946128824902911cee0098019083e1cea3c6c30305f609240c381328f17006400984bf083e05c23c4c1bd081a0d5a396c247097602ac396806a8f0f0c5c18983150aaa0fc42c284a48f030c44189858d0b120dc23bcc055059604423b7c2470d2d1db63b681e705aa045c3abc4950ead1db616d809b022e1d5e2a984368e8713a42154741898a12f41a247318306061409e472985ba155c33e87128e4f18c48c3903a8e4b08c40a5472382b22ce485d90cb026e067c38f800e8e43168c09b471f8de21c56009830d0db11bde37386eb0ae614a438986ce8d1f1a3c37b83d907b63be237bcf0b07a63bfa379c5290dd11bc612681488d1f366c6c983d11b2919ce0e180728ccb15cc1e2465d8996131c20346578c1a18fe30a81c5207518ae2d18b27072e0cb4262854f0a4a10440b841ef8a9a07ba311c3a3063d184e36986428c132bac36f45fd89ca10aa2f0c5310201177e29781008b6b05a409a45af82d204da2c7c1590b0d162e2958170854308041504587826a0abc09b4581894602821e1c2a702710efe1e1857f077d15e6340868509821aa22b7c55b0e2114862ad863e89f30d3c19044ed89fa10da0f7c4bf03dd12de0e382a9027912ce2268320895b0cfc33f415b82b6172a240c33f07e11106094812708810a8e0918127054511060ac8012884f04940939002880b11bc46c8470879f1074315438f897a0e2e2aa8170871313f41cb438783f207821c2c67b22ad0e0626086a686ff159c2b6856f0d5e0b142764341893610ca187c2590f01090612086370d2d0c2e2ab82dd0cfa1c3a183c5fd0c5d0c0681d862f05f31ba42e782ed922a1baa150c0f501150a6e26786a8851f0acc2cb85cf0dd10a36293852b0869003e007829a848b003c888423d801e13e20f7c00f080902a600780a8832b003c3da417d801e410a0b8c00f0b1d04f6007830e81a30a34178828e818b0084142400f818a003c2e980d081931344515408980fa25a2020c0b711f900ee5008a030d5a27f2007c0410076031400783150b2e03142e88089110205d2044c0c500c30c5483740418076031400783150b2e174483687be8077031418a800f0b2e00ec03080410d5a03140f78389169a) (ReplayFast.packedGroup 6 0x21ec0dc81bd12f6249453f4067807604a40918119024a048403380b5052e1ff442e80950ac215b42b384b5095e12e425d896112c625544b381b703761b0c14a82bf157a06e40de89210ad6259215fc5890246090c11f8921126e193c18742958b120c1409187e30faa1bec33186a50c66191c37c41bb8b1215ec18282f70cee1a9c2f086a4836f048c3fe8125057e0b1449e85c10d8502560918067016a04a442e87fd052e048401d8119024a025449081b9048606ec36182e712ca1c7420681b7057e24f42e089670b520a5403687370eba26c214ac2430372037c83387450ebe26c20dbc24303720bbc0db869505290b9e094812310ba04642c683090c5e17fc2a2895b125a10043b182c116121d620ddc121048604a409180b510ba06e414b81190b1a0c2438b82c5036e2af417780df0fc61a540368563081a1bf44b285e70c5d02560918067016a04a442e87fd024200ec08c812505fe160c04a830705ce08ec123823f127a259c49b892512ca10342e086c30376198c33d89630a821bec3f087ab0952180632486ea8377048c09280b50ffa1704361812910ba103414b8589060a04640dd86a722ae12a44b486c90b4a18cc66186df0fa21f4c83d87ab0dea1e222e0c5890af60c1417b86790d4e17848ab430784ce0c1a2a2c58d06121804317430780ce02d404a81290246217401d8119024a0bfc2c68583061217040d881bd125a2594183862f0ad6179c301860112aa256c36186cf0816151437486fd09523e722e0c067016a0254094812310ba0a5c090803b0b12046455e90ab05de1f5485786950a42255436d89370b82259c18786330c9212a437cc6df12d1170603380b502461b6c49b81210252217408c8095052e42ac85782ef0d2a14844aa856b12ca2af43ea82ff0b06170437586550dae258236dc11900ce02d404a8297215642bc89881208daf01e483345c180ce0a5c05a803b0246049425489690dbe18dc2ec89370256146a2b5c58d0612170481d452188160f7e833829581be01b204ac1230e3a1c6c4b2892512cd019e09081290246046409282ff0b06049c462884f0586019c48986eb012a192432388e9011e2424149823f00f612d458581b711a2249448781bd0f3906de0dc879c812b160c17f812500ce244c37486eb0246231416187f3024216341848911048e12ec0db903b121e0a5435e8095052623a43298596812b0494094884f081a06f425d82470e3618cc08c8abd0eea0bbc3e390910d2a1dbc04a81250252213c09188c5020e01aa04ac2f70cc60494094884f024623143bc88e302e614840c0890700ae025214ac1250252213c184858d00ce244c0908911048e12ec0db903b121e06f438d858305fe1bac3198123118a0b0c01d81190d8615241308abd0fc61f1c37e86190d3506de09289110e36160c17f86e90dd618cc09188c5058604a442787f30232163418485a52242166434d862f0f8e243c0de8abd052a0a4c46a88e90256171a0cdc6bd1229019e0918125118a0b0c094884f02421634368829900ce244412384bb0df21b242b585a5033606dc0d881bd11aa238c4878601233d066e36886c90976091c38c81250252213c09188c50af6046417b8abd0eea1f1c3c987b90eca1a6433187130bce1b5c7f8890f0bfe180448388e30a8e015c1ef8009033515ae368824709761be43648719024a04a4427857b0232163418482f72076243c0de840d157a0bbc3e38695213615ac34c8ff10cc6179c389456b8da21b2409283090b1a40ec48785a712021f543e38129109e103425d82470e32048c462803b0232175c2b586db0dbe15c431a8637020e02547e090668db712ec2c4857b024a16342c182f70db614743b789090cc60c9438983bb078a0dc400f83e910e91be638c81250252213c09188c5007615ec08c858d06120bdc37c870f0d86152437f85a52076243c0de861912311bfe0918125118a152438c8129109e046437f890f037a103455e877f0f8e1b6c34d46ff8246049446285490e3204a442781190b1a0c2431785e70dfa1f743f087e3204a2af434d81b10db6238c3d586030802241a37cc719024a04a4427803b024604642c686630dfe169434c87bb0f8e406c55e81b7036206f446a88e3121e467c30085e70df21b0a37fc66300761c640928129109e04642c68309207632b448781bd0b52176455e88d111aa1f1c120812b11d11b560f3867d086d019e14c87190da2048c09288c5058604a442781210076162418281190b1a0c2403386c90d86138c81d86a70d5232b448786630c6618640de86f90fb61f8c3e58abd0dbe08fc28e88e90c9e2422271c129024e13642e1801289b304a4093801485d724942de801a80cf1b442bd82f700ce1c4c387821b8b9e1b32033c123024e086a01dc57b02460bdc09386ab00761c3c033821b8cf219dc05140678076160c17f86ab0dd2048c0928067043602ec05c86b11195086e355857b05ee1c3c3318711025204942df821b09b20bac05b8845081a100447c85ff11e1136613184bb048e160c17f86ab0dd2010438c84e309b204a408c81250b1a0c2404487ab0b4a1f1481d86970daa1dfc2a180b7108a06f447c45438252048c42c81bd1299086e2c182ff0d561ba402082630af60bdc388870f0cc6150c10d45bf824604944a780b711f5010609181250081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c3c480410f6e0a9434a80e50c6a18dc2eb85d9128e24d44a180b70a35041e2c683090bfe18ba040c0ad024601f43fc8067024a041c0a880810a6e14ec4a481bb0d8502b6091807d0ff200ec09282ff0b1a160c184871d0e2e1c6458c894d0d8602b44a84151824601f409288b90ff2019c1318589060a12d425784b9128e25244a081bb0d8602542a1810902a21a9c35484670cf6191c49a893b00820a7c03b823f05921eba0a8c0950a86048c4a681070252216418482f70b4a170c48f824300da1cdc34a875d0f6e05441ab813b0bce17ac0d1892a8213048c0948859024a22e42c68583004a00a439a8942812b16341848094820f048c09488590b1a0c24206840b129a250404ac5bd207502060338123024a01f445c85190252216413181190b1a0c243d587a30ae21f4c3b08ff3103e1d24040894d207624942de891f128206e412185208103019c091812500fa22e428c812910b2098c01d8589060a0bfc2c685830c2e06f404086330dd61aa402085a50bae17644a1851b012a251c05b8935047e086429080250e6a250205bc1230252216405b80e1804a01b205bc58d0b060f142ce812b064a172204ac1230c7624d4095891f0486054a040c123024a22e417f85830f36254437586470c92251c49a823f0dad01f603382630252048c08c812505fe160c09380b70a7a211404086c30e2e025447c840d00fa1ba437586cf0c66174c07085bf0c8e192447988e7011e144c25a807b0f462e4481084e7089d03862c182ff00fa1ba404086cf0ba6164437586330252049403380b7108a025447c840d02461b0c38b853d04c6163412384bb021206dc2d388ed01c2049403380b7012a23e429e812301021b0c38b8129108a103413184bb007604643d587e11332041a0dbc119190e1a6c26b83a882131a1c0948125108a23e420681190b1a160c2d285c50d361f143d580e18a2a144c4778faf11e501f60708129024a019c05b8845012a23e420681bd02460204361871700fa14f4131803b0232010436485171976186465684e30b7e091c25d877f0f561b743e2869a81c304a40928067016e211404a88f9081a06f409180810d861c5c03e853d04c600ec2c4830502320bfc2c185e70dfa1f7c3f0907b06ae169408286e90082145c3d584bb0b7e038435441058b9e1b3a070c6330fb61f2c3f08119024a145c36f87ab053e12d4473864f11e50256091812501021b0c38b807d0252019c05b87f10a7a098c01d858d0612049c317903b0bce169407186fd00821f743f087e30a2e409404a82eb0b7d02560948125108a046412384bb0d361eac36e8401157a23c40d8860311b9020603e8129024a019c05b88450fe214f401d8589060a04642c68309010223e4317903b0a8a17fc2fc80e311ba23c40708041036201542008b810e321c048908b7d0d4a2ddc2df868b0d1a1a42040c12500ce02dc3f88123024e020408280950b7d04160948125016e211446e840d0e3a14f41318119097604143be90910ef1041609282ff0b06145c47e81b70dd1020603e8067016e15ec09282f701021c4c3888663020a16fc084851711fa06de35e80e08213019c13184bb048e04a409280b7108a10340de871d00fa14f408c82ff0b0602243bf87ab0b521f1446786970c661bac02088d7053e04ac4734105824a02dc3f88123024e02562e081bb014502060948125016e2114206871d0fe214f413181190c0e182c478805701c202542df81bb11ea12bc040409589760252070c1250fe20bfc2c185170a2623f447980b58e7a1baa04ac129024a211420681bd0e3a04642b8881f00d501f6094812500ce02dc42287f104c6048c17482cf020a0b2c16386c311ba23ac2a285c111f216fc206872c80cf048c09280671296038453f807d059e0b2c361854513f901f6092806711ee048c4a588130b1a0c240708a7f0c5e40ec071807d054a148c2f38127114e025454084bb048e02d4094887b0076046408486c30a921bf43f087e30f562af420081b114da180c4fe41098b1a0c24317812910f6048c4a581190a8a17fc4fe8a6d0362151c200877e820f15242dd40e58f7a1a6a071c2ff0b060be2070c12700ce229c04a8a810976091c05a812511ee04a443d8123129604640de840d020e038c07080e5213d041e09388a7025221ec091894b020a1cb2071c107081a06f43bf82ef01c6426c8334107837a042408382ef0d2a426c1354095816a019c4098127114e049447b812910f6048c4a5803b0b120c1408c82ff0b060a5404a8243047608fc4bd8a47146224942e08a7f0d8610342a481b70dd61a94187807d0cc6297429184b90ba906de09388a7024a23dc091894b023218cc327864914e601f428f84b50c1102d603388130246252c01d812505fe16342c183090e3a1c5c38c8b1914fe1b0c03e80ad8d7a0bb481d409580ce0a7414a8095024e229c09288f70246252c01d8589060a046417790372156426c3e5875d036e25ec0568a73016a1aa42d28152836f019c14e8295012a00ec0db429d9026048c4a58125059e0b1c36185c1148d0a56092806711ee048c4a582ff0b060a741528a310c0201f20dbc127114e049447b812910f6048c4a5858902320bbc81b909b0f96048452e830f016a29cc25a86d68243426c34a84b90a4102d6319864700fa148c36f40958252) (ReplayFast.packedGroup 6 0x1bac09281230fde049c44c80810e7a22d4460808f00f62e12020c123024a231445c80d700761b44358821b17b500ee2c483050252048c08c812505fe160c093803b00ce010405d80b9113220ec03488c70e3a06f4206807d0112179c03686c3020a0b1437486fd11961f6c3ef901b0a2e0a643e5907b0efa1b7c1ab84bb0c66169435488c880db02242f3807d024a019c02080bb0252048c05c883b00d2231c206871d0fde046417f8583012a01b43c487b70f56145c28988cb11821ba437586bd0e7901b60338041017602e404a808900fa04940948123107601a4463840d0e3a00ec2c4830502320bfc2c185a500da198c38086e91196145c14c85d90f461e9428d87cb204a1b7c31986a9119216a412088af025622d2036c5a5012a04940948123107610340de871d024e22642c483050d4e232412385a71176049409481231076049c44c81190b1a160c0558745215e1cac3d2806d0a2a144c01288bd0e6a2302056cb6300122d5a044c07d024a019c02080bb0252048c05c883b00d2231c20681bd0e3a1fbc093889900760bfc2c6858301121bac4658517053202b436186c9058a32ec2eb85e90c3222f445f8cad016a12d425c84bb118222ec46483250b6e039c1dd40b58246049c09288990b1204643be877f203608ec12386fb116e23243319156815b049403380410176048c05c858305fe1bac465851700fa04a441d8069118e10340de871d0af604642c682f70e22025436687a70ba61cac2eb88bd01c20f0204ac12502461fbc0938899095e12ec46181bb1191022603e812500ce010405d8129024602e441d8069118e10340de871d0fde049c44c803b023218cc04488cb0a2e0a6436f87d30f5612d425784bb1182230c464864f037622d4361823f06fd022603e812500ce010405d8129024602e441d8069118e10340de871d0fde049c44c811905fe160c37480890c92195432988c91182165c12384bb0a261af43d586c3058a0984177408980fa04940338041017604a409180b9107601a446381bd0e3a049c44c803b02320c2417b88b5052608fc04486c3058a2af43f186fd0bd6069c4594089824a048c45a858305fe1ba4094883b081a1fbc09388990af6046417b87130d7a198c2cb873d0c8a230404788c90a2601ec0448619172d01f603380410176049409180b90fde049c44c857b05fe160c17b85370a76138426f853911861b0c45f807d0e261c4433e8121116e174c2cb86cd0dd6194432988c1116a023c0f0807b03aa2e2203ec12500ce010405c80bb02461fbc17f858300fa0a6414988cb116a1bac040c653051d01f60208067017602e409181250a761b0c29c88bf0c1622cc16086050bce049c44c87ef0a6e230c0dd88c9048e04a441d8069118e10340de803b02323fc42d388bb067e02d41858c7f02960024608406980ce010405c80bb024604942c683090c5e01a429d85390d8617fc45f406980ce010405d80b900fa01a409181250fde1634184862f2076038c46582990a2e1c642d28129024e00ec08c87ab0ae21e943e987610e921e1436f808111760d6418c80951192249400d40958c66048c0938125113216242c182470c6a419c52688c08103048c092858d061240ec2d28129107602542b588c9115e06e44d8407d8246049c0928899097212ec45d8095119101a6020812300ce02ec05c81250fde1634184862f2076038c46582990e32179c094883b024e226401d81190ac6100420588bf1176041c30180950d8622cc46482c50362091c48c404180ce00ec09481230232049417f858d0b060c24131807d0ff222e442c80ad010216fc12380690ac61034200894d128a18bc08386030602179c361892b00820b340d882a5123101a60338263010216fc25d8247015a048c092807d117214640948859007604642c6830900d21b0c29d87ab0ae21f8405b862f0bce1bf41748152816f019c13180810b7e12ec08c8123024a01f445c8519015a01a4361853b048501a60338263010216fc25d8247015a048c092807d1172146409488590232163418480b70ae201a431781b680d302b40338263010216fc25d8123024a01f445c8519023202dc2b88749103e1eac3e28247025221643fc858d061208644a2826b207615142d280e312561a6c02081b100b218d42908069128e04244a0426b824601f4056806704c602042df84bb024a22e428c8119016e090e2b88247025206dc42c4219815a019c13180810b7e12ec091812500fa22e428c8119016e15c4123812910b2041c0dbc54302a71d2440f83de816f019c04085bf0246049403e88b90a321fe4131803b05fe160c29b84e109be14e44a48945020e253405b81530c0a06dc05a86e9195a01042ec85a90a36165c096891e816b1c0405a41b782460cfc1f489410b4e321a05ac5890af60bfc2c184a50d9a02d421a41538976048c09288b90ff215ec17f858305ee1c4c38886630242174c36685970dd6194c3198651126a1dbc4a3807720c904862bd858d07de125c64140b780fa048c0338539128a041c2a185371292098c04085bf0976091c0948859024a22e43fc857b05fe16342c182f70b4a02dc38987110cc61a643e2812112820cfc2b285d302a32454072c6eb0d9902de2d2807d0a86048c4a6806704c602042df84bb048e049445c8519025221643fc803b0bce)) (q (ReplayFast.packedGroup 6 0x48c09280d7010201b41cd885b003e2eec2bd858d011302541fa407b858614f403d408180a20494094808110ee220c044884681030bfc028803b0246049406b81290b06020403cc6e917b6023c03c80b7816e1ac4356887e816f21f4359889680f302dc047803b0246049406b8bdb0b060bfc374857b05ee1c4403c870e816f16342c1831506220eea03cc0510076048c09280d70b1204a42c18127016e2f4c369885310fa20e41378ba7084e1b545c2847300f2223205bc30505fe16342c1830905ee16842cb85d117760eec272815f08b619640dd8430811f00ec091812501ae2f6c2c182ff0dd2014409487e910f6223c13786af0da62e9c4488bd30b4207e41c385c10cb50206040808f0ba6014409487e905fe160c7f580e4811f0204091812501ae00ec1bd8bba810305d4020853d00da0094028803b024a04a409382c3011e020441a408f808200ec04782c30a7a1aac05b84ef0f420ef408740b78a2e1792047c2ff0612014401d8123024a035c18281290b1a160c17b83730776022405b808f0a2e144c26988531096057c22d86ea816f04a409282ff0b06097c14c8293174e214c42081f90dd5023e04480410a7a010416180510076048c09280d7161a15ec09481190b1a0c2417b808f212202dc3178bcd10a202d40da861b0c3a044442a877d10861c4c257867d109902de091812501ae00ec04ac5e700fb01f4082408f8076043c020408980820b0c29e806d004a00ec040c51900f70a5c03bc79f01d501b6028803b0246049406b812905fe16342c183091642061c0c0806d0782246c434406d8246049406b803b00a20c2417f818716420604094886710de01b4355883d052e1464020853d0586049c41b830506e6174c27787a10ee61d4c13a80e903a601d403b807910ca21b4609820680db04a417f85830dd22f6c358887080a3048c09280d7007601040288b4e80d3166434e85c480cf13941bd404180d201b402080670d7a160c17f86eb062a3faa033c123024a035c01d806700d201b40208bbb00f6179c03ec70100ba2f5a03dc6bd179a18645e2807b17760e848678bac80f702245e64041808201ec14b806900ce048c09280d7007602045e686cd0ba62eec04780950bae01f205ac3d906f102562bd812902460bfc2c6830912d221844938519030e009420483d907ea257a047c12306120bdc2ec816f034e24c2040c21b00d101ee034807b0b9e1b34040806900f6173c0368701024604a442c87f900ce010401d812501ae162418282ff0b061bac0718bc50d4e253c2d38941012a2c84014808f128502562c48129024a163400f81a907320fa41b8408f8b1a160c012879507890206034807b0246049406b803b05fe160c5dd80810dd602540478942812b173c1d087951759023e2e7858d0b061e541dd408180d2086c03dc0410246252c28c812910b21fe4036806900ce049406b803b0b1a160c5e68619178a01ec2e986bd1776254415285d712860de41e083d9004a102203dc2ff0b060542036c123024a035c01d806700d204145e68619178a1b3c2e9830905ee01b40d381231266064c88b8ba080db2eec5e685eb0bd206ca034c03b0246049406b857b05ee2f6c03680690e2201ec35886af12d501ee106894a80d3048c09280d700762f6c03686d317a601a4040894b0ff224ac356807b12a5020609186b10d5e1ff4496896b00f7181c7f540698246049406b803b17b601b43698bd30252020435886af0ffa21744b5806900f6256a040c123024a035c01d8bdb00da1b4c5e9812912961fe442c86ad00d2254c4a2807b8c0a3faa036c123024a035c01d8bdb0b060bfc374806700822c344b489510a321acc14b897300da09a4091812910c206f408c82ef0ea203ac01380290bc901b60938123114a200411d8247127e17044b840678076048c09280d702520bfc2c685830612019c3748bdb00da18bc03d896912a2218435989730a8a0254034893080f70c242c681230b060bfc03386e90076049406b8bdb00da40ec31786d317a602044a587f90d5a01ec4a9408182461ac435787fd12d601ee2fc891480db25344b286b112d9019e040806d008200ec091812501ae0bfc2c18127011e173c033809511461ffc4b6807b0dd50256091858d061240ec2ff87fb01c6257a047c08100da00ec091812501ae0f545e6408180da048c2bd858d06120414367862f0ba60fd44ae406d808200ec091812501ae163418482f700da0204082862f179a25bc2f781a7125d020609481230b1a0c24040862f207615145a7808f10c20164498408f8252048c17f85830dd6023c02c87e501c5023e3fb9120810304a4091885f12da1af40408069125d02062c182ff024625b437587ff024e228c3768125031217cc5e6807b81021cf449c808f00ee2e12036c03b0246049406b86d100ce2f3436685d300f62eea033c6d10435010601d8123024a035c094858d061222e446287ef10760104463862f2076038c46586b117b61b242a285ff00d901060918125118a22e406b803b00822f3403388cb0d62175c5ed86cd0ba602265dd807d86f201ee1ec8b4e80cf048c09280d7007601045e68619178a1fbc17f85830dd21bac0cd88cd0d9e17ac2f485d303662eea020c125024600ec06b804100ce232a036c8b3117e01a602c8b4e80cf160c17f86e90b9e) (ReplayFast.packedGroup 6 0x394214bc2970cb10fce209860307e519ce24d8663845e029232fc65d1d5e3ad42238dfa8cbb19747018e008cbb11342228ed8828b08ac0a24085810a03f20e8c1d100e5196625e82ec859b173c16641ef83de40ca329d0cd0cbd0b5614382d501a907be19881ef0869162e819832d097a162a328c3b30659193e0c881971dad19261028a6a8a8f151c5d84033897a00ca2d4c3150b5112d62d084b48243174c09041a9860606a228dc0210a350fbe01083ee852717441494647824e04940468b868c8b03bc069463f803e075231bc3c5072518b606e862c8c6310748cf4035806a005a317c16d026d18b60f480928c570f4421490eb06360de2313c4831745146e2e9851a87df174c1f7461d83d23f0230dc1370272055c398460b8832073e0e7862e8c1300146df408383d2020a2b6c43903b615b435c460787a22a5a300c6ef0d6917fe33980168bf70b8c38945f98a0e00ea2f7c3a306f512163cc84848bd300146ae45e1800a3592144c4e51fb1086e17b858305fe0a2410d45d989ce3b4a051c0b30145175e13782f88bab00146ca45c1800a3792284c5090cfd0d9622083648b7f13a42ed45bd800a35ba256c5fb0c0a01a434e84ac8b771a7433f45b7800a37022d4c5d30b2d0d962c790bb02b22ce40a48137037e0b641b245a584a2003a2b8c05d1c6515be1018138870300146cb427b8cc2196412a83808147028c05d89ff0aba09ea0eac5d103a915b636881e90cc115ae0028d588acf00146b64565800a364a2b1c0051b7515860028db281031c6c040454989461a0a2a2c2230595150e22182628a8309b40ee813f02ed028e11a84a313be052400880a28a7b00146e3453b854e081a29bc44d1f810d4e1a98449064114ce1d183228a4312741f683468a37140c1cb45198756060410b42b7856e1b1a200c401023e0c8a28bc423031d07160e290de891b09b47cc430b891a0c2a287c2d9034114360028d60875311148b783a88a131a0c16e856e879f18b41e781d1039e005a277c24f0d51054e0a9838f0c4e18c2271cd8b0b3e35fa270c443221d135e2d085a31e7112e638086ce896b168c73644af83023e7a254c26d0dc1125e1d58322890f111423cc995085107360e680e488ef13a41388a2a88eb004c186801888cf072c81d4459888a110c674443187562212204c4471f8110061d58cc687df140c1cc43df800e00246bf43d79ce209b477b43d5846a19a21dec26d02e90ebe11a81488753111419043a5889a0c8a1cac1c302790e3e2c887010c7e054a1c5c443088a38921c4c6f722b90e1e223910e870b12f423841c5a1c6058c0a38149020a0712025c1cb03a2012a019c4c3097e0234019801486ff0954354436584a204f21acc4bd08f10cee27387d906760df21abc2d903cd0ca61179056861f0b84340421d875e08720ddc11f03750ba616882e886170d941a24307890e1d04219430184da0be682581dc85df0e8488f42ed8732234c1c542eba07e045a174c2d302950b9e2b9857508f10b3e2bf858508f10b3638086c4859705840a442c99b7a1a246db42c780920ad402542c588660b1421b40f788b203dc04941c5867e071419f85cd0826180c31742c58a4a11e2154c2a9009d07160e285cc858714a437242bf845a078a15cc5b70d050a7e1b18342853b00246ac429b801236fa14cc2731f310a5e292852b072d0a561f483468527007c1f183af07290a3e245843284c7421c131412189fa04841c7839884eb14940b8426b878e27fa131c3d70641097e23b857d08e9091e21c8340848b13947da42438c8211ec10486870d0509061f489fe8373007c2c881b9072d08fe10486ed0d0908761da81708437142401d421984e2076a106c1c3008d07561f48343068e0e540f78398837735742268dd083730ed4449411f888611146b04051823e01420dbc1590e29020608f8080836b007412241a982b21c7a0cdc4410e4505fe315839481c7103c071416f84961e320afc5230f35056e2cf846d2065054e2e7883282a3007c44a41218ba60e2208cc59d02b5022616b8088808b0ad40224111898e119a087c4cb061d042612d829a820f0c4432e410589820e12075c5a30659039e29982b881cb105403940e38afe1614208832d0656167c23940e18a1e15cc28640bb846a052a05bc22f03c502ae0df81a0812b094c0438206811f02ac10e876b0e7d022636085510e21020625d8247216101f606f88dc80f7007c1cb40798d120ca203bc49b086d01b6094812312b6221c02a8a0e80a312ec880404184de05d201dc123024a035c09482ff0b0600ec028806d00f605e402780790b1a0494036812900f605e409180d70076011c00f8bbb0af601f4044812500f601b4094803b02fe00940288041110e21e4424853d0586146403b407d8246049406b803b00da01ec0bc8129008e2d3c00f8bbb07b201f45e6407b80da009402880410246049406b803b025202041cd885b003e2eec1d2807b109e21ec04782970586025407588870e96151c4f6407b81020e6c17f83090076048c09280d700da216c00f8bbb07422eb459385a3000201442bd83050252160c17b837500f61aac27286e902be02dc22d871117a61b4c2cb8605111501ee01d8123024a035c03680810736216c00f8bbb06ea0e940128051008204a45ed8095109201ec43c40958076))) (q (q (ReplayFast.packedGroup 6 0x7ba151c0270b490a5e013839484eb009c2c54259804e0d7a11ec02706b9087601382968437009c17641d5804e186a090c027024106d6013821c8347009c31f4195804e07520bfc02708c105c60138730827b009c3c5412d804e12da094c02702fd003e013800e824f009c11e40a9804e02a2092c0270329048e013817081db009c09e40c5804e0d1c2a788e508660c1c13a40ad846a052434185b904b2192c26386a880fb08bc0f3406d866e0de202fc5a3026901662e8859680770e6c0754029888a125a013c441015a01640968029007616240948123024a16342c1830905ee049c04e84d9002605b404f86910f0201f41b8847b0006109c0ef87b5027240342d0804f018a008c0d0828300da009c02f8b4709ca2cca062cb4b16be409c5b540ad80b204b42d18139005200ec0918127013a077c220807d80fa2f7c07686c080b300a401d82f705fe2d34010828b0ba602b41c880590246049c04f82a309b20cfc31740ad805200ec17b82ff169a008414580590246049c00f809f036a16242bd858d015a136406284a506e20c9421a40c5825216342c1812700c60f12056c5d30f990166014803b0246049417f82f7050a031406a402984360a8c01487b500b2002410d802905461ed4361805988c62d8a014c123024e20c4056831520de0c2417f818704360c2417b82a3034202b418a802916ae2c8c4c183151f96009a014c4d1000a10b45b540278252048c09280290f6601644dc802711bd016602a805912ad02b610d82a30af6160c05685070a0a415c11781a3060a2fdc28b8c0c860b00145b5851716f902b610d82a30f6a02b43da82a30bf10a1e1d38c08843701f410d8c2109a2048c0938fd7013d086e03e87b51832001c5ae40c585fe0bdc062407d80fa049c091809d013e074c18282f70936110411b407d80fa086c143882f0d79086e03e821b0b660a1c0918127013a08d400486db0c8d086e03e821b050e20bc0048c06850f01f4199850e843701f4199850f03a60a1c2d0821b105e01f435e8123024e027c23d882f0b1a160c3748001003a00847fc83c106fe1b6c198437f80122f945ff862b17e5086e03e83330a1e049c09181d3013e11ec17f82f7050a00ec268842d0d6901f61bf831500fa1b5c23481d30246049c04f847b0dd2086c2e98fea8a1f16242bd8123024e2fc21bfc37f00fa11a409181271062317437487d9176901f6373837f171a1b5c23481d30b1215ec0918127050e027404f847b094a08d403e86b318b901f65f681d3024a0bfc18482f71302007c5da8b63050a143c595826d032201f2359c6b3204e30d2359c0010b3e3fe463883cd16c50dfe36b846903a6048c09380ed013a027c362820908f61b941bf82870dea1be43598c3a8df326047d88bac8deb074c07684690dce048c093809d0d8a027c23d8209204e074c1438b9b0dea063c5c846f593023ec45c246e98246049437a437f83a6048c092837f17521ba437aca2f01a91ba61bf859f0b1a160c01083c106610dfe1bf821a8dcf0494093808d0dcb1b6c23446d788d2049409386d7011a1b6e21c8123024e421c04f46d783a61b5c36d8b8c8daf074c36b81eb18ea1b6e22080ec8daf048c093914d013916ce09181270b66027a234cc6308821b5a143c21b0246049417f82f708d20a1c01080d286ff1e542e9837e843715ec10d46d783a603b235ac123024e027404f823509462fdc0048c62836b048c09386b480bf160c17f86e9025a2fcc6468c93165e06440c086d3137d00ae1d381810f5100a60948123036a00a4015802d10ae017c431402b8252048c092883f00be20ea014c123024a00ac02b8029116106d636b802903691b5e094812510d600b442446c58246049c491412d888204b2361c00716ad1b060048c188d7b00245fb46b5845e0272096c12d0c5f02b42fcc005000e2fb2231c00517d906d6091812511c2015445f41a38c5e2fca096c1b508c6068c3df812d155e17e45b846b398ae145c620462f800a2d9a231c57b05fe160c17b8462836b0bfc184862f030e16242bd8129024604942c6801d009206d47dc8b668c5f16242bd81290246049417f858d061200145f98187003a01247dc81b48bf300145ff44698af60bfc2c182f7050e141401d437f8af60bfc2c182f706fd118e145850b0075068e0bc81a31f9e2d5a0d1c57b0b1a179c1fa830905ee068c3da80ed08c60794234806d0bf20a0c0028bf317ee139460845f9800a2fcc5fb84e7174111a62bd85830a0e0a0c28244638252049c095801280db04a4091878300d90dfe14285f886bb0d7c864835d02e10d7e231846902e1043e2ce862e820f041c087835f06fe1c82239c52b08e51ab62cd85ca8393168c0b281c900351a6e37386eb09e614b421a41c1829207040a546998e261ce42ab84368d2f130c26484328d2b13041bf4691897e3e3a1aacd8306aa3622330c12b025a198223fc2db0141030e0618116884319e407c439585b20e52063c0c708fd074621081d0887b071c21e41c9839204d2346c0af01151a2e04d80d682030ac40804687833e1c9233ec439012119ee057873a8cf3022c048852f01fd19de6b88dc109d6375232cc6590cee139c2748f328cef3cf42758f2a8cb339c473384e51cc9180e1ac84348bb3176476d8e4909d63b222ecc5d909d2139472345d98bb2) (ReplayFast.packedGroup 6 0xd0c1a484f50a620c744bb831f0f0a037c3c186648f0b39a460284b4863b0c74693906119c10c7622c831c8f07301470b4665863e386227ac4f5063e386c8308f4889eb351479d8e3309ea3e22298c31f1e72301479a44f5889a125a1b1c3e906860a5425f85d107360e4427d84f506c5093e1f4824f0ba20d0c1c884f509f60a5425f836386c6048a151c2a30155093e1f481a306860a5425f841706c2093c3328123064b14c47db424f86860c94127473b9d5e1b8e0028da6849f0d0c20b852b0789080e2e8873b0529055e0aa81570b42075410180ec820b041412784cb06890e0e1c180228cb71b8c32d4781831e38ca239d03308e60cb23bfceb909ca3aba3bec00519a91dee0028cd286bb1bbc1ae47418e82431a3bcc005199d1d061a181cd0e39152611785488e5305343b946c58122022c3a086c48a9316040848548861b006400981c3061916ee002800919a10b9e2a885bb05cd1a6e0f386cd0d92173c39442798d360acc13c4775804204823b9c28f0bf1031e2c981f701220794063808a8edf110c23c476d8746416211dc593016e08bc11d428585a615ec142476b808645ea3b2c15d028d0936126825303c5191600e86448ec7359c00e8cca8d0316448ad423b8e023fec7fc823b0d0112be1d384ae8ebf0d241e38ff68ebb09cc515424383d6111c86a824320c11d661f581228eab175475046f184ae1bc23a9c7531e2e13ac783475389ce13a4788475187720caa261c4c300c51cd62d08f448e5f111c79746e98b423cba356c1810e5d1a560028d568c17097455845c58b96182c2e246538ca61cd46bf46538322065c759464d89e2048a31dc68913e6295a2fdc4a313fe0584057855d08c5148e31285c689031554240423b8c9a1a52047c23b011d11962328652888318cc29142a5854a1102205c3610c750bb627d82ec8363102c0d844cf862a0162262c4c5099d157e2af85fa839f0c540018015003e17c2034c32d0dd201a434e8577039e1ab23a5c0091b251d262aa85570c291d161a783948e7f0eac017473b8aaa155c30647398826185239bc7010af11cd60c98daa810b0ac404246d58016027234cc4c3013914fe26184bf002903f605780fc8a471c54223844d1dd914760c08fce86eb14e41ba451586d60cb219ac53f066912ae136817686eb0dd428a878e8883057c2918440824f049c21b448585a6191c142433589560cd41fe84850ef9113e66c83ab1b55003e169800e857f1474227408786de2b74087816d010e006a116c36d080e132400a4089845e01f424d80890d09070615f822d03810b5e189822f00fa0b5c2cb45c393be08d41d785c30a911956280839d160e0a0c82b865518261b2416e85cf0daa1a620fdc1fb08be0242398c5d309fa0e42397c3a7042d1cb60cb8bc28e4b03b40b8816502651c8e10280928e3f1af40a2403b869200ea38ec0af00290c1e2cf830681bb00c419180dd11551c5e1198ffa8e2b382c70884431c0d06c60d8805300d5094611582508dfb048c2ba8577024e1bf2388c3ad02451bfe1a784b2825b04b430f46fd892a10da37dc0fb06fd18de27b85770ae610dc2aa863687c3116c21a42e987c243fa128c1e30383079c15382e9038209420fac1f504f11be6077808a8deb115c091412d83ee04b40f1425184a203b2374d03300d210640bf46e78da2173c38082cd0d8e134412e8b1308551b96341864d03c51b7e23d8ac287cb0fb41f2463ba11a18ec1a146db81d6106c2f846d787a60fe2362c52f08dd161e2c381868d8707dc05b450b8a9a142a360c3171ff11afe6d78da50a2e369a165ce8d031e3a0210fc21f05951af60f8800e8d6b16441c446b38b0a407a354c32b07060d0a16bc3470d0a156c16b86050d7d113e36f8797089d132e26586a48d23007c090412d85a204e409b824b025919f62d183648c9f174c3ca40e381c643fa325c49f07ce3fda323c2f105fa068231fc3ab0302179231dc5550c75122621a843309e21224091428f88aa0a3a31dc32d2066103c12c462f9ce6007c679461b8e4a08c416f809c8bf302bc2dc45f38b46399a2dcc0190026107c1b845b38c22156430640a1894608d405081090d050876137835081f713fc10e8436815b126c0568340811b03ec046421d8b2213fc010821c8b4b13f421a458d886e087610e84348b17033c3b6867284930794124800e8b131c042e7860e8b0709fc36782dd03cd15ee17882fd034d06fe82081bf05e2069a2acc2e10e1d143e17a870e86bf115c21a419586be06521cac7890eaa0e5211bc1e5046d133e295841702450aa615582a884b7133c12d86a4872b10341ca45078c9e361226cc1db085618ec35c44c783d219f225cc18117320ece358817482530ecc09444b78822048a24cc559094911fe0028dbc88d3096481943e587ca048a231c47f022d11862738fc288831f3c07444279d3a0f760028d9086eb0fec1ba83dc8843108468d826d19f51086139826f19e10e560de806a86070bf4181820686ff11740134039815e022c01c82b508410d7e0008ff8819f19cc24d807d019e10da1aec6190be50586057809e82bb05740b080ec867f173c25c43098aaa0cb42078274860f116c013430586262edc0b6907905ff0d9c00b42f79d1e09bc72b4027804e10ca176c29303df13d409140c58e5e12640624027804e)) (q (ReplayFast.packedGroup 6 0x1e6831807881430e8c0334079814201e408c80c50efe0ffc7574119862635fc7fc83cd1d6502861b28079806e01e40508235077204621c7c57f164a0e3a1dcc313207e469459289fe814301e401b80a10232418c189903f234a031475b818f0efe0dea08cce430b420462050c313014240fc2d081590f2a05240578099068e0f1c7fa83c702b20524104837903b2143c1d381eb1a4d058e0f58f8c8143151485d815902920b6410487c90f4a008a03cc079018a058c2d080a086570ee41a1423593be03961d782350022160203cc0c506260cac1a4836700f240fc0b180c502b21e540a48099068e0f1c0724079806e03142f98e491d1a16847448e8b1fea2e3c03c432b818a0c4c1a183c7065640fc1dc8ff51d5d0ee685d81590bfd0cae1a28037018a245c7244163a0c63aba072d0630f19028e23680e4806f028c3d1836101660c4c1a2834308f6000c0118bc70aaa0d841eb832b07ea0ee401b84c307c9028e3d7873b0e36028c39d87af02c61c6e75087af0e761752305c443092d058e3d7873b0f463c3c77580c502c63c241b281590b2216840a48f0d0412110c215871b0cde134430587528dbf082436f47b3800a37223d7c6cb0a821cec1808ead0f461cec2d087ab8a863b3a3d2c1711676430a3d1c0c50e761e8c7648f07018a09b47f28dc08f471cec06283011e0d1cee184873a827f2f0c09f86748f4306444bf473ba0e21cec06290631dd91cee83890630602031439d479f8eda350a3cecfbf1cdd1e6e13680a68f3308548ca814d21591e5e0b281348f2b42ec0ac830c8bef1e542fb90351e811e5681a8f428f270ac4103471b9e121c6c786476589fe00842c6471b939e051a2e3c4cb0b8d1a2e10486748cff00146d2463b8d16079a1f4c35b07d11816275875c8be3168c1bf406386260d843bb80630006106c01b85f08903120433f45c3887a024a287cafb19c110f609b843d02710676076819d0ec9123e01381e90ed1052e2de8cca828f052c0a38209029a18ea240c55b0c0a0fd2184c5a306110fee2d1850e864f114c193437587f60dd2028c71b00a1110618c8440870b15d424742e7870a0b9a050c5c301410d5e1ab81e4870b14941c2441d819e10720adc15b0c91104620884808f1f3f8403e471580123d2a284c5090855110638a8441088a3c523c6cafb1a411e2e31285888b333f3c71640698b320dbc034469b95ae024232ac74d23022c120e6d0e306ce1c740e690c6856f173c38082b70d8d09e631085010caa0a0c13c869a8e73173c38087390b111bae20983f08d8f1c042e7833f0a531b1c29486ea88171d9c0f240e38816038a3c4c445088638ba3c2c18112091e0e149838e8e63001466645578aae224a372c3ab19a9123e24780b10e0d1a9610a8dbc8ce700146da4551800a368a2a4c00519a2125c6d14509887244ba256c4450a650fce352915704aa078a0e2c361211a0d0c23d83c70959058e0b19117038a0d9c871859907e61722279c4f32269091e12384f884eb09d40ba43d1800a35a20d9c3d1036512b62148379073640e21fcc55109dd0b5e339854880330dbc00c42b98d3a0b5c15c426b84d60fe216bc731095a27fa15cc9ff09461422117c22f0946277c15c82d68ce7128c11786e505ad142e0f480b688b70e84101441d893619ca1f0c45b22460f8420e850a8ed310e47c64309a11a0d84184834287670ecc2f24757801239fa2dec3a3228116166348e7a85ff00146bc411998d2393a053c5bd0cfa39942de83d5014d04162d08364814f1d5c74382ff1d0a110c05384dd1ce5029e3ab8e8705fe3a1422185bd014e3a0c7c681e92176430c0c4904e814f029c08283770692046217fc5a106ca16f213ac25d00f9056e102815b00220bfa071c36101c500668638019016211ca071c34501c6127413a446d8b46102a182c585078103962d18361065e1ddc239848f045a13247fb80370392039217fc46d012107460b6830522e6074417f46bd840a00e446c45bd8b7a391a339c4370866022411786731ff61af23acc55302c11d5e3ab8e73000e35ba3abc0c51d011cc62cc87688d53120c52b429f82460f9414f451586c21aa4817436386da0d8a217c51509790e1621783848e4f09bc7f2471189ca13ac72b470f8d2e122c383c463013d00ee10b803b22251af63ab847c89df19fc277868486af0d5c35e46f585a20a2a244c48909ee10d21c8c5d107220f8e1f187588ccb065c0c98d828caf07ac0a1465189e20d7a326c6d31e21156622e84328a77373c6ea86ef1ba514c671486d31c490abe18182af030d143e83e85b50a7513d620b8370897b12f437a44b79ed61b4c7b3449f838e3fa2054c0a90ca110762cf827b0a520f821f4c3b701d50f5e1ad832b081e43fa1b1c36b02450c9e18e84570e6212dc196431d87621c4214ac4e5085610e4198839b00cd09060038cca83f702bc0fd420389362f020a9c5d107d2054c1a18241068e127c101841d21c61c9c28786568407054c1f485d10c2218341018558849f13dc32641ef830211420cac1950cad068e1eb827304de394a0cac5590e1e184417a901c82a7174418a8feb07d2438c1f48343052a12fc2e8819502a60ba4193865707221c1c0f7415387d20d0c14a84bf049e054c2d28fff0e61054e1f48343032a054c14a847b0346093c1f785d106c6) (ReplayFast.packedGroup 6 0x12c46c8649038e05e410285a109a608340028fcf1b72119411e81b5030e0bec176423d80960024269823d041b23640bc80051f9e36e40b98189082d012e00484d3009606e41068f5b1fa239d44c0818f1e9508361068215000a46647e88fbf03d2097419a8dbb08861a247ec866f0c7a134487c43359ec239dc30586551a5d08367b684fb08863f645d1820d00c23d42106cc7b18f20e84494833506f106e603c855083433c8c78f8f250d5a3472025c00909a6074c03c813b09460c5410687011ff20684055801f052606e43c18589009640ea106c4a3001201e41e280051b7212346b641a1800a36ec6da8da30c163342025c569009502ae32386c7090a0b4c00e80ef015608340d044ef8e021ce430a86b307e2155427745038a521b3a27dcf6d1a6a182c7ad44d389f605b432442b78e02173c3b382b702710cd6269833489f716742d484a287df26046b643c58ba6140c28d802107de234c1fb855d0ae6035407783c4894701e424e80090ac600146da8c691b451276004856080f317c403c448183a600a203cc30900f111b60148ef880f301e42cd83e98012159203cc309001201e42d18129800a26043658d6c820f007c0944079801201e4083823d800a36d46d985171b79041e03c810702b7168c2d4410780f2168c0ad8107010e119c1f4823d0aea127438184ee88cf168c0048311000a1b2c81f8d6c88bb064c8944107862201e42d18ff902b60024083835b800a334428e8db8820f0c442d1859713be27fc251810706b612021e0c005078104a62e98128882f162439c84668783371428e8cd2864b15cc27d8703112501e603c83250b4604b40628ba9001215941b1c6cb0acd0c9603c845d080e22b420b836308ba0c921b1c0790b4622b41b184950ab10c9619283c084b70024339401b8b96096c00d43ed801234da1d8c4cf1b710a7e20d871c80670d848af8343211a0fb401982590ea20a7a03cc00502b601e42d18309076211b42e185c50d9626046b845c580c209bc2e286e119b5171623b83e5130233222e1c3b10e9511b62d18da113021b2c6bd43b18b460ec221ecd7904d635d214dc1390e4210f424f80d880f30a6c2cd80788537168c2cd829b062211b481f82951b8e365423b80a688db0a546ca83e519a50a6e236829a8b37168c18881f7000604e401c801d075900662d1816d003111a678a8f071cae09cc3888a2a80f3365c6ea8dd104de1b8451580790ced0ec603083ad83ee10f4346436387620eb41b184688b1b00247a9458180123d3a2abc5a30529021e0868bb70ed6021a2a9c3192349044608881e281cb0dcc07240e3818a038a2a3c5a10d69076e21c81da8817139426c43eb8506102a195c3171ff2173c27e85a506561cf4166439989ca176a088c43302221a0a1cbc5530a090cae380832b0869076e13680bf0c5a076a176c6a70cb506d600f85d305da0e5c1cc83eb036914b62eb8db086bf0eac3d4432788ae13f42768557064d0cae166852d0d010546195858c815313fc07d88a906be02a40a8454580c200a2293c021205d14863058f008a1f0dcc01441038dde09bc36986b6818327dc13984e9018211ec081868b014908fe293850483bb09c40ee823f0d7510c62e385c885af3c4c77684311a2505f606d817d01a9018e03184c908e508be11782d6898f1b443004463815e126c03b816109ee118a261c439092d12d682d84991585122618080a687eb060487843e5830201021ebc59f06fd0f46274875c80d3166c1b7810d00d2171434f8472871f0f6c47f412788a6049a195c24f08aa1222044c49b011210da185c4430a65058e2a380c080f32ea466a403786e6074c03c40298052058c3aa803702c6029c01483132176062481f90f31a21058e062802901ca058c0e2838082c70394014831307ba058c81f876d0e61058e0728029006e0f42072c30901ca00a401b831306160e3c81f816300520d9419585a10692188c6348d18871f39041b285a118d23972185c3131ca63a7481f90bb18d634320b1c76d19f9039601480c51dda0314014876d1a260c4c01b903f1cad00a61848079006e029c0728313207e058c185838f000a356c0148cd2871f00dc03c80a701ca0c2c189903f07ae1ecc05787410b020d24104838e87af0c4c81f8215015e1d041a4838f83b2131c190430b80f219fc072416380f2039406285b681cb00dc03c80a7062640fc1c7830b01ca3ab41d48dfe81cb0c4c81f81d106ca0cac2d080e502c61e2413141639e5a1ba470a8f31088e058a185c079006e029c1eb8313207e0c2c1a4838f015e3ab43d582050d35014e8798053005d0f5e03c8037014e0c4c81f83b9815e1e521c7c0c51d9234e463590ba86170c4c81f8740854b1794152803084d7064c2d1879880f30c2403c4199840a170a03cc07920b20e8403cc079033204fc121c0051b61066603c824303a20662121c26b048601e418980051ff240fc66786ad1b5509ae03c8243018a0c4c81f826b03a23cd4691851703020e9c7a08fcf06163cfc290838f053d09ae1898243207e01e406285a104d60ee41eb87850d5a2e646d686e71b550f5e189903f0ef10ee600286be84d734843c28da6848701e401b80c51cce090c0d18e7104d61e72121c31304863fe473583cd1ad5090e0628e67096a063c73782430bf637aa08cc3a700cd)))) (q (q (q (ReplayFast.packedGroup 6 0x243708d1c818f002403a808b0c3e07dc0f182d1018a012c063828b05561d6c21c81f4818f022c0fb81e302de187c168825d04ee08f2060c0610181022e0458075018a0fa2061c6a503b1022e025807501160024060800500ea03140258dbf0fae36f2060c317000601dc24d80c1019a0582060c0770682126c3ac847c817f0a4c0a8408b80c2012c03a80bf01f6034403c813b01f616740628317015e000c3b98463025e05a4045867905e208dc561905b092a030a05fc00900ea0314094406588be2364324806508ca198415a86f281570f4c1ec8f24811b15d42a683f880eb023403a803983ee00e403080af018e04e2046c08d070202340258005027e3752046c08d040a236403a8039862a000c0108038811b01e404683dd011a01d418a804b00f2000c01081a302ee06446d880c11ad5023603a808d062a012c00180210156110c0028da10e8635a2055cf1d1b3a1e8472e408d80ea0c54025807900c2000c057802101562e8c23d87070ae615d4237808c815700146f280c11aed01d603a8b95017e012c03a88d902f201e40558f071dda3c5c1d083b31f6902ae05f804b00ea236405585a1043a05e410286cb02ea097406e82f6817f012c03a88d90156168410e8179040a01e400280bf1b2a05d412e80dd03460e8458180671cc103763a680ef0c8a11ac1cb40bf809623640bc82050b420104365854502ea097432a8756815702fc0028d9700ea23640bc8041015502fe05f807511b205e405584e501ba010401485ef0012343a06ec0ab00ea23640bc8079008200a428840ab80ea02fc02580ab00520fb446c8179040a0682055c009015502fe03a88d902f202fc00280411b2902fe02580051b9501d6025807901ba059403a81f703c607941688ba50516061407a82a102661d6c264846f001614ac0274075809603740b28183036a009403c807504960b54234826f0e4e19d45e18d710422082c0c584eb017e1eb435c42d59e2e3a3c1368fe51ba906d67838f770e4e37020c1c16501ba060c16a804b00f2092c12281b516063a6a0dac4e11af606d43b88e7e85ab060c025816501ba01e41258659034605d41bd85dd0d720b5477b424b84960804098848085ab196473881db0855060e02581831ef63c343938dc68307012c06e818300f2110c1af8743014e092c0f482010c8603bc32684d10815092e3a686f9099211bc292852b01de06141a54183809601e47758f330e4e36920b2c0dd02ca07dc09c8179026e05d412e818282cb12e40b2847705aa0eb406e821d00963ed4125846889730eb4251c26f079112060778fb9069511de2db82d582ca0eb4122853d02ca0eb406e84430baa087402582d4875b0eb40258451800a37521d6c0dd02ca0eb40258c690b810eb6025835f8a8a163216ac4770856029c125c4d101df03bc00e82d5160908761008185027105960b280dd049601e40028da700f200142728067043a07dc09c817902ea114412e86551ad508761af821d1de50d7e2058d90849701e4025824284430024794418383c2060c0c2824b044e03b20b2c0790cfd037602581650b3a088406e83a106be1df40338d511a96110c494834f036a34da1afc59d00960d7c1d6846d89720dea1d6cf8322aa1db47ae435f80ce012c00483230eda110c7b740dd8ef6012c06e8f771ee606041af40dd80960eb4305818107560f9406e81f71e190eb63058f7a844301e4025816504420eb479e84d7005634821d6c04b00f20eb46938d2909ca28ac1bd825d04de187c8d343ad8b3a1644025807902320eb2205c26f09b10eb67a18181074e1ab41bc880f1e8d088602580791a3e3ccc370825d04de187c77541a1874603720b2c3ad044200240b280291e010596004822103420594236830b0052343a110c1a1009600242058221027e3e2a110c04b090208841d18067009600a47b7448180523d3a205c1a10012102c025813f00523d72205c04b08860d6c18585fd005234da1adc005005236ca110c13f1aa1068603c8009034200a477441a1801201e40d080291e4d068603c81a100523c820d0c0ab04de102c03c80291e3d02ae03c804b00523ca2025c04b0156169421c8691018a068400481f5800a06e624b8cd08343012c062807905f502ae0d080ab03ee187c13f81f503c6088439241a18156012c30f825d025a16740628079001206843708d2a815700241ad859d0b42164402584f3018a01e409d81b91dd23c0477c8efd1f6a3fd426884370d0216f423d86ed1a1e2d4434780ab1e0506e61ad8009009601e424684812286012c06281b8890303142408db2891b03142ce84850343450c68e9145034112160628d2b0f0a0cd2055c0ab09dd12067f284db0f35119622f8722882f1c24281435b86b61b04025435b8012012c06280051b26012c06280050d9635b42808db9018a3e6412e8b0506b50cd60628db282cb00a477d404b82ca0cd40258405800a00a42a28153199a14746cd433582ca0cd21e2c0071b350cd602583e882cb07dc0fa861f03c6097413f817502f204cc125816501d90bee002879085db001c6c8423d81da05947dd8132841b3cac0a98f36838f2bbc05341b588862e8c23d8ff50ebe24a20c3c1710269012e025848113020c4c00180790bf60e140c381e9233200142a08d78830f02bc01c8091011614bc202404b8012) (ReplayFast.packedGroup 6 0x1fc35081ed04ce05ec20180511431084603a818b038e2604025803d00e6054c00283a91b560a646b541c78096071c106c0050539071e0c58075038e002430441c98d123dba0e3c009000a26046dd85bf1ad906d61968b290661068666d84470369062e5ca803d08a200f403a80791302054c025818b1c620a646f7418b807a01d403c81531302062c02581c70632097c00281a0838f3e1414c8e8a8343054c09d844d09660d24117864b0a76069422e870d1435062e03a806100ea0dcc01e804b00f226040398e67041a0a6479e40738b460ba41b0832f08e608b426481c900e501e601e825a80eb2e540c5821100ea068403c804b0f1210ac0028dcb09d2071a0c5c07900ea08440d0818b1e5e012c01e8e150bb62bbc32c407980ea08440d0804b042a01e4286807900960a242f04079888a01e42fe85c080f311147ec85fd000a139c5778d7a80eb01d429e81a100f2150c108407980ea062c33f407584220684025821500f2090c03a8ce88487110c29985fd19d901e61228079088a14cc6a842158342062c10a822180961a5210ac215159d08460d0818b00960844110823d800a356a110c1a1031608442b08221090e0682110c18b034219fc108c211001231a41228f6e842b0e641214211809608440048e12842308440048f268423111c2fe822083430684108803d0096085471a823d15de37ba11ec7a11ab908560c581a10422085411e81d1062600f481f91751f1632747bf8e8b0e8e27e44bf84eb04e60d4c1cf8162847b00f479c8f3d062640fc73386590eb908460d0803d031608447b9803d0f3e3ce2108c211042b00f42db42118316012c01e82050bd2113401e832307461df2102c03d0dc5068601e818b0b6e00f402581a10409082e0f885ae834300f43e09175034108160048e1e834300f4896416b8b3a07c40b5813683172e540048311007a062c00180a30ac1062e0c58009007a0c4400180a30aae18220c5cb9502dd05fe051800282df0024031c5a3007a012c339836100c60cba04dc38719f1022e83e849f0e4100f6025803d02de06840458283073a140431085df0c75022e0b781a1007a012c0bf808b09fe008421a86370bbe026c06a408b972a0024062817f007a012c102818b000a36ec226808a840b3ca478f8d1d00563c9a045c08b1c51062e062854882ff002401e818b22fa05fa0c5c0cf02dd026e27f8435086e1d942e88021018a026c8c8818b059e0a341fb839283eb0e9c23641a183e6240a0b7c03d0342168c004918f03d2009c21c8b95018a012c0b78e7b1c4a3f04699416f8342168c0b780c70012463c0f881f303d2009c229845708722e5406281f502ca107437e80ed1cfa0fcc7c68e7706d218a40b385cc83eb00f400480c50096082c0fa8ce30a3a388a0fac205018a00240d0803d0b4605bc063918f03d2009c21c841d1f8207d2105c1a10b461b040b74205807a45f40d0416f80122e540628563001206842d1918f03d2009c21c80c502de184c73f416f801206842d1918f03d2009c21c8b95007a0314025816e83eb34bc7c68d3482df05bc7e086430da634da0daccd71f1a33720d0cb95018a00242b18009009603142b580090342113400281a1007a03140dc41a1818a154201ac16d006a2eda01ec061007906461698182807b2e54062804b007a00240028dbb1b6645d46ac416584fe059201ec03d018a0bea0c6c27309d60d443a3418b8c0610da088cde71f1a377201ec0090b46463c0f881f3004e00f40bf818304520444249842f076e12f20c1c0ed02e21e5a0bfc5a3231e07a40138439172a03142b18005059219020b7ce250a62190a01ec317176e00f40864165844e079a0a8c27d03cd04fe03483e8826705b42c38bb681df3dd471984af1d190376325817e819b0cc4819836d0639030e0c68fb480d301a4061802902a603142d1804b000a03340c08cd5199e0ea466340cd9f9e0ef409440c380d2168402580c313020372061c0690b42168c02580cd0185037600480051ada35648a48dba819b04fc2d18009090a123469b85bd1e51030e00280c319aa002468e8d2b08b22e72061c005001203746d1406981de01a401480e31302054c0618005042a3ec421e40c385fe09b400286e119b901a6034800906c501a64c080c300d2002402586cb1bd901a600480c301de033403486cb02660c1c10a90d51cf504ce0538cf31cfa0a1c03b40698266054413586cb02a2179c02580a71cfa01a43568e7682a30c440a88ff91e9a41cc7ab41519ff239e2061c0c302830024025856a818703bc06680050282140418380091b7601dc0f580c2828303bc06680090b760014188804b1b66063c6de8ff91b7201a43568db6826734ac67990731a5903be07780291302054c00286cb1992147409440ef8012154400480ee825326046ba40ef81de001466840ef819a03bc00283630eea16f419a40ef800a0f2413683ef00960376002825b06b612b46ac40cd801204fc30440c7860e0c9c2d240a18ca2008427f829b055e04041fd80d8811738740158ce280f3113413140759c7e0284717404b80ea022c30f81f703c60b44104812d0b3a164402580790276031c5d280f705160bf4150818501ea191c099875b029a002c21c806105520e6c1dd901d081e184419186530281031e03a808b0c3e09740628079018e)) (q (ReplayFast.packedGroup 6 0x22e80a80dd055e1c4c04586c8812b168c04a869101de168c04a86912176062426d816502ce06cc056805d1b5d059e8a18165814e09441808d9481df03146d191431b65025685d85a10b2203bc2bd81bf02ca069c0ae81c30f9209448618013012a0e742d2802282cb0b84169850281df056486585a10b4605240d4847501de056e34b8099058904de0ac813681bf1bf424580de81db432c34380ed04461a1c0ae814882af3b3c7568ed10c4e3aea0a0c25304ae04da09fc5a10ce2055c0c341118222360a099c2411a01049e004847e824b122c04f41118052001c75d410f8f920d92086c165201e0894153815c81df42ec0cf8159033a080486181710cf5037e093843281bb41a48ac907c819b0f2c39040c7869e120c2148007087610b419e8375063d02fe7648ebd1d5e1dc46c240b99b12085c6c3409ba1e23b02041cafb199501a62cf807e80b3007c2e880be807b01e42d081710ade060a00dc3150b420162002c00500c201a400d8405007901fe174832f06c20372002c01b0052050400d80290009012e16c830e800b12740258009000a002402591430aa100160028db52126368a025c03d08ce012a034c01b00d101e60b481fe80eb143c774406386de05b45db810d0ed6005a028c5a3018d012e00d83e8807b04fc00dc0510036174c18a8feb0136020c00d804b007a08840308005080100f604d807903a2018c1e7808300ea012c01e825f00a2006c2e9813b000a02e4222888922e2018419184d1089e160c7cc825d00fd02e60d28dad0ca636a46d58447142d026e025803d0036020c102806101bd01e603c80ef0107006c0ad805080eb08bc04d80ef0036014401e804b020e01cc106801b00a20c942d180cd087205bc03a8005009600f400d8051020e01cc4c08009021e36ec2ed8fcf1f3205e405c808320f9043e0048d6c80eb006c028804b007a041c03985a3000a00241d8406380ea006c0a9806301df006c0258009000a1e44030838b037101d600d85a3099d018e00d815300f1006e03180ef00c6167402880750416006c0318bb702f209d203fc38903cd01d62ce8075231e05ac03f8bb681df07e4087401b976e05b42ce80ef086204cc8cf863100e2006a077c59d02ce04d40e5843080eb05ac8b880ef00ea03b2077c59d02ce148c31284cb0b9101fe2ce82b704fe003c3c5812480c72e5403f804b047a012c01e806300fe16dc0778789000a10a4190848708f60d241a28db281df168c33f407f80fe014403191710b22012c07781930222071c028859122e2064c2d1818b02f63e6412e81e702ca151a088c0ef00fe04420c9d057050612441f540ef80fe018c02580ef032606840e3d093160631a46fa41a180a2168c2c9803d207e06820c9c06300fe03bc2d18051009600140c981c70a2e386a0e3cdad070e35aa0c9c59120ae0fac10486ed1b5e36b43378da881df179c03f80630b46014401e804b01de15c45ce844d031e3e22077c05d1e7501fe03f8009000a08bc6d9407f8136018c02580ef00fe062c004822f1bda1384712418b8b46088203fc07f013603bc004878f045e39e41c38f6682f739ac1c3873481df0ca4028409b807a08bc12d407f80a208ec031c0510276018c03f820b027204dc04d816502e1026e5df849f05e208dc0f0407584fe01d203fc0b700c701440f981f100c605940c140758b9e105a031c0ef00c607a401e804b031601fc04d80a702f6071c0c9807503be3f043c4872e83bf34fc7c98d3a838f339428e8e2c82f73de428e8d40813701fc0c580ef00c6014401e8517009605ec03a81df038e111c04d85db0a66139c73741c7a1263d2203fc18b01de018c0f881f303d20144025807f01da1e5c0bc822f038e029c2cc8581088e3f3c7e08d3c838f012c0e38fcf1be6118467341c780123f3c69884af1cf1062e077806300a20ca41e08051007a012c0e3818a83bf38f471c86ad19d5071e03a81a18a2e001435f8de30c1633720c5c51702f7002469a8f690d5a3d8a077c05103e607c40c58aaf00c607a402580ef02f6064c0048e1c8327029c0048d2b08123d3a0bdc04b0a2e05ec6fb833b1c4d05ee0e39145013503be02881f303e2062c557806303d2415c10480ef000a37246e38db30d52370a077c04b000a08348a281a080c707c402881f300c6060c03f80ef007a16dc088c051007a012c3c0811100a200f40c74111807a01447c48f811f0e45d40c98fcf1e7610fc881407f8452077a031c04b00c603bc01e81e900a204440bd818f00fd044602581111e5601d438a417b807a00240bd822f0a3a3d5a0bdc22f1a5903be03181f103e601442e7818b01de060c13f841681df0144557803d009601fc0c7871480ff03bc6a2406383da014482b81f103e6018c0c182dd07d6165481f4063807a012c002800900c601fc0bd41ed80a200f40f881f30b9e0fac3848183000a37048a28cd483bf1c142bc41c79d3212bc6a7418b8d8e077c39b417b9a42147479b4111814e3dcc71585371a71037e002807f83761b94191407586c21ddc19784730a560c12028c05100c201d2028cb9500ea012c0e38153130201442f0804b000a357c14c8d5280a3012c01e8075038e01cc12f898103a2054c0c58211027606940028db11bc2379466f8d7b088a3f640c980df09be13541178385022205dc7e783230642) (ReplayFast.packedGroup 6 0x36c00a85d90c1a20943fe80dd00ae1a743f480712075034e18b8001062a038428280f301a502fe2ca81010e02047c08680bf0d9d047e08087010626164c2ca8315023e1ce430a833f059a0fc415687490e2e060a086c5930106191c0c840bf8b26020c05f810d023e191c16f8182821b0c5400280210626043205fc315010600140108313017e047c0d5812b81d61fec02d8806823f0c4c2ca83150e021ce430a854f07e102fe2688315062e020c2c9800506220c4c0d286470e02060c119868508f610b405f411981ba03642ec40fd85ba03f405280b10d2503f617182dd013901261898001062a0fc4383857f082a103c02440158626000418a84a108220fc42bf8415081e0054024c049058e03f2087c00102fa0292080c313062a06ac002808306260c540808020821b06ac080c1a501d6201c00380ff832e3b02077c6651d9903ae0758ebb07b23b02075c3db07a63b32055c1a506260c540d5802106223ab432980ab100d037e25f870681bb0c5c188865f04be20aa06bc007004102e618b8313062a06ac2838806810f0b640a840838b260d9203fcdbd1ac6376c37f8dae80e71a1c09f402180da35fc0108d8307420de418f83c706920cdc1a18d8080db008403f8d8100da36140e28d8280432d340398d8f0042007c6b381ef199501ce5a680211ace020c2d186cb00e5020e5a680211ace007c665818100da05d41de825d1afa187c0f28b951aaa197c30e40739afa01cc041864f012a01b46c289811ace168c083812d19963554223850b1f81020e0368d850ba635fc041809501ae1dbc6c04083862a245405c80dd1b0101fe6c1807f1b1e021c0418d66810f01b48398d84810701b46c28311023240fc665407f86221094199806d1b0a360c6c483550c0e020c6b3407380da0c640438d8101be01cc04a84e300fd01ce030863300e5021e6c6806d1b0a0ccc241864f012a021c8308d5481070c4481f8082810f01b46c28d8d1b02120c0438d870d52082407780eb1b061f646b38311015e1c7481f86da81df01b41b684b481d702bc38e81cf083603aa06fc36101be360c17485150c96096206fc06d038a3612043cd8d00da36140438d7f01be36041898367039a40fc0308d671fc6360a06fc06d0c4e361206ecd8701ba2d348aa8d8281bb01b46c280dd19961d8c00f833b1b0503760368d851b0e121c6aa834f0c460ddc6c1809500421af205cc153062a3fac2e9806119960eac0c082b90171035e04a806d0a863612063c00500da0c0406380ad006a36846ca827301ae007c3708ccc81af0024087806c818f00d405680c7031a3682063c005060201b2061c179218502b6002806d0cd20014115806c8153001403680a904ca03146c9800500da022c6cf8035060e36446d085a11b320d3c19084390b1e10d421980ed09a209ec2638d9a815300d4002806d01160c1c06285a1015235e46bd8d6b1ada02b46b9834f064210e42c78435086603b4268827b098e35d2056c00504ca01b2054c5a10d95025604a80050cfa362a007c0950152367400285a31b16463c10f8b3902b205140078356815300d46f280950b46128a04ac0a9012a02b466d4095812a36ec0628dd10626018481f8dc720e235da056cdad012a36ec0628dd1015a02546dd8dad0eda371c4c08d770602084c6ce40ad823e098a04ac09500120f546c54095812a02a60028d8a812b02546e88de3090636b41998b7916ea05641328dd909ba10e40dd80c70c5617e40578fb71b8e15f404882b100c2260407f4095866636b40028d8b02b209946ec834f064210e4219848b03ae16e2045c0ad06c901b601a8d8f011602a40368d7f172a362c369863f012902a60618d7c81430c1c37d80a90141030e04580351b1e0f9404ac0611995022e0458d67012a35fc5d48ccb0182362c6c180350056363a060c095060e35fa04ac08b1ace360c18b903f0295022e6c1808b1afa02540fd8d55018235fc01a8d8f09d603146c08b590e8e0df41cf8337064209cc0bb844902c503061838095806a363c6c186051b15022e01a8d8f04e203046aa808b1f7a362a045c0351b1e360c275863301163ed4271408b9b06031401a8d8f011602546c3827109d602cc6c080c307c235fa061c34f0ada0c82060cd83006a363c06080351b1e13ac1eb8fb51afd030613884eb1456362a04ac0351b1e2edc0bc8040811703146c0806d1afe022c1238d868117022c6658181006a363c2c580411af9022e036803500c20c5c1a08077018240fc173847c80db0c1c6c585a3004e10e42d1837f1aaa00d46c786571afa463c0f48612806b001404580951b0601b46bf80c3006901b60458005012a360c0628d810b460c1c0138d8b08a6115c37e836b065a0e6c20d8017029a05b46c380d71b1a01b462540d7811600142d1802708ae114c37e836b065a0e6c04a82031b0500d60458005012a360c18b80c500063604190832306920d3c1d18d87006a04ca04ac08b000a014403085a51afe130c665408b812a0d92008c31706fe0c1c013800308ae037c2bb808b09b60edc075841f01ae0614008812b01ba404c38f4011804e115c06f83b701d61c840ea80110c35037610382f3041d035e83e805f0b6a013c08687928117009c22b80df0aee0c1c1bf86c10046140413c808b20fa0fec2da810101ae081c2af82b30d91))) (q (q (ReplayFast.packedGroup 6 0x42a035c3ab030200c424b80090c7e0eac035831f02be1f44395873f021706c4879406b83020eac01785e30dc21abc358826907560c7c1a6840d037a1c6428f811d21e6001c03587450e661cac2f690910f4e042c19c854a80130eac1918009023207bc21183ab030205d42f2831f04c20d347cf82be82330eac0c08497110a179418f8635005e43cc2f1800706720e542f5866c80130024045831903020eac132815901aa3e7c4428e38801300240f780c1019502b600380ac822b09f48084097812e3b12089c6cb1d3d0446132808c821f05740c340dd83b207a406181728183001c01a40b7818a001c05b4073820a01f48a180c1000a2e5418380731dd6122400c4073860e03045ca8005018a037405480731969037606081010b420014183819b1bf633fc2578e428183168426d819b09b60014183807d0182014e0878553018a014c06e410f818a435a086c0c5000a3aaa080c5a10d82019207fc0c500ad03f60568d9081f703140568d9281df1a5c16240eb818a1b12072c28f049e086c21b40e380c2340a06bc57d086a10dc22a835881a736dc0638d72819f0eac68040cd8076340a065c0cb0147033400c80a31db6034c7028eb9019e121c76340cf9d723b6c0698e05088a033a069ceb91db6033406b8ec701a600cc5ca802881af033400c80d71a160e8c4428ee102da192407140d780760392066c0d700d33b1c0628edb00d23ae429380e480d3031403480cc81c7038c01940cf818a033a069cec7018a3b6c22180d281cb394407180330b422e543658ea881c7110c211876f01a5028607d80a081c315d438740dd8b7604ca043c0870491000600082ea81b700d435f40d5818a1dca069cec7019f098c76d40cd862205fa051c31101ae3b1c062800301ca2e5405140cb818a035c76340bf861600ca05cc3e310e902de3658e448167069c0df815500bd02ae72a8a531df102965818b54813f3f64755409d86fe37f41838033019e01dc74f85010cae3b1a04bcf8d1d7d023e1b98029018a38045ca8c690065023600280d681130314040c0050cfa3a7a036c0c51d3e001c036407d800a006203cce4900161d1a02bc0051d3d01562e7861080970224762403380963b8c06b8ec3018a054c76c8019006601540e28eb480ab031432e8b9c8067012c77180d71d86054c00c803320c63ad2019c0d71d86012c7718361173e00cc3a0404b80aa0064025802080ab00840cb83d901ae3b0c0e890351dbd01361e68020809743c40c080611a11012606280d71d85011e4c08e4880330064088403f8872101c1a481e90c72033200cc03f0031010e8788020807f074401f403d93b6079201dc001207d0066765803d062200ec5ca80031d923b3c05180431da21b0c03e8dff00324184053847b0196198a021cebb1d921aa448682091fce37fa01ec03d172a3b3a01ecead1d9600f476480c5083a3aec768834f0966312c3948dfe807b18cc7568ecb088600f405b826302ad00f60f48f8d1da208bc27c8eba80772e5476785a3083a00f200ccecf016600640218ec90bb2176a00cc0431d9e00647658ec9088e168c188803b1f1a3b440718ff91d763b3430c838f004100ee2d1831103d241f43908179029a3fe401d8ecc8087031401fc0d71d7500f68c7848f1da1005600a899f133a169c4c24015802a2b7c2d58a9e802b16b45d9400b87423b22000c59306220c5c041800500020bcc11c8169028207f42da80790b5e097c32f8255054620243f68803105a06bc25d814f0f621d82000c593000a0c5c04183110002005401f803d030e05c40c180d302da04e414882010c8e0ac4351825f0cbe011c4048811100a20b400582c1035a02043f6403f802a1654002808306260c5415e8021007e044c08a82df05b60b8c02180490c2a03ac4038829101a208c33581971dc9010e01083170626165418a8787012e126430a84a7098203ac4138829101a1fac333808e807f005418b831301fa01540258005062e020c00a80210b261654188831300020c5402b80a50daa027482d8699026a00342528043007e15cc2a680d508e201340868615015603ac40a881906362082026c317062200042ca831503ce1b3c02688131056207440b831b0345015e18a802105e20c4c2ca82970c2a04aa02ac04b00e2005417a8595000a0c5c04183110626000418a86b30f0e0fc4052809f02c215cc2a7855b044e0b440068471021e1b3c0268817102620ac1dd81a306362072025c005062e020c01083130002165418a804b014a0b6416e82d100ae06ac307841307e2153c026880b0ffa01543f440578626165418a861500ad012e00a853f0f0e001418b808300420c4c0008595062a1a4c252854d00960134086874900af03ac40387e700aa1fea026c6cf01b61762025c8250ffa015c3f44015800a020c1898315004202fc00a81ab034a03ac05c880701de03fc36b81971dcd005605f83170b26000418a804b01ba00f40c381710306034c0b6813905620054046823f009903761898595062a08cc38586850c2a183c3a486ea81a7164c0b883c30305005602580bf000a0c5c041859300020c5400a803d02e2060c09c82010562046200ac59504661c2c34282e50c2a044c00a404b817e001418b80830042164c2ca8001062a191c086818305ea0b8416f804b04661a1482d84a101a6) (ReplayFast.packedGroup 6 0xec0174011804a00ec017801109ce076c887402f960600ba025cee900760e84055400f8086084c007402f8b0a0042007c001008a010c0e0800f043e1a8c00d8e131c423894713825f071613843448ded105a40fa00dc0430622168c00d802f0426443481f8dec805f4434017401b8086168c02281d320e60f24284825d09a2006c802803b043a35b408783cd0d0e39e200dc01b1bd9011608280438002001475e8035003200ec0528e44801f00d40028265001d00d61b9801e80230044731401f800a007c00c803104a23be2018c669041242ec0c480dc803f007c0188251000201841b285a1217619a40c4820901ba343c77485211df500c633e801f8002007c75589811c8a0a0402b8b9500663af4010803107a201a2018c5a3062a041c7fc8d010302026a00fc031003e00cc5ca85a10225007e0008ebd0886007a018c9811c8900ae01581271d8900ae0028e9f172a00cc01580cb09ca155c04f402b8002063a00ecb95017d006e00085a3003a036407980f1036a011400d907c804f155c06540238b420662008c03b1a39003e000803b1c8a3af40528018801334ac69685571a6d000600080050042001c0048001000a03146fe800f1d560044019844d00462e7400c40238002031400480051bfa0044019800f1d56113400fc32300c2033a007c00f00c600142d1918f03d2009c21c8001060e00cc01080c50b16001c04b400f80c600140008021000e00040078005060e00cc03685a3001203146fe809d1d7e07ac0158ec4801f0014000806d0b4602dc01040098be2003c01d80050002002400c80530041003e00280010042031465a80050002003c01a8009003200842f380c50742001c7228ec50e8e01740654009930200040028043019600e400481e90096007c0a18030803f003c2e8801f00f60ed4011404b8002001401c8049001e04040648032809309bc1398e408013003c2e88009003e0a4c07b80e48047003c44080b88013000400280430196003c0808033006a00e4004803104da1b2c515859d09a244d421b800f0ba2122c24a80228087003c27e85a509da13cc1478391092a048c262829e806b162c0078001000a00d424d807709a2010c00c85d100b20cac3b2800903ba032a021c00500020084062845b196900d60028001001e008406280311d3a3a7c02c87710031002600080c519de390c0048e448063000474e800119fa002407f400184ca00c400780010d82168c00890bb02b20c340a480d502b500c600780010d82168c00880c502b2136c0a480e10bf2056c2dc400180220314000867d02b2052421b80d7013216e2011c00f07220f8c01a400180860c5c0018001009200c401140498002003c86580af036d000612880110586136c068800f01da06140248001218501260c2820101ea0aea021c4f709e2010c0ac811b0279010e27f84f7001e00441b285a30d0e1c1c08b816101dd00d60ca84190b6500c618b903f001e432c008867d02b206dc0ad8148803716d4103400186ca00040978148800309440088303018a08c41b285a30b3a04bc0ad801b08ea16e40008124803715d424a82c48023003c00d8072801f003c0888010805f00ec72a4011802209940074011818a0144002803500c200140628d010302010a007c0c5001e00bc1838011000a168c8c7802703d210e40188ebf00923e34025403184a20046062800f005e0c1c0088eff1ebe3d9c028813b011601947b48f6b096e1a24018814280230314007802f002203fc00285a30d9639140508035809a0062008c0c5001e00bc18380351dfa3d840458f63020600447b240358c3202240088307018a022c01a817900be41f40a681e90b62050c0e48f70806b0314878817504de36fa017c00f018a00bc01a807f00d63bf40628eff0c3203ec0cb80950d221a3c2fa409581f6065c0628f0506ba022c781407f805e003c062806b1dd2343c77f85191df901ae1288035805e001400780c5021a3afc7608619006a03140028ec101f60f34030807c806b340406781810bc500be007802f000a019401a8197095600d40cb80c5062e0f34879806b1a5640fc053406b818a1dd4317812080cb003c0628ec101163da402e8f4d0eea1a4473c84a91a6100be00780c5005e3dac2eb8051800a3b02017c00f005e09bc0a1872d03d23e640ba80c3004100be0628dbf21e20f340c08f5300c234da008c0510b46022c008400f81820234007802f00fe17c4032808b00d603f404a8db1020636ba03fc08d01160234007802f062e01fc18387f500d603f40548db107ca462a03fc00f005e00fc062806b01fa025403f81031b6101ae0cb83db0bed00fe33e808c801f003c046402b8ed2168c013400f807e168c183806b004a003c0e0859b231e009c0f481f3087202b47e0802b022a02cc0ae8144815b38dc71d8f8d1c7900ae7488e971f1a3a52007c3c500d600fc2d183070d96001c0948dc5006a003c0158de080d700fc056806b000e3362035c3c50b460c5c365903f15c500fe0178ac8806300fc31e402f806200bc0628317207e001c0694031801200bc0038cd6805f0234056802f0012001c018915519a60d3c0608321087210d427f842105f100c60038ccc805f0c5c0038061207e031c6ba82ef014d00260c083ab00d6002424b831f0bca112c22686dd005e00c4074874f0e56)) (q (ReplayFast.packedGroup 5 0x194c5034019800a33fc0c081f70079004600583df0031002e00d801100fa001400580210b4200cc221876f0039008600080050b52028a00cc0370011004600d800b0022424c002808f0041004600d800b000a004401d83a11f9a0c8c019843900450046000801b001600140518c69006623640bc800502e6062458183a11fea178c87483c70c2e0154726400b8002001405180110002001400c802100522e5401991710016188c2598d031c02187c0fb827f01d60934392400b8002001400c83490016428a010c08d00110046000800501c60014010801100020014010815307ea3b5a012c1530011006e00d8001000a009403e80271c0200ac7518b95006600bc7248273074a05d40bb80611a0600b4010805b017900be012898100f900ae0008005004a01f40138e01028607ac01985a10d96011a013c0270056260400080051d4609bc21c86ab1c92034436582190b3a16840f4803301260244369863901ce0424546402b804e10e435581f70eb626040f281e305561bd2013c001000a125c071401b804a01f4002801b004e1d0c4c080391c8210a436f8674804f009403e801b13020014221803311b205e45ca804902e9006e00d8001004a01f400284450cba16840028b951bf21b2c4c08de8804b00040028245004a07d40664025800209141b9800500f1007e0148008803b098c004401b84c611e40044011800e0022007c50f00130024007800500220944680401180120944000801b002200d400280191d7a007402b401b8002001400d801100ae3aac2d18ebd006a006400f910d052a391419480ca803f00040028ebd006a00ac00c401b84a20022008c1d3001300040078009003e006c77d8d0f1dd20094849860b092e38240088f00804b006c0078d0f003e1644013401b803e00240078005004a006c2c8802700623402013c181074e07d437090f315f62e642f1837b04ba062487483c70da2185c26886110d9a3daa012c001001e31946308d2d1e4206041d384971f6a3fd40ba831f03ea144c29c826d07fa12c47f6401b803e0024007801b1a3a424c1d08ce31f9a34cc8b181988037002401280050036182c1b28032804b007c1d38181001218cc00d9093160607d4152401b800a0d94755401188720662004c01f00120044002867d00420f348a28ec08023168c188800f19a20f347fc8d308013000400780350012020401a801107ca3d4a008c1810102168c00783a70022066c0208dbf016a3daa008c001000a009c75e400f8002003c0218083207e094473a83011df5003e00f80430cfa003c022803b21263c9c1c38e62801f011401280350036003c02580111c26) (q (ReplayFast.packedGroup 4 0x20c001815904ca00340d480110b2242ec334830d05b20264058800f11ca0d1c014815313020f9c1c683830af60a1437b80f90a6a048a007c001001200c4007401184a2163c1038136801f110423c82d6801b0004082800b04a2099412f81590a8a002400686d9002e0424038806f207600c422080151c1a121c789400d810640fc132800f00e200341b8857501bd003e041903f02b2099400984cd06e213d42bf90bb0cd21bc416c817121860214027400b842600c400580610771002e1ea800b217606241dc803b001e004482788d880232c0c72e8e5f0a8a189c004400f9e1e05cc0bc88d91e1a189c00f400b8772018400580bb001e018401d83010002029c746818f05ee0be2005c0010772018401d8189002205dc18082f71ae2029c3b8800b059500461dc8061001f00047838d970ee2007a003c00504a20044007801907aa001c008837301b614b200cc25100220bb403a401184a2041401882651dd63bcc0008eef1dda018468690f3031202ec77a814700124204354400b846a0022002c00b002201f4002806119fe06040b9865307be0092008c00b000a0044213801900023abc01d8e4309ce0cec1ff8008803300040028cff030246941b983bf1d5e2e5400c8dfb0cbe097c2578067103627447218eb9160e0a0c09880871ff2) (ReplayFast.packedGroup 0 0xc00483090001000e01f8001800a001c0ac83af0002002c082825f04a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31919 : (runProg 6 (evenMask 217) (s31919,get4 s31919 0) p31919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31919 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1350 82),Z5540,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2039 48),Z6435,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,Z7220,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4868,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1508,Z5744,Z1508,Z1508⟩,⟨Z2201,Z6600,Z2201,Z2201⟩,⟨(R (R Z3047 u115 115) u121 121),Z7461,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z723,Z5152,Z723,Z723⟩,⟨(R u96 Z1651 96),Z5869,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2340,Z6962,Z2340,Z2340⟩,⟨Z3248,Z7702,Z3248,Z3248⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5373,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1900,(R Z6166 u71 71),Z1900,Z1900⟩,⟨(R u112 Z2479 112),(R Z7098 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3620,Z7821,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4624,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u75 Z1389 75),Z5577,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2076 112),Z6506,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u54 Z2853 54),Z7259,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4932,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5772,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2234 75),Z6648,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3099,Z7580,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5203,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6042,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2362 48),Z6994,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7734,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z5401,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u54 Z1930 54),Z6298,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7127 u71 71),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3741⟩⟩,⟨⟨⟨Z288,Z4755,Z288,Z288⟩,⟨(R u32 Z1426 32),Z5648,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2142,Z6542,Z2142,Z2142⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7412,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5066,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),Z5812,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z6708,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,Z7601,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5258,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1812 u115 115),Z6089,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2407 48),Z7014,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,Z7757,Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1232 96),Z5430,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1974 u118 118),Z6324,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2673,(R Z7145 u71 71),Z2673,Z2673⟩,Z3861⟩⟩,⟨⟨⟨Z353,Z4782,Z353,Z353⟩,⟨(R u21 Z1474 21),Z5715,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2176,Z6573,Z2176,Z2176⟩,⟨(R Z2997 u121 121),Z7443,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z677,Z5107,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2310,Z6907,Z2310,Z2310⟩,⟨Z3190,Z7622,Z3190,Z3190⟩⟩,⟨⟨(R u68 Z1023 68),Z5293,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1848 68),(R Z6132 u71 71),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2457 48),(R Z7050 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3514,Z7784,Z3514,Z3514⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5495,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2004,Z6408,Z2004,Z2004⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7169 u71 71),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4396,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1360,Z5555,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z6439,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2829,Z7239,Z2829,Z2829⟩⟩,⟨⟨Z504,Z4879,Z504,Z504⟩,⟨Z1515,Z5748,Z1515,Z1515⟩,⟨Z2218,Z6608,Z2218,Z2218⟩,⟨Z3054,Z7468,Z3054,Z3054⟩⟩,⟨⟨Z740,Z5173,Z740,Z740⟩,⟨(R u96 Z1655 96),(R Z5883 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2344,Z6968,Z2344,Z2344⟩,⟨Z3252,Z7706,Z3252,Z3252⟩⟩,⟨⟨Z1148,Z5377,Z1148,Z1148⟩,⟨Z1907,Z6190,Z1907,Z1907⟩,⟨(R u112 Z2483 112),(R Z7103 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3658,Z7830,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z262,Z4648,Z262,Z262⟩,⟨Z1399,Z5582,Z1399,Z1399⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6517,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2885,Z7264,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u11 11),Z5028,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1547 96),Z5784,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z6664,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,Z7587,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5221,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z6064,Z1752,Z1752⟩,⟨(R u112 Z2377 112),Z7000,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7740,Z3333,Z3333⟩⟩,⟨⟨(R Z1199 u71 71),Z5409,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u54 Z1936 54),Z6308,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2646,(R Z7131 u71 71),Z2646,Z2646⟩,Z3761⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4760,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1440 96),Z5668,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2151,Z6548,Z2151,Z2151⟩,⟨Z2985,Z7416,Z2985,Z2985⟩⟩,⟨⟨Z654,Z5070,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5816,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),(R Z6886 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3154 u121 121),Z7605,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5262,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z6100,Z1818,Z1818⟩,⟨(R u48 Z2411 48),Z7024,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7766,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1241 96),Z5462,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1978,Z6328,Z1978,Z1978⟩,⟨(R Z2677 u115 115),(R Z7150 u71 71),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3873⟩⟩,⟨⟨⟨Z377,Z4804,Z377,Z377⟩,⟨(R u21 Z1481 21),Z5723,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2180,Z6577,Z2180,Z2180⟩,⟨Z3009,Z7447,Z3009,Z3009⟩⟩,⟨⟨Z694,Z5122,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5853,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,Z6914,Z2314,Z2314⟩,⟨(R Z3208 u118 118),Z7688,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5305,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z1856,(R Z6140 u71 71),Z1856,Z1856⟩,⟨(R u48 Z2462 48),(R Z7071 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,Z7792,Z3564,Z3564⟩⟩,⟨⟨Z1307,Z5501,Z1307,Z1307⟩,⟨Z2015,Z6412,Z2015,Z2015⟩,⟨Z2795,Z7189,Z2795,Z2795⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4528,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1371,Z5562,Z1371,Z1371⟩,⟨(R u112 Z2061 112),Z6446,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2836 u115 115),Z7245,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4897,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1519,Z5757,Z1519,Z1519⟩,⟨Z2226,Z6624,Z2226,Z2226⟩,⟨Z3061,Z7475,Z3061,Z3061⟩⟩,⟨⟨(R Z749 u11 11),Z5184,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5922,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,Z6984,Z2348,Z2348⟩,⟨Z3261,Z7711,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1160 21),Z5387,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1918,Z6202,Z1918,Z1918⟩,⟨(R u113 Z2507 113),(R Z7118 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3686⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4720,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1403 75),Z5603,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2130 u121 121),Z6532,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2892 u118 118),Z7274,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5058,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1557 96),Z5788,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6689,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,Z7591,Z3115,Z3115⟩⟩,⟨⟨(R u82 Z927 82),Z5233,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1763 u66 66),Z6072,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2389 112),Z7005,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7746,Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1209 32),Z5414,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z6312,Z1955,Z1955⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7136 u71 71),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3826⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4764,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1450 96),Z5684,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,Z6556,Z2162,Z2162⟩,⟨Z2989,Z7422,Z2989,Z2989⟩⟩,⟨⟨Z664,Z5083,Z664,Z664⟩,⟨(R u96 Z1599 96),Z5831,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z6892 u71 71),Z2295,Z2295⟩,⟨Z3158,Z7610,Z3158,Z3158⟩⟩,⟨⟨(R Z1014 u4 4),Z5266,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1824,(R Z6111 u71 71),Z1824,Z1824⟩,⟨(R u112 Z2430 112),Z7035,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,Z7774,Z3456,Z3456⟩⟩,⟨⟨(R u96 Z1247 96),Z5474,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,Z6337,Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R Z7155 u71 71),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4811,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1485,Z5731,Z1485,Z1485⟩,⟨Z2184,Z6586,Z2184,Z2184⟩,⟨(R (R Z3022 u57 57) u187 187),Z7452,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z705,Z5140,Z705,Z705⟩,⟨(R u96 Z1643 96),Z5858,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z6935,Z2326,Z2326⟩,⟨Z3225,Z7693,Z3225,Z3225⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5310,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1865,(R Z6154 u71 71),Z1865,Z1865⟩,⟨(R u48 Z2471 48),(R Z7075 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩,⟨⟨(R u82 Z1335 82),Z5507,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R Z2025 u71 71),Z6416,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7196,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4592,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1381 u11 11),Z5569,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2070 112),Z6498,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u54 Z2841 54),Z7254,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u75 Z548 75),Z4904,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1523 32),Z5764,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2230 75),Z6632,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3077,Z7486,Z3077,Z3077⟩⟩,⟨⟨Z777,Z5189,Z777,Z777⟩,⟨Z1712,Z5951,Z1712,Z1712⟩,⟨(R u48 Z2352 48),Z6989,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7719,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1167,Z5394,Z1167,Z1167⟩,⟨Z1923,Z6224,Z1923,Z1923⟩,⟨(R u113 Z2550 113),(R Z7122 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩,⟨⟨⟨Z281,Z4749,Z281,Z281⟩,⟨Z1413,Z5624,Z1413,Z1413⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨Z2962,Z7281,Z2962,Z2962⟩⟩,⟨⟨Z628,Z5062,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5807,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z6696,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7596,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5243,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u3 Z1774 3),Z6078,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2403 48),Z7009,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7751,Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1218 32),Z5422,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z6316,Z1968,Z1968⟩,⟨Z2669,(R Z7141 u71 71),Z2669,Z2669⟩,Z3832⟩⟩,⟨⟨⟨Z310,Z4773,Z310,Z310⟩,⟨(R u96 Z1457 96),Z5707,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2169,Z6564,Z2169,Z2169⟩,⟨(R Z2993 u121 121),Z7438,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z5101,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5835,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z6897 u71 71),Z2305,Z2305⟩,⟨(R u54 Z3167 54),Z7615,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5280,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨(R Z1844 u4 4),(R Z6119 u71 71),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2434 112),(R Z7044 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7779,Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5479,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1993,Z6344,Z1993,Z1993⟩,⟨(R u54 Z2749 54),(R Z7160 u71 71),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3881⟩⟩,⟨⟨⟨Z472,Z4851,Z472,Z472⟩,⟨Z1499,Z5739,Z1499,Z1499⟩,⟨Z2188,Z6593,Z2188,Z2188⟩,⟨Z3032,Z7457,Z3032,Z3032⟩⟩,⟨⟨Z718,Z5144,Z718,Z718⟩,⟨(R u96 Z1647 96),Z5864,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2333,Z6944,Z2333,Z2333⟩,⟨Z3233,Z7697,Z3233,Z3233⟩⟩,⟨⟨Z1095,Z5360,Z1095,Z1095⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6159 u71 71),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2475 112),(R Z7080 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,Z7813,Z3616,Z3616⟩⟩,⟨⟨(R u82 Z1342 82),Z5529,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R Z2029 u71 71),Z6424,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2815,Z7216,Z2815,Z2815⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4288,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u82 Z1351 82),Z5541,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2041 48),Z6436,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,Z7224,Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4871,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1511,Z5745,Z1511,Z1511⟩,⟨Z2203,Z6602,Z2203,Z2203⟩,⟨(R (R Z3049 u115 115) u121 121),Z7462,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z724,Z5160,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5870,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2341,Z6964,Z2341,Z2341⟩,⟨Z3249,Z7703,Z3249,Z3249⟩⟩,⟨⟨(R u82 Z1133 82),Z5374,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1901,(R Z6168 u71 71),Z1901,Z1901⟩,⟨(R u112 Z2480 112),(R Z7099 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3652,Z7822,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u85 85),Z4628,(R (R Z244 u71 71) u85 85),(R (R Z244 u71 71) u85 85)⟩,⟨(R u75 Z1394 75),Z5579,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,⟨Z2865,Z7261,Z2865,Z2865⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4933,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1534 32),Z5775,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2235 75),Z6652,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3100,Z7581,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5211,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6050,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2364 48),Z6995,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7735,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1196 u85 85),Z5404,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1931,Z6299,Z1931,Z1931⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7128 u71 71),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3758⟩⟩,⟨⟨⟨Z289,Z4756,Z289,Z289⟩,⟨(R u32 Z1430 32),Z5649,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2144,Z6543,Z2144,Z2144⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7413,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z646,Z5067,Z646,Z646⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z6710,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3151,Z7602,Z3151,Z3151⟩⟩,⟨⟨Z967,Z5259,Z967,Z967⟩,⟨(R (R Z1814 u67 67) u115 115),Z6092,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),Z7019,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,Z7758,Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1235 96),Z5453,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1975 u118 118),Z6325,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2674,(R Z7146 u71 71),Z2674,Z2674⟩,Z3862⟩⟩,⟨⟨⟨Z356,Z4799,Z356,Z356⟩,⟨Z1476,Z5716,Z1476,Z1476⟩,⟨Z2177,Z6574,Z2177,Z2177⟩,⟨Z2999,Z7444,Z2999,Z2999⟩⟩,⟨⟨Z678,Z5110,Z678,Z678⟩,⟨(R u96 Z1608 96),Z5849,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2311,Z6908,Z2311,Z2311⟩,⟨Z3191,Z7627,Z3191,Z3191⟩⟩,⟨⟨(R u68 Z1025 68),Z5298,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1851 68),(R Z6134 u71 71),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2458 48),(R Z7051 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,Z7785,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5496,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2006,Z6409,Z2006,Z2006⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7170 u71 71),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4404,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1362,Z5557,Z1362,Z1362⟩,⟨(R u48 Z2048 48),Z6440,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,Z7241,Z2833,Z2833⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4881,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z5749,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2219 75),Z6616,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3055,Z7471,Z3055,Z3055⟩⟩,⟨⟨(R Z745 u11 11),Z5178,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1656 96),Z5887,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2345,Z6970,Z2345,Z2345⟩,⟨Z3255,Z7708,Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1149 21),Z5380,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1911,Z6196,Z1911,Z1911⟩,⟨(R u112 Z2484 112),(R Z7104 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3660,Z7831,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z263,Z4656,Z263,Z263⟩,⟨(R u75 Z1400 75),Z5583,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6520,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2887 u118 118),Z7265,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5053,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5785,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6668,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,Z7588,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z920 82),Z5224,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1760 u66 66),Z6066,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,Z7741,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5410,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u54 Z1943 54),Z6309,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2647,(R Z7133 u71 71),Z2647,Z2647⟩,Z3762⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4761,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1444 96),Z5669,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2153,Z6553,Z2153,Z2153⟩,⟨Z2986,Z7417,Z2986,Z2986⟩⟩,⟨⟨Z658,Z5071,Z658,Z658⟩,⟨(R u32 Z1580 32),Z5819,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z6888 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3155,Z7606,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5263,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1819,(R Z6102 u71 71),Z1819,Z1819⟩,⟨(R Z2427 u175 175),Z7026,(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3451,Z7769,Z3451,Z3451⟩⟩,⟨⟨(R u96 Z1242 96),Z5464,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1980,Z6333,Z1980,Z1980⟩,⟨(R Z2678 u115 115),(R Z7151 u71 71),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3874⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4805,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1482,Z5724,Z1482,Z1482⟩,⟨Z2181,Z6578,Z2181,Z2181⟩,⟨Z3018,Z7449,Z3018,Z3018⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨(R u32 Z1631 32),Z5855,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2315,Z6915,Z2315,Z2315⟩,⟨(R Z3210 u118 118),Z7689,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u82 Z1030 82),Z5306,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u68 Z1857 68),(R Z6142 u71 71),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2465 48),(R Z7072 u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3572,Z7793,Z3572,Z3572⟩⟩,⟨⟨Z1317,Z5502,Z1317,Z1317⟩,⟨Z2017,Z6413,Z2017,Z2017⟩,⟨Z2796,Z7192,Z2796,Z2796⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4536,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1373,Z5563,Z1373,Z1373⟩,⟨(R u112 Z2064 112),Z6493,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2838 u115 115),Z7248,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4899,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5758,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,Z6626,Z2227,Z2227⟩,⟨Z3073,Z7476,Z3073,Z3073⟩⟩,⟨⟨(R u75 Z762 75),Z5185,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5930,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),Z6985,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,Z7712,Z3262,Z3262⟩⟩,⟨⟨(R u21 Z1161 21),Z5388,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1919,Z6208,Z1919,Z1919⟩,⟨(R u113 Z2509 113),(R Z7119 u71 71),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3688⟩⟩,⟨⟨⟨Z275,Z4732,Z275,Z275⟩,⟨(R u75 Z1405 75),Z5608,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6533,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2946,Z7276,Z2946,Z2946⟩⟩,⟨⟨Z618,Z5059,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5792,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6690,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z7593,Z3121,Z3121⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5234,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z7006,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,Z7747,Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1210 32),Z5415,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,Z6313,Z1957,Z1957⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7137 u71 71),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3829⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4766,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1451 96),Z5702,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,Z6558,Z2164,Z2164⟩,⟨Z2990,Z7434,Z2990,Z2990⟩⟩,⟨⟨(R Z665 u73 73),Z5091,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z5832,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2300,(R Z6893 u71 71),Z2300,Z2300⟩,⟨(R u54 Z3163 54),Z7611,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5267,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1832,(R Z6112 u71 71),Z1832,Z1832⟩,⟨(R u112 Z2431 112),(R Z7038 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3458,Z7775,Z3458,Z3458⟩⟩,⟨⟨Z1254,Z5475,Z1254,Z1254⟩,⟨Z1990,Z6338,Z1990,Z1990⟩,⟨(R u113 Z2724 113),(R Z7156 u71 71),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4817,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u21 Z1486 21),Z5733,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2185,Z6588,Z2185,Z2185⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7453,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z706,Z5141,Z706,Z706⟩,⟨(R u96 Z1644 96),Z5859,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,Z6937,Z2327,Z2327⟩,⟨Z3226,Z7694,Z3226,Z3226⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5312,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1871,(R Z6156 u71 71),Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R Z7076 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3596,Z7800,Z3596,Z3596⟩⟩,⟨⟨(R u82 Z1338 82),Z5508,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R Z2026 u71 71),Z6418,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7198,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4596,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1383 u11 11),Z5571,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2071 112),Z6500,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u54 Z2843 54),Z7255,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u75 Z557 75),Z4910,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1530 32),Z5765,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2231 75),Z6640,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3078,Z7487,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5191,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,(R Z6029 u71 71),Z1723,Z1723⟩,⟨(R u48 Z2359 48),Z6991,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7727,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1173,Z5395,Z1173,Z1173⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u113 Z2551 113),(R Z7124 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩,⟨⟨⟨Z282,Z4751,Z282,Z282⟩,⟨(R u32 Z1419 32),Z5628,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,Z6538,Z2138,Z2138⟩,⟨Z2965,Z7287,Z2965,Z2965⟩⟩,⟨⟨Z634,Z5063,Z634,Z634⟩,⟨Z1570,Z5808,Z1570,Z1570⟩,⟨(R u48 Z2261 48),Z6698,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7597,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R u3 Z1783 3),Z6079,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2404 48),Z7010,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7752,Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1219 32),Z5423,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1971 u118 118),Z6318,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2670,(R Z7142 u71 71),Z2670,Z2670⟩,Z3858⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4775,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1458 96),Z5708,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2170,Z6568,Z2170,Z2170⟩,⟨(R Z2994 u121 121),Z7440,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z5103,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5836,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2306,(R Z6898 u71 71),Z2306,Z2306⟩,⟨(R u54 Z3175 54),Z7617,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u82 Z1019 82),Z5287,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1845,(R Z6120 u71 71),Z1845,Z1845⟩,⟨(R u112 Z2435 112),(R Z7045 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7780,Z3467,Z3467⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5480,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1996,Z6346,Z1996,Z1996⟩,⟨(R u54 Z2750 54),(R Z7161 u71 71),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3882⟩⟩,⟨⟨⟨Z475,Z4854,Z475,Z475⟩,⟨Z1502,Z5741,Z1502,Z1502⟩,⟨Z2189,Z6595,Z2189,Z2189⟩,⟨Z3035,Z7458,Z3035,Z3035⟩⟩,⟨⟨Z719,Z5145,Z719,Z719⟩,⟨(R u96 Z1648 96),Z5865,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,Z6945,Z2335,Z2335⟩,⟨Z3234,Z7698,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1098 21),Z5368,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6160 u71 71),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2476 112),(R Z7081 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,Z7816,Z3617,Z3617⟩⟩,⟨⟨Z1343,Z5534,Z1343,Z1343⟩,⟨(R u48 Z2032 48),Z6428,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2816,Z7217,Z2816,Z2816⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4344,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u82 Z1353 82),Z5551,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2044 48),Z6437,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2827,Z7226,Z2827,Z2827⟩⟩,⟨⟨Z497,Z4875,Z497,Z497⟩,⟨(R Z1513 u85 85),Z5746,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R Z2214 u11 11),Z6604,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7465,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z738,Z5164,Z738,Z738⟩,⟨(R u96 Z1653 96),Z5871,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,Z6965,Z2342,Z2342⟩,⟨Z3250,Z7704,Z3250,Z3250⟩⟩,⟨⟨(R u82 Z1138 82),Z5375,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1905,Z6174,Z1905,Z1905⟩,⟨(R u112 Z2481 112),(R Z7100 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3654,Z7827,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,Z4632,Z247,Z247⟩,⟨Z1397,Z5580,Z1397,Z1397⟩,⟨Z2084,Z6509,Z2084,Z2084⟩,⟨Z2873,Z7262,Z2873,Z2873⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4935,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5776,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,⟨Z3101,Z7582,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5217,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z6052,Z1749,Z1749⟩,⟨(R u112 Z2375 112),Z6997,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7737,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z5405,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u54 Z1932 54),Z6300,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2628,(R Z7129 u71 71),Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨Z293,Z4757,Z293,Z293⟩,⟨(R u32 Z1431 32),Z5652,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2145,Z6544,Z2145,Z2145⟩,⟨Z2983,Z7414,Z2983,Z2983⟩⟩,⟨⟨Z647,Z5068,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z6712,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3152 u121 121),Z7603,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5260,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6096,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2409 48),Z7020,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,Z7763,Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1236 96),Z5455,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1976 u118 118),Z6326,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2675 u115 115),(R Z7148 u71 71),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨Z357,Z4800,Z357,Z357⟩,⟨(R u21 Z1477 21),Z5720,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2178,Z6575,Z2178,Z2178⟩,⟨Z3005,Z7445,Z3005,Z3005⟩⟩,⟨⟨Z679,Z5111,Z679,Z679⟩,⟨Z1624,Z5850,Z1624,Z1624⟩,⟨Z2312,Z6909,Z2312,Z2312⟩,⟨(R Z3205 u118 118),Z7628,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5303,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨(R u68 Z1853 68),(R Z6136 u71 71),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2460 48),(R Z7052 u71 71),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3536,Z7786,Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5497,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2009,Z6410,Z2009,Z2009⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7171 u71 71),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4484,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1364,Z5558,Z1364,Z1364⟩,⟨(R u48 Z2050 48),Z6442,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2834 u115 115),Z7242,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4887,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1517 u85 85),Z5750,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2223,Z6618,Z2223,Z2223⟩,⟨Z3056,Z7472,Z3056,Z3056⟩⟩,⟨⟨(R Z746 u11 11),Z5179,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1657 96),Z5895,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2346,Z6982,Z2346,Z2346⟩,⟨Z3258,Z7709,Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1151 21),Z5381,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1912,Z6198,Z1912,Z1912⟩,⟨(R u112 Z2485 112),(R Z7105 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3680,Z7837,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z267,Z4664,Z267,Z267⟩,⟨Z1401,Z5585,Z1401,Z1401⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6524,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2888 u118 118),Z7268,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z591 u4 4),Z5056,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1549 96),Z5786,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6670,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z7589,Z3108,Z3108⟩⟩,⟨⟨(R u82 Z922 82),Z5230,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1761 u66 66),Z6068,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2386 112),Z7002,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,Z7742,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1203 32),Z5411,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z6310,Z1951,Z1951⟩,⟨Z2648,(R Z7134 u71 71),Z2648,Z2648⟩,Z3763⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4762,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1445 96),Z5679,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨Z2987,Z7419,Z2987,Z2987⟩⟩,⟨⟨Z659,Z5072,Z659,Z659⟩,⟨(R u32 Z1581 32),Z5825,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),(R Z6890 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3156 u121 121),Z7608,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z989,Z5264,Z989,Z989⟩,⟨Z1820,(R Z6109 u71 71),Z1820,Z1820⟩,⟨(R u112 Z2428 112),Z7031,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7772,Z3452,Z3452⟩⟩,⟨⟨(R u96 Z1244 96),Z5467,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1981,Z6334,Z1981,Z1981⟩,⟨(R Z2679 u115 115),(R Z7152 u71 71),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3875⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4806,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u21 Z1483 21),Z5727,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2182,Z6579,Z2182,Z2182⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7450,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z697,Z5138,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5856,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2318,Z6916,Z2318,Z2318⟩,⟨Z3211,Z7690,Z3211,Z3211⟩⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5308,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨(R u68 Z1859 68),(R Z6144 u71 71),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2466 48),(R Z7073 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3589,Z7794,Z3589,Z3589⟩⟩,⟨⟨Z1326,Z5504,Z1326,Z1326⟩,⟨Z2020,Z6414,Z2020,Z2020⟩,⟨Z2797,Z7193,Z2797,Z2797⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4560,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z6495,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2839 u115 115),Z7249,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z4900,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1521 32),Z5759,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2228 75),Z6628,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3074,Z7483,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z769 75),Z5186,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5942,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),Z6986,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7715,Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1163 21),Z5389,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1920,Z6212,Z1920,Z1920⟩,⟨(R u113 Z2516 113),(R Z7120 u71 71),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩,⟨⟨⟨Z276,Z4733,Z276,Z276⟩,⟨(R u75 Z1406 75),Z5621,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6534,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2958,Z7277,Z2958,Z2958⟩⟩,⟨⟨Z621,Z5060,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5798,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6691,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7594,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5236,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1770,Z6076,Z1770,Z1770⟩,⟨Z2399,Z7007,Z2399,Z2399⟩,⟨Z3393,Z7748,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,Z6314,Z1959,Z1959⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7138 u71 71),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3830⟩⟩,⟨⟨⟨Z308,Z4767,Z308,Z308⟩,⟨(R u96 Z1452 96),Z5703,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2166,Z6560,Z2166,Z2166⟩,⟨Z2991,Z7435,Z2991,Z2991⟩⟩,⟨⟨(R Z666 u73 73),Z5097,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z5833,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2302,(R Z6894 u71 71),Z2302,Z2302⟩,⟨Z3165,Z7612,Z3165,Z3165⟩⟩,⟨⟨(R u82 Z1016 82),Z5272,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1840 u4 4),(R Z6117 u71 71),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2432 112),(R Z7040 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7776,Z3460,Z3460⟩⟩,⟨⟨Z1255,Z5476,Z1255,Z1255⟩,⟨Z1991,Z6340,Z1991,Z1991⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7157 u71 71),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3879⟩⟩,⟨⟨⟨Z459,Z4821,Z459,Z459⟩,⟨Z1489,Z5734,Z1489,Z1489⟩,⟨Z2186,Z6590,Z2186,Z2186⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7454,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z714,Z5142,Z714,Z714⟩,⟨(R u96 Z1645 96),Z5862,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2329,Z6939,Z2329,Z2329⟩,⟨Z3228,Z7695,Z3228,Z3228⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5353,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1873,(R Z6157 u71 71),Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R Z7078 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,Z7801,Z3614,Z3614⟩⟩,⟨⟨Z1339,Z5513,Z1339,Z1339⟩,⟨(R Z2027 u71 71),Z6420,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7199,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4604,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1385 u11 11),Z5574,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2073 112),Z6504,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u54 Z2844 54),Z7257,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4916,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5770,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z6643,Z2232,Z2232⟩,⟨Z3080,Z7578,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5192,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6032 u71 71),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2360 48),Z6992,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7731,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1181,Z5399,Z1181,Z1181⟩,⟨(R u54 Z1927 54),Z6228,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7125 u71 71),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3738⟩⟩,⟨⟨⟨Z283,Z4753,Z283,Z283⟩,⟨(R u32 Z1420 32),Z5643,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2139,Z6540,Z2139,Z2139⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7288,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5064,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1572,Z5809,Z1572,Z1572⟩,⟨(R u112 Z2269 112),Z6700,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,Z7598,Z3133,Z3133⟩⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6080,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2405 48),Z7012,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7753,Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1221 32),Z5427,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,Z6320,Z1972,Z1972⟩,⟨Z2671,(R Z7143 u71 71),Z2671,Z2671⟩,Z3859⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4779,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1466,Z5712,Z1466,Z1466⟩,⟨Z2171,Z6570,Z2171,Z2171⟩,⟨(R Z2995 u121 121),Z7441,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5837,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2307,(R Z6899 u71 71),Z2307,Z2307⟩,⟨(R u54 Z3176 54),Z7619,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u68 Z1021 68),Z5288,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1846,(R Z6126 u71 71),Z1846,Z1846⟩,⟨(R u112 Z2436 112),(R Z7046 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,Z7781,Z3510,Z3510⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5484,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2001,Z6348,Z2001,Z2001⟩,⟨(R u54 Z2754 54),(R Z7162 u71 71),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3883⟩⟩,⟨⟨⟨Z478,Z4857,Z478,Z478⟩,⟨Z1504,Z5742,Z1504,Z1504⟩,⟨Z2192,Z6596,Z2192,Z2192⟩,⟨Z3044,Z7459,Z3044,Z3044⟩⟩,⟨⟨Z720,Z5146,Z720,Z720⟩,⟨(R u96 Z1649 96),Z5866,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,Z6960,Z2338,Z2338⟩,⟨Z3235,Z7699,Z3235,Z3235⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5371,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6162 u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),(R Z7096 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3618,Z7819,Z3618,Z3618⟩⟩,⟨⟨(R u82 Z1347 82),Z5537,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2035 48),Z6433,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2817,Z7218,Z2817,Z2817⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4392,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1356,Z5552,Z1356,Z1356⟩,⟨(R u48 Z2045 48),Z6438,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2828,Z7238,Z2828,Z2828⟩⟩,⟨⟨Z501,Z4878,Z501,Z501⟩,⟨(R Z1514 u85 85),Z5747,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨Z3052,Z7466,Z3052,Z3052⟩⟩,⟨⟨Z739,Z5167,Z739,Z739⟩,⟨(R u96 Z1654 96),Z5872,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2343,Z6967,Z2343,Z2343⟩,⟨Z3251,Z7705,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5376,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1906,Z6182,Z1906,Z1906⟩,⟨(R u112 Z2482 112),(R Z7101 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3656,Z7828,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,Z4640,Z261,Z261⟩,⟨(R u75 Z1398 75),Z5581,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6512,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2876,Z7263,Z2876,Z2876⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5779,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,⟨Z3103,Z7585,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5220,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1750,Z6062,Z1750,Z1750⟩,⟨(R u112 Z2376 112),Z6998,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5408,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u54 Z1934 54),Z6306,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2645,(R Z7130 u71 71),Z2645,Z2645⟩,Z3760⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4759,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1432 32),Z5658,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2146,Z6546,Z2146,Z2146⟩,⟨Z2984,Z7415,Z2984,Z2984⟩⟩,⟨⟨Z652,Z5069,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5815,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),(R Z6884 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3153 u121 121),Z7604,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5261,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6098,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),Z7023,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1238 96),Z5459,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z6327,Z1977,Z1977⟩,⟨(R Z2676 u115 115),(R Z7149 u71 71),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3864⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4802,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u21 Z1480 21),Z5722,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2179,Z6576,Z2179,Z2179⟩,⟨Z3006,Z7446,Z3006,Z3006⟩⟩,⟨⟨Z693,Z5116,Z693,Z693⟩,⟨(R u32 Z1628 32),Z5852,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,Z6913,Z2313,Z2313⟩,⟨(R Z3206 u118 118),Z7629,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u82 Z1028 82),Z5304,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u68 Z1854 68),(R Z6138 u71 71),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2461 48),(R Z7069 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,Z7791,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5499,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2014,Z6411,Z2014,Z2014⟩,⟨Z2787,(R Z7172 u71 71),Z2787,Z2787⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4512,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1369,Z5561,Z1369,Z1369⟩,⟨(R u112 Z2058 112),Z6444,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2835 u115 115),Z7244,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z4896,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1518 u85 85),Z5751,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u75 Z2224 75),Z6620,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3060,Z7473,Z3060,Z3060⟩⟩,⟨⟨(R Z747 u11 11),Z5183,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1658 96),Z5914,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2347,Z6983,Z2347,Z2347⟩,⟨Z3260,Z7710,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1152 21),Z5386,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1917,Z6200,Z1917,Z1917⟩,⟨(R u112 Z2487 112),(R Z7106 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4716,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1402 75),Z5586,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2110,Z6528,Z2110,Z2110⟩,⟨(R Z2890 u118 118),Z7269,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5057,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1556 96),Z5787,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6672,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z7590,Z3109,Z3109⟩⟩,⟨⟨(R u82 Z924 82),Z5231,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1762 u66 66),Z6070,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2387 112),Z7003,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,Z7745,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1206 32),Z5413,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,Z6311,Z1954,Z1954⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7135 u71 71),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3764⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4763,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z5681,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2159,Z6555,Z2159,Z2159⟩,⟨Z2988,Z7420,Z2988,Z2988⟩⟩,⟨⟨Z660,Z5077,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5827,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6891 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u121 121),Z7609,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5265,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1821,(R Z6110 u71 71),Z1821,Z1821⟩,⟨(R u112 Z2429 112),Z7034,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7773,Z3455,Z3455⟩⟩,⟨⟨(R u96 Z1245 96),Z5473,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1988,Z6336,Z1988,Z1988⟩,⟨(R u113 Z2718 113),(R Z7154 u71 71),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4808,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u21 Z1484 21),Z5728,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7451,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z702,Z5139,Z702,Z702⟩,⟨(R u32 Z1642 32),Z5857,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2319,Z6933,Z2319,Z2319⟩,⟨Z3222,Z7691,Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1044 21),Z5309,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u68 Z1860 68),(R Z6148 u71 71),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2467 48),(R Z7074 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩,⟨⟨(R Z1333 u18 18),Z5505,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2024,Z6415,Z2024,Z2024⟩,⟨Z2807,Z7195,Z2807,Z2807⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4572,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1378,Z5568,Z1378,Z1378⟩,⟨(R u112 Z2067 112),Z6496,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z7251,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z545 75),Z4903,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z5760,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,Z6630,Z2229,Z2229⟩,⟨Z3075,Z7484,Z3075,Z3075⟩⟩,⟨⟨(R Z774 u71 71),Z5188,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5946,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),Z6988,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7717,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1164 21),Z5393,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1922,Z6218,Z1922,Z1922⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7121 u71 71),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3710⟩⟩,⟨⟨⟨Z277,Z4736,Z277,Z277⟩,⟨Z1408,Z5622,Z1408,Z1408⟩,⟨(R (R Z2135 u73 73) u121 121),Z6535,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2959,Z7279,Z2959,Z2959⟩⟩,⟨⟨Z622,Z5061,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5803,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6692,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7595,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5242,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u3 Z1772 3),Z6077,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2402 48),Z7008,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7750,Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,Z6315,Z1963,Z1963⟩,⟨Z2668,(R Z7139 u71 71),Z2668,Z2668⟩,Z3831⟩⟩,⟨⟨⟨Z309,Z4769,Z309,Z309⟩,⟨(R u96 Z1456 96),Z5704,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2167,Z6562,Z2167,Z2167⟩,⟨Z2992,Z7437,Z2992,Z2992⟩⟩,⟨⟨(R Z667 u73 73),Z5100,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5834,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,(R Z6895 u71 71),Z2304,Z2304⟩,⟨(R u54 Z3166 54),Z7614,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u82 Z1017 82),Z5277,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1843 u4 4),(R Z6118 u71 71),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2433 112),(R Z7043 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,Z7778,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5478,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1992,Z6342,Z1992,Z1992⟩,⟨(R u54 Z2748 54),(R Z7159 u71 71),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3880⟩⟩,⟨⟨⟨Z471,Z4850,Z471,Z471⟩,⟨Z1498,Z5738,Z1498,Z1498⟩,⟨Z2187,Z6592,Z2187,Z2187⟩,⟨Z3031,Z7455,Z3031,Z3031⟩⟩,⟨⟨Z715,Z5143,Z715,Z715⟩,⟨(R u96 Z1646 96),Z5863,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,Z6940,Z2332,Z2332⟩,⟨Z3229,Z7696,Z3229,Z3229⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5359,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6158 u71 71),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2474 112),(R Z7079 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,Z7802,Z3615,Z3615⟩⟩,⟨⟨(R u82 Z1341 82),Z5526,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R Z2028 u71 71),Z6422,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7200,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z4620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,Z5576,Z1388,Z1388⟩,⟨(R u112 Z2074 112),Z6505,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u54 Z2852 54),Z7258,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4926,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5771,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2233 75),Z6644,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3086,Z7579,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5197,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6041,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2361 48),Z6993,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7733,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1192,Z5400,Z1192,Z1192⟩,⟨Z1929,Z6297,Z1929,Z1929⟩,⟨(R u113 Z2556 113),(R Z7126 u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩⟩,⟨⟨⟨Z287,Z4754,Z287,Z287⟩,⟨(R u32 Z1425 32),Z5647,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,Z6541,Z2141,Z2141⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7291,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5065,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z5811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z6704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3146,Z7599,Z3146,Z3146⟩⟩,⟨⟨(R u3 Z953 3),Z5256,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1796,Z6088,Z1796,Z1796⟩,⟨(R u48 Z2406 48),Z7013,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,Z7755,Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1229 96),Z5429,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1973 u118 118),Z6322,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2672,(R Z7144 u71 71),Z2672,Z2672⟩,Z3860⟩⟩,⟨⟨⟨Z320,Z4780,Z320,Z320⟩,⟨(R u21 Z1471 21),Z5713,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2172,Z6572,Z2172,Z2172⟩,⟨(R Z2996 u121 121),Z7442,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z676,Z5106,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5847,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2308,(R Z6900 u71 71),Z2308,Z2308⟩,⟨Z3181,Z7620,Z3181,Z3181⟩⟩,⟨⟨Z1022,Z5290,Z1022,Z1022⟩,⟨Z1847,(R Z6130 u71 71),Z1847,Z1847⟩,⟨(R u112 Z2437 112),(R Z7049 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3512,Z7783,Z3512,Z3512⟩⟩,⟨⟨Z1281,Z5487,Z1281,Z1281⟩,⟨Z2002,Z6406,Z2002,Z2002⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7167 u71 71),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4858,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1505,Z5743,Z1505,Z1505⟩,⟨Z2197,Z6598,Z2197,Z2197⟩,⟨(R (R Z3046 u115 115) u121 121),Z7460,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z721,Z5147,Z721,Z721⟩,⟨(R u96 Z1650 96),Z5867,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2339,Z6961,Z2339,Z2339⟩,⟨Z3236,Z7701,Z3236,Z3236⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5372,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1899,(R Z6164 u71 71),Z1899,Z1899⟩,⟨(R u112 Z2478 112),(R Z7097 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3619,Z7820,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1348 82),Z5538,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2038 48),Z6434,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,Z7219,Z2821,Z2821⟩,Z4240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31919 ok31919)
