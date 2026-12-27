import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s33738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 1044936280432255142) (lf 9297870667660967264284) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1026937276696404100) (lf 9372026969911710318676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139654084542638) (lf 8560027917512914272268) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1378131176279400482) (lf 7379472335485979164702) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 747686058359308302) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371592886) (lf 9002893891570336563214) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5838921753) (lf 6715371526736136437776) (lf 5838921753) (lf 5838921753)) (node (lf 3825655849) (lf 7822239234749645635624) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 1107976778603741222) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 91270471270436) (lf 1056895) (lf 1056895))) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 882795691481792520) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 6862972507520915324956) (lf 11611185293) (lf 11611185293)) (node (lf 15638012101) (lf 137449759055994) (lf 15638012101) (lf 15638012101)) (node (lf 16846315699) (lf 9076599801972504543244) (lf 16846315699) (lf 16846315699))) (node (node (lf 96217938911367) (lf 981863889644052496) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538661834789) (lf 7527109338470707314718) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954113170) (lf 1125988427059118094) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445854497302006923448) (lf 9224470993237368012814) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 7896107275837910876200) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356763) (lf 1126007669787672644) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 9224317882944665042980) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 7896026202248525037592) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 1044932977064558600) (lf 2105561) (lf 2105561)) (node (lf 3440941) (lf 9076897070334237114436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 9297996768450533867548) (lf 11879702695) (lf 11879702695)) (node (lf 5436448837) (lf 141303619682312) (lf 5436448837) (lf 5436448837)) (node (lf 139104933028021) (lf 9224479999337111142412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 936836693155233932) (lf 1144014369366392867) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443154611) (lf 8043699237328807100446) (lf 16443154611) (lf 16443154611)) (node (lf 14564368581) (lf 1157559254988521498) (lf 14564368581) (lf 14564368581)) (node (lf 140204578660539) (lf 7231925402294775332890) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981886983952629915) (lf 7822131139562495524888) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107355) (lf 9150566937645734903848) (lf 12685107355) (lf 12685107355)) (node (lf 8389369933) (lf 639588113840177160) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 7748515307749944885286) (lf 3293453) (lf 3293453))) (node (node (lf 100617059377319) (lf 9371846792941266337816) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564861) (lf 8043699252721969889338) (lf 1564861) (lf 1564861)) (node (lf 1908841) (lf 15570108424) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 42334217707533) (lf 3342711) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9372062967922403770396) (lf 3288670225) (lf 3288670225)) (node (lf 1712335) (lf 945844441829752844) (lf 1712335) (lf 1712335)) (node (lf 69827109511223) (lf 7748380186566983991310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295474329) (lf 5829855753602429288464) (lf 14295474329) (lf 14295474329)) (node (lf 7986405415) (lf 7379481348182792060968) (lf 7986405415) (lf 7986405415)) (node (lf 1777753) (lf 11007172644) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 9076743924857162055706) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080595983) (lf 7895963151853741735960) (lf 2080595983) (lf 2080595983)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 945833992576417800) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 137450094542886) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241161) (lf 9372062965723380514840) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 78074720927756) (lf 132506789159081) (lf 132506789159081)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 12483674284) (lf 6641584557038233780252) (lf 12483674284) (lf 12483674284)) (node (lf 14430052487) (lf 9372081014206750490710) (lf 14430052487) (lf 14430052487)) (node (lf 13577380161131920359472) (lf 9224110704167666089996) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213615283) (lf 6862972508620426952734) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 1157522970298957838) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393785) (lf 115458251046926) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 152837888065560) (lf 7527091316375616405520) (lf 152837888065560) (lf 152837888065560)) (node (lf 3825639449) (lf 9150404808059149271080) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 945853789087875122) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 7231925407792333471780) (lf 2105599) (lf 2105599))) (node (node (lf 1319065) (lf 9150368770466037219352) (lf 1319065) (lf 1319065)) (node (lf 4228341791) (lf 8043681235024925491252) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 1107975676205760520) (lf 1056857) (lf 1056857)) (node (lf 3162407) (lf 9224480020227832070194) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 1044953874766045380) (lf 90170758299656) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 68727597867093) (lf 107761535320076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354318991) (lf 981870486713819164) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93091568025198314593337380) (lf 8043618172535514284062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 747686059164614682) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 7748371185964799000602) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426501156891) (lf 7895909108658213191704) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064487963) (lf 9371846801737359360040) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 15570575464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9371909859828724056118) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 1125997771565187080) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408175) (lf 9076843034835289964626) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 12819226767) (lf 9150485866255372320796) (lf 12819226767) (lf 12819226767)) (node (lf 114912724033677) (lf 725157614727577612) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664461525) (lf 7748326143371455447054) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1466515) (lf 981896874993221667) (lf 1466515) (lf 1466515)) (node (lf 16443154597) (lf 8043744273325080887326) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 747687700647411745) (lf 1761367) (lf 1761367)) (node (lf 1135045111048782010) (lf 9002812833374113513498) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 51129237069837) (lf 9150296712871999160344) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610995) (lf 9372026945722454507560) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853197) (lf 882782497342062600) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 9076680881059448520742) (lf 3408145) (lf 3408145))) (node (node (lf 819750800968704134) (lf 7822347312344609701912) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105535) (lf 8855419042361449857082) (lf 2105535) (lf 2105535)) (node (lf 66527500509225) (lf 16375513096) (lf 66527500509225) (lf 66527500509225)) (lf 3359035))) (node (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 6641584558137745408030) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9396297740) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 9076545759876487626766) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12147990661) (lf 7895891089861657165840) (lf 12147990661) (lf 12147990661)) (node (lf 135802102669479) (lf 6715425583125804515368) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1125990075454144548) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470046) (lf 9076843004048964386842) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 6375596047) (lf 9297915701458217795608) (lf 6375596047) (lf 6375596047)) (node (lf 4094009373) (lf 9371783754641110941742) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 1125977980355592200) (lf 6375989279) (lf 6375989279)) (node (lf 3195163) (lf 7748515314347014651954) (lf 3195163) (lf 3195163))) (node (node (lf 89464347826477860678565896) (lf 6420178592157042720796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1459212463588810756) (lf 9150566955237920948296) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1080992018976014504) (lf 6125012663782550487052) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 7895963154052764991516) (lf 1417261) (lf 1417261)) (node (lf 14362935430) (lf 9372063002007264231514) (lf 14362935430) (lf 14362935430)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448981879765196810) (lf 3408255) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 837769598330101906) (lf 6862999530218191224862) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823237144659) (lf 1157540562485264398) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955257345633878072) (lf 127552879132686) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141657) (lf 9150485859658302554128) (lf 118759605141657) (lf 118759605141657)) (node (lf 8120639513) (lf 7822257249148155150376) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 11946696754) (lf 6107586587) (lf 6107586587)) (node (lf 3162371) (lf 9076599815166644076580) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 7379535399074901999670) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 945847186716147720) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 9076743947946906239044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 13745036271621) (lf 13745036271621)) (node (lf 1360121175547961382) (lf 8043600157037493141532) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7181279243) (lf 141300398063624) (lf 7181279243) (lf 7181279243)) (node (lf 1675407239156768852) (lf 115458116829196) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 26939175854093) (lf 1116979577059827742) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 9371783745845017919518) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 882794047985975322) (lf 119311307530437) (lf 119311307530437)) (node (lf 67627146502203) (lf 9224110711864247484442) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 102815008792731) (lf 6346391613663047041048) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924949019) (lf 7822347321140702724136) (lf 67623924949019) (lf 67623924949019)) (node (lf 1810525) (lf 1157562558757945448) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 9224480012531250675748) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682362613892) (lf 8043618169236979400728) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 516153) (lf 9298276005921082507318) (lf 516153) (lf 516153)) (node (lf 1982692) (lf 1098986069003108360) (lf 1982692) (lf 1982692)) (node (lf 3522863) (lf 134155988795496) (lf 3522863) (lf 3522863)))) (node (node (node (lf 122891) (lf 3539313) (lf 122891) (lf 122891)) (node (lf 12819226791) (lf 8043708243428550230044) (lf 12819226791) (lf 12819226791)) (node (lf 114362968211596) (lf 1157509776025010188) (lf 114362968211596) (lf 114362968211596)) (node (lf 9298276040563618513108) (lf 9076491716680959082510) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 1135024762163740707) (lf 14161436819) (lf 14161436819)) (node (lf 3825655847) (lf 9298140884738121613342) (lf 3825655847) (lf 3825655847)) (node (lf 7986667603) (lf 1157522971775352868) (lf 7986667603) (lf 7986667603)) (node (lf 68727732084797) (lf 8560172040397571784730) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020239958028) (lf 6420223625954293252120) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16845856947) (lf 7379535393577343860780) (lf 16845856947) (lf 16845856947)) (node (lf 14832803997) (lf 1098955282677071880) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 9002956955159259398182) (lf 3522833) (lf 3522833))) (node (node (lf 100067236438150) (lf 9298086838244058185752) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105533) (lf 9150666026733141884986) (lf 2105533) (lf 2105533)) (node (lf 136905372803301) (lf 1126034055449444360) (lf 136905372803301) (lf 136905372803301)) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 7527028273677414498334) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1107974028415385612) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 8560090969007209201678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 810733705035399300) (lf 8043483056850111528976) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 855785096552530086) (lf 7896017203845363302440) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973286937) (lf 882796797234806822) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 137449289236506) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 855771900802187406) (lf 7527046284777389129752) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685107373) (lf 7896107279136445759534) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 945840589646282760) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 9076680887656518287410) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289447) (lf 7379409283991684235292) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 9372081006510169096264) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007723) (lf 8559982881516640485388) (lf 1007723) (lf 1007723)) (lf 3539273)))) (node (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 11068316686594672459788) (lf 9371702679952213475356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12101532535098593320968) (lf 9372081028500401651824) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846348531) (lf 7231925394598193938444) (lf 16846348531) (lf 16846348531))) (node (node (lf 96216999387271) (lf 702640709056036880) (lf 96216999387271) (lf 96216999387271)) (node (lf 1089973376620322962) (lf 6863008537417445982238) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1089990970954121427) (lf 9530515470) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641238745) (lf 134149948997646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 32437539397643) (lf 5829873772398985314328) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622839) (lf 9371783751342576058408) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 1125997774183022642) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 9002893903664964468772) (lf 3227907) (lf 3227907))) (node (node (lf 10773096719422698307588) (lf 7379517368183718068248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819325111) (lf 7896107283534492270646) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1107976775717404680) (lf 1810641) (lf 1810641)) (node (lf 3506473) (lf 9224416979728653418564) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133852209157) (lf 3178857) (lf 40133852209157) (lf 40133852209157)) (node (lf 1360121175480778766) (lf 7822257242551085383708) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1486246156383649802) (lf 141302814277640) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 139104664576213) (lf 135249326424076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 981879282806915107) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058227) (lf 7896107270340352737310) (lf 12685058227) (lf 12685058227)) (node (lf 14832804051) (lf 1157540563290570778) (lf 14832804051) (lf 14832804051)) (node (lf 13946306040904549089338) (lf 8560036932408750424090) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091610) (lf 8043744278822639026216) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 16510099574) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 97867675353126) (lf 3293449) (lf 3293449))) (node (node (lf 10846928735012546469922) (lf 7896107267041817853976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 499761) (lf 7896107285733515526202) (lf 499761) (lf 499761)) (node (lf 16443547845) (lf 14093533192) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 9224480049914646020200) (lf 3277107) (lf 3277107)))) (node (node (node (lf 15944059559941) (lf 3211639) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 747686058225090572) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 90169483231246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147990675) (lf 1135026961187029027) (lf 12147990675) (lf 12147990675)) (node (lf 65424633258023) (lf 7379472340983537303592) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038163) (lf 1157532867380150308) (lf 14967038163) (lf 14967038163)) (node (lf 14020102025499227422780) (lf 9224254827052323602458) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12684861581) (lf 7379454317788934766616) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 9150485875051465343020) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 738668406630367240) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 9076843010646034153510) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241189) (lf 9150548914451132366872) (lf 57727112241189) (lf 57727112241189)) (node (lf 1450145) (lf 9372062984415078187066) (lf 1450145) (lf 1450145)) (node (lf 136904835899561) (lf 6567680478356856487948) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 918820095555379332) (lf 3277179) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 8043537107742221467678) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 738668406630522894) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 9224173755661961019406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087519223940) (lf 7379409277394614468624) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1107989974287311014) (lf 9371756729744811786280) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 1157552658723962918) (lf 16711885015) (lf 16711885015)) (node (lf 17114816703) (lf 6567788577942053109796) (lf 17114816703) (lf 17114816703))) (node (node (lf 999903581619609742) (lf 6715398552731947221016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1107970178647539720) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 9224317890641246437426) (lf 3490077) (lf 3490077))) (node (node (lf 828759099802173604) (lf 7895918118056491204636) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125907840311429) (lf 9372081008709192351820) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114456239) (lf 6125057699778824273932) (lf 17114456239) (lf 17114456239)) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 1044936280432255140) (lf 9371657643955939688476) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1026937276964839556) (lf 9372081013107238862932) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17047339182) (lf 90169349013516) (lf 17047339182) (lf 17047339182))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1378133375302656034) (lf 7527046288075924013086) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 747675612126429198) (lf 16174948557) (lf 16174948557)) (node (lf 1144050111280234678) (lf 9076680867865308987406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5838921759) (lf 7895963147455695224848) (lf 5838921759) (lf 5838921759)) (node (lf 3825655833) (lf 7896026211044618059816) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1157560355305472038) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 9002758795676143108132) (lf 1056893) (lf 1056893))) (node (node (lf 270353) (lf 7822203197156533583896) (lf 270353) (lf 270353)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 778321) (lf 945846087204503560) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 135251876560946) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 8043564128240474112028) (lf 12684992653) (lf 12684992653)) (node (lf 15638077641) (lf 88520081375240) (lf 15638077641) (lf 15638077641)) (node (lf 16309182643) (lf 9224173754562449391628) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206245908614) (lf 981868287690563608) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325524299827) (lf 7600896314765679738910) (lf 64325524299827) (lf 64325524299827)) (node (lf 1744981) (lf 738678859909857306) (lf 1744981) (lf 1744981)) (node (lf 9445854496202495295672) (lf 9224480000436622770190) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738707979) (lf 7379400274593406222360) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622825) (lf 8043681228427855724584) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 14094180434) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 127554355527716) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 8043600154838469885976) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 9371864823832450269238) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 11945787400) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 9224480030123436720196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12819226791) (lf 9371783744745506291740) (lf 12819226791) (lf 12819226791)) (node (lf 6241755205) (lf 135250735710216) (lf 6241755205) (lf 6241755205)) (node (lf 136905641205973) (lf 6051225688587089690638) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 936845490254913678) (lf 963872580610506787) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416622757) (lf 9371864810638310735902) (lf 12416622757) (lf 12416622757)) (node (lf 14832804037) (lf 1157560354500165658) (lf 14832804037) (lf 14832804037)) (node (lf 1144052860663513306) (lf 7748434236359582302234) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 981886983818403986) (lf 7895918115857467949080) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845873339) (lf 9298140890235679752232) (lf 16845873339) (lf 16845873339)) (node (lf 6241755165) (lf 738667307118723080) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 8560172046994641551398) (lf 3211535) (lf 3211535))) (node (node (lf 96218610196615) (lf 7600977376260437671960) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 66528037642313) (lf 1099005860212703240) (lf 66528037642313) (lf 66528037642313)) (lf 3473717))) (node (node (node (lf 42333143932933) (lf 3375481) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583703081) (lf 9372080982320913285148) (lf 7583703081) (lf 7583703081)) (node (lf 1827023) (lf 1157540562351046668) (lf 1827023) (lf 1827023)) (node (lf 66528440148023) (lf 8560036925811680657422) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147957893) (lf 6198790635077291409424) (lf 12147957893) (lf 12147957893)) (node (lf 93696104730989123407855654) (lf 7600842277067709333544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 17248321572) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 9224317877447106904090) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4228112411) (lf 8043537104443686584344) (lf 4228112411) (lf 4228112411)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1044913185854963720) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9076897053841562697766) (lf 3490073) (lf 3490073))) (node (node (lf 57727112224777) (lf 9372080980121890029592) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 8855401035659521736776) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835670185) (lf 9002650696090946486284) (lf 136904835670185) (lf 136904835670185)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 1204357) (lf 1204357)) (node (lf 1425580) (lf 6715371533333206204444) (lf 1425580) (lf 1425580)) (node (lf 14430101639) (lf 9150666044325327929434) (lf 14430101639) (lf 14430101639)) (node (lf 13577380161131920359472) (lf 7231871351402665394188) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 133602810945683) (lf 7379481342685233922078) (lf 133602810945683) (lf 133602810945683)) (node (lf 16174948497) (lf 882794047180668942) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943320) (lf 9002956941965119864846) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 152837888065566) (lf 7896026197850478526480) (lf 152837888065566) (lf 152837888065566)) (node (lf 8120639541) (lf 9371765736944066543656) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 1157540564901183538) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 7748434241857140441124) (lf 2105597) (lf 2105597))) (node (node (lf 1319057) (lf 9297942723055982067736) (lf 1319057) (lf 1319057)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 1125990074983677960) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 8560235113882099269700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 7379517370382741323804) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295693) (lf 91270269943816) (lf 7181295693) (lf 7181295693)) (node (lf 68727597867061) (lf 9002893890470824935436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354310790) (lf 819741997224189982) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11363716799950966136882) (lf 8855274911780210950174) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544200349672429731908) (lf 1157516374034399258) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727731871803) (lf 90170288537626) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404369013426366930954) (lf 8043483061248158040088) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 67624059232283) (lf 7600977385056530694184) (lf 67624059232283) (lf 67624059232283)) (node (lf 1126021967399051418) (lf 17248878696) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3449251) (lf 137449960325156) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202318980) (lf 7379535382582227583000) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325151) (lf 9298140897932261146678) (lf 17114325151) (lf 17114325151)) (node (lf 876579) (lf 945863679390810120) (lf 876579) (lf 876579)) (node (lf 3440943) (lf 134154512400466) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 1564847) (lf 9371846795140289593372) (lf 1564847) (lf 1564847)) (node (lf 121509793800333) (lf 1157503178955145228) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 8559982882616152113166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1728659) (lf 1144026463994478627) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401683) (lf 747687708901818404) (lf 5973401683) (lf 5973401683)) (node (lf 1144052310303523002) (lf 9076599809669085937690) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10478020867438799962124) (lf 9297870665461944008728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325083) (lf 9372062974519473537064) (lf 12819325083) (lf 12819325083)) (node (lf 16980353243) (lf 945832893064773640) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9224254833649393369126) (lf 3440913) (lf 3440913))) (node (node (lf 100067236446375) (lf 7896134288639582126104) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 9150566947541339553850) (lf 1548473) (lf 1548473)) (node (lf 1621361844068098088) (lf 16509747208) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3391803))) (node (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702673) (lf 6715371534432717832222) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 17248124940) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 9224119712466432475150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14295474309) (lf 5829873768000938803216) (lf 14295474309) (lf 14295474309)) (node (lf 105015642841255) (lf 7379508369780556333096) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 1157562554194542628) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577470014) (lf 9224416956638909235226) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 6375858207) (lf 9371702677753190219800) (lf 6375858207) (lf 6375858207)) (node (lf 8389107757) (lf 7527172397661583638574) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 747682203089190920) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 8560172053591711318066) (lf 3244315) (lf 3244315))) (node (node (lf 97318121824421) (lf 6641539521041959993372) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463857246212) (lf 9298239987019668127816) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1117020815994978472) (lf 6567734521552385032204) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 872488965) (lf 872488965)) (node (lf 11068316686594672459788) (lf 8043537106642709839900) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14362984582) (lf 9372081016405773746266) (lf 14362984582) (lf 14362984582)) (node (lf 16846332147) (lf 9002758782482003574796) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593105863934074890) (lf 3473791) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1089973376620331187) (lf 7379508364282998194206) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 185823505580115) (lf 1044923633766301710) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554793) (lf 9003056021156922195982) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 9371864802941729341456) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 7896044225443127574568) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 17248436274) (lf 67626072694811) (lf 67626072694811)) (node (lf 3187075) (lf 9224173767756588924964) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 7600869289869380583448) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8043618185729653817398) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 1044926379994693640) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 9224317900536851087428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 22541129293829) (lf 22541129293829)) (node (lf 1360113478899384334) (lf 9371765730346996776988) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 7181393931) (lf 115459526115336) (lf 7181393931) (lf 7181393931)) (node (lf 1675405039931916340) (lf 9224317869750525509644) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854089) (lf 1144001175226703902) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622771) (lf 7527172388865490616350) (lf 12416622771) (lf 12416622771)) (node (lf 14564368595) (lf 1157532866709061658) (lf 14564368595) (lf 14564368595)) (node (lf 13946306041455445885018) (lf 6567788572444494970906) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120407194837147) (lf 6420178589958019465240) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455804051482) (lf 8855364989270316662824) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869909) (lf 16375881844) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7231925408891845099558) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682631049348) (lf 7527172385566955733016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 516145) (lf 9372062982216054931510) (lf 516145) (lf 516145)) (node (lf 16443580645) (lf 1107993268392067080) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 135255500439656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 221195) (lf 3178869) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 120960239378572) (lf 738678858970333196) (lf 120960239378572) (lf 120960239378572)) (node (lf 9298276040563618513076) (lf 6125057700878335901710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537345171) (lf 1144031961552699427) (lf 10537345171) (lf 10537345171)) (node (lf 34638307680295) (lf 9371927861033094037534) (lf 34638307680295) (lf 34638307680295)) (node (lf 7986733143) (lf 882795691481792545) (lf 7986733143) (lf 7986733143)) (node (lf 68727329235005) (lf 107762474844186) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361549) (lf 6641584554839210524696) (lf 10537361549) (lf 10537361549)) (node (lf 138001260109979) (lf 9371783753541599313964) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353229) (lf 1107962482066030600) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 9076743931454231822374) (lf 3211543) (lf 3211543))) (node (node (lf 1384489) (lf 9371873814539030609944) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 9298239979323086733370) (lf 1515697) (lf 1515697)) (node (lf 132506789388489) (lf 1126035154961088520) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 3195259) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 7600815249972386922526) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157560353560641548) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 97866064740366) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954848893111255172) (lf 6198817656675055681552) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076653869361651925158) (lf 8043591156435308150824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 945847192018108454) (lf 8120901657) (lf 8120901657)) (node (lf 17114816759) (lf 9076897047244492931098) (lf 17114816759) (lf 17114816759))) (node (node (lf 999887088878043278) (lf 7600833261072361553944) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685107357) (lf 8043681231726390607918) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 1044919782924828680) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 9224254840246463135794) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160359) (lf 7526983236581629083676) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 9371900864724097204300) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114734799) (lf 84671790792716) (lf 17114734799) (lf 17114734799)) (lf 3195211)))) (node (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 11879686309) (lf 7379472334386467536924) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485861384) (lf 9372081032898448162936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577880275) (lf 8560090967907697573900) (lf 16577880275) (lf 16577880275))) (node (node (lf 113809185431687) (lf 711647908310794256) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 8043600158137004769310) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 17248141326) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445854497302812360920) (lf 135249460641806) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50029725442059) (lf 6198808653873847435288) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622761) (lf 7527172394363048755240) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 945863684692525124) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 9076680879959936892964) (lf 3252619) (lf 3252619))) (node (node (lf 10773132748219717271556) (lf 7527091320773662916632) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325103) (lf 8043681236124437119030) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 1125991174495322120) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 134153572876356) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 8043618171436002656284) (lf 11879702695) (lf 11879702695)) (node (lf 1486246157188956170) (lf 1318920) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 139104664576181) (lf 137448349712396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 981880382318559267) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702859460787) (lf 8043681222930297585694) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704470319301) (lf 1157552657918656538) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067032763) (lf 91269800181786) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073901723) (lf 7379409281792660979736) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107379) (lf 8855401018067335692328) (lf 12685107379) (lf 12685107379)) (node (lf 6241820749) (lf 17248993398) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 9002812839971183280166) (lf 3326217) (lf 3326217))) (node (node (lf 1324083581899038754) (lf 8043681219631762702360) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1056829) (lf 8043681238323460374586) (lf 1056829) (lf 1056829)) (node (lf 16443547813) (lf 1098993765584617480) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 135256305746036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42332338626565) (lf 3252619) (lf 42332338626565) (lf 42332338626565)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 5436465167) (lf 801729253753634828) (lf 5436465167) (lf 5436465167)) (node (lf 9298276040562678857908) (lf 9076536752677232869390) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474323) (lf 1144034160575987747) (lf 14295474323) (lf 14295474323)) (node (lf 7986405427) (lf 7600833269868454576168) (lf 7986405427) (lf 7986405427)) (node (lf 16577650899) (lf 945846092506480676) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025498824769596) (lf 8560235090792355086362) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14832345229) (lf 7527028270378879615000) (lf 14832345229) (lf 14832345229)) (node (lf 4094124085) (lf 9371864818334892130348) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 747675606019325960) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 9224416963235979001894) (lf 3326231) (lf 3326231))) (node (node (lf 26940786663433) (lf 9371909843336049639448) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105521) (lf 9372080998813587701818) (lf 2105521) (lf 2105521)) (node (lf 128108474212521) (lf 7231763265011608305676) (lf 128108474212521) (lf 128108474212521)) (lf 3473729))) (node (node (node (lf 918828891648401540) (lf 3309947) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9150341752166807830558) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 738678859104550926) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822294) (lf 7748515294555805351950) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 954862087519273092) (lf 7526983229984559317008) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1107989974220161190) (lf 7379517376979811090472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384921) (lf 11141390374) (lf 14564384921) (lf 14564384921)) (node (lf 17114783935) (lf 7231871364596804927524) (lf 17114783935) (lf 17114783935))) (node (node (lf 1318945) (lf 6862972505321892069400) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 7379517383576880857140) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 1125984577425457160) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 127555295051826) (lf 3359007) (lf 3359007))) (node (node (lf 8560118009301034123428) (lf 8043492070646436053020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276964864197) (lf 9150666037728258162766) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17047617742) (lf 6567779557548658819084) (lf 17047617742) (lf 17047617742)) (lf 3342667))))) (node (node (node (node (node (lf 286731) (lf 3359055) (lf 286731) (lf 286731)) (node (lf 12550791341) (lf 6346436651858344083484) (lf 12550791341) (lf 12550791341)) (node (lf 14430101705) (lf 9150666042126304673878) (lf 14430101705) (lf 14430101705)) (node (lf 1657395039200673872) (lf 9002749775282748817420) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 17043571204107) (lf 3441021) (lf 17043571204107) (lf 17043571204107)) (node (lf 1378133375436873762) (lf 8043555122140730982430) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 1157516373229092878) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 9224254820455253835790) (lf 2039929) (lf 2039929))) (node (node (lf 152835740385304) (lf 8043555114444149587984) (lf 152835740385304) (lf 152835740385304)) (node (lf 8120639543) (lf 8043600163634562908200) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 1125991177113255974) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 9076545771971115532324) (lf 1056889) (lf 1056889))) (node (node (lf 1319071) (lf 7895990173451506008088) (lf 1319071) (lf 1319071)) (node (lf 4228341815) (lf 7822320306140008218676) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 11006148616) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 137450899849266) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 6862999529118679597084) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 88520215609352) (lf 15638143177) (lf 15638143177)) (node (lf 9224480056519836713138) (lf 7748515293456293724172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394321764486) (lf 774704900767768604) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369477) (lf 738675009941438490) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 6125057707475405668378) (lf 2056315) (lf 2056315))) (node (node (lf 10404224882845128286218) (lf 7526974227183351070744) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711622809) (lf 9150485872852442087464) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051474) (lf 17248698450) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 9224416962136467374116) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 9150404799263056248856) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 1098976173398310920) (lf 2105553) (lf 2105553)) (node (lf 3506477) (lf 127557442535506) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083120300036) (lf 3375473) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11745419407) (lf 7896107269240841109532) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 141303753916424) (lf 5167947789) (lf 5167947789)) (node (lf 136905641205941) (lf 6125012664882062114830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 936845490254913676) (lf 981886979388424227) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16443187381) (lf 8043708244528061857822) (lf 16443187381) (lf 16443187381)) (node (lf 16443416773) (lf 1125988427864424474) (lf 16443416773) (lf 16443416773)) (node (lf 1144052860663513274) (lf 8560090975604278968346) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 981886983952621714) (lf 8043492068447412797464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325107) (lf 9371927866530652176424) (lf 12819325107) (lf 12819325107)) (node (lf 8389369885) (lf 747674506507681800) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 107763280150566) (lf 3244303) (lf 3244303))) (node (node (lf 100616656707719) (lf 8043699234030272217112) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564849) (lf 8043735281518988918842) (lf 1564849) (lf 1564849)) (node (lf 66528037642281) (lf 1108013059601661960) (lf 66528037642281) (lf 66528037642281)) (lf 3424567))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 6346436652957855711262) (lf 7583703057) (lf 7583703057)) (node (lf 1695887) (lf 9395511308) (lf 1695887) (lf 1695887)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295441541) (lf 6715299469142098378768) (lf 14295441541) (lf 14295441541)) (node (lf 101717107957927) (lf 7895990182247599030312) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 1125990074983677985) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204125884) (lf 127553684439066) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6375596059) (lf 8855193843688383250456) (lf 6375596059) (lf 6375596059)) (node (lf 4094074909) (lf 8043618181331607306286) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 9529573384) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9224471006431507546150) (lf 3522841) (lf 3522841))) (node (node (lf 89462576903014139050622984) (lf 6198817663272125448220) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11953868503918762827780) (lf 9150548940839411433544) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1117024664621449416) (lf 9076437672385918910476) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1204359) (lf 1204359)) (node (lf 1523884) (lf 7379454319987958022172) (lf 1523884) (lf 1523884)) (node (lf 14362984648) (lf 9298239996915272777818) (lf 14362984648) (lf 14362984648)) (node (lf 16175145169) (lf 7748380185467472363532) (lf 16175145169) (lf 16175145169))) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 133602945163411) (lf 8043564129339985739806) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 1157532865903755278) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 9076743918260092289038) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 9371765723749927010320) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 7379535391378320605224) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 1044932980890206258) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105593) (lf 8560090981101837107236) (lf 2105593) (lf 2105593))) (node (node (lf 303139) (lf 9371729699350954491928) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 801731996492808200) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 115461874925636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3162467) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 7527091322972686172188) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181393997) (lf 97867339808776) (lf 7181393997) (lf 7181393997)) (node (lf 66528305913909) (lf 9076680866765797359628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 963857187447529502) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 9150422816960100646942) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12544308438262509879364) (lf 801729254693158938) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69827243630683) (lf 9002749782979330211866) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10404369013426501148682) (lf 9371648634557661675544) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638576115739) (lf 7896125290236420390952) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241050) (lf 1157559260223012968) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3482023) (lf 9076897052742051069988) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631073957) (lf 7600896311467144855576) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9371806279240076607646) (lf 9150666024534118629430) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 23757406242) (lf 1044942872669356040) (lf 23757406242) (lf 23757406242)) (node (lf 3457327) (lf 135254024044626) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 1433743) (lf 8043699236229295472668) (lf 1433743) (lf 1433743)) (node (lf 120960239378628) (lf 725164211797442572) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104664330421) (lf 84671925010446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013756563) (lf 981897974504865827) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8855419026968287068190) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 747687706754334756) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072701) (lf 9224173762259030786074) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 9371657641756916432920) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16845889723) (lf 9372080988917983051816) (lf 16845889723) (lf 16845889723)) (node (lf 14832853149) (lf 1044912086343319560) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 8560235097389424853030) (lf 3457297) (lf 3457297))) (node (node (lf 95668787273862) (lf 8043708241229526974488) (lf 95668787273862) (lf 95668787273862)) (node (lf 1548465) (lf 9298140900131284402234) (lf 1548465) (lf 1548465)) (node (lf 1621357445551554600) (lf 16778215432) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473723))) (node (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 6862945487022662680606) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 1098966829160628236) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538391) (lf 7231925395697705566222) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670941) (lf 6715317483540607893520) (lf 14295670941) (lf 14295670941)) (node (lf 135801968418983) (lf 7600869298665473605672) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 801732003941990438) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 134150754304026) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 6420241640352802766872) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 801725399422943240) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 107764085456946) (lf 3277083) (lf 3277083))) (node (node (lf 101716168335525) (lf 6715326497336932417564) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 9372026963314640552008) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117024664621220008) (lf 7231817308207136849932) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 1351112876781576228) (lf 9150341751067296202780) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 9076545758776975998988) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105864873598986) (lf 3506559) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1089971177462849682) (lf 7896017198347805163550) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 185823505596499) (lf 1157552657113350158) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775554745) (lf 9076842997451894620174) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639145) (lf 8043618178033072422952) (lf 12416639145) (lf 12416639145)) (node (lf 8255135771) (lf 1107983375673507890) (lf 8255135771) (lf 8255135771)) (node (lf 3195139) (lf 7748515306650433257508) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 7896017195049270280216) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9297996782744185028662) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 11140382728) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 127556503011396) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 40133315338245) (lf 40133315338245)) (node (lf 1360121175547961358) (lf 7379535384781250838556) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1486246157188972620) (lf 141301337702408) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1675407238955171892) (lf 127552744914956) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44531361898505) (lf 981877083783626787) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 7600959365160463040542) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785989) (lf 945844442769276954) (lf 121510330785989) (lf 121510330785989)) (node (lf 13946306041455445753914) (lf 7231871359099246788634) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 102814874558611) (lf 6641539518842936737816) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751533025091634) (lf 9150512894450206359592) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869901) (lf 16375619700) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7748434242956652068902) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 7600959361861928157208) (lf 1368103) (lf 1368103)) (node (lf 1056831) (lf 9372080996614564446262) (lf 1056831) (lf 1056831)) (node (lf 15638241477) (lf 1126007667169984520) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 137454523727976) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 8043744272225569259548) (lf 3288719405) (lf 3288719405)) (node (lf 120960037978252) (lf 738667313360044044) (lf 120960037978252) (lf 120960037978252)) (node (lf 9298276040563618382004) (lf 6567779558648170446862) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147957907) (lf 1080983764853276707) (lf 12147957907) (lf 12147957907)) (node (lf 4228309043) (lf 9372026940224896368670) (lf 4228309043) (lf 4228309043)) (node (lf 14564384979) (lf 882795697723179044) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025499227619388) (lf 9002893898167406329882) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861595) (lf 6715371531134182948888) (lf 12684861595) (lf 12684861595)) (node (lf 16845856923) (lf 7822320301741961707564) (lf 16845856923) (lf 16845856923)) (node (lf 14832738461) (lf 1125976880843948040) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 9224317884044176670758) (lf 3227927) (lf 3227927))) (node (node (lf 26940786663461) (lf 7896161310237346398232) (lf 26940786663461) (lf 26940786663461)) (node (lf 1515681) (lf 9372026955618059157562) (lf 1515681) (lf 1515681)) (node (lf 132506789388457) (lf 5682236762817187397644) (lf 132506789388457) (lf 132506789388457)) (lf 3375425))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 7822176178857304195102) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1125988426924900364) (lf 5436416017) (lf 5436416017)) (node (lf 140204310421687) (lf 9002812826777043746830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087519273106) (lf 6346391609265000529936) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1107989974287311026) (lf 8855247895680004816936) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384981) (lf 1157540564095877158) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889919) (lf 9224470999834437779482) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 999903581619609754) (lf 7895981166252251250712) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16980091067) (lf 9150485876150976970798) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 10334978056) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 8560235103986494619698) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289445) (lf 7600770212876601507868) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377247941) (lf 9372026965513663807564) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114734767) (lf 9002704739286475030540) (lf 17114734767) (lf 17114734767)) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 11879686285) (lf 8043555121041219354652) (lf 11879686285) (lf 11879686285)) (node (lf 14027399365) (lf 88520216551438) (lf 14027399365) (lf 14027399365)) (node (lf 16577880243) (lf 97865930522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938927759) (lf 774698303698001936) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 9371765731446508404766) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771796639890) (lf 1157559254183215118) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445854497302812360888) (lf 137448483930126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 6420169582758764707864) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 7600959370658021179432) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356819) (lf 13154656324) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 9224254832549881741348) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418740527108) (lf 7600878297068635340824) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325087) (lf 8855337975369133785142) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 882803388063301640) (lf 1810593) (lf 1810593)) (node (lf 3375405) (lf 135253084520516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3260777) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702671) (lf 8855274910680699322396) (lf 11879702671) (lf 11879702671)) (node (lf 1486246157188972554) (lf 2105352) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104933028069) (lf 9076897039547911536652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 97316511015053) (lf 981883680853491747) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170917) (lf 9150485867354883948574) (lf 12148170917) (lf 12148170917)) (node (lf 14295916741) (lf 10805788698) (lf 14295916741) (lf 14295916741)) (node (lf 140204578857179) (lf 9076545766473557393434) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 837756402579759250) (lf 7526983234382605828120) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399648923) (lf 9150548923247225389096) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 16778535034) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 9076599816266155704358) (lf 3178765) (lf 3178765))) (node (node (lf 1324087979945549858) (lf 9150485864056349065240) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 15369543845) (lf 1108000964973576200) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 137455329034356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 6375989263) (lf 882794047046451212) (lf 6375989263) (lf 6375989263)) (node (lf 2023543) (lf 9224110705267177717774) (lf 2023543) (lf 2023543))) (node (node (lf 14295670931) (lf 1117024657037197347) (lf 14295670931) (lf 14295670931)) (node (lf 4228309031) (lf 6641611585233067819048) (lf 4228309031) (lf 4228309031)) (node (lf 16577716439) (lf 1044925284308811812) (lf 16577716439) (lf 16577716439)) (node (lf 139105067245757) (lf 115459056353306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 7600815246673852039192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 801718802353078280) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128487) (lf 9298140881439586730008) (lf 57727649128487) (lf 57727649128487)) (node (lf 2105505) (lf 8855365006862502707272) (lf 2105505) (lf 2105505)) (node (lf 136905372803273) (lf 7748272099076415275020) (lf 136905372803273) (lf 136905372803273)) (lf 3506497))) (node (node (node (lf 918828892453732493) (lf 3342715) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439284441139) (lf 9297915704756752678942) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 738668412871671822) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822262) (lf 8560172033800502018062) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 3691241497) (lf 7895918111459421437968) (lf 3691241497) (lf 3691241497)) (node (lf 1515577) (lf 7527091329569755938856) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 17248337958) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 7748380198661611896868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 7379481339386699038744) (lf 270367) (lf 270367)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 747687700647411720) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 9076843017243103920178) (lf 3490079) (lf 3490079))) (node (node (lf 1044931881915957412) (lf 8855148809891132719132) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 954875284611965060) (lf 9372026966613175435342) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17047617710) (lf 7231862344203410636812) (lf 17047617710) (lf 17047617710)) (lf 3375437))))) (node (node (node (node (node (lf 141839281766404) (lf 3490127) (lf 141839281766404) (lf 141839281766404)) (node (lf 12483674284) (lf 6420223628153316507676) (lf 12483674284) (lf 12483674284)) (node (lf 13893181575) (lf 9372026971011221946454) (lf 13893181575) (lf 13893181575)) (node (lf 1657395039200477232) (lf 9076536751577721241612) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816619602099) (lf 9371720695450234617886) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 801729253887852558) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 8560235084195285319694) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 152837887868952) (lf 7379517363785671557136) (lf 152837887868952) (lf 152837887868952)) (node (lf 3825639465) (lf 8855256902879259574312) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 882803394304573490) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 9224119724561060380708) (lf 1056881) (lf 1056881))) (node (node (lf 1319069) (lf 8043564126041450856472) (lf 1319069) (lf 1319069)) (node (lf 4228341807) (lf 7896107282434980642868) (lf 4228341807) (lf 4228341807)) (node (lf 1056861) (lf 1098968476816801800) (lf 1056861) (lf 1056861)) (node (lf 3326245) (lf 9224471013028577312818) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 846773498580074636) (lf 8043591149838238384156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035269) (lf 141296773742600) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786694) (lf 918820090991108124) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11363464596172608782372) (lf 7896044219945569435678) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 51132995625029) (lf 1157515274522755098) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979483) (lf 7231862351899992031258) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404368998033204142090) (lf 7600761203478323494936) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1531963) (lf 9298059825442386935848) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 1126015366369067090) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 9297978751853001097240) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 1107983372787269640) (lf 1712289) (lf 1712289)) (node (lf 3359023) (lf 9003056058540317540434) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083657170948) (lf 3408241) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433767) (lf 8043681221830785957916) (lf 1433767) (lf 1433767)) (node (lf 12249052440094493409292) (lf 137449758998536) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905641074869) (lf 6567734522651896659982) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269907) (lf 981894675969933347) (lf 1269907) (lf 1269907)) (node (lf 12685058213) (lf 8043735266125826129950) (lf 12685058213) (lf 12685058213)) (node (lf 9003002018649834406084) (lf 1157562553523453978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052860663316666) (lf 97866870046746) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1286173) (lf 8855148807692109463576) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 9298239969427482083368) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 801717702841434120) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 9002893904764476096550) (lf 3375377) (lf 3375377))) (node (node (lf 100617059360903) (lf 9371864807339775852568) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564833) (lf 8043744288718243676218) (lf 1564833) (lf 1564833)) (node (lf 62129453998121) (lf 1126027458379579400) (lf 62129453998121) (lf 62129453998121)) (lf 3473719))) (node (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 6420223629252828135454) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 10805673996) (lf 1712209) (lf 1712209)) (node (lf 1684415537923153974) (lf 9002758783581515202574) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295670937) (lf 7526956208386795044880) (lf 14295670937) (lf 14295670937)) (node (lf 135802102669491) (lf 9150368779262130241576) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 1125990077601628196) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 9003056027753991962650) (lf 2089087) (lf 2089087))) (node (node (lf 4228112399) (lf 9150341748868272947224) (lf 4228112399) (lf 4228112399)) (node (lf 8389107765) (lf 9297996778346138517550) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 1107963581577674760) (lf 8523604047) (lf 8523604047)) (node (lf 3162395) (lf 9224480013630762303526) (lf 3162395) (lf 3162395))) (node (node (lf 89464347826477860678582308) (lf 6346391615862070296604) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459208065542299652) (lf 8855419050058031251528) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1117024664621449384) (lf 6051225687487578062860) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3227973)))) (node (node (node (node (lf 9798992004) (lf 3277139) (lf 9798992004) (lf 9798992004)) (node (lf 1523886) (lf 7600815248872875294748) (lf 1523886) (lf 1523886)) (node (lf 13826064518) (lf 9298276025712291807322) (lf 13826064518) (lf 13826064518)) (node (lf 1153054011328954544) (lf 8560036924712169029644) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 133603213598867) (lf 6715425577628246376478) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618231379) (lf 945844441963970574) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 9224317870850037137422) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 8043618164838932889616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639529) (lf 7600896320263237877800) (lf 8120639529) (lf 8120639529)) (node (lf 8255135827) (lf 1157552659529269298) (lf 8255135827) (lf 8255135827)) (node (lf 2105585) (lf 97867541135396) (lf 2105585) (lf 2105585))) (node (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 9372080995515052818484) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 882796790993436680) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 9002956971651933814852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 11142112670088899641358) (lf 7896026204447548293148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107537419) (lf 107762944606216) (lf 6107537419) (lf 6107537419)) (node (lf 68727329169461) (lf 9224254819355742208012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 981871586225446942) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966136868) (lf 9297996769550045495326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230532) (lf 1157522971104264218) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827243499579) (lf 9076536759274302636058) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421711769747) (lf 6198817661073102192664) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624193450011) (lf 9371864816135868874792) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967331868826) (lf 1157560359734657128) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 9224471005331995918372) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102788) (lf 7896044216647034552344) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 516157) (lf 9372026953419035902006) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 13153894408) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 137453047332946) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812062219) (lf 3506545) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9371864809538799108124) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989720716) (lf 693631317086257164) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 134705544077493) (lf 9002704740385986658318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161240211) (lf 981902372551442467) (lf 14161240211) (lf 14161240211)) (node (lf 3825655859) (lf 9150566932148176764958) (lf 3825655859) (lf 3825655859)) (node (lf 6376054867) (lf 801730904430362660) (lf 6376054867) (lf 6376054867)) (node (lf 68727732084829) (lf 7748515301152875118618) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280076) (lf 6346436649659320827928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12550824091) (lf 9371765739143089799212) (lf 12550824091) (lf 12550824091)) (node (lf 14832804045) (lf 9395339272) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 115459861659686) (lf 3490065) (lf 3490065))) (node (node (lf 100066833784966) (lf 9150512885654113337368) (lf 100066833784966) (lf 100066833784966)) (node (lf 1548449) (lf 9371927876426256826426) (lf 1548449) (lf 1548449)) (node (lf 1621361843598065704) (lf 1108019656671526920) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506491))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 7379454321087469649950) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1157559254048997388) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 7748434229762512535566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295670917) (lf 6862891436130552741904) (lf 14295670917) (lf 14295670917)) (node (lf 135802505322663) (lf 7822230227550390878248) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 1157522971909570598) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577273406) (lf 135250265948186) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122608365592731) (lf 7379472332187444281368) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685107381) (lf 7822320302841473335342) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 882790193923571720) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 9002893911361545863218) (lf 3293467) (lf 3293467))) (node (node (lf 128104447402149) (lf 6862900449926877265948) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 9372062992111659581512) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052578913616040) (lf 7748326142271943819276) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 1351112876781576204) (lf 9297915703657241051164) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 57729259970569) (lf 9372063014101892137072) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 9224119711366920847372) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376486105234) (lf 8043591150937750011934) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 120410953392339) (lf 10805690382) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456473) (lf 9224416950041839468558) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639129) (lf 9297996775047603634216) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961242) (lf 1157560356110778418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847))) (node (node (lf 29139809902597) (lf 6863008534118911098904) (lf 29139809902597) (lf 29139809902597)) (node (lf 8523341855) (lf 7822320307239519846454) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 1098969576328445960) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 9076843027138708570180) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666164741) (lf 3342691) (lf 22541666164741) (lf 22541666164741)) (node (lf 11142112670088899641358) (lf 7600896313666168111132) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486237360290627594) (lf 127554154201096) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136905641320629) (lf 134149814779916) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849072140) (lf 918828887084204067) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103915996995749) (lf 7822320294045380313118) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 945840592800858138) (lf 134705007206611) (lf 134705007206611)) (node (lf 13946297033705294348346) (lf 7748380193164053757978) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407060603027) (lf 6715326495137909162008) (lf 120407060603027) (lf 120407060603027)) (node (lf 94905178124558541550665754) (lf 7896161319033439420456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 17248977012) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 8560090982201348735014) (lf 3211529) (lf 3211529))) (node (node (lf 10846928735012546469922) (lf 7822320290746845429784) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 499769) (lf 7822320309438543102010) (lf 499769) (lf 499769)) (node (lf 15638241445) (lf 1044950569250865160) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 9076897090125446414440) (lf 3227955) (lf 3227955)))) (node (node (node (lf 42332338626571) (lf 3342709) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 1157515273583230988) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150688575524852891828) (lf 7748371179367729233934) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295441555) (lf 1117012562409111587) (lf 14295441555) (lf 14295441555)) (node (lf 3691405351) (lf 9372080983420424912926) (lf 3691405351) (lf 3691405351)) (node (lf 16577667287) (lf 882795695575695396) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792889672658288700) (lf 9076680874462378754074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345243) (lf 6862945483724127797272) (lf 14832345243) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 7896107278036934131756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 693632409685573640) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 127554489745446) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 8043744270026546003992) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105529) (lf 9298276008120105762874) (lf 2105529) (lf 2105529)) (node (lf 136904835899593) (lf 6124958620587021942796) (lf 136904835899593) (lf 136904835899593)) (lf 3408193))) (node (node (node (lf 774704907479523460) (lf 3244411) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686377) (lf 7895963155152276619294) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 725164211931660302) (lf 7583965201) (lf 7583965201)) (node (lf 135805995245751) (lf 9076599803072016171022) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087250788484) (lf 6862900443329807499280) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1107986675685277862) (lf 9150395800859894513704) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564384969) (lf 1044926383820439590) (lf 14564384969) (lf 14564384969)) (node (lf 17114816735) (lf 9224480007033692536858) (lf 17114816735) (lf 17114816735))) (node (node (lf 8191210140627843104910) (lf 6641611576436974796824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1098962979258581000) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 115460666966066) (lf 3473693) (lf 3473693))) (node (node (lf 128105521160357) (lf 7822131141761518780444) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 9372062994310682837068) (lf 117111747289221) (lf 117111747289221)) (node (lf 16174932143) (lf 9076491715581447454732) (lf 16174932143) (lf 16174932143)) (lf 3260747)))) (node (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 12684992677) (lf 9371720694350722990108) (lf 12684992677) (lf 12684992677)) (node (lf 14564270277) (lf 2105377) (lf 14564270277) (lf 14564270277)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198713999) (lf 918813493921341456) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325255864371) (lf 7379535385880762466334) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970819895442) (lf 1157560353694859278) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812229816) (lf 9076897040647423164430) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859659787) (lf 6715317487938654404632) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622837) (lf 7822320299542938452008) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 17248583748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 115459727441956) (lf 3285391) (lf 3285391))) (node (node (lf 99517413531813) (lf 7822239225953552613400) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9150485880549023481910) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 945853783786012680) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 137452107808836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450159) (lf 9150422815860589019164) (lf 1450159) (lf 1450159)) (node (lf 1679437) (lf 134151224066056) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 9224470992137856385036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 792721505079378060) (lf 981884780365135907) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702322573477) (lf 9298059819944828796958) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416787) (lf 17248239642) (lf 16443416787) (lf 16443416787)) (node (lf 140204578857147) (lf 9224119719063502241818) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 981871590655615122) (lf 7600770210677578252312) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393267) (lf 9298122875837170237480) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 17249026170) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 9224173768856100552742) (lf 3244301) (lf 3244301))) (node (node (lf 1324087980348203042) (lf 9298059816646293913624) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 96718788214909369626001440) (lf 9298059835337991585850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1099005867796758692) (lf 1126015363751493640) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391797) (lf 137455463252086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 1504253957957607438) (lf 1157532865769537548) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 69827109511255) (lf 7231871352502177021966) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990681) (lf 1144052852273938467) (lf 12147990681) (lf 12147990681)) (node (lf 7986470967) (lf 6715398561528040243240) (lf 7986470967) (lf 7986470967)) (node (lf 1108007568621101266) (lf 1157552658589745188) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153060609606975676) (lf 9002956948562189631514) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 882783596853706760) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 135251071254566) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999399) (lf 9372026936926361485336) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445588753034933305504) (lf 9150512912042392404040) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803241) (lf 8559928838321111941132) (lf 136905372803241) (lf 136905372803241)) (lf 3522881))) (node (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11289668611578937106466) (lf 6862963501421172195358) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448465) (lf 1157515273717448718) (lf 14027448465) (lf 14027448465)) (node (lf 1117028513516011702) (lf 107761669537806) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5838725145) (lf 8043492064049366286352) (lf 5838725145) (lf 5838725145)) (node (lf 3825655861) (lf 7600878305864728363048) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 1098969579348983846) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 8560036937906308562980) (lf 2105473) (lf 2105473))) (node (node (lf 270365) (lf 7527055291976643887128) (lf 270365) (lf 270365)) (node (lf 16980091053) (lf 9150404814656219037748) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 801730896981164040) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 9224416969833048768562) (lf 3178789) (lf 3178789))) (node (node (lf 1044936279962468516) (lf 9150296715071022415900) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026932878649892996) (lf 9372081009808703979598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16107815086) (lf 7748371178268217606156) (lf 16107815086) (lf 16107815086)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p33738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4537840100ee067c84986131e39424e0cf837705954246497908f863603c2846c35f05fa0c74190831714d229ac845c27d070a40dc153508983121d9c2d085010a0a03e4537908786ee09bc1ef50858b7a1132841c3c7010605cc1d3858f0ae615f43b3898701162732840c18502e141fe1e3808302e60e741d3858f0afa1d9c83ec9ad011625ea83dca6d064224e283cc779077e1cbc3ee50778aa61b9283ac9690fe62c9a839d07102e20f7c49785a10ecd41c60c28189125d41be017800ea0db0b0c0f681b0a0cf03c48258ffaa0c32a2c3f98932a0af0b740a38161006202b4008807700f2087411182210192005482b86211e55415e00b80150002415c16681050ea61c5c3b49061025a0c9c10782471e014186284851120c23c7482a8f20a0c30d4436482970e16154c16086e4a0af0a6414a834506a2339c6759056a05340a43a9505785660f7a829c2bd052d412e2808766a08f0af40784fd98c4216c2700c1eb07bd1fce0c4850502211d9e0c481108de306141ce817085bb0584018803300260b743788e1d0006415a378c0c9002200540098147006600c40b08fd905ba1bc400b90470fe61d9c71685871c0d1d9e0098017045200d40188033002a00042d8820f04160c9c09687670ed21c4c38b88390ea6041c08284c9059a0a5433f81a90d0a37f42e785b51c011fce00880150026051c7ec87f3208f16bc30e8c711c0e0af47fd80f103621404719c32102211fce001800120660b3414c8327208d1e361b6905a8de31454378471f8f1a216c3a246f18a120b740b085110026032401980311fb2005437883510eae40f411482cd20651bc672090651c65161e2de85b085bb00cc01881611fb2051c059818320960b74114822d0116419c8308013000217c4829843d06be1fcc3fb87170e3e1d4c43c8107020a0b442c3905b0e661acc44687010ac61bc2830c27b0062051c0c180ad00220004830843720d710fc03c5069899e132c2c55061802600043f987f70e2e1c7c3a9876d20c1419e28485110a2a00cc0188fd9015a00540088077044203243ab8f211e62419630d84db0941418e065800ea0c304b4082835f066a161c828c88f0f913f6600182e120a11d5e1a8820e85bb0b74019803102c240cc17082cd2096051c05680150022000c28a81bb0f1e1c7c3ab8107099201dc1108f291e561874439c6f30d050b760c180b3006600c40b090332096000c00082dd10e602543a2871b0f1a06ea16ec2dd04f6004c001800103761e2c38b8769025a0d7c2c387330f9217c419a487380660584001800110e60d7c82348738066058482580030002411c0098183016600cc01890330b0e1ccc44687c905a20b7482d827b066a40cc16e82e10006417c3598fd910e5417e38085670de1411e823812ca0bb1c0437845878ee21f542c3505b8e0615141df81510fae41664418772a0871c1c30483bf109621343ed45878b0e410a825c161006200cc001904b20af0b5c828504b815a412a82ac4bd093d414e000812d0eda1c7c3fb843ca097004400a81472095414608287570e3e1e3c0de504f9106211a826c80d10ef216c43b504b80ee0884787504988421032823cfd90ed141161108076a0870b4416e83bea08316ec2d8503f8c3a16c2402c88f100940f614882990c3a188415e8f30a0770b240d95039a01e06ea417c82f0b5940de3df87c10e521cac3eb8775077e161e2c38150a067000c0db8105205f1e3c800c8430ead32263858709203e322238cc719000d3fde7f48788995f11647e54c058e1e1c3460247938192003a391c0070e431c8c39047278e4e1e4a644c1b5191218648004c898e1e1c2c384902f0b5e17ec2fe86c30d8a11641148509064e09348198ff7195e322481ac04f02c204b404a87690e8721d43a15033a05e345c38587090b5e1b14193870f0bfa40c611482d71ffb063c7fe81bea05f344c387870b0e1240bc36383270bfa08a469d8ff7831e0b647fb8feea05f166c2c9902d0a4d2eb6387870d0b8e17245d64c058b8e1724602502d8c3e16c2815c70f0e1217ea814c87510151fd642d87f4a04f0fac812c7e30e261c463888006a04708840d94fef831e3fba810c17515391e1e3938786a03f18841a886c4a03b3f544044fcd800e3f340ce4811903a204280dc06118d520ce41985aca03318bc80bc5ad092620ce41990159086203a809c0250365404621085e4a01f16b43c58875105d403624a82852017204440e87baa01321d43da500783b206f2802c18f05b23f862d68fe10509400e011800ea0031c3438483d707923ffe178867c9ffb1e2c38b87b505093fee01280f89fe3063c16b8ff09ff30094007427f831e09fc7fbc1bf1feb3f1c3da4ff19fe209fa7f9c2811fe31ed438b878b03793fbe16c82849fdb20cc2d64fe581963f927f5c7b31fd321c43bf4fe7854a0a0a39ec8710e793f9601384bd01f13f267e487f49fc71c3438584bf0ca13f8641987b990861ee27efc43b000e1fd47eec85b0e310afe386870b057e194a7e5cfcb08791fe640e87f89fb73f2c21d4fd98e2e1e2c0dd4fd7805a003a7e5cfcb0fe93f5643887e29fa71c3438484db0cf53f4606882989f9f0b043294fcd8efe21c43884fcb8e3620c641885ac9f93216c4184fc790ea1e2a7e2c70f0e12091c2fe4fc3831e06fa7e0c1910501) (ReplayFast.packedGroup 6 0x7bc2898429128a16442cc85289c03005c00980151c4e380415c836f058e24e41988dfa9c0342247004e279276051c00b8013002a004400080f101f6032406584a31c4e415c6fd8dff066242be28990ab89264286096880d0ed7216c3b55057843e42ba713c14721563806700893099d700c48418161006a004400a8013002e02b40c180b5006629f4345893b125e02cc67583c50706051c82b8e2703f2080c2e085e10bc6251c4a4870720de032406e8941212201dc3139092a12313ac29f84af102a205c394872b10ca1dd434883b702a120061e483c10986131440086e106da252a82bc147126a03c407d8365019613f44008079214212042a78429098e178c31c894912960c2c82d4ceb8062420c01a893b006624bc0a380ad002e00540088ceb1c4e051c82b837700ed415e352814720ae09bc03b5057828e044c10185db19b2424407984030192032c225835720ad336666c8cd507bd42460a3907787da01e282bc52d127204744a24e27828e4112675c031006a24ec019892f015a005c00a8011208a03c407d80c900ee01e413783ed19b2335478483df06620dc449c468b8d4a051c3b38ceb09c2165c2d085010a0a141c27d907701f229bc55c8ab7157a0f041e290570a7e1c1467382030b8238247138627095e2054394882110ca162c269868a9c4f1b8478c8629157d38262da840099cf067c03b4a7d85ba051c0b08113006a00c401980b3016a060c0418017002600540088ce71c120f0c8408a7d1c4e24bc49d831b126a0d9484a81ed212237f284ac93506ca051c7059091900203ea713c00d063a0c8418b908d14da389c0d581cf1bf129f60a3909107ae0f2c0a3831d06420c5c192908d14da29ec53480f91c4e06ac6fe84c3098a381431586e514f9389e84a8e271bf142560d885bd1c16389e10281ca9c13339c16e814702c200d40188033016602d40c18017002600540089083212a389c675892f1276382449890b1216b0da406e89410a7e42d2704d0bb033e382485f8df8a177058467590bb127542fe1a68243041d42ee49a8365028e032c07d84fd100238bc7058dfd03de068c21485990b62184c263480187da24f42a181510eee1cb44008446a17317843074e27802200540098017030602d40598033006200d416e8ce7210642541e483c1028e058482b892f127642e407890bb028e03c40798e271bfa38ae26282ca9c4f13f449882c91c2207bc3518949217a38ac2148e27005e166423d8687098e104c26d8e2ca17b0da41f6893d0a8642d285dc2bd1c1242dc6fc50b98062420c0b08033002200540098017030602d401a8ce701660b7484a9057125e051c85c819f1bfa38246fc80f3216e131484950b98062420c0b08011002a004c00b8183016a00cc01a8ce701660b7484a9057028e03c285bc34905d6188414c5057828e1d9c27085010a0a141c27d80f914de2ae455b8abd0a7e1c1485b8a8106d2415a85bc3c5078242a60cf8226a12b051c0b0909519d624bc49d90a912620da470090b106f6252c2a290b582a242ce3bb872d0f46084a858ce03215f06cc2de85b70b76032c07d84fd085216642634e0186d224ec10987a30e5a1ddc0a8853f0a8615144a0893d12960fb43858dfd18ba380470550a999d624ec0a39089126a0d9485490ab06fe252c381854502a21de439788890dae189c317862b1282252427e90ad8bc61a8a855d089215224d413783df0b3a168c62c8c5318ba07bc07d84c50dca31b4351894b0c562522854c9350e161c3462f894b129203ec31584c518dd42560a39077125e425449883691276051c07984fd04261e8c396877702a2150c49e848107da37f421481ef1c15429e2de81b2a12b03c4844c26f06ee067c62bcc5718a60f7a83bc1470ece422427085010a0a141c27d8a8115722adc55e83690a7e1c1482bc1510ee61dd4394872b1042205c83484aa99cf051c0b08113006a00c401980b3030602b40418013002a004482b909500ee01e467382fd07860f2c1eb9081214e24bc18d8315126a24dc1b2908b20f60814499838d0f1a40dc4a582af0c4e41da845c3652115429e17e831d06420c5c192908d14da29ec5358a69040a0d94533838d01ae40dc53a862d055d339e056814700f201dc00681830106420c67383c519d624bc11081f904860744852c399041d428624080fb09fa0fb421490738bb616c2675c7672142035428283651525339e0a38113043a088c11090730406428c49d85db19ce16c430f8613212603ec27e854f07da131a673cce719d60f7a851c1890ece16841ef50a18ece035406b85050a0e2a4c55b8abd061614fc316909f82a20abc3ba909990d21f0284ad057028e05840898035006200cc05980ad0106005c0098015002201dc84a83c321024264848509b8c3216c284cc183064242345368a6f040a003c533808b080e29ca84ac147015a01dc1108223043a01e408981830106420c84d8383078e0f2484a892f1276003c0fc82030bb6178c0e28949126e0c143c69099129542560a38077044208743b390950a02141407c8a6f2126080c84ec5b30b61426e0a3907303f2080c844893b001e176c2f181c50386252449b9061060a0e343c6894b0e1642662a990770dc6425e30985b0a107044c041818502e2044c83f811d210542562d781470ece163c280850502e6)) (q (ReplayFast.packedGroup 6 0x20c08983c321020b7c497832312920c6c49a893b12320f2c17e8017002200041b1835b126241ec09283bb0ed224f438b8753020e139c1d689410c5a14ec26943ad81b6003c10290c512650b7e1e582fd0226005c00a8001063a0c8418b832513ca29ac5348a7b01c229d431684eb04320d8c1ad8a65024a0eec3b48a710e2e14ec3a984d3020d086638282af0f7e1ca43eb8865077e0b7c346417182c200c400a8013002e060c05a80b3006600d408982dd150205c40088919125e08641d680d91276003c25687a1078a0e0c49d8183011641841d081c3126e08042e085e10bc6251c4a48305208512b600a8013002e060c05a80b3006600c401a811302c20b74540817112320eb406c80110432003c49783c5095a24c449d835d21ad12b606c819f20de07e21ddc1870aaa01d40ae43ad802a004c00b8183016a02cc0198031006a044c0b082dd150205c449d8219126a4374830808b127e11ec1e483c5078224640c3892f00220eb449883632172251c3ce90c702ba15442aa89410f4a24f21d6c2190782058401880150026005c0c180b5016600cc01a811305ba2a040b88919030e434c4a083ad02ba14c42a685550aae251449e894b07761c0c31790df0d561b5c442872b102e144425643ad82c200c40b880150026005c0c180b5016600cc01a811305ba2a0486989411276086486e9061011624fc23d83c91232061c000815b00ea24f429d83bb21be0c9c870894d075a1c0416681050ea61c5c3b481270abe43944a184f70aea16a2872c4e3091e162c25590e3904220564418814a1c311ec1e48383074a15ec49b85a9211a140c3828948a1bf0e0c0008939024a0e641cf8769126e253438b82ff0e021d4c1df81070fba138c2b188278e5e209c2c550dd8736437449c43bb8a7608641c18171002a004c00b8183016a02cc0198031006a044c0b082dd150200041dd835b127204941cc839f0ed224dc4a687170ea6041c27185630cca43662c5881f0e66223482e50d38432058401880150026005c0c180b5016600cc01a811305ba2a040b889191276004406d800f21b2434c86ec38307420ea449b894d21b71c0484650d9802a004c00b8183016a02cc0198031006a044c0b082dd150205c449d821921af24e41cd90d3a0c2431604587a1880e24fa10cc161006200540098017030602d40598033006a044c16e8a8102e22464862893b125e0044076894121a624c410c87a08f4b14ec3d250d5880e003a3d0c031006a00cc497891906f2061c1ef8269002200540098017127603b4869820a84331c2c386894b129214f41b5862909d612bc10c881710d21e82869c37904de42240cf807519b2080c2ed8402a18b058401880150026005c0c180b5016600cc01a811305ba2a040b88935127624bc48c8011218a0d641e6837d07020564498894b100624f424090d121a60fb41f78941036618bc1018e050bc6196a869cdfd0852176c0d950d189c213dc28184fd128625244a0830b0c5a14f426948038a821e9610c84470f4a20a440150c5830602cc018816105ba00540098017016a00cc01a8113150205c449a90c51232061c49d892f00220f7c137827704d224c44a3906106c61c1c045893f0f3a431c0ae85310aa2155c4a0894b0c5e086436d87a3109a221a863c18702b6431a3cec70706c6004c00a80010ab215bc2bd8575128a25344a18395219e04143a987170ed2049435782130dde43243ce50cf85fe1994866c3bf20ba432e3ea90c9911e2232863c47b126a16a427084f70a0613f44a1894901ee250418580cb0c5a134c29985271289431600a80010dfe1c24385870d129a252c4a483670c560c2c15787bf0e521f5c1df838b0722049408290c38ed2430643a8752a17f1bfc384870b0e1a25344a58949072a42d61b3830b20ff18ac7004171802a004c00b8183016a02cc0198031006a044c0b082dd1502020c0c2817102e60e741d183a7075641fc1c1857d1c4a40dc380908d124e42d44a8808b12b942ee4be808b136942d61e290912163389c0fc50958cc219944ec4f218a223c82848c19f040d42361ad82ff04fa29f61df8a7d054d420e44187bea06f263404589d29c4b25e4045899c957f003c2108ab3805e0802493c9770116264a48ec91d0116249a540c08303121d9c270858f0b2e168428085050a0e13ec0b98a6f15722adc55e89f10e0a037c549862d06162004269853b0a7a2acc55f838107be05741c1807515020d8c700c2af19d70efc53ec7bf11061f5a269c705095e2054394882110ca162c269868c900309bc5408363055e1f0439587a104250b760b08113006200cc05981830106004c00a8a7d0d4a0b7417e83c307964204400892f06360c5449a893706ca422c83d835704f60a9c3e090370e560e343d0893304263156102893090030f2c1e182fd063a0c8418b908d14da29ac534835706ca09ec15387c1206e1cac1c687a114ce084c345c20514c90b7653e82dd02c200d40188033016602d40c180ad002e004c00a801121061a2c4978ceb12761a940a38017002600540088e0107820f14712909518aa37f410188010b82178c07989411292032484886270595425671286a5028e067c15e8931216a03cc4008e191c160cc449c905787320e6c713c02f03a138963528147022603c407d9095019613f44008dfd1c4a) (ReplayFast.packedGroup 6 0x15641eb83cb030604cc48d896b12c6258438085390f4205344af87710ee61ccc394881b1042162c83484e70a2e259c35286a7142e25a2099c08307864204063908e825f05c40c28035006200cc0418011038a0e9c167813312b22544045895d0afa05cc09790d482670b3c0e283ab07460e741e483c1070605c40c28035006202cc05a81830106005c0098015002205bc2be8173025e04cc86a89c11356266450a89bb0e021abc2af81570a6a16a427087fd137a198418281c70dda223439987d510c60efc346835d0c4e424c4b747fd89fe13e44db87a1137114d62af870108f226cc29a86ef111a1ccc3fe8446866f067c101416f859e07141d583a707460e741e483c502e2049401a80310166060c00b80150022389485d903720fa1c043ce8927066e163c2bc816f15e6425434080d90c6f2afc76b4337806205c40e283a7002a060c059839d20fa0e8c71283ab206e1c043ce8927006a42ec1e282cf079206140418017002600440b9812f066e13dc28190950d02054c8488e06866f40dc71283370c6e2d5c58884810cc21f22588c68113bb102400747c981da054c7168b111c0d18de0ab85a8866f178c85682010d4218dc0e884090d050b3e0e283ab074e0e8c1ce83c9070605c40c28125006a00c401980b30306004c4ee8959123625ac4ab895512a21c041af808b029625743b887730afa11ec39987290f921f5c1df8305059e259c19b85030d5e1aa42d489630a9625a24eec1c507560e8c1ce83c907820e0c0b88185024a00d401880b30306020c00989dd17122d642be8b8502e52d661d583a707460e741e483c507062d625c4c923138226ac4cc870106be052c3b887730e661ca43e487d7077e0c1416789bd066e1a9435786a9137626fc320854b0dc12e165c280c717112e5e26882db13412e2627e801101e52e1623d85a90022031c0a1854701e52d660c18e25217640dc83e891d0e020d7c0a587730e521f5c1df830516ae178c1018503059242b25abc9cf011626224eec1c5074e0e8c1ce8171006202cc0418013002a27742be8b56942b28544e04b57830a05cc5aac01116a3031c0784a1b83a208024eec1831c4a41f448e892705fe422a0e2c171030a00d40188033016602d40c18083002e0054008908102f2163c2c985730af215f42bf8a1b025e04c40e289dd12d6258c4b087010f4203b44af49dd86f20f7c8438269040d071e14c903d0c2e188435786a90dc227720e2c183038a254c4b5895d12ae003c380808b0f3a25444aa81c705e22c4e17c8aef8c3a0a5a0e2c1c50e02291457789c0838b060c5898269124e41f43ce8e2516a20bc40e2800e96a30a5c30e800f038a0be2589c15507bd2bbe2f190ad0d4218443418413005e0a5c1784a1b810606140bc857f0af215cc2c9858d0ab205c40928031006602d40c180170026286c577891b12d6258c4b087010a721e840a6895f0ee21dcc3998729103620842c5906909ce145c4b386a50d5e1a9c323895712d20dbc3704aef802a004c0598031024a05c450d8aef010642040c281790ae62be2588c1a708052be6063814295e7178c85686a10c6e1a0a577c083030a05e42be859303060dbc1ef826f04d224745248a7186d242cc0a54a658c3219ea524c96d011625ca50dc0832102031c50d4a458e021c144f04a358e6220aa50dc01102e203c250bc63f0dc1285638082de940b070417842df933226443ce89aa82e306140af8125006a00cc05980b50306020c00b8013002a00440b882fd07860f2c1eb831d06420c5c192908102f215642c685730af215f42bf80c7140a0b7c09880e11412282c3ce8b0516061e845804a0b96262c543d08b1094132bcc57787a115e10b7e0198a0505be050a502c7010e0a2d2a16fc327024a00c401980b3016a060c009801505be281450d814b142228245058a1509ce08643158627142e0d543704a1b802a000c3b987750e521cac3eb87c1077e286c15382d5020a0a14804875294372be41c88ae8940b286c5048363040a2812515c72b10cd286e1b28af315ee2bc429c84e7110b05343d2c58b0ee6220c41042df83060b7c3d2836502961dcc3ba87290e561f5c3e083bf054e0b54585839515bd1e96507808b140d0b7e56e808b15d905c60c2876709c2163c2cb85a10a02141428384fb02e605e40638383073a0e8c1d383ab05be04cc06f87a5102e05c4380870517dd05c6442853302e22e1c8468b98910b2e248468b9a902f2f845c28b970e0a42323d2cbbd0e0a2edc5dc8bbb0f4314cc0b842df87060b7c5868b2515f628341af8705060a12ae83c814a85bf03e41e2838305be28ac5258a45149228d43318701060a12ac0cf8a1b06ba1da61df82130fae12b6441879e8957080c70486811e350b7e1e282df02961dcc3ba87770e521cac3968821102e1e8c858819f095a14fc255821316ae2d643829068895b084c5aa42df878a0f041db835f06da0da45db8bb9177a2efc5a8853f09a6067c31381f9059642dc37042dd8a6215342a88945128205c62ad90e4824b060c05a80b3006600c40b082dd02e2020c08983c321020b7c49783231292000400a831b126a0c5449b87050f3a04943b487170ea6041c273891907ae0f2c17e84ad0432189c316862b1282252c2a886e48f3b0e1484644ad830602d40598033006200d40b082dd02e2))) (q (q (ReplayFast.packedGroup 6 0x37b462785bd036206bc49682c7057a099c4b183df1bd614e41d4839b074205344b5895712aa1dc435782db0e66223437643478fe6145c4c083468a2f0e844aa8103080a25821a3c7f312360d1c40d895706be052c3b88733111a4354065807700f2099c28b83770896285429389630bee17e44b2896b0e0e1abc377481b840a01da1a3c0fb02de01e413383ed0a2d04ce0978125006a00c40598183015a004c00a8011068e04cc40d893b010e059c4be8923018e2d445248a7107820f241d4839b07422e22538ca71211225ba524c077040a04f250dc56f0b51206e1a38011026604bc40d8031006a031c09e839b21aa14d629a8926925b15bc0e28a8a9037206c0998347025e00d401880ad002e005400880c701e624b45248a1b02792d562b685a8943709a400980c7002e00441b78a171435183e38784870c1d285e1348a169623070c0fc4a498a6a26044934a1b98ba317c1ef4a158b2616541ef49bb8c320bd24c0c0c721a924b603b807904de067c1bb83ed19b1206e099834716a91e362b7847b07920f1c2a485a9084a26ea3a9c70f0c1d14d6045808920c107162a38549080504ce1a3812f024a00d401880b3030602b400b8013002a004440d85351276021c0b3897d04d21d4c06e813303891d4e0b7878b1322248c064875301f51e2e1d4839b074228523a9c36502961dcc39487d704d2145c50284c3098a266417f878d077e26fc37f837f0dc914d63c5829b0a6a0f1440d800d068e04bc0928031006602b400b8013002a004406480cb130237b46f58def0ea624b421089bb84860802496c92d12f126061e28077033e07e41018ea70bc2286c12885fc925b0b5c0e88de8924f24fc0438980923b1f5c1df478b8a6a0f241e3838310360d1c0928031006602cc0c180170026004406480cb01f613f448e8ded189e37ac6f784c3098a37d4856892708f616a42ac856f0af615d43c583990ea60a7c15183bf0faa1f5c3998729111a1dcc0a58929125a24ac49084d10d5e1bb2493c12500262474008834701f6206c0648deb189e13f429a8031006602cc493822907422c441218de8923b00441a380fb002a005c0568125149114d640d8347025e049401880ad00260054008891d16ae14d403b8de7189a03246f582c713760f7a5abcca719ce314248ec0150026005c0928011015a05bc1378517068e03ec1f68079189a31446f3821f07bd145e6598ea71bda32c428b481b868e04bc0928035006202cc0c18013002a206c1c183c10792247449d808712fa0ea41cd83a117122852588c2d7206602244ce491d96220a6c40d83c9078e0d1c0928031006602b400b8013002a004407984fd123a11ec5ab8de71bda0b2415e84c3097a42b46f585a91bde15ec2ba87530f171a045cb8df68ea7000c16682810f6a1c5c3a9878b0212041426880871bee06dc1778de896af03cc524d07716ad24761a3801101e62c4440d83c5025e049401880b3002e004c00a8b591bce37b40cf891d142f108400781c3040124760c1891d149242f40438a1696b303cc056907719ce3a9a5abd0451d4d2c461a3801101e1286e1e283a9074a108450d4ab582062672493c3c9078a0e0c0c1891d124e0d940a587730e521f5c1df82ff061638945ab85e30d420bbc100481b868e049401a80310166060c00980150022206c49180f114e225bc0cf8ca70a69206e1a3812f024a00c400b8013002a004440d80f0951711ec20f85a8903702b4079881b189a31446f382c7057a0f7c6f589bb84d207ac6f482f105ae25e649b808712f1206e40d89bb194d206e29a881b0101285e0448980937732cc0cf83ed0101206e27e848107da3a9c2148cb1058e07d41ef4535833e328c8434517844a0f7a1a3c12f024a00d405680170026005400887670a02141428384fb0a6a145c1e2881b018e03e409e83470732003c4dd8a171c1210042de8202942f1a0470c8e2d05b62e7c5cc865f174126ee03b819f135700bc0fc49698936127430f852a90370f140e280ad026605bc0d18401208a37b228bc7670a0a14042d0859f0b2e06240978125006602b400b8013002a004428b80c701f2421c03b881b027a0c9c00b8013002a00444b48dfd08a60ff24b4c29b002e004c00881eb034e0af42008e191fe2382a40dc7670a02031c07c89692145145e3b385050a0216840c480ad0a2d14d6056881b0a6a0f141cf89ab1367031c09e49ab8ece141428081c50ece1414280859f0b2e04cc0b781a3080237b43fec44d00f104ce67381328a6b1d9c28085a1031214d406380f9210e17e410545178ffa145a40dc7670a0a1404056881b04d20ea48518535018e03e44b4c36f0279206e40d808b01122a2a40dcab5010e2db229ac5350ffb1d9c282850101aa05bc13790a3038a08940d184011bd914d63b385050a0216840c4851781f2421c03b8132838b080c7048ea682e307440fc416f80ee379c8538dec8267379c6f681a7080104be0928035006200cc05980b50306020c00b8013002a00440c28171025e0bf41e1908102f215642b985790afa15fc099813102de25ac4b1896112ae1c041c586af038a0c64189896712a6197c1ad82cf8dda071e86583be838b25ac38089610f42257c4aa879d01da254a0b7c59107ae0f4c0c1831b062a285485c85fa8267020c0c283c302f215fc2bc85730b1a) (ReplayFast.packedGroup 6 0x252433186450a2e250a182c87f126e09a44b286ff0e121c2c386870f129a252c4a489470ace0e44182866120ba223439987d5108a0efc304836b0b820cdc498496590fe24dc1348379030e0f7c1c183a90736253449c856712ee25ec4a4866101da2504275896512fe25142a68b5492ff1c0429986af1267162c49986ec92f71c042f190ad0c8e1a843138641128219744a5880186c21aa429e880092ef0de40c3826907be0ea44a68701070621fc49b89430cca2bcc4a4868109ce03b44a087a1128a153406c89650c6e1f2450b8153089d25962b38701090224f44abc53b21b124ce864881e923714d440bc0d921a91916384868112d9145e4a4870508f60b744a287a101da250216ec18712c90b3e23d81870e1a178c8568af30c8e1914214857b080615542d44107802200540098017016a02cc0198031006a04bc099816f024a060c083816702d2022416e82cf09c2168427b850309fa24cc3aa887f04d2061c40b89a113b2275417f87050c5a1e7410c89af06b2145a40bc269030e040c4d2899f0e0a0c2c48d862d0f420f7c26989a30a761e344cd4755939621fc55a42cf84d2255c40b847b0eaa101443f8187059e26844ec87050f3a26bc1b9839b07be1c2434089db0cc225b2167c103134a246c167870913521a0432f896d998625a60a98c72859f061c1ef83a9073626a44cb865f059e268c4b2c54d1435246e185870506b20e041df89a70fae18ac39487bf055d205e134818710fe267417f89651236273c382879d135a0dcc1ef870b102e27424b2c3a90736274c86d89ac92af264c2028933932a040c4c7887f8742255a3aac2690e1a178c856891b080a1a8430883a907421a0a16ec087030e060c29a897708f60b74270858f0b2e168427b850309fa26144c48983061618b4269853b12fe1c6e545844c826f04dc75342dd88f6021c0b4816703060b744c48705061610144c2810312f21d5438d870b1316205e1b3907e8e37061c38d85a88eab15342a889870f42260a38dc30b0e0a15bc2bd8987131a197c167897b124609bc40b896c859f0c2c38282ce85bb11ec043816902ce061c0c1870d0bc642b420286a10852189c4c2865d0b72040c4968979130e19c44c687010f42260c31f887f1315041e00880150026005c05a80b3006600c401a812f026605bc0928183126a0b74114826921ba255c49b81071292140c48d41078266061c09780310166060c00a80010e0a0c2c3ce8933127202541b9874507be1c6c38587551296041c1b3862b09ce08624abc2690382281410082f90bb640fa499c30b0e0a061c3ce893906e60f7c384870b129a252c1c8866106ce071c82f491b830e1c342f190ad07be080c2dd837d03650b760c1853505ba418243fc3670a6e1a9c400c6ed0dae2234447887e85bb24d485f818705ba163c2cb84fd21a203dc4a580c70702431c0ae4775877624f216ec187126a42fc3ba89490e0a11ec20289431002246c16e85a892370c2c38285590ade15ec4a2894d0cbe0e5448d892312720b3e1ad86af059d248e0c3837307320f7a48dc39506161c141378931102f0d8c8664801926a061c85f877512921c14185847b1286139c40089410c5a134c3d0853114362512400c949126e250c331838d0e0a11ec49a81870aa216a42ac857b129a1a04400826f12620d8c867480181b618dc0a98abf1c591dd623d85030bc642b421486a10b7213142028611125a03dc4a0894309322514063848f196e1e820b7c1830ece1fcc06f80e101a613842c785970b3e141c27d816f010e059c3ba82691236206c400881705fe0c2c5cf481b874207045898a04902f200440d88170e0a2f940818b9e92370dcc1cd90a2902f423440b835b173e18b4700481b9722040c5dc480196f6040c5c3477583062dbc5b88b6316ea18b4185870509a61e8429d8b7316d612ac0a98452895725a4293416f8ece13ec28380e101be1fcc0a38ab9156e2a045498abd0c5a0554185870510021e848518abb070604e454f835b1c0104ce0978125006a00c401980b30306004c09982fd02de12ac4ac8a6f141a0c74192816715d624cc59244ab85fa0c6c1908323132224ec4918965137905be09982fd025e04940188033016602d40c1801700260054008881b02de24bc48d808702ce02244a8895d05aa12ac1af836912ae08144a742d58e0217e44b5416f85fa060c0568505063a0c5c1928a0705aa059c0448775130205bc6f38ded0f8316f40d8416f87ae0f540b7807908f61f047538429141316dc0d847c188f60fbc1f6844b036224b407c85a9194a032c2bd85751d521a045058a091d5e42342688b0282df08140b7477595da2cd44998a0e85ab27945348a7b14d60d94382814b0ee61dd4394872b0fae1f041df82d5054d281e0c18a15010e059c56e8a0712662b9a50ac9e514d229ec5358a6706ca1c141c684aa92cb059c499c3650e0a12aa442c08b011224ca40dc13306420c6c09280ad002e004c00a801116a203ec1a380791be50d1e27e848107da3a9c0fb8428826704bc0928035006200cc05a8183002604cc1a3895914de28343b3816909c214042838b1f164a14fc3828884868f04cc0978125006200cc0c180ad002e004c00a80110fe624bc043816702d202244a8834712b9145e1cd83de868f1fcc48d892f068e26046268c511bce)) (q (ReplayFast.packedGroup 6 0x1c6e3848c6b00be28cc16e800e8d1702ec3a586458e561d7c087416b8e161c245da86ff0b260f741e4854506da162c0a783bf02d6044c810463780aa01c4486818308ee02ea29ac26508ee182a28bc36d0a8a1a4436d886509d7220c44044e18b4a0f741ed80710189134e3c283ad903a1fa21a3c7310ec90cde3558cc6860b2e942b48a9c85bf16b43f1887110590b762cd83dd07a2031c0ae42d587a20f246448356857f18841a980cd053108662dd8617057d05be24a8137800e203c421871c826b16942d08023085104ce4388734825f033c00741258e1215ec2d4410784de067c0fc40b58f4a0542059c035006200cc05980b50306005c00a8011024a04bc0998187020e0bf41eb816f026a24bc4ac8087011225444ae82d508f60c144af833709c2163c2cb84f70a0625844b381030f4225544b1831312a618b4269853b12b62a2c2278075035604dc86a413582de0f2c17e8183015a0c6c18a832305ba0d1c04483ad133226d44c889bd02061c144dc82df081604d429a89b709d618b410c836306ce25bc4df83bb0aae145a29ac57507ae061c2a884f50a2e11e42d44135826a003a28bc3cb030e12ac0ae43ad86460c5418d83d705fa0eb428b8535080a20044d0899513b213ac316821906c625d41ad8205135d14d6191831506360bf44c9899d139e272438284eb0c5a1e7410c89ad06c608144b94517830e13240818801133a263c4d284eb0c5a134c23d87050a6214ec399899b0ade1c6a1d6c3ad060a272c06d89dc875b0c54081830513390d1e191831506360bf40c1893b126a24dc4a487050f3a41ec1a3894109d618b410c836318a90d1e191894901b60d1c273800f0812250a1a3c5510646252418a8937063624d41eb83cb05fa060c0568347075a24c41b183550432189c31586e112950d1e2a883cb030e05741a384ab840a01ea16ec31502de22144bc892705ba021c081897d080a261216ec16f110a249c18a897906460c6c1eb83cb05fa060c49d893512921c143ce907b09562504275862d04320d8c49882dd09ee250c3d084d3128a14ec09c877485bb11ec20282dd12861e844a244ab910a249c182c0db21a905be1eb82fd03060c741908317064a05bc1828169011212ac5758afb164a1c143ce8b0d01c22c7c275862d04320d8c1028ad889570c9418b8321063a0f5c17e850501c212ac23d82dd0a6a10145788b3d166e2ce438284eb0c5a14cc28b453582062c145748b01161214cc275862d09a512ae17e8b3515da2bfc598870509d618b43ce8219161e0d8c1028ada860b0c9418b8321063a0bf45348a6b14f61c143ce80e120f629d4275862d04320d8c345416f82de29bc0438ae082df05bc0c1850501c20c140438adf02061014572430588f60b7453d8a7514f2101438287a114ed05be0b7808701122b8a0b7ca67011629ca083c133025e049401a8031006602cc05a8183002e004c00a8011020e05bc4978959010e059c0b4808912a2257440b8953060a1bfc385870d20ea42d44b3430592a6256423d818705aa0c144af833709c2163c2cb84f70a0625844b3830b0c5a134c29d871b12b50d6630e82f0866f257c23d82dd080a258c3d08960860b256427e895312b211ec0c385510b5215ec2ba896b12c21c04081895507420c141ef82670356253c1b1833712ce0c2c32f90cc866f0d640a983371bf90d667538337898a1084351430592b20d641be83810356253c83a880312b60fb40aa8ea682df061c0c187670fe6037c07080d309c2163c2cb85a10a0e13ec5378aeb163e2c945908087011218b4382830b02061e845708b1d09a62bec591853d07422c9c1c083df0956099c2fc824102a606ac17c82f11c0a185c33d41078266061c0978035006200cc05980b50306005c0098015002205bc083893b010e059c0b4808912fa26d4134830506f20cdc1ef83a11332040c4dc80d90816003a19bc6ff0e161c344df89bd01da19144db430584d2061c4c8878b060a0f7c37f870b0e1a26fc85a89bc860b0dcc167c37d0419041e00880150026005c05a80b3006600c401a812f026605bc0c381250306041c1bc82cf02ce05a4044833709c2168427b850309fa246c134875507be0ea41cd83a10d02200429a89a113b626bc84a897f13ae03643c683048a6b0ea41d08681148a09a408187331352269406c878d0cbe0c163e48304866f02240b4816703060cdc29a86ff0e161c340768637080a273c4e889c90c8b13ac322463784d221fc38687090d0218dc4d089db212a25b231bc70d0e12040c4d489a501b2197c4b486369003267c08189d48a6b09a41bc818707be0ea41cd83a10a6a2914400840513a626b44ce89cf0cc203b44e484eb12fe27342a6856d0b5212044ab89c290030de40c3826907be0ea41cd83a10a6a29143aa847b05ba03b439989a113b2276c4d789d513ae13ac84a897e8e67040c4cf87a1134514d62f190ad0c8e2bcc35086270c82101432e89d113a626b44e4870310010cde0b48087030614d4202898501da260c27183370dfe1c2c386898b13121916314853d0a2f162c87184ae866f11ec16e89870f421c0c382898b1312190485642cf86f2061c0c1891b04d221fc49b82cf0b4213dc28183df128625241d486630d0203641828a1702a638b2182ca171dad0b3e43f8937060a24fc2028943059e) (q (ReplayFast.packedGroup 6 0x347c00e83eb02d21f8c14d862b0e2634dc3d988090b66194c25f86110c26349469d8d3f0922124c33186ab05091b4e098806f0e1a1c245fb870b17f2182c5c5862b098a34da305c3d707a238aa0b4c3eb02cf134c0cd413182ce04c43c9416782d200ac0b34169987a01bc671870907b60f5c398416781021704387870917ea16941ed83dd0186244c13286ff08ee182c425872d104a1f6c424872b10ce326c60f870d17ee1c2c5fc859307ae0f441e490a302f2271c56184f3062205a40b386910b161b4c1df47498c2e3f3a398c1f919fa075c5974131826230f20cac7310ea104c600f83d707b601bc3848195165e07e400485a50b360f741e88227018a2d6c4898c6b00ba02bc5278c9b02ba091410381310145065603787090b4a0f741ed83d1003e089c0628b5b1226338c635819500ba2e2c0748a4e8e3700ec61c408180de1c243868bf70e1e2fd41ed83d71a5617141018b2e80df1c243868bf70e1e2fd4040802100de2cbc2e2871b035e16dc695471b8442020238bc0dd001d0866827879e80df020401087090e1a2fdc3858bf900de18ac3148b8b17e6067c076807e80df0204010805503261c343848bf70e162fe410c891300de293c03f854506da067c5c5830b02fe427a037c081004201bc69b865b8b7640ea10cc219059234da10cc70917161c343848bf706161c2c5fc83670e1e2fd423b82650306020402a81930dfe164c1ee83c9055e1efc39487490fae02dc1df808302ce05e4561408181021c343848bf70e1e2fd42e28b2f0b820f6c1eb8fc5040106962dd82c920250206386870917ee1c2c5fc82191716069432d8081149e34dc076862917e5196e69585b70e1a1c3c2f341a58e1208641648b8a81031c2410c8b8b0b4a0f741ed819f034a2d6c0628081122519562db870f0e1a07bc2f342199a5616dc386870917ee1c2c5fc870f07ae0f2414d862b1a6e08643298d130c22179c69d81ef19fa0bcc16c809c8c8b18ac5c54637905a16b2302c04d0bdf16b47e4843889cf031c00744e189a60662237c77311061d7220dc72d109506de27985168103051c108805d010231aa0b5c65b0b5e195204ec70f0e1a1c2437f8baf176602745d0847309de170c23789a903020c4420d8b4f04be182c424872b0ebe043c0b580550e1211bc4d4809d174216941ee83db007a0314486416b8e121c3c5d7809d174211cc3868bb30b861c2c5da841b169e1bfc12f860b10961cb441287db108e1ca43b981b71a6e18ac5c0846f13520c440c0871709de03b40b58a3288371c2423789a90e2e1c3c5d7870d176602745d085c30e162ed42d283dd07b60f5c1e884e70c562e0420d8d2b0bde089c06e80ef01da138400780790082030c585802b020d17be387870d0352067c2f744e18e121c3c5d7870d176602745d085c308de26a418884ef08e61bfc30281810c8a212220dc7090e1a2ecc23789a90622060404e8ba109de1c3c5d7847309c2106c02a807500e228cc48682650c6e1d243a687290e5a1dcc3ed882502d5106e27087090e1a2ecc3858bb509ce18ac5c0846f13520c443878baf013a2e842e184ef08e616942cd83db07a2115c11383e10326067c20d8b0b0fe2098c0f487310f351386384846f135202745d0803d09c22432237c1b70e2e1c243868bb30e162ed469b862b0e3506de387870d013a06dc237471b81ce2e0238bc70b0e122ed43868bb3174e18a4273c09d08de0fcc69b446f8e121c3c5d7809d17421c345d985c31a550fce387870d036f16cc2f2409d8e1223043868bb30e1e1c2c5da85a50b4230f40db809d174e18a469b83050852347c2d985e7002e196c32881d30536185c68982810f660b243898ce30efe066a182c5b901af009c20140998b4a0f741ed80c30132026c300409d8e2e0fcc1f087090e1e2ebc3858bb5036e2e8c60f846f0a821c345d986ff07b60f5c21084e71a56171458582030402074438d8055088e035c3ff87291042162c04e822100f5027638485a507ba0f6c061809f013a0c1238dc709036e2e8c2d283dd07b6031438d890c8e2f1c240db8ba30b4a0f741ed84e70e2e0314635890d00be1c6c0758a328e2f007c2d085a509ce10a42e087090e162ed43868bb3001e1d5406e862b1701139e384859307ba0f6c1eb83d1079200b4204817921462ea454e80ff135106de61e87090e1e1c342d285a10b360f741ed83d707a20f240db8b0b09ce0fb422b84290bce16cc26380cb003e003c01680c32146243401d89a889cf1c2c3848bb50e1a2ecc5d386290e1e2ebc0db8b0b0b8a10fc6958d370b661c5a0dbc70d0e1616942d083db07ae139c69b81b70b8210a410183ed07de0b2432d41b789ce34dc21f85a50b3634ac2ed871707da06dc22b4717987a105438488c10e1a1c2c32d86510536185c68982810f661c4c3f187170842347a38bc01707cd06de27381d3087e30f420a84a307da347c00b83e50fc61f9438987170f121cdc0db87558e121c345d9870b176a1bfc00f80d7001e037406d8b8114660c2c28b41b7987a105438488c1005a00bc2038045193633f45d2808b036d139e384870d17661c2c5da85a50b360f741ed83d70c5218ac5d38b8107da03b422b801f01ba003c016802f0186041c03b40d78e121c345d984e709e62ea44d4840901ae003a3a5c2010e6b00bc399c24703a1) (ReplayFast.packedGroup 6 0x16841eb8099188201bc5a4803b04a91ca6384870f0da6297c3858c190e1a305c314862b100101be384870f0b4a0f6c1ee80db018a245403780990e1630643868c170e522e343158c4118de02bc64e80db07a21c2438786d314be0b741ed8227004a3f5a037c06f01b61c3c384901b16bd1b4e06d87090e1e16941ee83db018a2454369806f00be31aa394c3db07a242a2369c5a501b6182e2cd84528a831f8c4ef4517804e003a155c28706ad09563b389de836f16f420040db8e161c243878c190e1a305c0db8b8d0c56221456a851713be0c4427980550dfe0f5c1e480fd013a095417a865d0d1a219439487730556297c0a980da855706042a287a481b71c24386870f182e145c4ef831109e61bfc3858c19036e2e34315888515aa03f404e83d70792095417a865d0d1a219439488810f7e0d9c00f87e907a20aac007830501b63304600853d0dae1a94198887e88d303440074337822e0cda0dbc1b704ab007c3f48792836f2164387870d07ae0f440db82550caa1b4c1654255836e007c1eb83d10c16095416585bd0ea909563f488590e1e1c240db8255039e182c4428ad50e1a305c28b89df062213cc0c0870b18321bfc1eb83c90c4e16e417a865d0c2219ec3468651080a219c1f68bfd0e5601bc2b48469104615023cbc84d0f2d1da600f8755844206ba305c1b704aa16942d0842888df060423742558a2e1d520dbc7090e1e0f5c0db909316be0f441658193110a2b5428b89df04aa212a0dbc7090e1e221456a870d182e145c4ef831109e606043858c190dfe0f6c1eb83c90c4e0b2404c860b01fa027417a865d0c221a344328729040616cc0db8a5f0a8a1f5a305c7090e1e221456a851713be1c3438583d7079216e430586510c220bd442542558e161c243878c1906d6221456a88590e1a305c28b89df0622060402a86ff03822ddc1c982550ed12436434875e813f16941ee83db013e030a465c01f09cd22163f4801f001e031c44248c1803e003a446c7d9077d22162c983dd079205d243fc35717a9216600f87e90e121c3c28b89df001e1c3c384859307ba0f5c1e480c7019205d41788ad5109703f404e484787ae0f4406482ca905b16d42f248178e1e1c242fe480f8442082a401c70f0e1a1c241ed83d70bca16dc58885fc8a8315042c547e38e1e1c242c983dd079200b43f1468b83021a2a3f4c02d0fd1200660080ed17191f8e0bc87e315a91fc62d2859b01323f8c2dc844c8fd31c24387859307920f740bc8ad50a2e277c3f1c7e301fe301a3f1c7090e1e164c1e483dd02f22b5428b89df0e1e1c242d283dd07b6102c2048bfd01862fb448a803d0112309a3ebc5a50b361dcc3d2805508ad1f2641487628f4b0db40a847a1819612723bac72f03021d8c08743f38e1e1c241f985c30ee90fce387870907e62fb238dc5c50e351cb6396874c8f37032c06483570a4e1b0a237c10f08de05423bfc7b50e9321d442c471d831a0644668428183221c3438587090c2219ec33e865309920b3414d849120160a0238bc71d000d03be68983d707920bd40778d3a8e271c3438582c90b76194a322c18f1fe50266098809881df0b6c04e40998c8a16cc387870d0bce179420a87491a3e16cc04c870d0e161c4c329865101de1c5a389c1d30132184c3cd829b059206441ed83d1187a34fc671801703361dfc38987b305060c9c1988cbf0f3f031c007820d003e089a3cdc6150c261c34385816b094630f46928d3f002e0fa43f1871310121e3628784928e93344c386870b0e91191604c83db07ae0f441e490a30c891e2e071800e8eeb17245a447658b7606c2322c5a50b4210a4386870b0b260f6c1eb864504060b242dd816b0ca6104425f861109bd19162d285a108521d542d285a108521c343848d2b1a3e30f420b83f317dd026638485a50b420f6c1eb8131013210a401782011a56347c61e8cfd03c2105c59443f38b8a2ca2070c70d0e16038406f816a8133026438687090b42164c1ee83d7079216cc1f981b70812184430b802d005e0be40bc8767013a19143b289e10cc6276a3b2c709020203f4565475181fe3022327c70b0e121c3460d870f183216942d0842917e2170c01e8c38836f1c34385865301da194204cc1b7001a00241eb80990592419a04cc00900de026403c864e81331c2438780988c9f1c2c38485a507ba0f6c1e880c5044e245c80d8b60836f003400483db07ae0f441e481b7214603ca0dbc00d001206dc078851787b60f5c1e883c9214506de09886270592193c073802f0e1e1c342d285a107b60f5c0fc81b70bce10a20dbc3d707b607e4387870d0e1217b43aa81b717de27845a585c70ea106de1eb83db03f21d54387870d0bda1c2437f85171652292c4e0830f0b8a06da28bc3d707b607e438486ff09de170c66f8cf91872075c50c896b0622145a3aac70f0e1a17b43848c1713be2d245f685c90ea3010461c46459a2e0b5c68143058e1a1c2c06d80d902d5059e1ed83d7135504c62628304810316d421083fe80df01bc386870917ee1c2c5fc83d707a204c404082cb0c8a34da040c16703a60204398c70f0e1a1b4e2d985e682cf01bc67180810e12232c3868bf70e162fe43698bf30c5234dc0b5830507e60a6c68f8415003a059c1f346d38262344c0378ce301021c24465870d17ee1c2c5fc84a30da6))))) (q (q (q (ReplayFast.packedGroup 6 0x306c2798311030601c45a6803b021d01c6384870b0b4a0f6c1ee8041018a245c03883d70b4204444f1864f00ea00b43868c1b0dfe13cc18885c101aa21a4433868f0cba164c1e482810caa009417c800f176a1cac06584de850300b42d283db07ba03142c983d707a20f240fc824503a2028c17a8175069e0956113820681ab1c2438585a507b60f7402080c5122e01c432785c100de1bfc4248534808301d4038870b0e120f742d0859307ae0f2400f82551196003c06480cb022205d43aa89e315ae1b4c32e804117e203f407f8bb51812035417840418e161c243868c1b09e60c4403a808300de1bfc1eb83c90b8601043478b4d10c6223c3d380fd176a28141788b79036a096c1c9822e84ab00b403a40e58c321b12038c0e500ea00b412a800f019201c212ac02904a901c6037870b0e121c3460d807117e2170c03a802d0cb616f4394806f0e161c243868c1b17e2170c03a802d07ae0f441e4828105aa0d5c67c82450b6226ec0e842819976343c03a870b0e122f6c1988d31191233e406ec245041d0356202828080e301d4016825500521c2c3848071169a1e4c03a802d07ae1c2c38483dd0b42164c1e4872902ea1de4385870915ae01d401683d7079203f43b98bb5080a2814055407184aa16f4014870b0e121c3460d806f07ba16941ed81d3036206bc06a89e30e36245c06280712006037420142558e161c243868c1b00de0f6c1eb8203169a171432d80270f2501d638587090e1a306c03783db07ae1cbc239807501ca0c1464a40e58e1e1c34071c421105901d6385870907ba16941ed80750186245a03ac689019601d438984a30e5e11cc63f8c8d003a1c2c38488df003e03940758c271896278c531803d0076017427083e880eb01d42398c9d0e5e1a24065870b0e121c3460d83dd0b260f6c1eb83d10792300c3168b8f0596188c24e817915ae1d340718c2713c600f401d80fd17e22d345da840503f2070412a474d8e9a1a262398c8d00ea327438587090b42166c3a78c9088e70f742d083d702221c2c38489e30e121c2c2d283db07ba11cc06189170b260f240bc8ad701122ffc20287508cb701d46968cdf0e161c241eb83d10596343c1528b8e88e71e2c037870b0e121c3460d8bf10b8630e4386870f0bca16d432d870b0e1210440378bf108e6306c27785c308321fbc426876100ea0f742d0859307ae0f240bc8ad702fa1d5426d8c41022231144f18689021d1e2e385870917e20f742d285a107b60f5c0618917007a1de608889e28e5f1cbc384870b0b4a0f6c1ee80c3122e009432d85a10b260f5c1e4811102f2278c56b803d00762fc45a68773080a095407e8bb50f2628123b9c70b0e121d42397c70b0e120f742d083d702221cbc4f147638c4616c23aacc3100ea310438587090b42166c61a874f898e12a4601472f80de1c2438585a507b60f74061891704ca0434397430f861e07a23a6c65b20c51cc630d8fd28e5f01bc23b870b0e121c3460d89e309e60c440c086ff021e1d8c414884f0c0d11be29f846e8e27003c32dc06f0e161c243868c1b066e2fc42e183dd0b4a16841ed83d70186245c08889e3007a30e4387870d100617b219bc40720550956384870f0c010536427814b90521d3a077c26508ee02da03ac07501de01d4385870907ba16941ed83d70012196c017802d03f2030c48b873104a901d603a833681ab03543c540998c22427203ac06f0e121c2c04c8071122e11dc132807514c6007c02a83dd0b260f24389814d0226232c12a85b3005a1b6c5ff814b02f22b5a36dc70f0e1a101c2f2414b830602242b480b70e8e1d34447884d0ef61ddc0b683af029505360a686da8e271c3438585a50b360b2422684c502d5053638587090e26304c1ee8593079217040a6817515ad1c4e2cd85930a56149c30987f0829b01bc23b826503061bfc29c8117029a1de4414884f0c111b6e037870b0e121c3460d83dd0b36164c1ed83d70792095400780cb0a4e05d46098ad7022e32ec182c5c504062d3212ac70b0e121c3460d806f07ba16841ed83d7005e07ec0888b4d0e36278a077c627066e232c00f80550e161c2437f859b0b260f741e883c9001e0c1406580c902ea03bc5b08a1f06da05fc2a281510ef21cbc44486d70d4a0d5c294825481df0cdc02a80ee8da71c2c38485a10b260f5c1e484df05ea3024081809c8503091405540ef8792164c1ee81750e1a1c2c38480ef197e344c69286110cfa19ec0c882cd09920a045318ad7022e0454806428186d6189c386870b0dfe03bc60f8d131a4a184438986d30db616cc14046db8e1a1c24530806f07b60f5c69585c504062862369c5450f4a1b4c36d472b8e161c240808c0885030a0425186508e53031c7fc46d39112182e41487788a8318442d8444f8b7216c2070c0e114ba290c0908a02866f02642d2860a81c303845588117179d0b761f6845684ab1c2c3848b61150e2d7419b8b5281d301bc386870917b2171458c40e1823a045456940db99f234bc16c8d0e80df1ca406d80e100de31ba070c7090e1e1b4c52f80db01d2038416e800f0e121c3c2a040e98e1a1c2c07480eb02d501be03787090e1e16941ed83dd01b6031448a87290b3631040578c9d04aa009c22742558e121c3c06d86d314be0b747eb406f8e121c3c2d283db07ba036c06289150e52) (ReplayFast.packedGroup 6 0x26024ebc47d081d27560f781cc838f071c37749d3922a20a24e8c0290b7a183c13b8273035d273e25185090925273624889cb882a132420849c9805e00b472949c7802e35f24e1c02f005a39824e0c17103911be618a86f905e926fe3dc8716937b187c24f849d09aa14724ddc46112fd26e636586c306ea1b924dbc1c10bd926d61bd86e4935f0c6434f49ad8c3e1e8217dc0d1052d0bde17d83c305ed26ae1148fc29353078443f49a7819612e424f49a58c3e032c25e87a1093e0ff426a841d0a3910e620a8438934712f470449a186461a7a4cbc997093d147628c851d0b51267e170884a933b3fa448d499b897612744cbc00b0805264e30f84a0817b02f403b4991a04a0f9a4c6c02f1195262e14d8fc09313005c38c49878c2642724c2c2db12cd260e017897293030b84085497f883a103a4bec421081d246e0eb891a92f711e41ff4979802a1c8a4bbc2e11f8525d640590c10215214e429885e8f9f18844b5477d8efa1f3a4b9c421082125be21f84a3080525b627c869e92d716d42d84969803a00546c74967854a3f024b2c2db1f81258e42985ac92bf0424800871692bb005c39149578e46254e3dd8fc092a30cfc14b494f862a0bd2426c5bd1099253624280c292970b1c0d9494983da0bd237bc6f70bf5251e12081eb0399112e225840292830e8c0bc493f815e01a249bc29b0cad24c623e8930887310e4207493184ee1d4a493c1e3123700540cc4917887a245626484590825244e1bf86e4922312448058fc091bf02bc00987190e7e01a2447c2a5110b3f047f5819c889f184c2274883905e1d24334487589521242438c827112921a63d6872490c7054c03f485b8b7a00a4201443988b210e21a9c62106a62156066829690a72044248484d805206ca421c613208120ee06388629073142422c843c9053144424a43b982fe0ee20dec18d037902d60bf80b490370c5440d481d82fe416a237c4ed08dd138627684e081f71c0c07d48078636421a3f0c70d21591a4638286908d1f1c14347414f82fe053a376c7010dd91bbe38086ee8dd31c0437446eb8e021baa346c7050d191b5638186d4833306340cc419d831a06720cdc18d033502ee0c180ba816f060c05b410f8302043a36bc7030dad1b6638186d88c0f1c1c30347d18fc21f423d8c7e10f611f4e41488068efb20a43be40078fa6001a3dec7d30f791d6e3e9875a8e771f4c39d476f903a1dba3acc81d0eb11d0640e87408e73207439c47ad909a1eb23d1c84d0f451fb643487ec8f8b21a43e247ff91061ffa3e5c8830f9520d642188548edb210c3b6473f90b61cfa415c87510751cde43a8736904b21c4429482390e220e22d6c8350b59162e415858a904320942c5481f9046162a3eec8210b151f6e40f858a877f1f741df47258fb60efa003c725000d1c5638a800682db05f40b640b9830602e2440c1911fcd0a0e0c8828290ff063c0de41b9831e06e20ddc18f03750e063858380836f00a40db40ef830603ba083c31b020d21e6010904490cf0c6c8494865804a41b2062c18b018903060c580c0817f062c05f40c38316030a0aec18702b905e60c2817882eb06140ba46e58e161b92351c70d0d451a8638686a08d3f1c3434f469d8e1a1a7234dc70d0d3505ce0c2817282ef06140bb46fd8e121bf2371c70b0dc51b8638586e08dbf1c2c36f43dd83160f721ddc37d07751f661df87d90f2b21a43ca47df877e162c51a87de90c7054c0a147d58faa0efa42ec3bf0fc21f7a42cc465005a104a425c18f200d14d60278534909308a410748378c2a16c23d3c88f0f4d20ce1938211041920b61a7820e900706448064801848a00ac0e847f186aa083a3f7cfc71f851fa6008800e81cb32241aa870b0e1203923f1c0ed02851dee3bd83f28faf1c2c384901e8f7f1a1c33447a5957a022448846ff8e1e1bfc3d285c90b8a2f723d2c70f0e1a2fec2e38bde8ef71dec3444793908621723c5c84310f11dee332871a8dff1c3c38686fe8ef32d042e18b228da70d3c14c46898e1a1de438686d3180a1a22142c19105091de63698be50b8a2c820b4c18d02d11dce287851519711dc6386870900de30442e28b448ebf166c2c9852b0c93033c292409d8c920104385809d0c921aa45d547558e1e1c2c0378c0d0d522f223a8c64f0e351d3e03682268e9b3f1c3f2474783223f820dfc1bf0e43001c39087908e8b16b4003872110691cbe1148ffc8da71c3c36946558e1e1c3438586548da72cec6028be287e71c34384806f07e61b4c2e38bee8e5720cc24a471b8e1e1c3438d8bad173a17145cf471b8e1e1c345838b090b862bea389d00f03791bfe5998b350b862c72369c70d0e120fcc5a546898b862cf232dc8370b59195660a8b470b922faa327ccfd1a760b6468946498e1602745c986a71729010635786ab008118e617c82988c13063c81c45438112022c546453582c202540038fdd0e8913860bf830d021d11ce31c86490b610f76245827901850e061c086e2877305b43bd888f0e8e1dc405b83b9029d0c1624085490b510b56383860885031c2c18f86410d3d054606884a081f70db436c40f581f6002c07a41118b1a164422940d5804a282203ac18300be150c0a840718c2a032c25f849e80831c2438583dd07ae168408889e301aa21a43af85a507b6010406289170e1a)) (q (ReplayFast.packedGroup 6 0x16c40c78623105e193c3f7406f804a06c2020cd2b008201ec03783590b361a942c98525066e04d2020c59b0d4a164c29280db001e01047e285f100f61c3c3858709102e09342d885fb08b20f240c7819111b2236c67786a9051e23121e4c8310fea10f40288c9a8083036c007850f00821dcc0668fc5102e342c8188cf486b317c419b8c6b009a1c3c3848fc519fa17ec0c78cae866f143c6924167887a116456a8412826b1c3c38683db07ae04d40108be917ce080c2e2877881b700bc06d8359005e00b464285a507b6030c2c983c902f201ec387870d07ae0be46818167081610242f2865519f201bc37f83f30e3619843d2416786b200bc1eb83c905f201ec387870d0b42179c19b81668b4300bc1eb807b07b6080436d902a86b301ec387870d06b20cdc2f24359866e0d621fcca6b160603fc4aa4359836a0d6406dc0db081640aa1acc3db07ae06d4100807b0b42164c1e482f906b2137c695871b0ec6193a1acc3db07ae06d4100802d0b260f240bc8d2b07ae0f240da82f900f601bc344877b0e36311408181e114dd059e67c877b1a0503a616b8fc081b71c3438483d707921a041ac867a813f2f3408a8a5a813b185c2d8407b813a01ec38485af0e161b1469f409d80f61c7469f407b8c0a16942cd809d210a0084110807b0419027638787090bf616bc38680db013a0024203840b02ce01ec2f6867b013e34aa04ec605003e036c3528fc50b5e1c3438483db07ae0f2403d8af3001e03a433d82f9013a193c14988470b6607ec57840e9801e1a9457980db00f63f141eb83c901d22ae4179864f013903a62d78fc5001e1c2438683d7079219f406482f081271d0c049409f8d4a3f14384870f0bf616bc1eb83c901d21d7c57986390ea101ee302870f0e1217f42fd8205013e01ea06dc5f10d4a1c3c38485fd049a3f1411485fb08b216bc38685a50b36164c1ed83d7079210fc22683f515d616d40fd83f9001a102c33d849d05f2149406d83270bde1d443bd834f1986327c3b990348bdf1c3c38485fd049a3f142fd845919f232540c780510bdd036e074809d0532036a1fccfc507b60f5c2d2859b089a16d40fd8aeb07f21a9438787090bfa2bcc3cd820515e303a4695479b8b5e3f14007841115e21e6c1064b0181964152579c75f001d181638485af0e161814362871d86aa1c2438585af0d86322436283270a121c3c2fe82290bf611647e2824d195640d464246058b4a166c22985930c0a14ac38e8c6b197e34fc02685f10a2a23247ed471d9a7e2bcc2f885bd0b6a2c02302c6050e3a34fc57985b50be22c066718d2b0e1e1c242fe82291f8a33f40ec86088e3b181469f85f107a20f6c113870f0e1217f4580824d0e3a01446254b0187a20f6c113804d0e3b1c2438785fb08b208341a7871d0bdd18162de8af31f8a34fc384870f0bf611642f88c6b0c0a33f2579cd1f088a31aa578c70d0e1216842c983d70792033c0668fff09bd2bb6288849295d716942cd83ef08992ba6029843c95cf00741f34ae59456207a571c4a907d12b8601781ce95bf3fb456ec7b91f812b6e114820a95b3007c0a980c701f12b5e0b0804f025a430c0854acb819a0d3c0a2472b89a21caa46ecaa71532040449c4883844e0832433c4bf09390396017841080df01bc0728d3e8dff170432a86fe81cb3f1407247d785b6220a072c8dd082a1c34385870907ae0f2467e8c890b621f5c07283550c26187c3f88d131a76193c17986c7041a34dc6928229175a2ec438d850913c6219c3c88b7f102218bc24948dd80de2372559c3970ddd237669f85b10c26186469b86871a7519561ed83d71566103a2e3c02d081d01be2e384150be201bc32a81d3159501be2f885c700de1aa435388dd0b922b2a56ac4c9092923762f886a50e1e1c342cd859311ba302c5e8865b0a4a14ac3de8731069e34ec5058d128b8f171c569c5f11597205c7e282290c1233f2561c01f019641ba55fc01d07d52af60ec81ba94d329a4141475187ae0f2417984070ea1276e39388408ee30b3414d82948eab074c4ed40e98eaa03a402087708eab1c3c386870b0eaa01043538bd317ae171458b47558e161d5455e85c516861aa458a4abd8e1a1c2c60786a917952ae62d0859301a2137a55bc19110610b7e0c6801d05bd2ad617a81ce95631eec1424a9d8f161ae2549c4c701e91e6e38587090b36164c1e883c90f36003a16fc2df07d12a1e27587dc9503032414b4a7b8a1e1252302c18f0c0929d60c7883094e70b5c3a3493f809224fa538c01d0331237e02488de94d3402c2494a678f023f1c43f4a638e4221fa3bac775077d208618c86a0877b060c410881f0e5a243405c83bd021d29860ae837901ed297e2a8837386e6057252ec5470a55293e31080c920a5292e27e84f50819292630f8523019e127a522c025035d290e0f789d5039e06c418983a105e928d6268849094670b340e74a1f8bc6195a50dc2d910fd2866170887e942f1324251849c942b0af417d4a0f8a46033c4c94a0d88fa1d4a505c2db050928261bb826707bd281e36586c50a9626d2502cc6318c20f7a501ccb9196a0f7a4f1c2d90371278616c8fc093a300a42de89d104ee0ffc4efc4830ea527762ce85a7030e062c3fe49518c420adc4a849db853606c24c5c1d3131527663c9878e9317262c0d8498189a2) (q (ReplayFast.packedGroup 6 0x62c0c48afb133200ec4834b7f8c420cfc3624b7b86360c4c0e74b6d882e1a1c1f48b6d0b9d252e10f894a96f3144c24a48e991fa03f44744b7784ca11dc16a481f8882110c40f4b75862a09a40e0820096e715fc0bc4b718a26124a27ec4fd09ea1042145c5af051606ca1e0c4df0c460f025b7c491203a0fa25b6c3ad107d275e67582ac8c1f183c4eb875296d7099c1ef4b5d89f21a6a5a4c13300892cce25180f29647054c09e4b19862601020d0cb33048e0682575c2210419219643283de94bf10a420849d5875615fc0bb41a18342083a44ec4a301ed11562a586e283432ccc22b81a10476090c102889d08aa0f7a44ecaeb166607b458c85e7858606aa0d0cb33005e2bac599889d04162ccc5758457043e086c1ef839903962bac22b821f04360f7c1cf85e70342167c5ae41a188ae2bac10f821b07be0e6411081a1033e0d2c3b38b3303a2003407b8a5f01e11cc60ae80f48bcf2ccc57584570b6e07bc5a485e716462da4398820b04362752398c23b040a1cc25b4c20d041e087c10d8b6784860f7a5a4c45715d62ccc587873113aa24c2591c1ef0b6e0c7c18c8b210361275610f81ef0b6e08144ea81cb00120e640d8831307bd1cc60f785b704160834591873104860c4c5a44b4584422d125b1c31907bd2d862db909a96bf16ec2a04b45968a082a5aec7530bf92d6e35486af11b11b062b886c10df92d661d090a496af1b1c5aac6cb0c261b925a9c57b074a1bf25a7c5fb169b180c5a5c26d0ea50c162b68304968b092c106802104421da459a8b4503652d261b783de950f2a1c36b4b478012083410581af03662d0c1b78b468a0f141c3b34b4586de2d125a3c39b168b09a41ef4b4383660c6c0d74b3b882e0f9a59ac22100421da418d81b2966706440c78f3888ab2bac10f84551632252a598c02f081d2cbe05780449653140c351445595d61154575821f0b6e0f2c1e6820d06de0804593c02503552c962a785a8964707bc0d78b218012073a58fc02f08252c7610f820c929b01dc4a6807e88ab091c22a4b19804a2baa22ac21f0415114622a859908a12c5e33e868309f21a8a589c73b0fd52bae0c8818d031e3be41238aea962313ec3b34aeb831a06440c78ef915d6389a578c24500562bc406e4371841e0dc41054b0f847609cc1054b0d848e082a585c34109ef055409e430589ee0c12584c24703992c1e12387f0960b118c2094af38686083256ac02f15a92bc60e6820b07320c545044aeb832206340c78ef9005e115c1238ad5839a0c541078399149b29341074ad387462ae62bc8178951715cc0bc4a7f848e29fc4988a85873a05e253fc57d0afe180a531c243040d29361058a0984de0dc41ef49db848a00ac0e648b7862a0f7a452c1ef0bd522760f681cc9137086c10548998056226222bc3d5031606141e783d9078e06340c78457114a276c66580c9134a002400f87e718ae31ec44e889b114e058465148a7830a061c1a7813c914b115c0c381890322063c012889f114a03cc676800d018e32b43f38c87114e30b23f3c18b030a226222bc18b030a06440c78457113e229467687e70e5232b461688a71132321a453c18b030a0584057889a8fcf06440c7802f19d9115e22b802713b603243f3800e8ffb00bc460445787aa062c0c383cf0b4e16741ec83c7031a115c4528c57003e1ff2452c18b030e064444f887918b5115e0c884571a22227e012818703120324823473f94120faa22bc7e708ae063466a821109461cfc44e818b088a227a3f3c18d031e00bc665473f831a33540c78ccb000a000c21f83eb0fce1cfc034889d005631ec0578c28913b06340c78ccb0316061461480af18f6226612280a288af015444c859d0b4e115a44cc18b030e226445b889d00be229244cc18b1132019402e889e9133062c0c388a700c22262504d01d092527b60eb81bb133b26743c449db8322063466749bd804e03ca4d2c1870312032407949338c461272498c247041d24b62d580130e2924a62bc817292471bcc33d491f8bfa180c49881cc908f188414b413b873a15cc09d8174902f17c428a843c8e9f09c43a748078c420a523f7c18f05ae298a3f0c4f90d411e9627a849709bd0f061bb837107960f0417a82fb09bd1e7e19187e08f3715dc1d286790df91dee1bf86e284f309e4062477983c2173c4ed887e8eef1d4c3b9c6e30ebf261c3724751803e03c23a1c5070d451cc62db81ac8c7718ec2d8471d84160e6c106471b8a92153c24f471380fe01e413880c28e1f165c0ad870d89721c2e07c80f3063a1d9a04ac7432182025448a810a8083010450447098082269237fc04113791476020851c860b010418246db808224b2344c041100d1a0602089228cab010454545a9808216a21efc04107bd193e193820e8c73027c5684605822e29022f7c0490e4516965b38b690d4e2d922d0c7bd0505166e00e83e909a7134c0cd459388a6008c22643f38ad60e5c49943db88b217ea1ebc9f901fa24a21e8c9ed01fe247a1e4ca4d158204545e04359819e148c09f433793ce2a1408e8a7e851f031c28b413586aa083206dc72d0eed01067e28135008234fc06d83db07a233f464483550f3d04d60208d3f01b63f1467e8729191101ee0c787128083010403d870f0e1a179c0e98ad2808317c403d80410e623f1440b8cfd0452) (ReplayFast.packedGroup 6 0x177c346835b144e1b3e32585b08d1b061c0c588f104ca13cc18887050c4e06144fd817b10ba1f5443787a70d221714509868d010e022451185f914a11a360c2818713f603f411a8a31144607ee1ea83d90382210c0fd45df830e0ed452d859d079e2d54371453d8b3a0f3c37186e50c261b2c1dec595078e02645de43b5830a061c4fd8389031623c431c86cd06c20ed452c83bd0d8e14f42e085df04b2099451185f514ad177e36686c706221c0c0c3818b11e206144fd817b10ba1f5442887a7128a410c52b85f30bea29445118089046914f618883bd0e06061c0c588f102f6169c1ec875314ae099423b885d2086222c366832b0daa1a1c69c850d8c321b221dec32b1a790ed61b087030d9a06140c389fb0712062c47886390656168c1ea817b0b4e0f641da86c701c20ef43a986a10d46295c32e862704ca1bac448889709d6217436b83090a7a289c3238a52877b0cac0c3818b11e2311c01e803b148e178c50943b58d9a168c2ca83d5078e0ed437e869f0c261b221dac185030e27ec31c867101fa28c2195c595030e0f1c35283bd0dfa0cac338866f076a143431c85df022a29540818a308bbf061454d8101159114360c28aa9178e040c5c943b58d4a16741e786e3030a06241da85a50a1a045c46e450d830a061c4f7850b81fa28a21dac185030e142a195c3bd0b3a0f3c35286e3030a061c19583b50a17048408e86ab14010ed63528595078e1bf432e818b030e24841da850b0d9e045c477847708d628f42f98a368a17169427983110b3a0f3c35286e30c0a1c0c286850b031605ec0c385a707b2177c41385c110da1d4c34686d10fbe21ac08b88ef04ca28f2435c18b030a23dc1328aaa876b1a942d28595078e1bf432e886b076924860c28187155a045c51f4605830a061c302486b8316061c3678117072623bc51084770bea28f2367c18b030a23dc23b846b155617cc55145a5830a061c0c48921022e24e21dac3b3076a1434285818502f6061c2d383d909e6177c41385c1109e1d4c3038aab022e28f2195c6a50b3a0f3c371818b030a05ec2d383d9031216943a9892b06562aa44878bcd13622f2c5e48703065f0db4188826508ee1b3c0b1885c8657062c0c2817b06560cbc31c8115159e2b4447f886b159924ae0c5817b030e062451d8a5b14b223c44958a5706560cbc435c7030622099423b885d0d9f214430345a58d4a16541e383bd0dfa19742ce83cf0dc606140c385c10b4a0cac19786cf10d6296408a8ace90d718e432e817b0e0a0c44279868f10d621bc20d885d15ca177c0b2818b030a23fc5bb8259159a17d45464ae5831606144a2811511fe2ddc2358acd0be62b124a2c18b030e23c45bb846b14ae17cc52846cf8b3a0f3c35286e3030a061c3538a5b0d9e026469946a7822a15145684639830a061c0c48945022a24aa2efc705062213cc572868e8b4b062c0c2817b030e0624554890f179a28ec4d88bcb0e06151418884f30d1e21ac436841b16ee2f242f98bc30ad211ac41343bd8b3a0f3c35286e3031606140c385a707b2062407087010c721a9c554890f179a28ec4d8856b0a8a2f74132826104b22f2458a85a50ea6177c2f085f717962eec5e184f3007a11d404483bc97bb061c51d859d079e1a943718bcd0a8a0db40c28aa90ad60e5c0c489b10316243c380817b0b4e0f645ee83bf10ba225c82e865d17be2f243a98be1179617745dd847509e21f7a5f0c187147616741e786a50dc62f342a28185155215ac0c489b10316243c380817b0cbe13cc5e3882708ea11ac5dd840517852f7e0bd885d10a206244d8818b121e168c1ea847716ee1f7c2e084f30d422f2a5eec185155215ac1cb81891362062c48787010b460f540bd830d06060c441848b1517262f2c5c18bdb179211dc5ee86a1176e19743398bc520ba2f1c271887097bb17042f182d51776213c278882697b7169c1ec85df0ea51cb605c872d0e4918e60c281870d5e1aa431c46a7830a061c35386058c0a2aba5ecc6430d452f5e36286210532211c1d28bd586260be25e9c267044d2dbe006840f082610542648b6e97a33aac0b08e58867b033419e8296979f0cec1064a5f9766297a5e0c76b024d2efe2a6815c977b261c37e4bb98af205d25dbc31f0c8e1a8a062c27101892ed602780069767104423d8412976305840824baf96f2144c8504bad8b7a12f406b48b7869e009415e8291052e16bc416820d0362099c1d0821f116d1ede3db880d0506124c14d8bab894603e25d4c34f04192e9e2bf86fc974b092411e83de8897008c2254ba3819a0a5c1898298974306745cfc83305052e76193820c9737107c200477d8926413435b40a5805a02920b6c38906721df40b645e9884216d42f449b3801601e24c6c59d0b2a263424685270a4a061c0c2835513652e665cc8049009e31325cccc49009631da5cbc6f30bf52e567e18285172308a43274b8f89a2200a5c6c2cb01e92e2e19389b2914f03344534b899fee06625c3c18b030e2e124c6c0a3030a061c026805300a231dc6248c8f06b2033c650813d114e17c41938c87131a29cc6404b85803e01e2051c18b030a00b412680a297030b5c7e14afb849a083a329c6930ca5053e1b686d681b7053c06d80b6937f26fc1424a6f87aa0f1c17a4999894603d24acc185031229bc07e8958920f)))) (q (q (ReplayFast.packedGroup 6 0xef437240bb830a045c0c389ef013e16942d183d509da13a42788aa5154e2a7c19b80e101f621ac08d80bb0d421a8c5db86730c7e2a4454c860506ce0c241c8881c817703ec4358185155604640c588f70b82178c536803b0176052c42782d4823706140c588f7030e27bc2d3859d00aa017c16e8aa081f7169c1ec80fa823306140c588f70b4e0f6423b847515562a7c07dc5dd0ea501d604f8185030e045c4f7853902f6209c3ee858b1112416440a8347013e06140c3811713de046c29c85a506560f3c2ce80750c4e1b9407d860480eb06140c588f7030e27bc22b83cf0b3a053c55786e50c7e19045528a9106120d943468074822f062c0c3809f022e23bc0fd8a3d08ee09940c2811901c21c040b185610b4a0cac2d183d502f60f3c2ce86ef1126225420d82d50b820a0437186050a6e209c2798921046e1a8a140c3cf0b3a2d5a11bc627112213ac44a817b030e14dc36b882706ce13b45128647147107ee08c832b0b4e0f643a982f30d8e34f208cc18b030e027c08b88ef030a046451e85f50be628840548087192d04660b18187013e045c2d2811903f6062c0c3811711de2884043847704ca1c1c08f85610b4a115c0bd84f30502209c2c587af109e065411b82d50172171407e887f00621c8208cc09f0316061c08b88ef0ac216942fc8a3701120a0408c81fb924207ec285411989e60462140c187079e167429b8533148228e40a4c4730dc904660c5818711de11dc383817b0fb6201422f409f830a061c08c8aa902922f2404f8397072603842fa8b64813f061c08c8a3b030a2aa42d383d902922f243a982f3013e0db42a2818913620a045e584f306220e3c0c5890f065605ec19780e10ad61bbc44a8897104e21742358259178617dc5b2432f8316243c0c28aa902f617d42f98b65178609642b4846b0fbd0c362b58ab285e70f3c2ce87728293062408c89b105022f2c2798311071e061c51d818b121e0614554817b079e1674197809f0dc61b9430982f302920d943678b8285e706140b18aa88293059423b82650fbe0efc0a4814b02c203ba140c38f023206244d881871476062c487818515520cac2d183d502f60f3c2ce82f305020c341818309162a2e4c5c18bdb03f62f2407084770ad60ec4372869f0f3e027c32e8bbb0a8a13c41f943b1831226c40c38a3b030a2aa40bd86270c8e19045e2809f0a7e13b4543438f82320614554832b030e0f3c2d3859d07b21c1c3818c211792027c3af8752850304641c782f3050206244d881871476062c487818515520cac0bd83cf0b3a0efc48e87c909d60ed458a803b09c22f141d886e5013e151407d43b582320e3c17982810316243c1958bdb076a11dc5e4438f830a2aa40c38397071e03840fd8b9285e7061c08c8a3b030a2aa41e7859d06ca0db45c182f3013d0ed60c489b1030e28ec0c5890f030a2aa42d1817b077e247427583b517761e7c1d88bc50a7e13b40b287de876b1f24278868c8763189c31f809f0a8a1b5a140c18b121e09841328b1517b62f2208cc32b031606140bd81870c720ed408a835f11fe04642c085890b0a13b427484f109e62b1c5648abb159e0a0419b80e107620f2442e826104ca29e43688acc8793168c0c2830d061229e454b86470f3d0ec62d183d5030a225c44586ed0cba1a7c313863f07910cde2d1859507aa0f1c33786a1177a1a7a140c185030e0e141c58a9b03f6038208cc185076a04540c588ff06be18e40bd8187023229e401d8261061a0a0407083b1159a1c1c23b83e5070a2a6c0fd8acf0b8a1a2c1868261007606140c383cf07b2015402e8337021e089c3b081930f2e0c3a1f2c30d0bbd0ec60c5818511fe05ec2f985f5158a02a4546846b0a860e1c60e872c850318e4186818b030a045447f835f02f61c041c585de823306141da8115031623fc31c832b02f6061c1e7859d07ca04641d8830306220c2454d8acf152e2f6c566847703f60384140865d0ce62b242b186ed112a209c35382f38c821b92140c185022a062c47f835f0b460f5414086a1135e1a9c56885c10c4e1b5c443841b16ed07ee2d1859507aa0f1c33886a1177a26ba08cc3b5022a0614195818702320e1c1c2838b151a2a6c07081c103f6159c2ca83d5078e1bf417986210d91159e3798d3c83f70f3c2ce86e30dca0ef40fd4119876a04541f2818b030a23fc195817b030e0f3c2ce811904b209945468acd0da217dc2fa8abb158a03845ab84750ace1b8c37786a710e10f2636b8ad082330ed408a818507922a5c31c818b11fe05ec1f2835f111a24341df868d0c16217440c888b0232115c1e7859d0daa1b94313864d158e14fc03a43c982f60ed408a83e506be223448686390792043a03ac10f00ea12bc01889908dab0ed408a832b030a1a9c07d8ad08da3169c1ec85e10ea51a3601e810e87cb06143838705159a2f6c56743c9830a0ed408a83cf0b4e16741ec83c90e0e1c0c566877715a10f261da8185022a115c31c818b11fe046401880070fd600f455d829b06be0cac2d1817b030e169c2ce83bf0c1601d41e4853d158e0f941f68d210852176c2d889870c3e131a29ec187031226621dac187079e16740c483b514b61b9429e86410c7e03d22efc03b04c21dd229ec59d079e061c1da8a5b0dc61b94309818513f60e2431c85a707b2296429e875314ae) (ReplayFast.packedGroup 6 0xb8443f89d90f7d1bb615289e08dd710942e985a90ae217ea278c1d71f8e286220cc01d05c21244405880921823f1c3a48fd5130204244bb887f0f7e2afc1f4839309e2075c0ea846d046a10643f687aa8dd3007c07b46e186a20bea36bc01d031a12442af88091faa2afa36ac351052d1b1e0eb891b03761a361088ada8c73151c2d4460b876216945b1839e8acf182c7e041378aba396409b86c11d32128c2d786390ace1a3436346cf89b61272346c01d0b5e1a3473782a501d21ecc7f4819b03ae3582363c68d1cc11b062548e988ad314440298fde826f3a6409b85691cca39cc15280e9003a1ecc7f4819b0d4f075c6b245698aba16bc7448c970ad104de00e818d026e3994739801d031a03a43dd83ad10221c8c55f8149885e124a074c2a501d104de2d781490d223a747268053026e2dc2348c34f10a905262ae85a502911a3626d87a08d17066c31685ce8acf032414a856715dd19c60c687168abf10b4218853282931bcc2d783510abe0524362455f8eae0d44125855f052519be2f88e9c8c9b143c2f890168c83196c16b863f8e4e1d1c31dcb911f8518e60c4818701e9182e166867e8c0b128c3d045df841a1c741ab45dd859a0ec22e2c2cd0dce1a0a2d2c22315e5162e1988513100514a629480748b130cc42898a688b0b09ac03b45838ece1fcc27d840c8b0303c482580f88ad3034417d82950acf0d1419d855f85ce0f7a2aec21d0a8708fc10545398a96244a299c137092514be3108bd68a5b005c5b644ed83222b7a1c2c1910fad043e276810e82df06440b74119823226d20a7c385029d047612e811c8a1b06445da450b803e1c3a279c0270e1113a60c68978816f099405b44e1819a22da257c013127d11d6024892c88e72b54713441b8476226a1f9c5b9133502ee23b80ba83ff16e401384c508010546311815083fb07fc1e981fc8517002c14543e5803e218a1e4caf110010efe2b687a4877b014c40b43b58b6e22921d8c61910e50e7e30c8922872f091c30143918c4628521c7c1891c650e061d58ba686db0eac5b94347864a1d0a13cc48b04f10cde0688932865f0e7c360432b8aa61dea188c6231fa10bee31182fa85e7155c1c042dd8a12132425042d5802e105c1f441eb839e07440f681eb16cd0a0619d82b7052505361e283d305e102de23b80b7029a02ea11bc52f0b1a14b20fdc6170cad06562a586e082f70604184891c829f0d6c17f872482930f3c2ce86e4823b018410b410f821e12bc40a875c8237062c0c3890500be287208bc7d111150386064829881770994303409f8c2e0b045404075830a061c0a08cbd0b460f540c5818502f6061c1e7859d03120cac04f80750242047448c88eb017627f4383826508ee045c08d80e105020e2c37186ef1402224444990c90a6e0d84275841b0fb61b5c16a84f30c4e170435189fe8237045c0c3809f00ea04840c58185023a23ac05d89fd08ee1c1c0bd83cf0b3a046c0a78b77109e0524413414f813e01d4090811d022e061c0c280bb13fa0cac2b385c10236061c0c285a30b2a0f541e386fd0d4227fc2e1814f13e1052629b8533140205244fb414f830e062c0c288eb08ee1c1c2d1817b079e169c2ce8429089e1b94500853706c21f7427586d88237061c0c28189123213a427989f9066e27fa08bc187013e01d408e8121030a0f3c2ce811706c20d6c50089eb0dca0466325863a822f01d404f8121023a06140c3855f01c215744fa85f913d20e1c0c489190ab627e419b89ff0622062c47580bb13fa11dc132817b2086170c20289f08177027c03a811d024206140c380bb0abe157407085f313e902ee04f80750242047408b80bb030a061c2d383d90ea60bcc50083610a6e1c0c0c588eb0312246419585a307aa05ec413858b11120d1c36b8627023227c401e811b13fe1a7c2868c46823706140c4818712320c440874119822e06140c3818b11d6062448c80fb0da227fc4f283110076043a08bc1850312061c48c84f109e627c407d89fe817701d40c2809f024204740c385a707b21d4c1798a0106c21c0c0c588eb03122464195817b0b0611ac23a89f513e217cc2fb80fb01c227a44ff838b04b20c440e34075813e0cac0c5818502f6061c1e785a70b3a0f642d2811713de23dc0a7807512420c4405d858308ee11ac5558aa30be617dc3bb80e1151218141ca825906da071a05dc09f0b4a01d449084f30622053c0c28187022e27bc29c818b11ee05ec05d80e10abe162c1a3811b0d1a046454f803b0da229b208dc09f0b4a01d449084f302f606140c3811713de14e40a780bb01c2157c413884f111222540c588f706560f3c2ce8aab16ee0a0437786e90dc60ebc34386d70c0902ee0a7809f0b4a01d449084f3030a061c08b89ef0a7205ec05d858b068e0654413886d0622062c47b85a707b208dc55181fb0ea617d42e082f315121a443028259011618a434680b7154a046c54f41fb830a045c0a7809f0b4a01d449084f3030e27bc29c817b0176209c42781fa846f053c04f85a500ea24842798185030e045c4f7853902f602ec413884f0be607ee555886b0c0d04661a3810e8177027c0c281170aba2a8c2fc820e80eb053c0c28117013e061c08c80bb00ea156c2af8aa7066e03820a7c185022e061c1e785a70b3a0f6438387010e062aac0708aaf0ea6)) (q (ReplayFast.packedGroup 6 0x31c4fb8eab15463b1a553c445088202d2552c4dd16092a8e1f08a6d13ba28f2550c4a9150e2a7e152888a9537043407a4a99818e393254bc189079e061c1ea8b8c8b930a942e44a958f2221fa325c64b0d892a4e1bf86c495230c9c5754a8f825a040c1424a8d8eda04b2544c22115d60b5c397c20b064e1cba429c4d105b6214c3df4a87801a213a4e6c68709a20e12427c8130fd627341f447738b7e213c3b949dd80161f6c4ee87729503132431e4871823e12521cec00d08ca2bec42c824d01560e745dc430d90e20c324e5c00d139529b60ec82d7112a1e243c78fe90f7229c4419c8330509296e26b8410939726444e5816e94af032452b471d80a61c7252cc0c91e1d295e0658f7694ab3b4c2dc8eec94a70c64351495f8196257a506c273141926e6114880e93370d3410746958b5e26e231ec5af0fb61bcc1cf83b10c7a1a54362834d05e121f643e85b7133524ce0c8893294a3348c3ed4a4781963e2a2e5c7070e0a172a520c5b9144928fe0638ed0947b031c75d4905920a16e42da8fb094770c9c4984a398b1e05e251bc0cb018e3ada519c0c701963b3a3edc7db0ee528c60658f1e9453032c0638edc944f031c7724a21944228960638eec944300342dd89ab11963aaa50eca211439288e7ab85b31eb928862db85bb1f61287679385b31e45045e08b833893eb27d47d24a1589522bb23a0c7410f09284e70185bd1c5127be4f78eaa940303240d049ff809e37ba4fec5b91c5124ce391893293f727ec7c785b51f4d27ee2d985b91f152436726890d1d7527de77285b31dd927d62d98faa921f1c8c48749f18de61b2a4f7c5bd1da527ae78789e98b7a3db24f2c1d917122af24ecc04b000d266600689988ee700343b949b585ae26c63c887bb172926ae2dd8e02933721f42de8f949333091c10581a3039926563798247123d263e0e98b088ee7091c3b9820b039a09bc113497981d23fd444a495f8192031c7614945819603247b4493f825a1dbc3dd49398f760a0a49ac201035518fe31f865a92670a944874819854a2062427c0c90fb6213c0c4859d030e168c549492d85ae26a2495c2d71247075c490ca67033524660278744921f1e143dd8ba0921b00341e449059f3616cc7ca48f783b21e143c888f183321a3455e489583b222523edc00d0fb6091c477c1d1062a0732444c80910263fa444448dda05e260245bc50914d1229637985fc912b0b5c43f42e985d20742448c0c71d550f263f383c891171e1c444c7bd1741221e1938afa910b07340e8831504051a2e0f1868a90fb3c5c2da8f2290e721fc7fa80e890df1ef443e486d86a2083241ac4a90a6714440298532904f1bcc5a68b9686f30d4457d416984462f3a09bc13706f205a23efc56f14b90de63fe800b06f2209a297c415099203920b4c169026d02de05b85cc833b07640eb8d6282d305a4065819d0b5e128c24f849d10ba135426c83e10b7e007c28588c10fbe0de407989b50b5210240a9852b0a5e0b2c18d831f0c1a17b22c2c15301e5067614d8e59003a39946b281d703361e047e3887f05c205a406585af1cb23a6c26d849d07c216fc00f80ed033a08742c2820a833b007414d894d0422041c0ce8785106a0eb43428abf10da41aa0b4c671053639640c6801d1cca3a246b281d702d120d63c188350c663a62436c3dd0186108c2f6486b8b32153c38947df8b3a1f7a431c5af068a0a6433cc3a1041d0dde19d8377041914be2d78351140e14bc33c829890bb0c74588459b882e078c2cd4855830e062c03b4851828e04aa3efc5a7030e1fb21bcc37906ee1f7c1e6837906ee030c03b484f8ee6091c16581f30626072a2e4c01d0b91209e00680c916f60b2a412c3130621207615983de90333f0444287b504223f1c4d5820a902f1ee40744743847e0f7a216c5af0e8505a60b4819b0f0a3fa44088637085a124a40ad00b092120161d0804083e30f141e981f115691fb622687128fbf01fc24280768fb700343b982470aba0744107839907bd1f462d787d08faf1a1c1c247d189aa13f424e46c38de61b0a3e4cb7d151e03fc4c747a58f4a2a5407e89948f4b040c08089348f3f0e9c0bc477b8312061c078426b84d6030a3bbc4d5084a03923bac19b15ba1e0a3b9c24706e11d86373867c826f1d8409b46c18f0e1ef43604761992e1d7e12384728b933fa47ea882503360fa42e486328ebb091c3ab47438de619f238ec51108751c3e3c287bb0d83066c0e98a331f811a9e06482ed052919060c6865b0f0e1902338c6c11d1119060eb891b0d1a182229ec0d1052910660c78640871f08a43f841379cb210642d78137031a0074338870f0e3a14f425183e101961a9c2d7849d09aa16fc33786e9071e1bfa353c2e1031a1a9c32d472d83b21c2238ec4a3003a063438e8e8b15b2393c26887218dae204c414471d89523a22387c53d09460f842d78e670952398400f80cb0f421ba407c84d909aa056c2d485bf071f108c306838f0ece0c942f6467189463a7c73484a91d1a007c06587a10dd203e4264810d02a63944029895f059a0b5c14a8e7688333a6409b8e5908323a6c73282e1003a063435387eb0cb62afc33784310dc239cc4c287b90ce11a9e39386a710fd1b5e02980068833106474d84d11d11106636b8e651d32106474446d79d1a063436b89628e13) (q (ReplayFast.packedGroup 6 0x23456f89b50d5b1d644088870811b290c401812109a20b6400e808d136a204424a88150d5a1ac4335877f1fdd205658a827f1486048440a8a249487048400e880314862a660c8805313ed290e401828d024209fc5508a43112317c420c412190062a6414689b50eb2204479484d11302125444881211fde1ed47e3874902c910de22c8436902b1344254881513092a8600e8aa095bf134416d81910e2e05bc80087b9021604845054a258b62184c5124a4395ca425c56f491185b61344488497585b61344414816112e911ce146827b04fe0f84006800b0836290c5788473048621964a5886495e316542d184df14bd2a6654c85f1051a064413f800b100626d44088af109a22b3c414849509522c542198a9f10861c8c00d8e3695e33efc06388431dde28547dd4803851a09ec0068b6300a614445b282db09a220a4401880b064e083c1148af116aa02560b0809496cb2bc47af4b6395e228f24c5c7b913161fba567c4d1159e124254cca9916c52b3e16b8ace96c72c141468a3d0a223d7c16d84d11052200c40683270fea2bac38e8b57888a3842588c5ad10222c42521c00d0016290a588c8290a22014c5884b05851a2c125aac8491cc92d361528b4c8ce30584096428d851a005c3388db8851b2d54338827f00a6426c7d78331137e0a347a74b558ce228a25a6c19109d23f343dd8b9e95b712a455fc1910a65245e6e48d85155a353a338c9170ce2000400d801d04fe16c4308861910922afc1988adb095242bc089800b17a2058454f8de095b73c9c6998b451c6d2afe69e8f2b168a38ea338c27f0b621864308884900a606440068719000e1dac42784a90ce23ef40b08abe937f06444df49898322262438b816f151f1dac3dc8a8e922f245c00b8b4c922f031c13f85b10c22186448b8191001a2b6c2548b6f109e11945aa8006922f031c48b884916a9245e063827f0b62184430c891696ab014472649178322003448b800716aa3bd256dc5f115b52d56254884e922f143c0c8800d000e245a5a6c0c71ae9245e0b787fb122d2c560638ef091130a944448a1496231324657841294db12a480b4529878e16741e783570a51299e533819893cb21b43ab88f1842208a44f246d183b223c233bc2db14d919d616b82db1ea50a3600687330b620a340068733048e1d7c57886770cea07342fe86d108212b1e15284ec90e321c44c0416d809e05845638716811b134416c818d200a196c2d68fed09da1d143ad872710221e4c150898112ee12543358561011a1abc0b64b0584f62bc60068a6f8ebe29bc3994ae5818e3bca34cc4250d32179256fc0c71ded2b762898331151b013c0b08a8d0e2d2b6e0638ef495ab031c75c4ad181923be2377cd01168a38520b2c4d1130225dc1708b790cd6058c0b0816510fe1bbc12b88930f5a08d2567c80b10263f1c3de887f0eaa2782566c98112ee02340034ac9818e032476549378d0a24da563d00102152b160638d6a957f144c198812c9577134440a8a0a956b01440268dd695671844557c6930cad2ab611081a495571a4c33d463f831e18fa554c515087521662648858953309fc0c78a98954f0f7c5d2834b040d2a660058a9883df07bc5844aa383222a668078a98953f2d14110885495330b5c276875510fd2a1e32c8651063e1f8248cc18f12312a06006828d0516087c0f54439875a1fe421c83e694db0b5c75e41bf85ae06fa52cc1890b3a0f3c0c383d50b46131c5c64a579cb216ec74c4a51831e409a4fbc723136909fe065827e92af0b5c4ab44a584421cbc575427f84fe27dc16b818f094a28a44d880530e46005c6dc4a218992042a4fbc4a514ad26fe16b89be9333266406780d11c8d266672480cd1cdd1f6e00b841713211dce20a84a307d1129e5a788270aee137a13fc27f094a3d3a13fc99904fe129466d875e873b0074253427f8192032c2528f770fb60a9400e827f003a1f6c3b989f70196044c0c984a5073927de02789328ee7129451b87db0c4e0f8406581930ee509fe16b888f042208341058327045209fa3edc0cb0fb527d674885b31d31272e26d83b08fb712947bb87db14da272a3edc4a5032629447a7439d873a398464787da939712944fa493f875a1fe421c8ae6921b152c293463d927e0a120a4c001075a20440a483ea894b032425289f7018e005c31e890d1aea2854408839d1ce626d44e5490d894a24344fb80c7002e006c0008d750a220584855832715d6353a4fbc4a513bb005c00e8d84921b12a4064863d894a005c31e85bb1b9118f6252801b003a2884089863d073a396231ec4a5003a3c9c52c8ce1003628841f0816113ba3c0416b8419136217c43ac8f2b1302042c5408f28894b032431e84a5034214cc48649cb93323992486cb6f08ca2a6231ec63d0b76129424686711093031c1ce463d8c7a12a454380c90342031c2998eab153e3b1a31ec0c701921294424851100a60684006800710261fec41484c909a2104c22c8ae9073a3a6464b866f0c7a3a6a424ceab1d8e243453689f6894f06343a244a580a221242dd80c9018e0684003871910262a1c3b584a9094a129c69a8f811dda14440b08829025a272c09384cf06be2a9a424c051001a03240d080070e32204c3b58aa30a220584414812d09920c9c2098459109214d2551c051019206840038a870952) (ReplayFast.packedGroup 6 0x1d7a157c2470e66073437c891e83bf091c399879b123d04160298567020a2b7c7af410582de0ca4196851100a6000c0c882d7061e1ad429987190e2a0a6c25184a90ed643040ef8161024e04140a38a9a83bf064438a8fc70d6a3ecc44a87ef037e077c0ee82af046a1eb43e1456782de0cc419380030d1a159c7b0468d82de0c9c029820f0b1708a40df45678c32044c24686f30d961b142a585270b22118c41341bf832206fa0b7c51100a606440b78719151e1c5a174c41703c62cba127c02b048a1f9c174824e8a8b08846f24513972e180c2418b4a886f22540ec878f14ce1ee441941f180422a7a0f4c191121d05961088327040d02d614d810d01ed000e35681650a8a159c001816504f600bc0f881130d5a12341e481e90b66425c11b80b502c210dc6e98511118202fc7208a7f015e23fa05ac0b51d4510de0c88adc83d31ab40018165079200bc0f4804f0a1a1fec42784a9118214440b78e3d0992111421b8b1e879300bc1e441e9832220d474f4165800607a42898017003a006c00885b3212e1a3426882db0b16362c521801d0036005c2d9909709a20b6c2c58d8b02ca0c9c5758d548d1b362416486f482cb282c3da87bb21823f1c3a4881102c9144e0f480030a25194e860880b0929144e2d98191212e144c26882db0b1605b41878e6b0a22221c4c545138b66425c0c886531ece144c1988a8d1cd200b405a46538b66425c32983311f7d194e02989be8c77075c3da87b31f8e3fa40dc868d12350c3e16d8191037a1e443dd863a83d3000c0f486c10022006c00e80170952170437784d105b62aec2488327065a0ca4405881321823f1c3a487bd021604245508fc102c20c2414d830f0ca616dc0d982211a890c3e335866912ee21fc38082570fb20c3a377cd890b6e285440987bd0dea0a6c7e082d70ddd1bd62db81b30442354a360cadb03d1194e57d8e5283d3000c35681e90ca6004400d8017001e361c6a88c3f0b6e08845a346538ace3eea0f4c01d03d2159e268816e83d300747b181e91b9d11b64bb8b911415000e23686ad00061516008906e800711b40018619005e05bc26480e520e62c22297c5b3213511b62368003002e007484d85b71b0911b6001846d0d2616cc30c827b032205bc29984c90946299433f8aaf0dea0c4c178446d8006064423688350b82287484d446d832220d42e08dc903d2288c84d41e980a61d82001c6ad000600bc3f481e9005e02d456d80990d5a3fe479741e9813200bc00e80b50ca6014c0c886ad118238fc222816f0a5e264205ac1910be22052001c56708da005c00180b50b66151436081e91b351b062a286110b66144424984a3155e0b246c541e985ae202c40990c11f8e1ef455082851f820cb4194829b10fe0c1c0f445458b6614442a2400388da159c50a880b102643047e387bd00063d8436082d715420a147e0832d06520a6c14f81e88d8316dc79541e9802e00442e0887f1f86074c12b81b103d233a43ec40b5802e37442888053066217c405a83e30e3a1fdc3b687b9202a04b44e98284816b17c405a858b05ae3d72236c5670a22014c56d86c10b66184455f84a3155e11b414d86b505923c1a360c05302261ab455f86c109463d9479786b50b6e009414d894b01ee03e40d881b3064208843bec7670b2e05722b3c51100a6064400e88890efa16cc3088693157e128c557846d05361ad46cd895d0ace05ba3bec01d00a61b047b28dd10ec3075c3f746c18a22014c19889bf1312365a001c5110be2000a236c5f108d915162f88545094611b62d9833108d9159e26487bb0acd1ad60c889568ca700bc00e84a9054a1b04427424f93b609141278a4c8b130bc418a85ec8a8b1a4c30883310a262dc42c4880d10260a6c43b87bd0ca60a1436682cd0ec21ad2267c0171b15132e027816105ae18f2236c611155e289414d86cd050621bc35b40b5899e132c0c8851306622dc42c4877d101a2024409870306ce1dac7ea87bd050a040c4ec80b4825300b446040b5a15604a4000854507d60fa423680b495cb00bc7fc46538c22194a444c01d11112b362d681490e89000e0018001202e0f8c7ed477f8efe19a24fbc18f13ed0bbe27a867e849f0bbc12781d0954305f40c0810495331d6c3938acc948734145a28e1682df014c288816e8ddf1bbc78249d980362762512c6110d2619424e9c10316f1262e16d8b8e8da31c9c36846ad891a1ab2438cfc71fd21b42384c4d10e1106f60de87228e5f134439646ad81921ab2390c18f031a3a92356c08d10e202343978f830d5a13440d087208e5f0324397808d10e3007400d827f1c3a3c3c6888b44902b1b5c358472f81920234397827f21363e140d08717202a1ab45b884a90a823e02397c0530d5909d613a80c28d63144440987fb13a62ba2356c0c71d8d11ce108828d8e5e0832046c6b1011a007454c828c811b09fc04684730036348c78f8b451c6111ce0468a29051a0b5c78f80530d590a363588473102a2c14046828d1ea6007413f819100a617c438b8f550f72425c4c28f50902b11cc358827f051a0234582867509da1d1c15283311ea2425c7aa4803a12e3eba239c08d1e9e02342398f1e8d63023451446458536074c32246ad832209fc005898b0e2d18ee31d8fee837b1344356412183b21c9c0de408d824200744018a4309a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c405681a108ae0f7c17e82b106320c5445e88d70426236408a8351040a06b42dd86de822b22bc0d08acb118a2bac08a88a90aae05720b1c3a10342115c2709080818706840c6818f0186394c0b181a315a60bb40a888cf1cb6134472b4163818606340d08acb1c8622bc63e818f1ca631e40bc80b1010e02b422b8163040e0f7c17e82e5117e03f44518325063a0c8446b88bd116a08541ad8363118a081445c4215831a06440c78725123a22343cb90830f8a079c154868705c5084e0c6819106ce18ac4eb4207818606340d08acb1c8622bc19d88c5022a22a41be8bcf034107061b182a68187030c1238086834705e405681a108ae07041b5829103060ae41ef418385660682061c179015a068422b80c3115e060c0d183df0382081c1a783c2840f22fc0d0818d031e0a64148861d0c420c7c782838111ae198446d41c1819a42020d1c1a10676060c10681a1067623141e588bf031a063c6668cc902f202c4043845700821e7445e418382f202b40d08457031a063c5698151119e3bf40d183df06760b3c0c141a3834206340c782e709a23c120c1c1a1042a4202061c1a102be2b2c0614179810e06840c6818f074e090c5658559115d030e0b087208163021c12580c31142098445a808704ba22e410281790306231405681a108ae06340c7868907be0df411188a903460a440e08e53016237e20d1c1a1031a033484088af022a390c0588de68307068418d831501bd05e604380c31142097445c820504ca235413088b5015a06840cf81a304420bec0bc8315064607dc45f88d70ea617d481f85910b3e236c26f8661070505e606188a104ba22e410f8087015a115c12583de818702b41ee88d504be098c45c88b50186088405f40c3810e08140d0845701860704121868901bf032414840c3810e081405681a1031a06440c781f9020e0c545688290810f22ec043825b04b223541ee88a0810f22ec11880ad0342115c0c6818f0186228422f88af010e08bc3d587950f8a037c19d834507be0bf40a788bf062a0c5c45a88a3007607920a7c2fd034206440c782e3020603f432e88cf11460c9446b866111b615dc3f340df9176063c11880c31142117c4578087045e1ea43e587a7030602b407784570322231410988a9029e0bcc46c870306c21f5417e80df07bd053e1be820681bf064445d823108be22bc0c780c31142021c11787a90f96231410988a90f5a1e9c0c180ef02f222fc46282f311b21c0c1b0814f0faa22f418180df114505e646288bb0462030c450845f115e021c0d08acb01de063c1d282eb11b63914735811502f22d6a22fc36b041d0f0e1e1908086d706841a786f0846306841ca83870726236c46288af069e2752061c8bb031e030c11840ef8eae0682061c7a7108a02b407780c286d30d3c10ac0cd0285084e08a835f066503be233848b0c0e2352056c1a1078a094c1e6823f015a2284138856501de420445740ef8342159445c88bb031a063c1c982310f5203bc2568055042621b41b5836911b205e617988a881df22e40c687a9095a03bc4548369042903be45c818d02ba155c46c836b042902b611f88bb079a094c0d0818f015a22d413782771172159446a846b115e021c1c9822f0f5e052c077805500ba018445488c90aaa0572056c3c5015a05e41b6845f11b502b61e9835d047e22ec0c688af010e02b46ac435d80761f4c45140ad847e22ec0c78253115e021c1c9822f0f4e060c10d88b90836320c05688bf01fa0c04451857b0fa902b645c823f1176063c12988af010e0e4c11787a703a6060c05681a119060d7414388bd06c61ec618387d486bb22e411f88bb115e0e4c0d08acb118a0d7445088b5030606840c6818f0f6222f415e85588fa700fc3f988c68f63094c0c68191060e29f22bdc36306d222f406f88a88ab31c840b08e5288d70f14840445f8ab215f4466845f047e22ea22fc46b04a6063c045839504621ebc3e9845e8acb0d3c1034383919e06840c787e90aca39a470a80b10af615f43cf882d117627540bb88db0706158c82e82310f62225a2bdc18f03422b2c45781611d7915960d0818f048e29fc45d88af04b20e4c043856504661eb4498889320ba236c2bd87e68fd3063c58f8e691c2a02bc6cc47e7868a0d4437e47d98c2a003424e80090b720c1237bc615093d11fe23186f6813701e423f809b0e251f0e1cf909b07620c642da86a28ecb185425d849c8e93151c27a856d0b510c1618284008e3b0134222843a8d67143c2f886b2860b100c182849e8df3074c3ba44d388020ffc27a8b2487cf134c1f3409d8b66027237ac2c90ec91bbe240840c8a7f0094551410f8a7e043a285c0cb0a151b062d98a248d1b00944a543f38c2a0fca31dc1d70c760a14193820f041a08a4108899d03710abe18e82ca8213042405a8fc084fb043444e41e984fa07a2001c00300221ab48378003002e0044356800f005a36542888017003a006c35682d71aca245c25482ae8c8b006c6a742af82c2004400084931016203440990c10ed61ef45d881271f8204340a3829b01e1093e0d98645035d05be4ca82ae81bb20044ed80dd049e0e644a7410585ae0a32001c16f020a00bc001827b048e1ccc0e6831505ea0e9448f4567921a1b12194c2770c1d05be082802f00062654089810502de0c9c246823700ea) (ReplayFast.packedGroup 6 0x106c1ef834514c504b6002818f025a3d8209dc1a1000a14240c780b90c46269a096c18f0a2a3aea05cc0b91eaa145475b40b98a1e144475f40ab8c46034424f409d8bee082a01dc20b03560a542db8b74805715242954005800a068401d8351068a0cec1a7802b08ae08dc04e83df0562053c18a80b9034200ec1a2833b08ae02741ef802b069e0d4411b80050562053c18b80d1041608845df80f1004a001204ec0050436150a037c2b105ce053a002c1a1005600ec1a7835100de04ec11b80d10c460d140558177032206340c78e531e0e1c8419d8327000a0cbc0c7818d1e0a0584459809d059a0be418c81ac813b068414a88ab0cca198445688b1063e13e43f0809d0d3d00160d080d10c46115c00285ab02c204b43b7887b0d721b9c2fd860304da0f7c1738195052904ee01d832703420d3c0c880ab08b206340c78e530e4200142d5843d0fee1db433840ab849a04ec232802d015504ee01d813b0055065618f867c832306440d0803b068a00ac22b832f048e187417681cb03a20034526831b0529064612381a100760d1419d8457072e17f423e8b0f07be0b940e581f30ea501be015856f0ae20e5c0d1803b03420d1419d845704161d0c01d802b0ade15c42b9806f0322068c10581a1069e1c840ca814f059a0c9c0c6818f05ce0c6478281ad049a394a0d6cad702c222cc32f88b0834700ec015856f0ae205e20cac03b005615bc2b881a1068a0cec0ca82050342115c3008273103906560d082b3007606841a2833b08ae150c1ef419183420af40d083450676115c0a78179164e0c541ef826904ee18020bcc2050c05052e0d083450676115c20d83df05ca06841a2833b08ae07ac004814b0b5e0a245a381b1040a07b4526414b88ae068419d81eb001a0d1414a82b1029501be0d0803b06a20d3c11b802a807700ac107803b15f624c40378178810f0ddc17d406f849608fc352806f031a063c72981a108ae28040c881611d4a13dc09e820d07be15340438ba31e0a060430b8efd032a134429285710ada234446986a9118506460c6818f04961a940d0820d010e3c140c08efd09a222b42b684df0307165c292418186222f5417d40878342115c30e808715dd05e6107806f031a063c49881791e0d05ee020886c82f324c410781a10c42115c11f824b14020a64423831305f20f7c379837b16fd058e1bf8bce822b1344329810a81bf068415882e502f101be50081a101be0a4414b85af103601ba06fc2bd034102c652781a0810f2c6414c403b95f6083c1d38a8b005700ec57d8087005600ec0d0845706760d1408a80b101be052e20d83de822b06841a2833b08ae0b9c5d2889b07bd037e01581a1068a0be4058c1a106a2037c45d8115072a0e4c058411580560c5445a80df1176095c18b88a303020c6446b870505fa068414388bd06a200ec041818f045e084c3d388d90faa0bcc1b288a881bf00ac18a81a1050e021c05cc205164d021e01d824d034200ac06f8287117a0d1419d803b0106115c04382e707be082c1298457031a063c504827104e622d445088d5060e0d7423b81e50172052c3cc40879176068401580df050e22f41a280870076020c0c6818f1e0a0be40c68191031e0bf418c831511ae22d412b82330f561e5484c81e70d0e0ab206fcafb0075030e1ad87b0810f0f2401d402b80760f240d0802b029e030c01d8757010e06340c78f071dfa037c30e882d041e3c1439083270229037e0c78087031a0684015814f1dfa00ec06187571e0e1a441498721064e037c08ac4d10229053e311853c822b020c0c68005031e2ebc0af89c908ca02aa06fc8bf018622ec1c6802b117a0bfc0c8818f022a0b8a061c24d007500ae0c1802b0076068422b8377174902fe1a2820e8057021c01d802b0636068422b820f068a2932015c8bf11760e3404181a1031a06440c788b504ae0c0411787ab0f2a1f140f382e300560acc0d082c10cba17040c6818f0d3a3c0c34388d6805700ac0e4408783420af404340b181be22ba043c8bf017e021c3d580c2810f021c45188bf015a02fc0d08351117a0bfc0c8818f0f8a0b8c32e80b1064a053c46b88af0cc2037e1c088da816322fc0568191117a0bfc84c81a1068a068c22b818d07be086c06f4087917e02b405f81a1068a22f417f81a30076020c22b818f0302021c5d283df1176094c10d822f117202c43d3836304ee1f5438388d4810f22fc05680bf010e04563e387ad0185037e0e088b8818700ec041818f049a08e445d40bf80760e3412688ba810f06841a2834f029e22bc08081750af2233a01dc1a1018600ec04382b70345021e06181a1057a00ec04380ad81be0682043c03b0186021c05681a108ae0d1410283df056202c40f680ad08ae06841a283df018600ec0438205056202c419188d706a2404c45e81a1031e16bc2dd85bd052a1b7c13f88d90c563d1a058c1ad035616bc00582948077030c04380ad0342115c0c783a1040e0f7c17282b106320c5c18a88bd11ae228c45a80b1118a0d4410281ad035616ec01086df017e2364450862b0076365a058c0ad010e0e8422b81a10186081c1ef831911ae1c140b188af05620c5c45188bd016206441ad838902f604543e58332840f0cec58e41a38676087c140828b052105e60d0845705262a041484115915e05f404383a10186)) (q (ReplayFast.packedGroup 6 0xf5404480e5078e0bc401b89870c322d844e5896b14b1022601b898707aa0f1c04485b50b6e089c08c82f509b6296208cc037044e261c0448119139614a208cc037044e261c04485b702320efc54b416f9962098c64541198b460f5401b89870d3e089c04485b70b5e167434a8119081e0024006825a82330f541ec840b0bf217cc0b885ec806f00dc3ae8037005e05ba01cc18b030a062447c803911c102262d18595213618aa01bc0a307aa062c0c283c70ca6196c04482f1006e30b46158c25186e30a416b81d912f229ac4808c3f010a07fc3f7801d185d00de044865b0ca600dc34e40898b2a0f542ce83c7114e18841a8807501120be437985270d8a0464370408986a201d445385950b3a17bc29340378ca6094c2d183d5078e0bc43038959011234346768417006e341c30c85b1089e1a8c216408987aa0f1c17882530b460f3c2d383d9011233dc665841719e2113c3518cff05961d4c1528af50b862bda303c18b031219c2044c18b030a0b5c3038a6b1202022457f469d84a6028c1ea818b078e06246408c9318f600544f282f1190e0b5c338c907120200f44aa465b814619c46948c97187633ec0f086530cb519c60c581870cbf21e4633465b831606140c48013015e23cc47180fd0009194e1ea83d90401193616b8637854a1dd2315d02d09bd089e2d3859d0f9e3f6422685b70316061c1e783d910da2e14113460787aa062c0c283c7031209ec16b82f112aa29ac48080ff007a2c0c20289068c0309b447b45f58c420d4414c45ef86a20c422d6c133056116ae1a880748b3f013c13642538b3e094c67b459f83ae078466e457b803a066a2bbc48b092915a63bd8e2b01e5159614d855f84da254a12dc3d5079e16c44c385b704b515660c28187027d155e0c38189097a26f21fbc3f7093d155600a81d70a870e540cd453d9102005423b4535830e062414d8b3314d114ce84d846a8a5316dc2da8a5889f3012c13644f7889e11aa27ac4211c1112b609e813f064e22da245c007102511f62d1859d098e061c0c480f3004a296223bc26d0f7511ae2ca852888cf10f422fc7f5055900de16b82e11a2900ce0c581890066240401889548067062c0c480370066239222bc6870ef1112e3df83c38f260a4a1e0c18b030e26ca1d1c595030a061c2ce813f027a0d54292439787aa0f644e0439584da1e120d0c0cb0119001600281a0872700142f74389800a2b321c1c005153106f600281bc86ef0014588436b800a19321b2c0050fb50d760028a6c867f0014395416d800a05b2199c00517690cbe0028fcc863f00142b44303800a14ca180c0050dad0bfe002855e85fb00143a242f3800a405a173c0051f950b8e0028962859f00147ed42b7800a1c52158c0050e210ab600287188553001438b42a7800a196a149c0051fd90a2e002863685030014418427d800a16b2139c005105d09b60028722800f00140034269800a14d2133c00520310996002895c84c70014546426187c2097e2d3859d0899096e165877a84b31864361425383c60784665424b800a237a11fc005132108ee002902682cf20443fc800d02cd08e6119844b173616a2119c4c1098616a2118c61d052908be191821784de08020e7c1ed05622c840d885af039e003414a42158aea137a103c0250b6e081a0fdc4c50b7207ea109c5af0529081e06a8a09036507ae35087e109fe12720f3c1cf04d207420f2c02f0482073413b85fe839317f423186fc8383187435341ad867e211a048c71f0121068e2888126834317bc54a4195850e03443f180aa832312dc37b418f84be1e8c10b418d862621b4402875682f70b9c159829482c71ce41d6804704fa0fa20aec0f101ee15440ae413b9092003a096c617052d03be3d287c881bf151c2b885a8817f013c33840b984961d0a043c087015b144428a8f92810f3b642878ece800b02e404380050a1206841a886210d96115c05680bf05260e941068b6b041d02fe04380ef015a021c002850903420d4431086cb08ae0ea40bd40b186a2293a056c0ad010e00140d083510c422e8c05f80b1031a063c39085111df902fe0d0808706a2209437040ad81720684043862106a2115c056824304760f7c17280e0817306840438621000a14241a881630d9102b60d08757010f00140d08457031a02b405c80bf02ee021c0a78311068a04b406f40878342063400280ad017205dc311850901a212843cd80bf05da0bac17280ab09ea115c0438397027615d41ef833b07820822043c0bf03420bac172845704760f7c19d818d000a02b405c808702ef05dc758850f1d5105de28a8f2082772c3c2fe412d848e02fa06fc1cb0d12082a05fc12d0173001428481a108ae2b2c05c80df017e0e8c09d8041175104ee41681a081bf068415980b9834203341a780050a12050c56580ad08ae06340c782fb05220e8c416820d04ce0df41ef82e51e0e143c77e40ad8342115c27080ad03420ac409d80b9062a2c9a05cc0ad01be06841588005031e053c05c413b815a0f2c06f813b044205740d082b1000a063c05c80d1029e0c5c01280f0829700a43e040df8296037a056c1a108ae138405640bf83420334002850915960d3c22b8291105a08341d38040815b068422b81770436087c1ef8345017e0e8415e80ac817f02fc0d041778342081c09681a108ae) (ReplayFast.packedGroup 6 0x1f40188035007a168c2ca83d5031606140c383c70312089c44f805b05ea137c02c405b913e00f411385bd013a14ca02cc05b00ca03fc1e8805911c902760088189030e2d4406380f309460a6c44f803d044e004c0c280398ab204f42848327007101960c58187145e0164485405b831606140c3818902060f5c02c88e8807330cc5348c2c806b01f401e819308fa00d401783c707aa089c2de803901460bd201cc07d032611f439a803598b6308c1ea83d9078e3164178820105ae00ca018c07d00b600c401e81b7094616f40088185030e062461b8227113e13146198c2d187e214c6218533018e2d4414d84ac806306140c48039006200d449d405b807a01f42de819307aa0f3c1ec83c700ca016c23e8227140a1344638853300c7031c1d1405b802200f4009805b07da227c031889f099200f42d183d5030e062411380f301ea30cc06382c909a211ac3518c430c3219fa031c03d0b7a0f541e382f105ea089c01780a280b7062c0c2818700c623ac02d89f280c7062c0c2806300b223ea032c07d013a227c032803d0b7a168c2ca80a4813b01f404e803d0b7a064c2d1859508fa029611384df0812028e3948532813b062c0c2818911fa250c0188c2280fb01f400c8089802a308a03ec3d5079e0f641e38c5700d3004c6144065831606140c388fd00b227e2030c5a30b2a0f541ec869f09be17ac07281f880bf188c25f82c10cb100f612f8d1d007a004400d8017184601760c5818700f100fe1318b9104d100f601f8cbd007a02741ea8185030e0f3c1ec83c700ba0d641e0811880bb06140c3805c807b02740c28187007a031c02ec359074500f601f80a3088a013401e809d000e1fac222805f00ba03f40308ca315ce105401b4061913e00940d28cad0aca022202fc06100bd01760c38189124a062c0c4897100ba239a01fc0a500f900f6158873d030e062410880690476128c07a829b047e0cbc61d824b007a00fc63d819f12b501860c58185030e01844f9805d11f501860c58185030e019403088ea814b028c222804b047e062c0c28189192e058461d893d007a23ea03ec18b030e197c04e80a300fa044c1ea83cf07b20f1c1308c4918ae2e64131826d0a1214443dd807518c20d4462d888100e231b203ec09d0316061c1938075131a0ac47f480a3147602946248c8100fa21e4108811a814b01d44c682b11fd2062c0c380a5015201f41088c3b19c2246c67d40a9814a01d44c682b71f8e16542ce81130a4e0f3c1ec8c59015208a412a40a98c3e25dc1348c7108b2136c5cb86f3081a03ec33d40a580ea263415b8fc70b2a167408985270c3e168c1ea818b030e21e462c820f045225dc6388b6109b61bcc42186a30cf5027604e842d015202ac09582610316061463a851502de098c62483010ff60ef422c80a482df007423e412b813a229c65e40ab809a16542ce812b0a5602a400d842d013a062c0c285c3113205bc6628ca9088a17c41df850f196a02ac2518a5082df04ac04e80a9030a16542ce852b00360624222816f0aae349c28885ec8aaf17c42ab45ed8aee2b0407f89c48b87111400d83d5079e0f641e385c30bda331450185f10a1e0efa2f6c5ed0c0f181c22f8d268c0f144413145ed9942323c2f8831e8b8716542ce852b02df02ac251816e8aaf14541df445f8a2a098a0b7c01b047504ae453809c823731ec48d8c24815310b404e88a7170e317422f8cb1009634842ca818b030a167429585150be201d40b78007055a1fec3b5843d087604ac22c80650152081408d453589a215da02fc18b030a061c54189e700be23d222fc01908bd11f644f8c5288bf227c66a442d864e027444f8b87079e0f64441439782c22f04156409d830a061c2168b8b0a6a10b41ea8185030e0f3c1ec83c7013a2634026813f0782033c08cc6ad1409027629a845f013a004400b81191845027622f809d170e11f462d409d885a170c1668c67013a344416b8cfa813b062c0c3807d013a01e41028009072d117e216853508be0b3400d84450c0d117e0c58185085a14d400d84450aae170c0c381890c0e117c13687bb05060a6c2f680fd11f627cc02e8a83040a07440048b508bdb062c0c38189124a239c02e8971040a389a2abc55708bf117c2f64607855a1fd423e85ed9a3217c421d8185030e1424287813f019e34222abc9bf1a0a17c41df8185030e1424287813f019e33ca29ac42d07aa062c0c383c71a0e14d41788cf105ae155c2e18327137e004403c8c5d0bda242402c8a2c8bdb062c0c3806300b623b22e1c595030a061c2ce80750c9204f22abc185030e2634026813f0782317229ac2470316061444c8c8b00a234842f8842d1a0e16541ea859d078e00bc71382cd05ea14d41d185251a3601d4287832702ce2ac229ac051019e136c2ac800f08261424008852988b2119a23ec477050910b62ca83cf0b3a0f1c1ab852b00e90efe22f843a84c3007c08cc18b030e046212dc2c10dc1089e065855682e304f409f83270a1214d2044c5a3030e16740c4808901e904661308078820f10540db409d8316061c43c4089898e032c3bd4037806e089c01b89870b460f5408c869f02e200dc0448411001a002420680e507aa061c2da85e50bd61604083809c82e300dc0448411001a00240b8861f04b505c601b898701121044006847c8233))) (q (q (ReplayFast.packedGroup 6 0x17ac13b81f88aff15a4188457589761bda117c2c9034a11ac1178656807b16bc01e456983ce07445bd83048acb16d4018455982a61d4224bc497027203d22abc4a1093e14ce26c84b500b9147630a85b90061145e01484f4835f16d4208840f035e16d426f4215882208542074513805e12b62da84ac830f120c0c341a38c4600c2019c5b9097618541fd8033080105fe0bf817d0345062e2f8818a8473118c11c4507804e130c07b425582c21efc085875b10c1073e0e782bd052e0a542c0841b0d01046600b801d023200441f0802f001e032c12a42518ada14aa122c305074e04f20e1c251123e0e940e84119802e006c08c802f1ff20324065808d1a8d046640782210022106c12182450232253413f8159001e016c0e185e6839f0b940e7411585b6045227bc621095d13ce005800909b6128424e8413176615bc2a384fd00b913862b7847900b9084e01282bd042606c226fc575030d01a621085b509b6186c208840d0012003427a80690941042680087b90211134e2db85b0813b0e640d981b1062a0272177c4ff05dd12462458490895f0d44103c297040e0a62083c4a3020d12b64b9897d084215d41fb42078626081c107447d8be2145416743bf877e06ea235c0250de910b616c89a884b3154c12c44278de6144a100c321040110265a180b904150fe609a88f10fe10fde01383ff080211e40c243d9882e0f621fac13f150a050a1f3c01f02a620ec7eb8a85027d0f7e2ff83a90bf50f6616c845687af2924291835501d6050a1eac41703c60f9a1dec00907790f4650b87be807b00f425043cf897a29221e3ca6101e50f0642e80f2877f022c02243bd82a6026a1dac6e90e610a1e2d782870c950ece30a88668757033414b8ba300810afe31082bf02561a4207fc3ab01fd0dbe13b831500b50aae1b7839905550ebe2dc8615132d0ea61d486fc81af12d406b85af134d0c8e2da84f5202217a4004832312da25ca1d1c39901390e862b8852487372f4c3f84359869a016a192c615097e1e820bac3250a0d03fe2bf817481b70ecc1d780da81fb0d6407e89610206255207ec0fd01fe2c0a1acca77125e0404535435388f2114a182c36f0736016a178c50f059d0a263dc90150f160a0c249862f0d6d09a6258805c82df12ec0b74261802e006c6a1425f953a0a4a12acd830d5a3602129cd8d1b2e0a946be423f85b60b5c6cc423988c20172119c4d900b900c60658027097a00c20cac523057e06541a942278da61a441a7882d0566081e10683a10081081658f8bb30ade0172034c56f0a8e12c402e806912f5080e30c89f0835f11e421383fe833f12743ef84a0831b0f2c18d815c8317143c1734031806212720c4c299052a415c1b7805a806300c418240b9806202e20c3c03109a50616018823282e300c411c416f80621f62095c031031904960188748823700c410341198062219207dc0310ebd037e0188aa6815700c437540a98062182a052c03109c1028e0188b68813b00c4504404180620102044c03109e501f601886fe80eb00c428e406980621b6a032c0310249018e018868880c300c432a405d806216a202dc03107bd016601885470b52037c2b786830cf6103418c85d717b100f601884130ade2ecc24e87d10c7100e63a084ae806f16e42a04035804e2d42018c039007a009c01a803d079e0f1c02c807506ae00c4210803680630f3c01a83c700b201d41ab803107aa0bd41ec805b0e9600f42de85a707b206bc10287530b621afc2fe405b807a0f541ec8203006a0f1c01882f50b461654570806300b6089c26f405b80b6017201ac89f007a00c42d1859507aa0f641e3803509be01a417c81f900ca018402d40698b2a168c018803509be00f41ec802f1306091c44240658b2a168c26f803d07aa0f641e382f903f20174030c0630b6a10844b980610bd60024006861709ea191c14a406384a630dc61481d9185501760c2818907f1016e02d8103020241c202dc1850312258407e8a76806300f4113803100b616542ce85270b5500c601a805d005a16542ce852b00ea0c9c65e80310c0e325a02ec05b0192145c01e405b807a089c02d85950b3a149a02dc3cf0b3a00f402d85b90dca0f1c03a825906ad016e2998035844e00f2019c00b07ed00c61e3805b07aa00cc17a8035002200c401e805d044e018c063853309ee0fd454b40338066018c006873280c7016c01a8011007a0f540c383cf031215a202dc03300620044453805900ea21541028e27114e016403a801100b5016601e85950b3a089c2934033987600442ca859d007a00e4113852700ea018c01a83d507b207e402c803280c70f541e382f100b70a1c064877a80b3016c01880110b2a167401e8039044e149c03a805d05ae016406489a50ef60fd414485b080b700d466580151855016601a8ccf002a30b201cc03d044e018a01ac187031621e4018c031006a00e400c8068807300d40448c52806b00f42da801107aa06140c383cf07b20f1c0c48227113e00d462d8a05007207fc02c8533018e05c45a84059807a06dc25185b50b460f54638869f159e0ed462c4039884200f201ac89f007a089c00880130072108401a4039802630cc61685a30b2a0f541e382f509be310c26882db00c900d601e81b70946227c11385b5030a061c0c48533018e2d4414d80388063) (ReplayFast.packedGroup 6 0x3244f58a310196003428881151e5202141d18f00810b144416b80dd0c7a02fc79540618b5a011a02bc0cb08de002c09d80c900ae031c7bb8f85001a143c2f880dd04fa391c028816680af02542dc85af001a015c06787f1026a0d5425385f90a71015e065846f0192003404a89bb001604ec1d185b90b6a16f40b984a708b2118c0c28215082210541f7841f00c207f43e1869b0a620bdc069871300ae030406d854b023e3ce423780db012a16e40ec8085167a2cdc4818b3f0c5217aa069c0950b6a16f40fe846f0b720364069815b01b6047c07e80ef03c60764129405788de02542da800b0e26030406d8057023f39c476282f5007d015e23780db05ee02542da85bd03fa015c0428f3509a23cf206dc0150032351a042c1d908de02542dc812310823e0c2e786630d0e17ac4804057812a16d42de81fd08de16e479c85db03b2005453b890316722cb450886010ac211c40428057023e036a10ac00d012a26ec2538463030a002c20283fd0a4e135c10a825900b9135e0068095094e002c4dd80c908c6061409d840507fa149c264846f074616e42da859709ae13ec34a85f90416084407a829b0ce23cdc6c685a1028119c623780950b7216d42ed81d712361e047e3865b94323e0a2edcda11b4e1cb46d244a7937616d4209840f083e129a2d0c05100a639122b5c41f14b505ce49481730afa104a17ac5111ee907460e888ef110a0f1417a45678d0e134416d877f130911be1d1846e8a731b2c29c86c488df02542dc846f1eba37242b380950b7216d47d8801500a618022b3ca41012911be152846f12f228f46ca8053028111be04a85b51eae02542da80e90f76289c02984e91b81090e35883310b41044e16686f8812b032c04a856704fe044c1d18f448227044c12185db018e21242b5827f0cb61764424856b0a2211ba32fc2d910e5196e78d89751d4d195e0b081148bb7031c424856b00a2176c0068113048609fc16b846f1d4e0ddc0b085f10c7a02fc78e446f85ae014413f81d912f222543f787910f1e005400c87590ede20443dc84931f820a1452a835b053a05845d8846f024d176e089824304fe031c2888ea70bb325e452a411382260e8c13f8f44822717042ec88490ad6058408982d7001a26d414687590352088410f8bb1021604342648a5f0b2e13f439845d9832609fc06389ee848709fc7c640958192025412140bf864e02fa2b5c27f1cfd159e064824384fe3db20a0c64709d21e12091c7870da103762f88376817f16bc2b3409581960252056c2d70ad5025613f80ad0cae16dc04a82cd001a0b5c77d81d115c2176c59885af05b63c6c2ec8670815b02fc04a82db05ae0b3432b80ad04fe03741d18d8e81bb0a9413f80dd018e3ad402980151699037600a888b102609ec13f85af001a2b840e881e701ba074c2ec85db03e6090c0cd8b310822016c3c2878309920e9c27487b9092a0a0c2848123064e08341be81410ce23b5a056c2cd0cae16cc13f85af001a3d1c0568fa0817f025416d82d7059a195c13f85af001a3d047c880ad95c207442ec85db0cfa17e4598409584fe3e34063865b0cae197c13f800d10920254114820f064e0a143da87bb21821dbc6b78689099213442088db30ba6357c45280ad017d1a2608581611abd02562d9827f001a36c46b78d5f012a259a338c5f90cf9197e32d801504fe241476982a500a6157a32dc27f10f9195e13f865704fe28fc13f80cb1f16002c09d8e7d001a196c19385af02260cc42888f9902c204547cb8567954a1bcc2b382028cb709fc523827f147e144413f800b074604ec7a18e7d017e1dbc4da865781923daa04ac0950f6903d607b80f5018e0eea073c0290b7a039c16187f308010ece1d980f88cab0a943234653882e058a0e0c02f03820bb42b4c5690531194600a8922822f1aac08b86d8840b151c27e82048c97009c4d14649809a11141b2464783c600540cd43e7818e0f9a122c3c50489148e2a586e480b316bc02c4397809e0e5a0bec70102f90f5e29183d688fb014c23e42f18be20bc209dc02d027505c600f817081531574054417f80a605fa2d3c053155108160178204844f031c1134559818e15621b9c0cb06e501de00f8076819b03342d346398c222aaa1d7c4bb075d084e064821284c30074130462f819a1b4a1a9c54906a518ae00e83e882f703240bd41fb858207ea015c56f0055182e2d98ab28b8f11942e3459d86ea1672279c61b09e513862a484e08773005434540db81b60ee2055c4230155181e34986110b6619441bd8ab28bdb003400581ae8ad70b6c7a443a3801a0c363998247161a073447783a3041d05f60be856b061917ae6d28e75015e387a2f3c5490ada01721eac01707a9149e2a4856f0a4d179626d840c8b87155c28f805c892f02e410743c18bde04ac37043ab869e20b41d5820c87670f0424e42b5856a0aec02d4373858204b41d984bf00e203d437484970a9a0dca26fc00d0016137c2084095809e02522d5c61b094116a6066861d044d169e1a782908b4700bc0e643eb8b7a2a8a03bc15300ed0c8e21085b50bca1a6434b84ff064506be21081ae87af0f5c1aa87f1001e051405083a680d71cf47ea806b07d6051c5d543a7874e2ae20c1c58f0305071e38081c68b3b1aec22a457f8afe0a522cac04d059d09de0ec892083f3)) (q (ReplayFast.packedGroup 6 0x37f400a8d48847b007400b8d8284270c742c1420583ae15ea0f5ce05095237f2096c2c1025907a6310834906220bec1d28287140d073e2eb8b28832b3d2c2878f4082fb08f41248041060a08320b1c05300a23752090c0570b5e05b416e8262823f12fc0f5406380ae16bc19d80628117022c184410b804a073a080c02f040903be4118fe9082e078c1dc852c816f1a1c13285ce811f17c4153408b8242042c6f9811f1bc2013c07785c10326040470e80b71c760e8428a8e1103b218241738229011e022c22c85ff0c0609e40fe89d511e502de05b86270202387402b85af06a20a5c14c8a07059a1b9c37980fd1c7104860808e1d00ae16bc2f884af1c75047e0808e1d023e17c41bc8e3a823f00b40858df3023e0ddc718411f81de17040c980b70c4e16fc1f08057007a063c2648e390e5a05f4708410b82020952077cd4f03d203bc0808e1d0426047c71c81630215047e0f480ef029238c40808e1d05c2048432885f105361b8471d40ef8202387410981e904b2007402b8e11005e047c0778e39059a0bb418d8e31007a06542648df302da0c2a18dc4a909a21242176ce3b0be2040470e8e11023e03bc17282eb005e16bc15383011be60cf40e4426580ae16bc41f883d075a1e4c1e8862a8427014c10942418be20e720d3c05104d904066a781a71c22090418d8101142509066a78241034e384405b82a51255069e0d382419a9e00541b141a7816e09040d38309054a157a0f4ce350b6a38a20d3c309048207a40d3425d805e063a120c1b5034e0c9c05b80570b5e0c2c1e4820f041a0c240278211032637cc4478bd316160b3416d836d074e1a0c71c41a7834e02dc1b180010a7a353a0d3c2410f663fa405b81a7142638a415285b5033638d40f18d4e834f09043d98fe90f7609b412e81a706360bb4132857a848302dc4408308816f090405b8e3686c70c6c50981a702323842184ca130636380c0d38e1100ae2b92176c31b056b0a9412c425d80a20c2a0bec2411c5216d471a844b0fae0b340778e1c82430b840be8a131c5216d415381211c6905f60d3831b054e1c9c15a410b834e0524718831b003a001c15b826d04761fec3f588612182110422183e9082a09740858e3905da17c40be8e3a85db015c2f2883920c905f60d3831b003a09b405b8e370f7603a470e8149078238c2085c2e104fa19ac334810b0be213bc0be425d834e0c6c00e82b71f8e097415aca1904cb075c6a7425d80ae069c0a48e310b5e132425085090636007400387eb07d202dc71b826d0f7603a470e84150ff638e412e85f1087a11642f2425d829238c41e08e3a8293069c18d801d016e38dc63284a90292001c11d88130fd6215c2218a35092621d43c68ae30ab613941764149816e38dc25481a7063600741818df302921eec074825584aa3872109c2551be5069e0808d4e831f015c1b34163816e38dc02b85af094612a43678e30820302dc71b80570b5e078400b841702021e443c483ad10460b5457185cf094638c4343849d09b638e2080c0b707c217042df89a9059a04040d3892d04263872080c9a9059a015c2d7829504c902de31389ab04b231946348d4f020203ec70880b7082e078c00e8609054e09cc39d87870e4e20ac0228047123626a42e6825d06120d8c0c7838d0e4902de1f0845102c6189c6a780fb1c2216cc2dd81fd02020a6c4d5825903c6007402b85af0be238ec05b84310fde1b5470e40b7882e2cec5968b1b0fca101439b8fc710562cac02283bf016d058e26486271a9e03ec70881010536096420b89ab03c6007402b88591bc20ad4004816311ed0ad66a78101053616cc1f08057007a297c20884131c62165c28184fd0a0a11640b58d4f02020a6c2dd805700a2062c71d86dd076a0e6c09a4277973a282a0f5c0570b5e127c2d982970b3a07aa132c2d71c3907060ec82e11241037615a80dc8203189c12c82411356007420b859b09460dbc71886470f061ee43c288110f021cdc1ea81e300ae16bc1328047085e125426881011c723f0413b8e1d038238421b7c9ab0c8e1e0c3dc87810e6e078c02b85af093a136c71c8047021a0dcc4b28e1c848327f471b41cd8f360e020e4c05b03ca09040e6836f03910e86123811f005e03bc0ef891f07032d4c209433d85720cf21b3c4db00790c6e71a85b71c050c2e70883c91bc10bb61768441103e1f7451584eb06361a3c1db830b0db218d218dc6330c620d9c36c42ed8e061c143184259943a09640178a2304fe0e044fa80510635096602b82ed11820962176c905070227d450e801d01f6288c1c987850f220bb21c0c3810792288a1c0c27f005a015c007801f04b2013418d8a1c840f0c9c103431b920a007415882b71fd23f1c36343158f0a1e4436342f5872a246a176c6c704ff37242d98dc084b338dc2d98e3484ab015c2d78863075507ae0688623093a053c0b583190ce607aa129c5690529085627d85e683cf0c5418d814e835b015c2d78317063a0a520c4c3bd119505ce20b8b2e80c70824031829682b712f425f85be823f0bb407740fd8d0e0f0c33340ef805e079c02b85af03122dec14a40dd835a201c172805a81b30e0409e81450a9a0e82069c4590819030616c89b0817f18b43344095883e1354208408589a2095202bc09500ae16f413f80c713de212472c8161009e) (q (ReplayFast.packedGroup 6 0x2d476e419b8c3212ba05ac0331d5602d4816418f83ae005402880b7854a150a05ac18f005a170476982591c9a007402883c11d8e0a9435a403380663aea023c4210be20a4c1b59015094614f400484f4806707a40198eaf008e35e47658ef70be219dc25f404783d200cc77b85f11d5e02dc13d81751de602d47748ac902923b842878d79054e1e1c53a88770c8e12fc14d82cd008d02d61b78ee11af2143c13d85f103ae005456482a7052612fc3c3878b059a066c14d804785220c9c13386b6806707a405b8eab0066011c17b82a70f7a02d46bb86ed1ad902d61708276808f0c6c0238d731af602d46b64047834617c402341a39d9a0b6417b84be80673aac0d181e9006635ec04787270a7100ce75581a3016e07a4019817503fa00540eb848d046e03241fd85f1011e143c25f8787059a14c40cd445185e225bc1b541a380663aac0f480b7034611446bd85f10526405401381fb83f613d2228c51907f50ef63c383bc87f700540eb80bf1de9068e0ba80b6808f13c413940339d5607a405b8033008e068c17b82731f8e0b8442582a70f7a3b144b38ee684ef09dc2f884be83473aac05b81e9006613ec0a4c0d10c460ca425e8b010e360cdc26c852a808f02dc0f48eab006605d40238ee31db63b0c05ac5f103b2135a023c51d016d00ce01981a3008e3b8c76f8ec30be20522023c0471af6023c3de8d6d130a35da023c1d7002a032c013864b097a105413b808f0e761e1c02380b5033509de00a81d71d9a09dc77a41a388de3b8c76185f109be35c2019c1a306de1142015c4210b6a05bc25d803312fa00ac1fd41a38b6a068c771434983c201ea191c5e901c60c8c4d0425189761d942ba834904a111be30a856483d33bbc2378eab016e113c1ce8ee503b207a4776412b8b6204ac277446f9dde02dc755846f084207fc776854d1ae91586153878703ae005425f855b8ee2066a2a6c1d7002a02fa237c54b1db90e36237838c8a9716d4816414f8b66053a05bc0b71d75149e2688a7a816f3aac05b85268a7b14142084539933e35ca298c29b05220c9c12f86610cca2d045ae8b388a5b1114026893e8a4f3bc46ba8519811e1c9c2f8828b1fd21b1a282c4c914f5140e1ae8d7689ff17c41ae44fd84e63f1c44a44fb9db63b8c272c1d9011e1c9c50c44e1909635ca228c5f105c212fc6b842f78be23bc20f4c65f1d8d04ae02b812a816f02dc0f482f71da510de2198eec85ef3aac17b8eed095200741c4443389520e2217bc6ad0c2604ac17b41e983d202da095c35102560a5a0f4c2f71dba40b41a881e903010e261c482ff047610cc39f427785b218da0a7c9671da9052615282d909d902de27080b71dde3aec7698eab09ca3aac2778ee51d8e00740ec82d90eea0a6c35690970292007c6ba865311ed05260a48451088a07f457e40b79dde138405b8ed11d4e3ad476784ef1d82176481640b789c23aac75d84ef003a02dc0a79097003a3b1c16c843704b107060ec807a816f007405b82d9103102de7628ec303b240b417080b7082e35b20a7cee71dbe0764170884b0382299c3c7829b04221ee40a782771d9113867778ed3130e138475584e589ca3bb42548ec7054a2442277c5f509d7015c7ec44e58d5a17d2270ceef130e3b4c755801d1d763b7477684e10bde206476344e185c23aea26fc1d709af0b6403d44bf83ae01ea253c5bd213503d607a884c89431bec33e40dda16e037224fc1d7054e01ec3c382cd0c8e0a6c118448583c21c2207ac029098a03d442d41fb894628d205fc4d105c2286449087910f1e20443c980bf146905d6064802703f60b04262817488f70a9420f447388e6299a23ccff513510276012809c88e30a94328446982de11a21f9c5b3106d0e360b7838d07e60254270841288df136c26c84d50b7212ec1a4833d00b9110e4a8805a813b0af404e444189b60c9221ec6230afd10c631184d283df00bc0f7442f8842192a20fc015125502760a7809d05f50bb630d82ec832314640c843f78de60e7c27f83d087df24542bb43ed8be2143c2ca42df882a0b7a035c29b00d50f56356808d1eed0f4633d8a530d050efe1c08080877b1c9c36343639b2236dc0ec8d8280ff008c03f406588f60192194c3bd004e0ca425e80cb09b20ff4201841d080a16bc2ab836300b90ef601384bd0196100c2d7849c807b015c01e41018c46034408042798b2209e2194c4b1083e0ca41fd83fd00121f421dcc2e108ad0ede23183f6875f16f40f843ad8b7a1da21d5c4790ddd0ea606783a10936127428f85af067a01742c98b9a874f186c23c90650932015c1f684de84d3153c13443a18a92153c24d426b890a09aa1bdc32b0dc60dec426439d819213da0bac17501ed0e3625d861509310e06004897286f3015c2d84373822209521b7c5b503450d9e2de830486c7153410943498b72185454385530a960eba19ec41d08020fec004847912fd03e642880f88653002c02b840080671084019431b884207fa188cbd3041d0c2e30f8519134d0c262de8fd8860b186c0184101893a040425042f581ea06ca176d06509b6040424e42e7802a0bd2109c0f9042603ca16ec01b002e3502084c4a302110a1e2f0832880cf051c03342798b1e15b4214840c84cb005c3a68b3a84ab2d3c1d486fd0bfe0f144ef4249849200640098d808493) (ReplayFast.packedGroup 6 0xad600a8760811300c46b2404f809e09b43f787bb03b203a4749404f9cee39c40ec831b143100c602780a9056a0f04173861f006216e425e808900fa112427f80da85cf005400e8dad1b3a058416b889512f21e446d8875914420c9215ac01d002a187c2b28dae829b02ac2f24087897a0224224807c809f021c054861f009e16c40ad83dd0939013e043804f015217040a6902d056a15520a6c5c1009e0aa43dc830b205a05346e584db073e1a5c2eb827f847217920a6c2d912ce09fa043c0a9009e0adc7e381b50956075c257855505ce0a6c108865b09b613cc1cf83b106320534043820c895f013c21344ab8782368a213c55505361b820d1c49d03460fda205c7270f7a11b21eec4c9093109de84d8e8c815309dc00a8db904ee004427b851109be113c27084f1095e13ec37984ff0b4a0e04007834d0152102c5cb84270c060f7425544ff802a00646a689791aa113ee00a8dc512f2373a278c511002a00444b584f50c32128c24981971b95138600a8da289bf005400e8dae89af02e44cd805a895f065c2688494832f204c3de880b1f8e286c0cb89e087031bcc30c82030a461b1213bc38100a609dc25786011d0d12be029898709ee3a2c73783d11ac109de1c08053095e13dc0d380710f221eec7ba893308da36dc7d4909b04ee27ea257c05309ee261c0d383151b3e24cc6dd4381870212bc1fdc05307f512ee02982fc895f0e0402984f7130e3a644998e728703013c13687bb070213dc03884bb089e12ba25dc04f055201c480a826d0f763e542578a1504b2425a1c0c04f055240542e0838109ee261c154901504da1eec3c884bb142a24cc7b644bb9f020964236909b1f7512d684b8dba895f3dec0748fb086c706d40eb836287030c0c41484a309920e0427a4429930e10a41528f9a893f0ba45898b3a80d701ac158449985ae05b2247c01b05f9122e5a482b088e713b40cb807a88e30b6431f445583c205ca07cc4a3091e03e2214c5551b5d104616c855e80d701ac19743fb8c0209b418a8d6287a30a942aa43a78916124a1aec1d708e50b7e00e8944858309b406042b9863621fa096c2e102d901c6027860080bf034402f8071025a0dd422a42ab809a37b2143c2db0e8d097600a82fc83bf0a9400a84e90e1d074612e909a838b032c176415980a20bf2095c02f03be2c24399824701ca0a1c0e685fc80c70bac172802f048e2c2403181c8823f034400f82b902b21602089c02f048e0742081c23903c903fe160811e816b044c39940878d021602032c0fb0065011e16d855e80673aec0328033008e3b9405a8eaa8067021c01b803280cb00cc0328047010e07f42468eab1dca04ac11b82f702ea09cc1498fc7202a076430e817b0192127c6bd84e10a1e0b3424a8b17020603fc53c419b8be2066a05acec712f23bb2032c0b5008e021c75580651db63b0c0e289791dbd0716761844f05ee35c406bc2d7097d019602380870066186c26d84f3071a035c070800d00ae0254208841307a2019425a81c5093103861c684db0c36419424e84b101c2297206bc033010e011c06b800d0555035e1c684db0c3602542088bb308260f4403a83a701ae0192155c0870066186c023838d029f136c1fb849c81c315c41e840b58066021c02381751dba187406884db20ca0cdc25883d10ae20f0452e404781c2021c019814f016a3aac04c82ab05ae011c77a84711af50aae0238ecc850309b449c4231805a06ba070c087006602d4070814f00d23b8c76185f1013210a20a7c033010e18744b540e18b6a0c1475440b58b6a426a043c0b5010e0a040708ea71db23b4476085f109f903860a780b5010e0a0475580e10a1e17c400e86ad04e609f47e387f90e3a08c40d388951bd604a472342319be2007c0d38fd71c9503867668eeb03b20b5c17b807a810f0a0405a814f091a00cc1188ea7010e3b6476885f1052640541398fc70c3a212c53d82cd09921a0c373825f064e0382118c033029e02d411882df091a3ac40bb84ff1d5908c6140814f0d5a00cc30e80b51d563bc42f8856104e63f1c1608231059a1382140c0b5029e00cc1558ea71db217c41ae8ec105020fec76a428185023b621aeced91d4e187406485f10ac235ba155c0b5029e00cc75584af05563bc428785f1003a1ab413e87f90e3a1284028835d1c9e04a46fa44a18be20bf2140c5f104fa0a04408887706d629ec25184c90d8218e436686e70d650aae3498611003a0e2425186070c160b1405c820f055612841ab44af9d56026416fcef10a1e0bdc30e86ad0ac2140a0a7c2df006602d40a78ecf146609e20a7ced90be23b3c30d8ea7095e3b0415387bd0b620b5c0a744af81a211be30d84db20ca0cdc0cf8a5d1496164421bc0590b610b7e16f8edc88530fec76f441f8aba05a4431805a85bf02d40198eab0c36136c16f8ec71aea107c1528a2910ce3bb216fc4db0c360bdc06882de87f7205c149427989b6186c832819f04f2127218dc26d0f2109e613c8a5c85bf0cdc0cf84a305be1792133c591085102d605a8ed283370b5c03d412b8c3204aa05ac267016a1ab40198eab03360c6c772436f84e621c4145431b83b2007476382d708e509de00e876084cf02d4755801d130e10da05ac0b51db907a611488a4816b00cc05a902d0c32136c02b849d0b7e068e321839e816b))))) (q (q (q (ReplayFast.packedGroup 6 0x29ba019c5c100d600cc1e08f3880673c042e0806b00e200cc30f902d00ae0c4426d86f3073e127425c84b30ba20c6611c85fa86233d7c2e0806b130e014c16d855f054a3d720b9c01b02e5045e29b8116853b165c14e410f818e043a187c19306c50bd600d849e81ff006c22a405f81fe017a174c61907ed063601282f48217032408541258642063202cc12500b10b9e00d82e885a3015c20f42cf818e1612162c4b10a6509862a9837a8137002404d4163809a058a124c26104910a7e0638b2284d3005c59d422f8be2169a0bdc61d02f500c60c98030830f16ec117415781960eca0aac0cf053d050e21085b5030e0202035c42f00d504f64b99049077e0024231826909e901ae035813d058a3992035c13d058a01440358f3f1e0e0fcc4998f6480d701442f8806b01a6019428a861b09b617c423384590bca104c2118425001a16ac21b849c81a7136c06785ab0a12147c16885290bc901ae2f8813d058a0b3c03581f300c901ae02883f305ce01ac78282a90f72282c193820d041e055c06980cf028620ec075c15517a501ae1f9805102ae0aa449987b91ec6282c193820d0422034c067849b028620ec075806b1c250b9e77d89331e8d0b3e09e82c51e71034e284851f08ce0b44069415789b2055c28d82ce85a3108c2128276859f13541674157819e135426c83f502ae0b3e11c805d0c1a0f7a162c02f07460bb453741f38662117a09ec13d1eae018e31180d1005e0bb421e80630b6104f60f982c500ca399431180d1027a3d82162c623044d04f6103845e81db147c1a786910c5e03b44a0813c857f014425041f381a200bc176843d039a0344017843d0eee0bb4080862307e607cc15f8405058a17dc4db42c58b4617f42ea85b0857f00bc20785fb0ba616c214fc5c30a36155a0f9c69f135e07cc570429d819e055c386427780ba033c28d849b0aa20fd2122c5910fd907766c180131bfd031616c84ed0e8e112c07e807b05460a7c1c5856303ba071a053c0311e3d01b609d84650b8e093401685ff014e082c243806d018908b60f08d7e84570b143f94071818e01c2102c51103f70bcc4b782ce832f0c7c4b78302824f0d54032404f90d208d2018c04f109200c2054d09b1ee101ae026844500d5013e018802d001e00b4126846504160dc43a780a6808304a46a9403180620194063804f0152049c020803100ca043c22784fe824f049c0548041002a006401880650a96043c6a54127815216d40208015003200c40328127021e426c6a94127809e0104008819703f502a6020803100ca007408782488083049c0188065040a0fe40188065026a0d54054804104563a52102c04f024e02a4020803100ca0b643f88135045208444478205089e3a4a102c1d91712278a093c0410b6a02a402781270a96358484b81d71d16197c13b4127809e010405485b50062019409382d7026a426c84b8211111e3a7a093c6a5045a01341c782d91f863ff43c8878f064e20443dc86ed13c20a6c0938204845b0b6413684110f221eec1508a1b1f863fbc0ea8387067208d43d687cc8457113c05f4041808200c403287f1026a0fe4114821113da3702020c0a91cfe013c01880650082043c3f880710452377402681be808300c40328389094608ac00f815315b2161418e87f1026a0914020422b809e00c403283890952128c1aa87f1026a0844115829b0b1601346f183110c2616cc1bf865884570cbc0268de0840b261c6f1412795b2273c41d40a9809e00c403287f10452069c3c88b808073111401c8a70809f00c403280a9009e036c087c3550fe220ec59185210f3d02a6018806507f202a40278f7a815300c4032804f015201c47bb40a9826a0d544c380a9017f18643798a93070102a67c08f831b46075c05f407187ae283a027c031057e0192018c031019601c400a80a91ac202a403880150062013c02b810f1ac622544bc8791102220a4268909b212e3a7a087c0571fb23572054c071002a00c402780570152043c6db89790969043e00a801d00a6144410282d702c222544bc87910f1e1d643b788110f722ec409384931f820a7408742058a22005402b8161022a426c6e240a980e20054018805701523f646cf40a980e2005401880a903b20584044814f00ae3f646d3414f80ae426a054c161015213444c09029105101c602783fb0062013c02b814f040a01c40d387bb0f2211b484d8fa8840b01c435681a70f76015c84d830f01d23e5c2278fb6829f00c40278057029e01c47ec8f74829f014c156876b034e20fc3c886a50a2205fc29a839704c60d7c05481d9157a212c116822b05a20cd482885cb0fa902a6027803100ae426c7ec8f7c8113237450c404f8062032c018804f015202241028015029d0816027805300ae08140eb826d0f2217b47368a1b21363a0a102c04f029f17b46af40a98062013c04480a9002a17b40a785ed00a610a20a7c05300ae3da4288909b0a6a3dc2054c0890062013c2f68d9d1b5617b402b85112136195c6d94089819200c2027c6ad1d121ab400e81a709d6023418a8d9e806300c40548089040a0b9c029801503ae187c136879114320c640a7804e86330c9426d8e9a85cf014c2134205815200c404481d70a960f0402984e90f0a1e443dd8a19040a39b474180e90a5e3a02102c2051ce63a6c152852f1d31) (ReplayFast.packedGroup 6 0x584198808e807f00fc07d803312d23bea01fc03f0065023e28a863c807f005c00e80fb1af900f6205808e806700cc1e0803301a200f4090803d018600ce01e8147027a051c01f803d091a00cc0ac804d00a63764723899904420d9c26d807d07c900ce019803f0cde10620a3c03f028e39cc01e902d0b7a16dc019803f03263a6c52b8e911cfe0f646b24147807e19bc0a3415b804208841274159807e19bc17e4147807e00f401982a705fa013473982d70816151414640759cee357473882e1069100fe01e803f00ea04f630f84d3013504b60d88217036501d601f83c1007a00fc028803300ea27dc7c1407580a2069c170902d0b6e1e4403a8f7b1352368a03ac02506161e4450c81d312ee08a442f82e1205a015c30f8843137e1ad4193829b0356244c36486c50dce19ac264849d096608e403a85ff090e1032061c033036a030201fc03f01a200f4061812189e601bc83284310207038406882bd072204e42c040d580d2067a061c03d007e188c06181590be216c42de8f9e8183030404e40c3807e188c068803302b2064411382f7066604b43f584c9024103060688623057a0e44012829507320be41e581e7035a06ac01282bd044e08840ae40958be23e7a015c61500560e3201fc03f02d9018e7bd81e11b45013e16180d4807f0734019403d80c60f040318033006200f481681b51caa00fc72d813d013500fe0188c7d18f201c40328053037e10443f789bf04ae0e1c1ad8307009d00f603183c100660254031809b007a026c028803100e20194061902d00ae00c430f8993093a142401f826308b20c9c206820f07e208a40df8f08813740b402b861f09b6068a01ec03300c600c401e84c901360304032409b80c6292404a815b205900f6028902d00ae187c5078993093a00f4032850909460ccc1cb823b0fd6051c21f844507d207bc20a809b0819030e26480c1893204b4788409580c60f0404a4059a05a015c26d906502060cdc23084b300b1025601981b500c640b409e8031034e3c3c0608f2880c7025403186230186034411380e0833f072418240958186136c04a80628187030c0318623033e089c032419f8602023c74e4121833e0712061c0c300c600cc090815581da0562090c1550c4604842d841558c4605542d841218c46089c032805101a20484166829505320a6c193854308be07647dc415585c204860688623044e0194103812081db17c479540c380c6188c0198095099205640c88227025a019204ac62302a20cdc2a384b30472103405585b080c7018c22080c301da39dc73c85f10066395417084bf1ab900ae015816f012a0552076c16d018703b4019866f018611c472d40c381da19bc019827321823f1c16b8aa110fe3f0c3a384ed03aa0e1c11a87a71932030a076c03304661704076423380c6185431381f384b216c20e6c05113ed06462f88fbe80c7018c30d81910b6216fc0e4c61b09b6015c832849d01c2146c25883f104fd06460318033036a053630d85b1027b136c30d8057007a419424e85470206101c11c869705de19ec1d285f30b11040e02b90650c36136c24e8547029903b602882fd034e17c43c88f2b112a3ed206ec5f11f0901ae19184f501da1834162406380660374031806a80fb0e8403e40ed8646183409e406381da018c0288e790cde3a845638e5c81db17c404787270f7a3f0c114820f064e282c6d184bf1e1d037617082d71f0501f61d5844c80d701ac73b8e9f1ace11ec72d406b80a23ca47c18fbb07a2372a031cf2b1f0a3ef41e88dcc806701ac076810109aa0344019806300fa03740c8810280fb0344176802f0c46094c08084d510420b9417581cd00fa0f3415d860f05f60dd40b584b7063101f6176802f0391018e076806b005e188c068825305ca0bac01980631fb201f42df89470885018e076806300d505564dd815481db01ac1e080ec83df022c2d841c5866e1dcc20640e181c209e2076c0d301da168417e41819df60e3478140ed80d60344311818109b6419407683368303188c1a7862f16b20602072c0e51662135411c41c3897a0ca414e8b9b067a08cc1d4406b80d60714035803303de00bc0e1873312922c220f7c06b0066044a03ed02d1376015c01e82c500f907464608dda816b0a9405a8b0882db0144003816c825f0084097416d811e3e12035ce6502da0744035861b0b0e3d120e8c1ef02da014400387eb0c36136c30282d51b2905b679c806b03a2210c0e881ef034e217c3dd861f1eba3d7c34382db1416199c19386e70d8a0c2c4898af30dc903be0478f6080d739947808f3900d603bc26d8325034e1eec26d8f5d0bba259a077ce651e0203bc0b68033071a3d120b6c0331eae3ce4028816d1ec60a940a08d9882db069c3dd89851eb903be7328f011e7203bc0358f5f064a13240b640ef83de01440f98f3d1e760ac40778d8c83e707bc03581f309920afc0d387850f76195411f8966857f3d8c0b6c07105b605b403241f38c3e01441bc80070fd60ac424e84a305aa17246cb41ef80663d5a0e8c05105fa034e2f88f6080d73d8415f8e64806700cc0f7806b006616dc3b18f3880d700cc0f780330b6e40b47b08e6500d607cc75d406b9cca069c3dd80510be200cc0698f5f05b6282c2af8327053616dc34680d503ee125a019c5c100d600cc0e8802f0782)) (q (ReplayFast.packedGroup 6 0x6d40cd80e680c300ac08080fb1b223d3400a81e300da39840288061006e02dc7a8406180a200ac6c88f41011a105c08180d51c1a078c00a814100c20a6c0868558820300ac080805100a601344e180650212232c706410980560f2446580aa8203040400a80fb0056026c17e4103888a0bd2080c02b1b2209ec08940fd805603ec6c840e79b2200c46df40d5805603540178f4e81ab035403288c101ce03ce0158f4e81cf039c0158f1e81cf039c01583c91d11039e015823d00a603940ef850d056e1fec39b802b1c623eac22282e7045e096440140e5805636e206ac02b1f1903462f8827c819f01440268dd8818b0b6c26882a902121242061c0510183031417e40b39e0216ec7ae40ad81f63bf2055c051009a3772053c0050eaa157a04dc5f10135027613e801b088a10e204dcf4f014e3eba048c32714e5023e02982aa810f09944d4407b8042408a03ac04d1bf901be16d84ed126e0e12015c06d005501ae0f087ee80bf37a41258d6a80b311dc7f740338f0a1eec0cc8165050900ae015805900be00cc008806f08d20354035862301a212f41948b0102920cdc0ab83530222095424181390bf61e6c14c406f80be01640198011011d017e01580330022017c03a80d1013a01ec2db806f0206419203dc6230216030203ac05f00560af4370405f8066092402cc033002200ac02c862300f612f41948b0102920cdc167844904290166015808700b2030402f40598056034426d8075064a11bc26d833700b20ba202fc02b0a160344311805f0782089c2d882d102d206b41598295076a12cc11c809109b21e6c02e85fb0c1a16fa048c23902a2103429580ab04cd021e015850b01a2188c017810104a6039417582e5080a047c0f2805a80bf096c02f407182de039a015c02b00e2032c176814d013501c6015807100660044043808f8c3e032c18583cf097a2c044d68157078e13545df83cb0ecd021e015807100f7032c04340718066032c04780710186056404887fd00f502460198a89018501c604780cb006601c406780ad01ce067c76081610ffa367405980e701fa26e4000809112ed02b6067808f019603cc3fe8f45015a1292079c0cf0066038671480131b5d033e047802b0066005c6d18119002e033c6ca8221047e0a32067c01b011640b2038c0710055023e01580cb0066092404787fd007d023e4ee80311e2d01a600b8d84805700ac065806905da023a034c02b01960bb4034803300ea05b403185f1019e106407340cf81960bb4031841902dd01a630d8069019e0de407040cf89b6186c0679065093a146c28f84b104ee107413f408f829a038203ecf1d002a36d203ac0cb0c36136c3d084b320ca00cc00881530a3e09dc03a818900f212242f2407589b6032c03e40638242363c0098e0a807f25a401f402b811e00ac0318033002203cc337814700ea19bc1f540f3805604f40318e64811f00ac0318033011e01ec33780c302b203cc0978e8282b339b400b8d5c81e7030c00b8d6902b2359a061c2dd1bb6004c6af408f8066032c01781191abe004c0e8407b9ab6005c72f4063811e00ac019801100c63e246d48013002e388c7b980cb097a030c09e8517036e094479f8f7f082a0ee47c34063805603cc1d7815b0be2023c019819f05c20604031807a833f3dc400b8da6830300ac2db81f101e7056c047802b00660604079819f1b4e004c710419f82de039c2de801105c2067c5d681c3087e11f46b6419f8b7a004400989a90f222eb40e187f9087e08bc6f541818066023c0b7842f01cd05be00b801b1a8d056e047802b027a3ce207ecd8d002e3cca079cda10026386a073cd9d00263862047c08f005600cc07e80e701e616f416b815a81e7373400b8f9e81cf0b5c008816d0b7a093c06584bd175a070c1dd8fe501ce03ca0b6c16d1b6a006c6aa416d8026005c71741598be204be548900481fb2244047c02b011e04f47b0408f805603f4019812f027a3d7c008800105b6023c0618eba828f06bc0b7806a825f04bc09ec0cb15c904be019812f1b32004c70a412f8066000416d808f025e35ac0098de8825f16f40198011038503f607e8033025e04f45618f4a827b005c08c8d9a825f04846da80131c5d048600b812081fb00ac01980fd025e36cc08c8d98825f00cc00980171e922b0c71640fd8066000416d808f01fa04bc019812101962b946c7412f827a363c0978d6e827b00cc08c8d948243006c08c8d4481fb00cc00b812101f904be017812e824300cc00880cb118200bc75a81530aba08844a640fd8066005c00980fb1c15031616c8472818712f41948ad9059e21741d4403f938e3bea015c033002200fc015806b0186031407e8f131e223c342f882e1045a01ea07ec011005601ac00a8da71b5213946d040c5802200ac03580fd024233947988f2f1e4a03b40624121807a3ca207ec011005601ac00a80fd1b8e25e46e840fd85ae17c423940c38066004401f802b00d6030c07e812b1df103f600a80db1b1a032c0179002818700cc01f8011005601ac1f0800101f6030c0c08f071e0a3bfc2f882db156e03f43a387f50d5e10ec21f8328818700546cc8d9b0be20b6c5638d96807f00cc01f80c302423c2400a8d9c8243048478e803d1e35048600a8dae818700fc019801d002e35fc00b801d1b1200740768470811f) (q (ReplayFast.packedGroup 6 0x44028803702ee07ea01bc1ff084204c42408037018e042486a83728083031c00f81530ab20c5c2c04005808200141ce80510d4a041412481a7000e0aa43c887bb10be204c3b680bf00ca0c0c414817f099201f402c8a1501a9016678c8f091b023c6c4f0805905b2133450d862d060e0a8c19681db038e199a03ec79121360ec409c82cd136201f205fc24900a20d5409a8211017e03ac1c481eb095211141258d8681d73c241608f1a81ab1344796400580a2010408280eb000a0352095c12b1afd03567918f0f01aa04560358d84800b010408283e10c423f6427781ef10fa0b3406a8d8503c20012082c041027a043c032851102c2132c0828115064e02fc79440eb804e13d426180810b6a426c191860d08a501a6097903e80ab01a478b404181d601042f8805100aa092417e405580aa03ac02085f104fa204402882f10316116c22e836b05fa29ec1f1853b09c6335c66987dd0ffe111a020cf2f1e3a12a478e8041071103ae79580eb1e4d044604084f506460444241818481d703ac0a385f10a1e014413e81671e1e008e01185f10a1e0dac0fd84a305a20acc0d686e8828f17c4028827d01aa09b2075c05101d6128400885f10a1e062c149827d05e61164144816709460cc4109815300c903ae01385f10a1e062c149827d05e61164144816709460c9c1988213041e08340758064813f0d4404f41278a1214440938202827b0e74787413987620e7c16685d103d23f0a097c17b05a104ae0098dfa823f01346ed411d9c92012c6ee4119803e0b3c1578ad88213007c26281ff15b208ac16741038a4a16642a487128203143c2f8811281fb0124057848a81df153c26340d79b3e1ab46ce40d59b0a004c70140d1809227fa062c395124d02ee00e80ba8187006400a8d4a81830f0c33540bb802a36aa05ac0530409024e02981fa811b143c0fd4089816e3de203ecf091afe37ec3248f0c808f0a4c3dc8331050a171412f4041899e3c72019c049006500f602580068067004c0578093056d00be01e8033084200bc018827b005603f44b54033805e00c401981910be20b6431d80311b9900ce0178033008200b4023825d00a213f474a404789fa3712020c033005e00f405b804100a613f41478ee88083097401880411ba500ce0178031016e0b640618033005a03040e0819d1d2e014c026850f0112262c0328ddf02be0c9c14f4033805e0b6425f802f007a00cc029828f09fa35ca019c0c1005f00cc7af803d0a2600cc7af8047006600bc01e83c9025601f405d8e9a80fb113c7dd40479b9600ce01e80e500660024006802f005a011c00a80b709ea128c181806500fa0dac09c407d802a01f4248810f156901f62da842109920edc8244047806600b4017800d0012039400a80b7008e04e409780d0808f00cc016802f007a02dc0238e630ace113c08e40478066003400480e5002a031405b4033807a12b40238033007a023403e85f100da39aa03ec07d016d0236072801500a2001c023803301dd011e0958033807a023401982a501ca00540234033806600f42278f5c8067039400a80b5006502ee02881de8067039401e83c9131e113c00a82470e660b3401981a71d310236029828f00c901f6147837700c901062f8818b04fa1164408813c807b02dc05d803d00120034016807d011a01040eb801d0062035c06a8ea2811b02dc00e82d90712128c1ae82d9006202342f89005018213b41988051009a0a6c0328ad91a8102360628d6880fb00f401680bb016e01f40468db31d06075c0d38100811b00b4018810303ae286c3c88811034e149c742403d817600c405b802b0212023401e804101ae2304720804d0322123a06bc5f101ad010600e802b011a00c46e985f10a1e09f43fc81a70e3a01046b3403d803a0b641ae8031023e014c026803d023104f62828412823f007416041199af6232c6aa4109817600c408c8fa30be201f417e8053009a04240324119816e02ec03e80310232075c50d8791102209b4029804d00ca149c4658e2e823302ec0368103806236d42f880c31abd01f60188001002a01f46d985f1018102ee07d803f017602dc0158103011a0464004802d0712047c2d99097025e09f42f88f6702730314735412f9022069c73585271cd1047e2548f63018a399a08cc10301f60464069802b011a02dc13e88c10a5a385c287833f1c29046608180fb007e02ec05b8987023104760368e6682330e242548f5c818b0144062411380a2042e1f784668213232c71640bb81f60394081806d1eae02ec732410381f63d12073c05304d9039607d8d948177014400a84e90282001c1588785107e0a843f58133002a078c20b892704d201142e6811d043202ea05bc02b1e3e018603080e7084202dc015806d12d603946b0801503ae040c01b864d1d15040e018827b01f9039605b8051056a039207ec1ff0c49039e05b806d006200ac07381031ac1039e01580fd01ce00540eb810185ae1e440dc82290065039e02881b50056039c1208daa81fb01440d384e9003a36aa05bc061005603f400a80b7084201b407d8e6100a224cc0ff8f50816f03f4030802b00da03ec7a08e6100a202dc1208f54816f01b40158e6100a200544c389331ea10186030802b061e01b405b803100560404081c5191d1d040600a80d580a21fba05bc02b061e) (ReplayFast.packedGroup 6 0x2cd406f4089817203d4105408781720d5c02d821b041100d605c86fb006a28342fe408580e2069c7394081804a0f341e582c7044a24d2035c44507d90136026809c808f1df42c04027805602c402380271eed011e0588027004a011c02b8fd713d201ac2d28221021e082c1148057004a02e416181ab03a60c840dd80f70f22128c4088aed1d8d01ae2dd800100d5011e0138047108600040f8806b80e201aa023c027008e00046ce8f6b0102210c7b7408183c2000438480a880d710cc7c04027804e0094000806b1f1a06847eb8081015638c47d68e891b72111416c80871f4a16dc095408180d6009c0da82210cea0a32035c6190b6200045b08025029e3f5c0138f8d1512006c05582b70e6e022c7448db901fe3e9200dc01b002e352a013ca8900d6009c32288430111009e040802500d606847eb8843002e02141c484a91f7638dc74c82d9009a009a040c06b16be426c5448081010a02261c484a91b9102161c484a90116192412c40818036022a035ca8900d60004044808501023522042c0250002021401684e7011e27da042c193010a09b43c88f9d1cfe38a416c842d10fa029a044c00101c101ae0128001029e2d847eb8a891b5e0384035808580a2047a035c06b1f29020602689f6808f1a34027806709ad009e00d80a6800300ac0008031004e010e0368004804f00042de8027036a011418480432136368c7bb8f811ef612147c14043800206d40228b610085009e036808105b200040da8045008e010c2de8027010a031c1aa87f104523f0c3c787b91f820a6c0a5812d13a20c8407b85070b62130411c847f0bf61e7c35e8144810b020400081b5008a011c02182d9011235946e08dc91aea02146dc408985b216f4013824f043600040f88163036a011404489bb0c1e11fc0c281b7082a02340958e3508ae38da046ce9108ae3a62044c5bd0d1a00040f881b5001a041416184d68103011c2de81f1004e3a6c71c8dcb00a204ba021c5bd03e2010a023c4a7000101163098045098a061a022c5bd098a07fc23582c9143d00d605c8602800300ac0da800101d601b400085bd004e06d402280351f5e17c408a8aa31eed00d600085bd004e07c401a866f1d3a02346f04035800201142de81f10d1a009c0288081018e03f420482c30422052c0e9832101ee128c2288dcd1c76011c00980af006a0bfc145408180a216f42288fb51b9a38ec77881e1002602fc0838302808b000408b804512d5019e10d81f51489011e6e68e3b04963a72020c0d10239008e0be820a800300040ba80410236011c2dc8541005e01b40ba8131087e008c03380cf05e1019e098843f0212038a011cda901ba1902000c041023600040118047811201842f88f751b3e00541b740238002046c020809b0046030c03680ab01360bf2011c30f00d20a9c39383bd143236f2000c041023600040238023005e36946d0872f1b4d01762b58aa513760172023c11b008200040338dcd0a1e17c4013827d102202040328093105216bc26480471b4502062f882a70f7a1c9c1b584a30102048c55e822906e2046427f80d48103370c0748da080cf046c0008023877a0a9c03680cc8003010408d80f9036a07f403380c9004e02042f8827d01b220440008019004629ec2688d5281b3143c2f8827d06d6128c06c822701ce019206cc27d0ff216bc20080930806019421f8481105a0d3c21a8b4b01b20f6a040cdd11b8e1cbc6e94067823600540648041004e04342f8850f00ce01940298303032e155415685770b5e0a6c3b58081052d043600a81d70192019c11b806500a6144418185550c82128c14d819101ee3ed47de8687068e2d0207cc02700d205ec81f85a900ca03e408684a31b9a17c4029861d08fa09f421f881107fa29ec0e784c90cfe0b3413681c100323532086c36b1b9903e62888053019200542aa8303055a15dc14d876b15de020619380f88083009c02084c509e901064b5804500823ebc2da903f004e13d4040832300861304261843f090608e40b890490ada15e456580e388fa0192020c96b02360104022c0450c4903362f880dd0cde37340c78fbc808b009c27a84c1098608e482484dd0cda050c07140418b6a40fc02180450be216d481f81b51b9a0104408831480cf20b41a78229041a08444f64045836a16d481f8293202a0104021c0270221010601384f509461304576813900ca0acc02080cc806b009c099873d008a010c20a810d07fe00d421f8066827310842da83230d3e07e2046c04d011904be16b812b8026029a082c5bd004e041208dcf2b004e0014118802d1fae0a3c06480651e463c3c6c2833105ae11e41424105820a052a075c0eb00f9045e2de868d004e0af40d9821b014a03240a5807b024a016c1a28679052104562de80270192029415e814b00f60416092812c80fb0694235807d04de080207ec0b9081203d6107821b0696016a075c4c503fe11ac09882c90bc609840b540c5802a0312044c02b0111026e07d809a81b70d8408b40d581b604aa061c0c303b902fe00980fc813f013c08d402f832600ba030c19300c101f616480f480b300ac1ea4055803e0b3a027c1f7009d00160028e58806f1634122400580563c7c07d8f01000a00dc227805500a2001401b86130c4e027c0f981151e1d00de0aa805501da001401585b902aa)))) (q (q (ReplayFast.packedGroup 6 0x15c00584d105b6027c7ae80150132012c029809b012a1a1419386130536128c0b5820d0656100a00ac3a3007a00ec01b86ad00723bec01e83a3002600ec01b809f1eba0b6c26886ad00ae002c04c804b017e014c04d8093012a1a14309829b202a128c0b581b3092a0cac35784031e95004e009803d006e03ec01f80611eb63bfc6c98015001a143c05e803280c3018401e803f01f6053c7ac4061807a00fc01d865d002603ec0178efe802700f401f80fb15aa00f401f80370d5a3d0c6c98057001602cc00981f11c1d014e01b84d10076015c04a84a300dd012e05b803a807f003400581af018e00f401b86ad07463ad402b800d014e0c0401f81f100c500f601e803b05ae3f0c114864f015200ea01ecfc7011900ee06380c9007a03ec759803b009600da01dc03d006e1234064800d061a00ea01ec01b006e1ab40648023019200dc246800100f6035a01bc0cb006d006600c803c806f014c1d181a100c201dc0568a371e8200dc03c8e0d0026364203cc0530342018403b83a31e820ebc05640778036000478a406180c2014e4af805301920e8c79a801b1e16000416f804080731ab4006803880b7069c040405580ae002c0c684028097015c00580b4807300bc4b48193005600e405e8127032900ee79a86ad1e6500de1d7804b1c19009e01b80970056009c14f8153018e04fc2848327003e028400080fb1cca014402a843f00761fd479c87b71e9d01560a980c7004e04fc01b8055098600ac14f83550a4a15c42b7805b00fd009e05080370056054c0878027150a164403b887904ea0eb203bc0a10056031c01b9003021e009c542857d06820db402a84c5012e016c03c82cb00ee156203cc0a1003e054c1e9894c80b70284015810f02f2009a02ac0c7006e400c04b805515b20c7402d87f300ee04240db82230231016e02a8ad9063a028414f83410696016c03c821d010900de0158153003e031c050810f006e0fd4292818310d61c2a050c0c70251025e0a980c7069e0da414f8573041e2304050879e80ef054c00f8077012e25343b383c5147101e60a9801f00f209c41f2402782a6007c063883b053e15cc29285970a8e1c2a004c0090ecd001e003802680e3001c038404d800e013205ac0070169030600384ba817f001c06040bd800e044a05cc007021501be003806e816f001c14340b3800e065a057c00704b902ae00385608153001c53940a7800e1ac2052c00706ed028e0038918813f001c4e6409d800e0c7a04dc00709d902660038384812b001c1714093800e0a4a01dc0070875008601080c9057a00ea044c04f0111024600382a68093399402480408097012c020408f80260102046c00704e5022e003828a8103001c13e407b800e1902023c007003600142b0828b008e358a02cc0070831010600382fc807301b472f4009863a0c840d8400781f600e4003804100720024019c06d1cc9002601c80590326002401981f10b7a02cc7a28017086603ca019c009007200cc75d80591c22004c23a81a70e6e1eec03d8211041a01640128039000e0024193834d05060a6c04f884d03563d5c7a281d302e501ee0048e110026092c21f8b571e8a216c5d684a306063d3a019c03900b2001c00481350fe208441108229049a3844732824b085600ca02cc039000e002407d8f01002a016479c807b00ca04d43f88211049a399402880c512663d5c4c38f5c80f703ec01c80591e7200247808015000e014c03d844f12663d7203dc0fb005600e47a780591e7200e40018f4480b30e740034041873a3ce201cc081000f001c07d80d2800f002400d80ed03ae000404a806d0cde00ac2f8800700a23ebc06e804100ca01645d48e3b042200e2020c6ad0be200240eb8015060612a402086171f7900262f88dcd001201ec00d8d94801301ec20d80090116028a004c07b079607b418683a3161a091c583800903960884189831702b9022e1a1835880f701ec0724031800e006c018800501222bea003c0070103006c03dc0310085001e00d80b70be20004040802f00f601b404a8e9d000e3ed2040c01b0085001e028801d0132020425482a5000d02060188fbc80f713f42f8803100da19bc03d80510c0101ee018801d002a00046da40718486366a02cc02b003e054c01b810307cd011e7f4802680830ae43b88542804f07642ad81c08047000478440078606157c0038281074e0b4c42b80db0c69006e01580250046010400d819313d6000400d8027012a1062020c1f100da009c000801b012a006c000827d0a7e386403883931cd9006e012801b00470324023401b803608840118027036a02040f8801b804a006c02c8fd68037008c03d804100360232011c0c7004a00040498221155a023c0a983e50116008c7fd80f10a0203ba049c07b004a031c7eb801b01560232011c1a90586008a046c9f71eed01ee356807b004a011e15e803b014a02342d78297052a0cec0ae8317008d023601282bd00760294346808d008d01ee35680251fae009c0da807b0442023c04980818b6e0202049c1f100f5023e11083e5010b01dc135820a80f71ab40128fd7004e000403d866f010a069c4da80dc810b17c40b6407b804a1ab47eb800104fa1064042403b80f608842d7803a810302042ef4047808e0572046c025058604940d8408b844200940a980bd0d1a) (ReplayFast.packedGroup 4 0x3572009c0030036002c0214011804e0922007c0010005002e03d800381f6003c0168e6500a2000c00a800a801f000c0078065014a03ca007c00f0006004c7b0813506aa00442848af900e60df41cd401181e601b4732800f002202f2009c0f300da399400780110201000e009802b1e8a064c0018d91002e0082009c02b1e9e16f40128f6101620ebc014868d008a00bc027801309ad00be7ae909b02763994708802f1b1a364c04f8d98805f01440474025805204ec73280510b7a1142010c06d00b63992004c009008d001e0048006803f0024055400f8012003a00ac0af1b29004e2db8066801b006c032400b9392020c002400380123d140018fd7004a3d1400180091fae007c6fc802d0099000e002800304423994108821f16ae0144005805f1b2a092c1b280891c1d002e0908b570139000e0028e650006002c00b8051034a3d742548b570475002e09080491a89000e00280211e72000c0138eba801300dc356803d07463d14006801500ba15ac02b800b002600240a7803f0192031c34684c30bbe01541618035010d004e00a814f074600f40178f5d002600ec01b800d00da39940028051054a05040388ac4802b00541d1803d1ebd00be1d1803f00fa00541d1803d007600cc0178f048067015c2a040158746004c01e80370076)) (q (ReplayFast.packedGroup 3 0x1c006800b1b390036003800f001a16a4001801b00ca01b430e8005003e024400c80691a910036001806d000e003c1ce800d00360014040807b102236d42938db2801b00ac001801b00da001400780071cf6014405d8040801300340014007802600540158db9000e009c001806d01020e7400d8005003a069c00b40078006006c032800300da006c002801d0012187400380810b3e13e46a0903f213a04da004c003003601b400280810122007400480a3037a359a004c0031aae0e0c6bc400781163fa400d8005000e0204004859f1ae500560098014802f35040358d68802b000c02c8003003635fc00e806d00b6) (q (ReplayFast.packedGroup 2 0x1c001801b001a002c002803100123c72006c0050182000c00084de8017003400380030036004c0114009866202a2002c003000a001c007801b010201b40058d5f001200440d3400580060004001801b000e3a9c01580030036001c78a800d1e120014013802d002201d401880b90a1e3c72009c0030002) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33738 : (runProg 6 (evenMask 217) (s33738,get4 s33738 0) p33738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h54 h57 h68 h69 h74 h75 h85 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u68 68),Z5071,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1762 u97 97),Z5849,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6953,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z299,Z3874,Z299,Z299⟩,⟨(R (R Z1278 u9 9) u57 57),Z5212,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z6118,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3050 u115 115),Z7134,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u11 Z522 11),Z4787,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1418 32),Z5356,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),Z6442,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7496 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R Z6796 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R (R Z7724 u54 54) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),Z5104,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u99 Z1847 99),Z5951,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2937 113),Z6990,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z343,Z4029,Z343,Z343⟩,⟨Z1312,Z5259,Z1312,Z1312⟩,⟨(R Z2135 u97 97),Z6166,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3103,Z7171,Z3103,Z3103⟩⟩,⟨⟨Z634,Z4910,Z634,Z634⟩,⟨(R u96 Z1456 96),Z5376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2337,Z6566,Z2337,Z2337⟩,⟨Z3325,Z7551,Z3325,Z3325⟩⟩,⟨⟨Z921,Z4996,Z921,Z921⟩,⟨(R u96 Z1603 96),Z5671,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z6833 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3530,Z7766,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z161,Z3800,Z161,Z161⟩,⟨(R u119 Z1181 119),Z5146,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1925 37),(R Z6020 u68 68),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2985,Z7036,Z2985,Z2985⟩⟩,⟨⟨(R Z401 u68 68),Z4509,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u74 Z1343 74),Z5280,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2177 74),Z6340,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3147,Z7434,Z3147,Z3147⟩⟩,⟨⟨(R Z668 u69 69),Z4930,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1500 85),Z5409,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2362 48),(R Z6713 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7590,Z3378,Z3378⟩⟩,⟨⟨Z967,Z5020,Z967,Z967⟩,⟨(R u96 Z1643 96),Z5720,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2628,(R (R (R Z6869 u54 54) u68 68) u118 118),Z2628,Z2628⟩,Z3566⟩⟩,⟨⟨⟨Z263,Z3857,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5191,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6074,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z3006,Z7100,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z498 74),Z4734,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u11 Z1380 11),Z5330,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2242,(R (R Z6382 u54 54) u118 118),Z2242,Z2242⟩,⟨Z3207,Z7472,Z3207,Z3207⟩⟩,⟨⟨(R u11 Z735 11),Z4946,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R Z6741 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R (R Z7626 u54 54) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z999,Z5055,Z999,Z999⟩,⟨Z1712,Z5771,Z1712,Z1712⟩,⟨Z2673,(R (R Z6896 u54 54) u118 118),Z2673,Z2673⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5075,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u99 Z1800 99),Z5862,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2865 u55 55),Z6958,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,⟨Z1287,Z5224,Z1287,Z1287⟩,⟨(R u112 Z2074 112),Z6128,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3056,(R (R Z7153 u54 54) u118 118),Z3056,Z3056⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4840,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1425 32),Z5360,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z6506,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7512,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4976,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1575 32),Z5612,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),(R Z6804 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3498,Z7732,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R Z1870 u68 68),(R Z5974 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2958,(R (R Z6996 u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨(R Z350 u69 69),Z4169,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨Z2144,Z6298,Z2144,Z2144⟩,⟨Z3109,Z7404,Z3109,Z3109⟩⟩,⟨⟨(R Z641 u9 9),Z4915,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1472,Z5381,Z1472,Z1472⟩,⟨Z2344,(R (R Z6654 u54 54) u118 118),Z2344,Z2344⟩,⟨Z3331,(R (R Z7559 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z927,Z5001,Z927,Z927⟩,⟨(R u96 Z1607 96),Z5697,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z6838 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3538,Z7821,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1188 85),Z5154,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨Z2989,Z7075,Z2989,Z2989⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4601,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1353 74),Z5298,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2189,Z6349,Z2189,Z2189⟩,⟨(R Z3156 u117 117),Z7441,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z680,Z4934,Z680,Z680⟩,⟨Z1505,Z5414,Z1505,Z1505⟩,⟨(R u112 Z2376 112),(R Z6721 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7595,Z3393,Z3393⟩⟩,⟨⟨(R Z983 u81 81),Z5029,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1647 96),Z5743,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2648,(R (R (R Z6875 u54 54) u68 68) u118 118),Z2648,Z2648⟩,Z3589⟩⟩,⟨⟨⟨Z270,Z3861,Z270,Z270⟩,⟨(R u96 Z1232 96),Z5195,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6083 u54 54) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7105,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4745,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1395,Z5340,Z1395,Z1395⟩,⟨(R u48 Z2249 48),Z6399,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3232 u55 55),Z7477,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u11 Z742 11),Z4950,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u32 Z1533 32),Z5541,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R Z6747 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3443,Z7690,Z3443,Z3443⟩⟩,⟨⟨Z1015,Z5059,Z1015,Z1015⟩,⟨(R (R Z1736 u33 33) u50 50),Z5780,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R Z2677 u115 115),Z6933,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨Z1095,Z5082,Z1095,Z1095⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5867,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,⟨(R u113 Z2921 113),(R (R Z6966 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3882,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1301 u81 81),Z5236,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6144,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R (R Z7158 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4865,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1432 32),Z5366,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 Z2313 37),(R (R Z6514 u54 54) u118 118),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3317,Z7520,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4981,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1579 32),Z5653,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),(R Z6811 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,Z7752,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3769,Z152,Z152⟩,⟨(R (R Z1170 u21 21) u55 55),Z5133,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1881 37),(R Z5992 u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7017 u54 54) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4241,Z356,Z356⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨Z2164,Z6310,Z2164,Z2164⟩,⟨Z3125,Z7410,Z3125,Z3125⟩⟩,⟨⟨Z647,Z4922,Z647,Z647⟩,⟨Z1485,Z5390,Z1485,Z1485⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨Z3339,Z7566,Z3339,Z3339⟩⟩,⟨⟨(R Z933 u81 81),Z5007,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1628 32),Z5705,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z6845 u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3543,(R (R Z7834 u54 54) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3832,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u119 Z1192 119),Z5167,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6044,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2993,Z7080,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z452 65),Z4685,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u11 Z1368 11),Z5305,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u11 Z2205 11),Z6360,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3165,Z7447,Z3165,Z3165⟩⟩,⟨⟨(R Z697 u10 10),Z4938,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u85 Z1510 85),Z5454,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2387 112),(R Z6728 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,Z7615,Z3399,Z3399⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5034,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5747,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2665,(R Z6882 u68 68),Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5199,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6094,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,Z7122,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z506 74),Z4763,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1407 u75 75),Z5346,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u48 Z2260 48),Z6410,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),(R (R Z7482 u54 54) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z771 u75 75),Z4957,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1547 96),Z5545,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R Z6786 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,Z7695,Z3451,Z3451⟩⟩,⟨⟨Z1022,Z5063,Z1022,Z1022⟩,⟨Z1752,Z5788,Z1752,Z1752⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6940,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u54 54),Z5087,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1843 u35 35),Z5871,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2930 113),Z6982,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z332,Z3977,Z332,Z332⟩,⟨(R Z1306 u81 81),Z5247,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2130 u97 97),(R (R Z6151 u54 54) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3092,(R (R Z7164 u54 54) u118 118),Z3092,Z3092⟩⟩,⟨⟨Z626,Z4904,Z626,Z626⟩,⟨(R u96 Z1446 96),Z5372,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,Z6530,Z2327,Z2327⟩,⟨Z3321,Z7528,Z3321,Z3321⟩⟩,⟨⟨(R Z906 u50 50),Z4992,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1599 96),Z5666,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z6816 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3514,Z7758,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z156,Z3793,Z156,Z156⟩,⟨(R (R Z1174 u21 21) u55 55),Z5141,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6008 u68 68),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2978,(R (R Z7029 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z378,Z4349,Z378,Z378⟩,⟨(R u74 Z1339 74),Z5271,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2169 74),Z6324,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3131 u57 57),Z7417,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R Z1490 u21 21),Z5403,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2352 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,(R (R Z7583 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R Z958 u51 51),Z5015,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u32 Z1633 32),Z5711,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2556 113),(R (R (R Z6864 u54 54) u68 68) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3559,Z7842,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z258,Z3852,Z258,Z258⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨Z2997,(R (R Z7090 u54 54) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z491 74),Z4701,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1375,Z5317,Z1375,Z1375⟩,⟨(R u99 Z2226 99),Z6364,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3182 u54 54),Z7452,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),Z4942,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,Z5470,Z1519,Z1519⟩,⟨Z2401,(R Z6734 u68 68),Z2401,Z2401⟩,⟨Z3428,Z7621,Z3428,Z3428⟩⟩,⟨⟨Z993,Z5044,Z993,Z993⟩,⟨(R u96 Z1655 96),Z5751,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2669,Z6890,Z2669,Z2669⟩,Z3616⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3870,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5203,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6113,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,Z7127,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z510 74),Z4774,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1411 u75 75),Z5351,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2274 112),Z6428,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3252 119),Z7490,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z775 u75 75),Z4967,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R Z6791 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7717,Z3456,Z3456⟩⟩,⟨⟨(R Z1036 u68 68),Z5067,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1757,Z5816,Z1757,Z1757⟩,⟨(R u119 Z2833 119),Z6946,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1041 u68 68),Z5072,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1763 u97 97),Z5852,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6954 u54 54) u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R (R Z1279 u9 9) u57 57),Z5213,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),Z6119,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3051 u115 115),Z7135,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u11 Z531 11),Z4793,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1419 32),Z5357,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),Z6444,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7498,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1572,Z5603,Z1572,Z1572⟩,⟨(R u48 Z2458 48),(R Z6799 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R (R Z7725 u54 54) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1129 85),Z5110,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u99 Z1850 99),(R Z5954 u68 68),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2939 113),Z6991,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4101,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1314,Z5260,Z1314,Z1314⟩,⟨Z2136,Z6294,Z2136,Z2136⟩,⟨Z3104,Z7172,Z3104,Z3104⟩⟩,⟨⟨Z638,Z4911,Z638,Z638⟩,⟨(R u96 Z1457 96),Z5377,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,(R (R Z6634 u54 54) u118 118),Z2340,Z2340⟩,⟨Z3326,(R (R Z7552 u54 54) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z922,Z4997,Z922,Z922⟩,⟨(R u96 Z1604 96),Z5679,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6834 u54 54) u68 68) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3531,Z7768,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3823,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u85 Z1185 85),Z5147,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1929 37),(R Z6022 u68 68),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2986,Z7068,Z2986,Z2986⟩⟩,⟨⟨(R Z404 u68 68),Z4529,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u74 Z1347 74),Z5284,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2180 74),Z6344,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3152 u117 117),Z7437,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z669 u69 69),Z4931,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1501 85),Z5410,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2363 48),(R Z6717 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z7591,Z3384,Z3384⟩⟩,⟨⟨Z968,Z5021,Z968,Z968⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2645,(R Z6871 u68 68),Z2645,Z2645⟩,Z3568⟩⟩,⟨⟨⟨Z265,Z3858,Z265,Z265⟩,⟨(R u32 Z1219 32),Z5192,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6076,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z3009,Z7101,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z499 74),Z4735,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1382,Z5332,Z1382,Z1382⟩,⟨(R u48 Z2243 48),(R (R Z6384 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3208 u118 118),Z7473,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u11 Z736 11),Z4947,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1530 32),Z5511,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),(R Z6742 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7630,Z3437,Z3437⟩⟩,⟨⟨Z1005,Z5056,Z1005,Z1005⟩,⟨Z1730,Z5775,Z1730,Z1730⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5076,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z1809 99),Z5863,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R Z2866 u54 54),Z6961,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z310,Z3879,Z310,Z310⟩,⟨Z1290,Z5225,Z1290,Z1290⟩,⟨(R u112 Z2076 112),Z6130,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3073,Z7155,Z3073,Z3073⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4843,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1426 32),Z5362,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,Z6508,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7515,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4977,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R Z6805 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5128,Z1154,Z1154⟩,⟨(R u37 Z1874 37),(R Z5978 u68 68),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2959,Z6998,Z2959,Z2959⟩⟩,⟨⟨(R Z352 u69 69),Z4205,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1330 u10 10),Z5264,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2158 u10 10),Z6300,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3115,(R (R Z7406 u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z643 u9 9),Z4916,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1476,Z5382,Z1476,Z1476⟩,⟨(R Z2345 u101 101),(R (R Z6656 u54 54) u118 118),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3333,(R (R Z7560 u54 54) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u81 81),Z5002,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1608 96),Z5700,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2501 49),(R Z6841 u68 68),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3539,(R (R Z7824 u54 54) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5156,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨Z2990,Z7076,Z2990,Z2990⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4617,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u11 Z2193 11),Z6350,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3157 u117 117),Z7442,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z4935,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u85 Z1506 85),Z5416,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2377 112),(R Z6724 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7596,Z3394,Z3394⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5030,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5744,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6876 u54 54) u68 68) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3591⟩⟩,⟨⟨⟨Z272,Z3862,Z272,Z272⟩,⟨(R u96 Z1235 96),Z5196,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R (R Z6084 u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7106,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4751,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1397,Z5342,Z1397,Z1397⟩,⟨(R u48 Z2254 48),Z6400,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3233 u55 55),Z7478,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u11 Z743 11),Z4951,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u32 Z1534 32),Z5542,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),(R Z6780 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,Z7691,Z3445,Z3445⟩⟩,⟨⟨Z1016,Z5060,Z1016,Z1016⟩,⟨(R (R Z1737 u33 33) u50 50),Z5784,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2678 u115 115),Z6935,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1116 u21 21),Z5083,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5868,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,⟨(R u113 Z2924 113),Z6968,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3884,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1302 u81 81),Z5237,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6146,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3080,Z7160,Z3080,Z3080⟩⟩,⟨⟨Z618,Z4875,Z618,Z618⟩,⟨(R u96 Z1440 96),Z5367,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R (R Z6516 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3318,Z7521,Z3318,Z3318⟩⟩,⟨⟨Z883,Z4983,Z883,Z883⟩,⟨(R u32 Z1580 32),Z5658,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R Z6812 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,Z7753,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z153,Z3771,Z153,Z153⟩,⟨(R (R Z1171 u21 21) u55 55),Z5137,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u37 Z1891 37),(R Z6002 u68 68),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7021,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4249,Z359,Z359⟩,⟨(R u74 Z1336 74),Z5268,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2166 74),Z6312,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3126 u57 57),Z7412,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z648,Z4923,Z648,Z648⟩,⟨(R Z1487 u21 21),Z5393,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2349 48),(R (R Z6678 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,Z7578,Z3341,Z3341⟩⟩,⟨⟨(R Z934 u81 81),Z5012,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1629 32),Z5706,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2550 113),(R Z6846 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,(R (R Z7835 u54 54) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3842,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨(R (R Z1974 u101 101) u118 118),Z6046,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2994,Z7082,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z486 74),Z4689,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨(R u11 Z2208 11),Z6361,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3177,(R (R Z7448 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u74 Z702 74),Z4939,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1511,Z5463,Z1511,Z1511⟩,⟨(R u112 Z2388 112),(R Z6729 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,Z7616,Z3424,Z3424⟩⟩,⟨⟨Z989,Z5035,Z989,Z989⟩,⟨(R u96 Z1652 96),Z5748,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2666,(R Z6883 u68 68),Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨Z290,Z3867,Z290,Z290⟩,⟨(R u96 Z1242 96),Z5200,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6096,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R (R Z7123 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z507 74),Z4768,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1408,Z5347,Z1408,Z1408⟩,⟨(R u48 Z2261 48),Z6422,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3248 119),Z7486,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z772 u75 75),Z4958,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1548 96),Z5546,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z6787 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7696,Z3452,Z3452⟩⟩,⟨⟨Z1024,Z5064,Z1024,Z1024⟩,⟨Z1753,Z5801,Z1753,Z1753⟩,⟨(R u119 Z2821 119),(R (R Z6941 u54 54) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1122 85),Z5092,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1844,Z5872,Z1844,Z1844⟩,⟨(R u113 Z2933 113),Z6986,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨(R Z2131 u97 97),(R (R Z6152 u54 54) u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3099,(R (R Z7165 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z627,Z4905,Z627,Z627⟩,⟨(R u96 Z1450 96),Z5373,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,Z6542,Z2328,Z2328⟩,⟨Z3322,Z7529,Z3322,Z3322⟩⟩,⟨⟨(R Z907 u50 50),Z4993,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1600 96),Z5667,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z6817 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,(R (R Z7760 u54 54) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨(R u85 Z1175 85),Z5143,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R (R (R Z6010 u54 54) u68 68) u118 118),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2979,(R (R Z7030 u54 54) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z379,Z4401,Z379,Z379⟩,⟨Z1340,Z5272,Z1340,Z1340⟩,⟨Z2170,Z6328,Z2170,Z2170⟩,⟨Z3141,(R (R Z7418 u54 54) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z660,Z4927,Z660,Z660⟩,⟨(R u85 Z1497 85),Z5404,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2359 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3359,Z7585,Z3359,Z3359⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5016,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1635 32),Z5712,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2557 113),(R Z6866 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3560,(R (R Z7846 u54 54) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z260,Z3854,Z260,Z260⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1981 37),Z6058,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2998,Z7093,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z492 74),Z4705,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u11 Z1376 11),Z5319,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u99 Z2229 99),Z6374,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3184 u54 54),Z7468,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u74 Z715 74),Z4943,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1520 32),Z5480,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R Z6735 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,Z7622,Z3430,Z3430⟩⟩,⟨⟨Z995,Z5046,Z995,Z995⟩,⟨(R u96 Z1656 96),Z5752,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2670,Z6891,Z2670,Z2670⟩,Z3617⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3871,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1254,Z5205,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z6114,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3046 u115 115),Z7130,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z511 74),Z4775,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1412 u75 75),Z5353,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2275 112),(R (R Z6430 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3255 119),Z7491,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z777,Z4968,Z777,Z777⟩,⟨(R u96 Z1558 96),Z5588,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R Z6792 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R (R Z7718 u54 54) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1037,Z5068,Z1037,Z1037⟩,⟨(R Z1759 u97 97),Z5832,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6948,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1070 85),Z5073,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 Z1796 99),Z5857,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6956,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨(R (R Z1280 u9 9) u57 57),Z5217,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),Z6120,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7136,Z3052,Z3052⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4808,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1420 32),Z5358,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),Z6446,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7499,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4973,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1573 32),Z5610,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z6801 u54 54) u68 68) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R (R Z7726 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3761,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨(R u99 Z1852 99),(R Z5958 u68 68),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨(R Z348 u69 69),Z4129,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨Z2138,Z6295,Z2138,Z2138⟩,⟨Z3105,Z7398,Z3105,Z3105⟩⟩,⟨⟨(R Z639 u9 9),Z4912,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1458 96),Z5379,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2342 u101 101),(R (R Z6636 u54 54) u118 118),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3327,Z7556,Z3327,Z3327⟩⟩,⟨⟨Z923,Z4999,Z923,Z923⟩,⟨(R u96 Z1605 96),Z5686,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R Z6836 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3533,(R (R Z7818 u54 54) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3826,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u85 Z1186 85),Z5151,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1931 37),(R Z6024 u68 68),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2987,Z7069,Z2987,Z2987⟩⟩,⟨⟨(R Z405 u68 68),Z4533,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u74 Z1349 74),Z5287,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2182 74),Z6346,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3153 u117 117),Z7438,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z670 u69 69),Z4932,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1503 85),Z5411,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2364 48),(R Z6718 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7592 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z970,Z5024,Z970,Z970⟩,⟨(R u96 Z1645 96),Z5733,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2646,(R Z6872 u68 68),Z2646,Z2646⟩,Z3575⟩⟩,⟨⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5193,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R (R Z6081 u54 54) u118 118),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z3018,(R (R Z7102 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z500 74),Z4739,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1388,Z5334,Z1388,Z1388⟩,⟨(R u48 Z2247 48),Z6397,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3210 u118 118),(R (R Z7474 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u11 Z737 11),Z4948,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u32 Z1531 32),Z5537,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6743 u54 54) u68 68) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7631,Z3439,Z3439⟩⟩,⟨⟨Z1010,Z5057,Z1010,Z1010⟩,⟨(R Z1734 u33 33),Z5776,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2675 u115 115),Z6899,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5078,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5864,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u119 Z2872 119),Z6964,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨Z1296,Z5230,Z1296,Z1296⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨Z3075,Z7156,Z3075,Z3075⟩⟩,⟨⟨Z565,Z4848,Z565,Z565⟩,⟨(R u32 Z1430 32),Z5363,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,Z6510,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7516,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4978,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1577 32),Z5649,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),(R Z6807 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,(R (R Z7749 u54 54) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3765,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1165,Z5129,Z1165,Z1165⟩,⟨(R u37 Z1879 37),(R Z5986 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2962,Z6999,Z2962,Z2962⟩⟩,⟨⟨Z353,Z4229,Z353,Z353⟩,⟨(R Z1331 u10 10),Z5265,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2161 u10 10),Z6306,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3119,Z7408,Z3119,Z3119⟩⟩,⟨⟨(R Z644 u9 9),Z4920,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1478,Z5384,Z1478,Z1478⟩,⟨(R Z2346 u101 101),Z6664,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3335,Z7564,Z3335,Z3335⟩⟩,⟨⟨(R Z931 u81 81),Z5004,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1624,Z5702,Z1624,Z1624⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6842 u68 68),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3540,(R (R Z7825 u54 54) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5160,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6042,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2991,(R (R Z7077 u54 54) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),Z4629,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨Z2201,Z6351,Z2201,Z2201⟩,⟨Z3158,Z7443,Z3158,Z3158⟩⟩,⟨⟨(R Z693 u10 10),Z4936,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u85 Z1507 85),Z5417,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2378 112),(R Z6725 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7612,Z3395,Z3395⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5031,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5745,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6877 u54 54) u68 68) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3594⟩⟩,⟨⟨⟨Z285,Z3863,Z285,Z285⟩,⟨(R u96 Z1236 96),Z5197,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6090,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3028,Z7118,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z504 74),Z4756,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1401,Z5344,Z1401,Z1401⟩,⟨(R u48 Z2255 48),Z6406,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R (R Z7480 u54 54) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z748,Z4952,Z748,Z748⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z6782 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,(R (R Z7692 u54 54) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z1017,Z5061,Z1017,Z1017⟩,⟨Z1749,Z5785,Z1749,Z1749⟩,⟨(R Z2679 u115 115),Z6936,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5085,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨(R u113 Z2927 113),Z6969,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3885,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1304 u81 81),Z5241,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6148,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3082,Z7161,Z3082,Z3082⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨(R u96 Z1444 96),Z5368,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u37 Z2315 37),Z6526,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3319,Z7524,Z3319,Z3319⟩⟩,⟨⟨Z894,Z4985,Z894,Z894⟩,⟨(R u32 Z1581 32),Z5661,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z6813 u54 54) u68 68) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R (R Z7754 u54 54) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z154,Z3773,Z154,Z154⟩,⟨(R (R Z1172 u21 21) u55 55),Z5138,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z6004 u68 68),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7022 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z360,Z4293,Z360,Z360⟩,⟨Z1337,Z5269,Z1337,Z1337⟩,⟨Z2167,Z6322,Z2167,Z2167⟩,⟨(R Z3128 u57 57),Z7413,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z650,Z4924,Z650,Z650⟩,⟨(R Z1488 u21 21),Z5394,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2350 48),(R (R Z6679 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨Z936,Z5013,Z936,Z936⟩,⟨(R u32 Z1631 32),Z5707,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2551 113),(R Z6847 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3555,(R (R Z7836 u54 54) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u32 Z1203 32),Z5178,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6047,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2995,Z7084,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z488 74),Z4693,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u11 Z1372 11),Z5309,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u99 Z2217 99),Z6362,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3180 u54 54),Z7450,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u74 Z703 74),Z4940,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1512 85),Z5466,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2389 112),(R Z6730 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3425,Z7617,Z3425,Z3425⟩⟩,⟨⟨Z990,Z5036,Z990,Z990⟩,⟨(R u96 Z1653 96),Z5749,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2667,Z6886,Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5201,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6098,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3038,Z7125,Z3038,Z3038⟩⟩,⟨⟨(R u74 Z508 74),Z4769,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1409 u75 75),Z5348,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2269 112),Z6424,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3250,Z7487,Z3250,Z3250⟩⟩,⟨⟨(R Z773 u75 75),Z4960,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1549 96),Z5548,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6788 u54 54) u68 68) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7712,Z3454,Z3454⟩⟩,⟨⟨Z1028,Z5065,Z1028,Z1028⟩,⟨Z1755,Z5813,Z1755,Z1755⟩,⟨(R u119 Z2822 119),Z6943,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1124 85),Z5097,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u99 Z1845 99),Z5883,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2934 113),(R (R Z6987 u54 54) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,⟨Z1309,Z5257,Z1309,Z1309⟩,⟨(R Z2133 u97 97),Z6160,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3100,(R (R Z7166 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z628,Z4907,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5374,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2333,(R (R Z6550 u54 54) u118 118),Z2333,Z2333⟩,⟨Z3323,Z7530,Z3323,Z3323⟩⟩,⟨⟨(R Z908 u50 50),Z4994,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1601 96),Z5668,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R Z6829 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3527,(R (R Z7761 u54 54) u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3797,Z159,Z159⟩,⟨(R u85 Z1177 85),Z5144,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),(R (R (R Z6012 u54 54) u68 68) u118 118),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2983,Z7034,Z2983,Z2983⟩⟩,⟨⟨Z382,Z4449,Z382,Z382⟩,⟨(R u74 Z1341 74),Z5274,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2171 74),(R (R Z6330 u54 54) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3143,Z7421,Z3143,Z3143⟩⟩,⟨⟨(R Z665 u69 69),Z4928,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1498,Z5405,Z1498,Z1498⟩,⟨(R u48 Z2360 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5018,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2558 113),(R Z6867 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3561,(R (R Z7847 u54 54) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z261,Z3855,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1992 37),Z6062,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2999,Z7094,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z495 74),Z4709,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u11 Z1377 11),Z5327,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u99 Z2232 99),Z6378,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3191,(R (R Z7469 u54 54) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z721,Z4944,Z721,Z721⟩,⟨(R u32 Z1521 32),Z5502,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R Z6737 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R (R Z7624 u54 54) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z996,Z5049,Z996,Z996⟩,⟨(R u96 Z1657 96),Z5764,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2671,Z6894,Z2671,Z2671⟩,Z3618⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3872,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1255,Z5206,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z6115,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3047 u115 115),Z7131,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u11 Z518 11),Z4778,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1413,Z5354,Z1413,Z1413⟩,⟨(R u112 Z2279 112),(R (R Z6432 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,Z7494,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4969,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1559 96),Z5592,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),(R Z6793 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,Z7721,Z3465,Z3465⟩⟩,⟨⟨(R Z1038 u68 68),Z5069,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1760 u97 97),Z5834,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6949,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3686,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5074,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u99 Z1798 99),Z5859,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6957,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨Z1281,Z5221,Z1281,Z1281⟩,⟨(R u112 Z2073 112),Z6126,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,Z7152,Z3054,Z3054⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4839,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1424 32),Z5359,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),Z6494,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7500,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4974,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1574 32),Z5611,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2463 48),(R Z6803 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3496,Z7731,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3762,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1147 u118 118),Z5122,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1856,(R Z5960 u68 68),Z1856,Z1856⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u69 69),Z4153,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1328 u10 10),Z5262,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2141,Z6296,Z2141,Z2141⟩,⟨Z3108,Z7401,Z3108,Z3108⟩⟩,⟨⟨(R Z640 u9 9),Z4913,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1466,Z5380,Z1466,Z1466⟩,⟨(R Z2343 u101 101),Z6650,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3328,(R (R Z7558 u54 54) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z924,Z5000,Z924,Z924⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z6837 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3536,Z7820,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3827,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5152,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z1950 u54 54),(R Z6026 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2988,Z7071,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4569,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1350 74),Z5293,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2183,Z6348,Z2183,Z2183⟩,⟨(R Z3155 u117 117),(R (R Z7439 u54 54) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z671,Z4933,Z671,Z671⟩,⟨Z1504,Z5413,Z1504,Z1504⟩,⟨(R u112 Z2375 112),(R Z6720 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7594,Z3392,Z3392⟩⟩,⟨⟨Z979,Z5028,Z979,Z979⟩,⟨(R u96 Z1646 96),Z5738,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2647,(R Z6873 u68 68),Z2647,Z2647⟩,Z3577⟩⟩,⟨⟨⟨Z269,Z3860,Z269,Z269⟩,⟨(R u96 Z1229 96),Z5194,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,(R (R Z6082 u54 54) u118 118),Z2030,Z2030⟩,⟨(R (R Z3021 u51 51) u57 57),Z7104,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4742,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1390,Z5337,Z1390,Z1390⟩,⟨(R u48 Z2248 48),Z6398,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨(R u11 Z741 11),Z4949,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u32 Z1532 32),Z5540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R Z6746 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3441,Z7632,Z3441,Z3441⟩⟩,⟨⟨Z1011,Z5058,Z1011,Z1011⟩,⟨(R (R Z1735 u33 33) u50 50),Z5779,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R Z2676 u115 115),Z6932,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3703,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5080,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5866,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,⟨(R Z2892 u118 118),Z6965,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨Z1299,Z5235,Z1299,Z1299⟩,⟨Z2084,Z6142,Z2084,Z2084⟩,⟨Z3077,Z7157,Z3077,Z3077⟩⟩,⟨⟨(R Z591 u10 10),Z4854,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1431 32),Z5365,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u37 Z2312 37),Z6512,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7517 u54 54) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1578 32),Z5652,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2473 112),(R Z6808 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3503,Z7751,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3767,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1169 u21 21),Z5132,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1880 37),(R Z5990 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2965,Z7000,Z2965,Z2965⟩⟩,⟨⟨Z354,Z4233,Z354,Z354⟩,⟨(R Z1333 u10 10),Z5266,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2162 u10 10),Z6308,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3121,Z7409,Z3121,Z3121⟩⟩,⟨⟨Z645,Z4921,Z645,Z645⟩,⟨Z1482,Z5389,Z1482,Z1482⟩,⟨(R Z2347 u101 101),Z6668,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3337,Z7565,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u81 81),Z5006,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1627 32),Z5704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),(R (R (R Z6843 u54 54) u68 68) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,(R (R Z7826 u54 54) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3831,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1191,Z5164,Z1191,Z1191⟩,⟨(R Z1972 u101 101),Z6043,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2992,Z7079,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4673,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u11 Z1363 11),Z5304,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u11 Z2202 11),Z6358,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3164,Z7446,Z3164,Z3164⟩⟩,⟨⟨Z695,Z4937,Z695,Z695⟩,⟨(R u85 Z1509 85),Z5453,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2385 112),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R Z7613 u54 54) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5033,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5746,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6881 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3595⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5198,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6092,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z7121,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z505 74),Z4757,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1404,Z5345,Z1404,Z1404⟩,⟨(R u48 Z2259 48),Z6408,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3235 u55 55),(R (R Z7481 u54 54) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z766,Z4956,Z766,Z766⟩,⟨(R u96 Z1546 96),Z5544,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z6783 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,Z7694,Z3447,Z3447⟩⟩,⟨⟨Z1019,Z5062,Z1019,Z1019⟩,⟨Z1750,Z5787,Z1750,Z1750⟩,⟨Z2680,Z6939,Z2680,Z2680⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5086,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1834,Z5870,Z1834,Z1834⟩,⟨(R u113 Z2928 113),Z6970,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨(R Z1305 u81 81),Z5242,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2110,(R (R Z6150 u54 54) u118 118),Z2110,Z2110⟩,⟨Z3086,Z7162,Z3086,Z3086⟩⟩,⟨⟨Z622,Z4903,Z622,Z622⟩,⟨(R u96 Z1445 96),Z5371,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2318,Z6528,Z2318,Z2318⟩,⟨Z3320,(R (R Z7526 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z897,Z4991,Z897,Z897⟩,⟨(R u32 Z1582 32),Z5665,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R Z6815 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,Z7757,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z155,Z3774,Z155,Z155⟩,⟨(R Z1173 u55 55),Z5140,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6006 u68 68),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2976,(R (R Z7028 u54 54) u118 118),Z2976,Z2976⟩⟩,⟨⟨Z377,Z4333,Z377,Z377⟩,⟨Z1338,Z5270,Z1338,Z1338⟩,⟨Z2168,Z6323,Z2168,Z2168⟩,⟨(R Z3130 u57 57),Z7416,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z651,Z4925,Z651,Z651⟩,⟨Z1489,Z5397,Z1489,Z1489⟩,⟨(R u48 Z2351 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R Z957 u3 3),Z5014,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u32 Z1632 32),Z5710,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2552 113),(R Z6863 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3557,Z7840,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z251,Z3849,Z251,Z251⟩,⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u118 118),Z6048,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2996,Z7088,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z489 74),Z4697,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u11 Z1374 11),Z5312,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u99 Z2223 99),Z6363,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3181,Z7451,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z704 74),Z4941,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1515,Z5467,Z1515,Z1515⟩,⟨(R u112 Z2390 112),(R Z6733 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3427,(R (R Z7618 u54 54) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z992,Z5042,Z992,Z992⟩,⟨(R u96 Z1654 96),Z5750,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,Z3615⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3869,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5202,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6110,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3041,Z7126,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z509 74),Z4773,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1410 u75 75),Z5349,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2273 112),Z6426,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3251 119),Z7488,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z774,Z4966,Z774,Z774⟩,⟨(R u96 Z1556 96),Z5583,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z6790 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R (R Z7713 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1030,Z5066,Z1030,Z1030⟩,⟨Z1756,Z5815,Z1756,Z1756⟩,⟨(R u119 Z2823 119),Z6944,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3758,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1126 85),Z5101,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u99 Z1846 99),(R (R Z5934 u54 54) u118 118),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2936 113),Z6989,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z336,Z4013,Z336,Z336⟩,⟨Z1311,Z5258,Z1311,Z1311⟩,⟨(R Z2134 u97 97),Z6164,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3101,Z7170,Z3101,Z3101⟩⟩,⟨⟨Z633,Z4909,Z633,Z633⟩,⟨(R u96 Z1452 96),Z5375,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2334,(R (R Z6552 u54 54) u118 118),Z2334,Z2334⟩,⟨Z3324,(R (R Z7547 u54 54) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z920,Z4995,Z920,Z920⟩,⟨(R u96 Z1602 96),Z5669,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z6832 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,(R (R Z7762 u54 54) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5145,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1924,(R Z6018 u68 68),Z1924,Z1924⟩,⟨Z2984,Z7035,Z2984,Z2984⟩⟩,⟨⟨(R Z400 u68 68),Z4493,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R u74 Z2172 74),(R (R Z6332 u54 54) u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3144,Z7422,Z3144,Z3144⟩⟩,⟨⟨(R Z666 u69 69),Z4929,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1499,Z5406,Z1499,Z1499⟩,⟨(R u48 Z2361 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,Z7587,Z3375,Z3375⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5019,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u32 Z1642 32),Z5715,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2574 u118 118),(R Z6868 u68 68),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3564,(R (R Z7848 u54 54) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z262,Z3856,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6064,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z3005,Z7097,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z497 74),Z4729,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u11 Z1379 11),Z5328,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R Z2238 u75 75),Z6380,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3206 u118 118),Z7471,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z724,Z4945,Z724,Z724⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R Z6738 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R (R Z7625 u54 54) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z998,Z5053,Z998,Z998⟩,⟨(R u96 Z1658 96),Z5765,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2672,Z6895,Z2672,Z2672⟩,Z3619⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1275 u9 9),Z5211,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2065 112),Z6116,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3049 u115 115),(R (R Z7132 u54 54) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u11 Z519 11),Z4779,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1414 32),Z5355,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),Z6438,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,Z7495,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1560 96),Z5595,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z6795 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z7722,Z3488,Z3488⟩⟩,⟨⟨(R Z1039 u68 68),Z5070,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1761 u97 97),Z5837,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6952,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33738 ok33738)
