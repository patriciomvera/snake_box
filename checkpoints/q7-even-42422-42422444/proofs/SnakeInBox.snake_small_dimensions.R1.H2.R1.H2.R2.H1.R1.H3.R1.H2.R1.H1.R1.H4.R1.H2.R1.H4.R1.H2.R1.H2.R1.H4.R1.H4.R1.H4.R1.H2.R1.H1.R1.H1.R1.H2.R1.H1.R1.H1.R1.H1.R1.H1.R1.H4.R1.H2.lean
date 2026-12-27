import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26558 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8043492064049366286352) (lf 286725) (lf 286725)) (node (lf 12550856885) (lf 9371729708147047514152) (lf 12550856885) (lf 12550856885)) (node (lf 8191327264458147414166) (lf 1157555957258895398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072140) (lf 6715398552731947221016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107355) (lf 7600977388355065577518) (lf 12685107355) (lf 12685107355)) (node (lf 6376087631) (lf 9002749773083725561864) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 51129237069837) (lf 7822131141761518780444) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 9298239987019668127816) (lf 1548449) (lf 1548449)) (node (lf 1941613) (lf 9076536759274302636058) (lf 1941613) (lf 1941613)) (lf 3539285)) (node (node (lf 57727112241189) (lf 9297915704756752678942) (lf 57727112241189) (lf 57727112241189)) (node (lf 131406606491847) (lf 1107974028146950152) (lf 131406606491847) (lf 131406606491847)) (lf 69826975031351) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 9372080975723843518480) (lf 110512261243017) (lf 110512261243017)) (node (lf 2007221) (lf 7527172394363048755240) (lf 2007221) (lf 2007221)) (node (lf 16711885015) (lf 17249026170) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 14228553884) (lf 7379517368183718068248) (lf 14228553884) (lf 14228553884)) (node (lf 8389107741) (lf 9371765743541136310324) (lf 8389107741) (lf 8389107741)) (node (lf 14966972575) (lf 9076473701182937939980) (lf 14966972575) (lf 14966972575)) (lf 3375405)) (node (node (lf 52231030431771) (lf 9297933718055750565916) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 9372062994310682837068) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1135039063399170220) (lf 9076870025646728658970) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260771)) (node (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448521) (lf 1157562552583929868) (lf 14027448521) (lf 14027448521)) (lf 66528306077785) (lf 1144006672784883747))) (node (node (node (lf 10537279629) (lf 6862900447727854010392) (lf 10537279629) (lf 10537279629)) (node (lf 16577454263) (lf 9298275998224501112872) (lf 16577454263) (lf 16577454263)) (node (lf 8255135771) (lf 1157554862176436328) (lf 8255135771) (lf 8255135771)) (lf 3383707)) (node (node (lf 117658348617879) (lf 9150485864056349065240) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 134149814779916) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 270365) (lf 8855274910680699322396) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 8855419057754612645974) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144046262788145326) (lf 127556637229126) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3539313)) (node (node (lf 34637770711055) (lf 7822320294045380313118) (lf 34637770711055) (lf 34637770711055)) (node (lf 14631485651) (lf 1044923634303172630) (lf 14631485651) (lf 14631485651)) (lf 1702429936701104218) (lf 1116994970222805027))) (node (node (node (lf 10671497359) (lf 7379454317788934766616) (lf 10671497359) (lf 10671497359)) (node (lf 12416639157) (lf 9150566939844758159404) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 1157560360539963508) (lf 8389369941) (lf 8389369941)) (lf 3375385)) (node (node (lf 50029859676187) (lf 9371909843336049639448) (lf 50029859676187) (lf 50029859676187)) (node (lf 516153) (lf 9298140900131284402234) (lf 516153) (lf 516153)) (node (lf 66527500509225) (lf 7305604289999667413014) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 11544101029) (lf 9150566931048665137180) (lf 11544101029) (lf 11544101029)) (node (lf 5436448781) (lf 2105377) (lf 5436448781) (lf 5436448781)) (node (lf 68727329169461) (lf 137454792163436) (lf 68727329169461) (lf 68727329169461)) (lf 3195259)) (node (node (lf 3288719401) (lf 8043744273325080887326) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470487) (lf 1157552657918656538) (lf 52232641470487) (lf 52232641470487)) (lf 68727329366077) (lf 1135043453861691427)))) (node (node (node (node (lf 2483134469) (lf 7895981161854204739600) (lf 2483134469) (lf 2483134469)) (node (lf 1523894) (lf 7896017203845363302440) (lf 1523894) (lf 1523894)) (node (lf 9076798001593970114710) (lf 17248600134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099733975230)) (node (node (lf 114910844559497) (lf 7822203197156533583896) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845856923) (lf 8855364992568851546158) (lf 16845856923) (lf 16845856923)) (node (lf 6376054815) (lf 115457848393736) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 9150296715071022415900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9150512914241415659596) (lf 2105529) (lf 2105529)) (node (lf 68726792233005) (lf 108861986488346) (lf 68726792233005) (lf 68726792233005)) (lf 3359067)) (node (node (lf 89464347826477860678582280) (lf 7600833264370896437278) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1071971074416623758) (lf 738678858970333196) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1684415537855774774) (lf 819738698689306648))) (node (node (node (lf 109962438312073) (lf 6420169582758764707864) (lf 109962438312073) (lf 109962438312073)) (node (lf 1499191) (lf 9150485872852442087464) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 1157554859894734918) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 47830836387863) (lf 7896026202248525037592) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 8855364995867386429492) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 90169349013516) (lf 778321) (lf 778321)) (lf 3506477)) (node (node (lf 52231030431759) (lf 8043564128240474112028) (lf 52231030431759) (lf 52231030431759)) (node (lf 118211393167559) (lf 8855419053356566134862) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856700463) (lf 115459727441956) (lf 62129856700463) (lf 62129856700463)) (lf 3211625)) (node (node (lf 8560118009301034107016) (lf 9371765731446508404766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948553) (lf 17248141326) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 1135001672419213347))) (node (node (node (lf 13758603405) (lf 7822131139562495524888) (lf 13758603405) (lf 13758603405)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967399051474) (lf 1108013062487457896) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293455)) (node (node (lf 1253401) (lf 9371864807339775852568) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 8043699252721969889338) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 82472901722126) (lf 1810593) (lf 1810593)) (lf 3522881)) (node (node (lf 1319069) (lf 8043681221830785957916) (lf 1319069) (lf 1319069)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 111225898279995991998988336) (lf 135253218738246) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211639)) (node (node (lf 91277957943850287122137102) (lf 9298059819944828796958) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1531287651155091538) (lf 1071945232067444758) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980598971) (lf 1080977167783411747))) (node (node (node (lf 11745353871) (lf 7895963151853741735960) (lf 11745353871) (lf 11745353871)) (node (lf 12416622761) (lf 9372026947921477763116) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 76974940848136) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 1270064574955225115) (lf 9298275989428408090648) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499761) (lf 9298276008120105762874) (lf 499761) (lf 499761)) (node (lf 136905372803241) (lf 9224065673668950442006) (lf 136905372803241) (lf 136905372803241)) (lf 3391821)) (node (node (lf 30239724216359) (lf 9372026939125384740892) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738445) (lf 137449759055994) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028021) (lf 8560235114981610897478) (lf 139104933028021) (lf 139104933028021)) (lf 3375485)) (node (node (lf 7583703085) (lf 9150566932148176764958) (lf 7583703085) (lf 7583703085)) (node (lf 65427317907479) (lf 1157560354500165658) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792889672121417788) (lf 6346364587667236257808)))) (node (node (node (node (lf 40133315338245) (lf 8043618164838932889616) (lf 40133315338245) (lf 40133315338245)) (node (lf 1387172460931514421) (lf 7896026211044618059816) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5973401625) (lf 17248878696) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 12147990681) (lf 9150368770466037219352) (lf 12147990681) (lf 12147990681)) (node (lf 4094124077) (lf 9150566940944269787182) (lf 4094124077) (lf 4094124077)) (node (lf 14967070935) (lf 135249057988616) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 14832345229) (lf 6862945485923151052828) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 8855419052257054507084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16175177901) (lf 130852219371546) (lf 16175177901) (lf 16175177901)) (lf 3440993)) (node (node (lf 92919941079177) (lf 6862972508620426952734) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 891801246301208588) (lf 5436465225) (lf 5436465225)) (lf 140204310192311) (lf 1144000075715076124))) (node (node (node (lf 1269903) (lf 7600761203478323494936) (lf 1269903) (lf 1269903)) (node (lf 65425170161687) (lf 8855364989270316662824) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1126008769299300422) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 1252047977422454807) (lf 9297978751853001097240) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091037) (lf 9371846809433940754486) (lf 16980091037) (lf 16980091037)) (node (lf 1056861) (lf 9002749775282748817420) (lf 1056861) (lf 1056861)) (lf 3391797)) (node (node (lf 105014031999119) (lf 8043600157037493141532) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 9298239990318203011150) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 134151425392676) (lf 16175194287) (lf 16175194287)) (lf 3244399)) (node (node (lf 11068532865974057410572) (lf 7822257243650597011486) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1522266157846528083) (lf 1157554856136638478) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9445854497302812229816) (lf 1144009971319816227))) (node (node (node (lf 112711552868493) (lf 9150296712871999160344) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 7600977387255553949740) (lf 3825655861) (lf 3825655861)) (node (lf 1126020867820241050) (lf 1157555961956515948) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3457297)) (node (node (lf 10330573028833030774806) (lf 8855364980474223640600) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 8043708259921224646714) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 108861181181966) (lf 2105553) (lf 2105553)) (lf 3260743)) (node (node (lf 319523) (lf 8855355975473992138780) (lf 319523) (lf 319523)) (node (lf 6107553869) (lf 9372081016405773746266) (lf 6107553869) (lf 6107553869)) (node (lf 9445818464107210014928) (lf 130855977467986) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375481)) (node (node (lf 131403384938639) (lf 9298077834343338311710) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 1125988427595989014) (lf 16443416787) (lf 16443416787)) (lf 16846119099) (lf 1117010363385823267))) (node (node (node (lf 1187857) (lf 9297915701458217795608) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 8043591159733843034158) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 6051207670890045292552) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 12550643867) (lf 6346391615862070296604) (lf 12550643867) (lf 12550643867)) (node (lf 96718788214909369626001440) (lf 9150503904843137646664) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136355549880488) (lf 129752439291926) (lf 136355549880488) (lf 136355549880488)) (lf 3195219)) (node (node (lf 1324087980348203042) (lf 6641584558137745408030) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7449731143) (lf 17248092168) (lf 7449731143) (lf 7449731143)) (node (lf 138555110105268) (lf 9076870049835984470086) (lf 138555110105268) (lf 138555110105268)) (lf 3473789)) (node (node (lf 11879702701) (lf 9372026940224896368670) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 11006910500) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513899808129212) (lf 6862891436130552741904)))) (node (node (node (node (lf 40134926082057) (lf 9371864802941729341456) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515701) (lf 7896044225443127574568) (lf 1515701) (lf 1515701)) (node (lf 5973286937) (lf 17248927854) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 12080873624) (lf 7379508360984463310872) (lf 12080873624) (lf 12080873624)) (node (lf 4094074909) (lf 9372026949020989390894) (lf 4094074909) (lf 4094074909)) (node (lf 14967038159) (lf 78074720927756) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 34636696870935) (lf 6862963500321660567580) (lf 34636696870935) (lf 34636696870935)) (node (lf 1736904) (lf 9150666036628746534988) (lf 1736904) (lf 1736904)) (node (lf 139104396091597) (lf 7748524308352129875994) (lf 139104396091597) (lf 139104396091597)) (lf 3539297)) (node (node (lf 101716168335497) (lf 8043564129339985739806) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965257) (lf 1157554856002420748) (lf 7583965257) (lf 7583965257)) (lf 139654554370230) (lf 1116979577059827742))) (node (node (node (lf 42333143965709) (lf 6346391613663047041048) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639143) (lf 9298140890235679752232) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195803) (lf 1108000967859552338) (lf 67626341195803) (lf 67626341195803)) (lf 3449251)) (node (node (lf 118208171548823) (lf 7896044216647034552344) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 8855401025763917086774) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 108861046964236) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 7600896313666168111132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 9372081009808703979598) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 108862791794726) (lf 17114718415) (lf 17114718415)) (lf 3441009)) (node (node (lf 1062952877965025444) (lf 9150422816960100646942) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410953392339) (lf 1125988427059118094) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483) (lf 963870381587218467))) (node (node (node (lf 25840603766799) (lf 6420223625954293252120) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 1157559260625666158) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 12416393367) (lf 7896161310237346398232) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 8043735281518988918842) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 10773132748219717271556) (lf 8043735265026314502172) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 22146662476) (lf 9372081032898448162936) (lf 22146662476) (lf 22146662476)) (node (lf 2007157) (lf 129757942218856) (lf 2007157) (lf 2007157)) (lf 3473785)) (node (node (lf 1071961176731410574) (lf 9298086841542593069086) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1810645) (lf 10805788698) (lf 1810645) (lf 1810645)) (lf 68727732084797) (lf 1135026961187029027))) (node (node (node (lf 26939175854089) (lf 7527046284777389129752) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624193450011) (lf 9297996778346138517550) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832738461) (lf 9002704737087451774984) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 14698373275) (lf 6862900449926877265948) (lf 14698373275) (lf 14698373275)) (node (lf 1564833) (lf 9150512912042392404040) (lf 1564833) (lf 1564833)) (node (lf 1958125) (lf 9076870023447705403414) (lf 1958125) (lf 1958125)) (lf 3342675)) (node (node (lf 12215189671) (lf 7527028273677414498334) (lf 12215189671) (lf 12215189671)) (node (lf 61028197523471) (lf 1071945231127920648) (lf 61028197523471) (lf 61028197523471)) (lf 2023543) (lf 3383707)) (node (node (lf 11879686313) (lf 6641611585233067819048) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 17248337958) (lf 118211661586583) (lf 118211661586583)) (lf 69826975227999) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 17314365444) (lf 9371657637358869921808) (lf 17314365444) (lf 17314365444)) (node (lf 12483739828) (lf 7379508369780556333096) (lf 12483739828) (lf 12483739828)) (node (lf 9076798002144061571222) (lf 1157559255793827878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138711704186097745982)) (node (node (lf 82209907429036952849072136) (lf 6862972505321892069400) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845873339) (lf 8855355985369596788782) (lf 16845873339) (lf 16845873339)) (node (lf 8523604059) (lf 9224110701968642834440) (lf 8523604059) (lf 8523604059)) (lf 3490079)) (node (node (lf 10478020867438799962124) (lf 7895918118056491204636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105533) (lf 9372026963314640552008) (lf 2105533) (lf 2105533)) (node (lf 68727060930637) (lf 9224110711864247484442) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 57727112241161) (lf 6862963501421172195358) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 1125988426656464904) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537923154006) (lf 3539327))) (node (node (node (lf 92369178460297) (lf 5829873772398985314328) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622757) (lf 7600959370658021179432) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 945864784204152902) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 116560313417880) (lf 7527091320773662916632) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 17114587295) (lf 6051225687487578062860) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 34636696838159) (lf 9371720694350722990108) (lf 34636696838159) (lf 34636696838159)) (node (lf 179225630408775) (lf 9372081008709192351820) (lf 179225630408775) (lf 179225630408775)) (node (lf 1957999) (lf 9224470999834437779482) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 8560081976655523119240) (lf 8043600158137004769310) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948559) (lf 1157507577135939598) (lf 16174948559) (lf 16174948559)) (lf 66528306077753) (lf 918828887084204067))) (node (node (node (lf 11611021453) (lf 7379409281792660979736) (lf 11611021453) (lf 11611021453)) (node (lf 12282290327) (lf 9372062974519473537064) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961242) (lf 1071984265468428392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293453)) (node (node (lf 117659959230615) (lf 9298059816646293913624) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228243487) (lf 9372062982216054931510) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 135249326424076) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 270361) (lf 9150422815860589019164) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 9372026971011221946454) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 129755660517446) (lf 1974385) (lf 1974385)) (lf 3178869)) (node (node (lf 61026049777679) (lf 7896107270340352737310) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1157552657650221078) (lf 1744981) (lf 1744981)) (lf 1702428837122097210) (lf 981896874993221667))) (node (node (node (lf 11745239183) (lf 7527028270378879615000) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 9298140892434703007788) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 1157562559563251828) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 50031738724379) (lf 9371927857734559154200) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 9371927876426256826426) (lf 516145) (lf 516145)) (node (lf 1621361844068098088) (lf 8559982887014198624278) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260747)) (node (node (lf 12080971941) (lf 9298140883638609985564) (lf 12080971941) (lf 12080971941)) (node (lf 7315628109) (lf 141302814277665) (lf 7315628109) (lf 7315628109)) (node (lf 1675407239156768852) (lf 135255903092846) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3219847)) (node (node (lf 3288719377) (lf 8855401012569777553438) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 1157554856941944858) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658419804) (lf 1144050653250650147)))) (node (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8043591156435308150824) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 14094180434) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318)) (node (node (lf 7674638256168252850316) (lf 7895990173451506008088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 9150512897748741242926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604047) (lf 127552476479496) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 10478164998020239958028) (lf 9297870667660967264284) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 9298086866831360507980) (lf 1450145) (lf 1450145)) (node (lf 1639378441600868428) (lf 115459056353306) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3318163)) (node (node (lf 89464347826477860678565896) (lf 8043555122140730982430) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1071978771065200782) (lf 1157515273583230988) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 140204444672215) (lf 1080947480969109528))) (node (node (node (lf 900812294652559497) (lf 6862891440528599253016) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772698647) (lf 9298059825442386935848) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 1157555959406379078) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 47832447000599) (lf 8043600154838469885976) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 1056863) (lf 7305649320498383061004) (lf 1056863) (lf 1056863)) (lf 3359023)) (node (node (lf 86441664369572614550798350) (lf 6862999529118679597084) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13826064583) (lf 9298140911126400680014) (lf 13826064583) (lf 13826064583)) (node (lf 69826438094895) (lf 127554355527716) (lf 69826438094895) (lf 69826438094895)) (lf 3309929)) (node (node (lf 1417261) (lf 7379535385880762466334) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 1157533965415399438) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072) (lf 927837185984806947))) (node (node (node (lf 13758734477) (lf 7895918115857467949080) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 7527109346167288709164) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867162) (lf 1157560359734657128) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375377)) (node (node (lf 31337759301641) (lf 7822347312344609701912) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325103) (lf 8855355991966666555450) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 9076473702282449567758) (lf 1777873) (lf 1777873)) (lf 3547567)) (node (node (lf 1319065) (lf 9371846795140289593372) (lf 1319065) (lf 1319065)) (node (lf 15638012041) (lf 9372026973210245202010) (lf 15638012041) (lf 15638012041)) (node (lf 111225898279995991730552880) (lf 137452242026566) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3252619)) (node (node (lf 97318524477583) (lf 9371846796239801221150) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287651155116117) (lf 1098966829831716886) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 139105067032763) (lf 1117005965339246627))) (node (node (node (lf 13892837519) (lf 8043537104443686584344) (lf 13892837519) (lf 13892837519)) (node (lf 12416622745) (lf 9298276000423524368428) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 9224002615577585745928) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 1270064576834289691) (lf 9372062965723380514840) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056829) (lf 9372062984415078187066) (lf 1056829) (lf 1056829)) (node (lf 132506789159081) (lf 90170020102166) (lf 132506789159081) (lf 132506789159081)) (lf 3457357)) (node (node (lf 10846928735012546469922) (lf 9372080982320913285148) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15906480269) (lf 1157502079175065608) (lf 15906480269) (lf 15906480269)) (node (lf 136905641074869) (lf 9002956972751445442630) (lf 136905641074869) (lf 136905641074869)) (lf 3391869)) (node (node (lf 3288670225) (lf 9298140884738121613342) (lf 3288670225) (lf 3288670225)) (node (lf 65426780905495) (lf 1157562553523453978) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792886373586534460) (lf 7526956208386795044880)))) (node (node (node (node (lf 22541666230281) (lf 8043681215233716191248) (lf 22541666230281) (lf 22541666230281)) (node (lf 1387172460663054372) (lf 8043600163634562908200) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8120901717) (lf 15839010924) (lf 8120901717) (lf 8120901717)) (lf 1056893)) (node (node (lf 14295474329) (lf 9297942723055982067736) (lf 14295474329) (lf 14295474329)) (node (lf 4094124061) (lf 9298140893534214635566) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 137448081276936) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 8117414157133615939724) (lf 7379454319987958022172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295867593) (lf 9150566957436944203852) (lf 14295867593) (lf 14295867593)) (node (lf 16980484301) (lf 134150754304026) (lf 16980484301) (lf 16980484301)) (lf 3473761)) (node (node (lf 128104447402149) (lf 7379481342685233922078) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465169) (lf 945844441829752844) (lf 5436465169) (lf 5436465169)) (lf 139654621749462) (lf 819741997224189982))) (node (node (node (lf 10335928460) (lf 8043483061248158040088) (lf 10335928460) (lf 10335928460)) (node (lf 65424633159703) (lf 9150512894450206359592) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 1157552661676752978) (lf 51133398278171) (lf 51133398278171)) (lf 3326211)) (node (node (lf 1252047979033067543) (lf 9371765728147973521432) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 729169) (lf 9076536751577721241612) (lf 729169) (lf 729169)) (lf 3424565)) (node (node (lf 7010483411371519295630) (lf 9371765730346996776988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259986953) (lf 9372026966613175435342) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735759) (lf 135250937036836) (lf 140203907735759) (lf 140203907735759)) (lf 3285391)) (node (node (lf 90673421238059478307602444) (lf 7896044219945569435678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 185823237144659) (lf 1157555955648282638) (lf 185823237144659) (lf 185823237144659)) (lf 9445854497302006923448) (lf 963869282075574307))) (node (node (node (lf 112711552966797) (lf 9297870665461944008728) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655833) (lf 8043699245025388494892) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331868826) (lf 1157559260491448428) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 9150512885654113337368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 8855364999165921312826) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 115458251046926) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 181425459019852) (lf 9298276037806919712880) (lf 181425459019852) (lf 181425459019852)) (node (lf 9445818464107209818288) (lf 134154512400466) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408249)) (node (node (lf 855780697969049742) (lf 9371864810638310735902) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1745107) (lf 738678859909857306) (lf 1745107) (lf 1745107)) (lf 1144052860663316666) (lf 1135024762163740707))) (node (node (node (lf 9346855575561) (lf 9371702677753190219800) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 7896026214343152943150) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 84671522357256) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 14698127515) (lf 6420178592157042720796) (lf 14698127515) (lf 14698127515)) (node (lf 1564861) (lf 9298077857433082495048) (lf 1564861) (lf 1564861)) (node (lf 131957033337000) (lf 130851950936086) (lf 131957033337000) (lf 131957033337000)) (lf 3227987)) (node (node (lf 100617059377319) (lf 6715371534432717832222) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302181903) (lf 1157540562082611208) (lf 5302181903) (lf 5302181903)) (lf 136355885252788) (lf 3506557)) (node (node (lf 11879702697) (lf 9298275992726942973982) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 17248321572) (lf 119311441748167) (lf 119311441748167)) (lf 9445872510601273245884) (lf 7600761199080276983824)))) (node (node (node (node (lf 92919001391241) (lf 8855364976076177129488) (lf 92919001391241) (lf 92919001391241)) (node (lf 1548469) (lf 8043618178033072422952) (lf 1548469) (lf 1548469)) (node (lf 8120901657) (lf 17248977012) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 14228357272) (lf 7600869289869380583448) (lf 14228357272) (lf 14228357272)) (node (lf 8389107765) (lf 9298276001523035996206) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 8781289767206029213708) (lf 17114587351) (lf 17114587351)) (lf 3457321)) (node (node (lf 52228882915351) (lf 7527046286976412385308) (lf 52228882915351) (lf 52228882915351)) (node (lf 1736908) (lf 9298239989218691383372) (lf 1736908) (lf 1736908)) (node (lf 139104396091565) (lf 8560181047596826542106) (lf 139104396091565) (lf 139104396091565)) (lf 3162467)) (node (node (lf 128104447402121) (lf 6862999530218191224862) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416017) (lf 1157559254048997388) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 1134993975837745182))) (node (node (node (lf 42334217707533) (lf 6420178589958019465240) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577405111) (lf 9371927866530652176424) (lf 16577405111) (lf 16577405111)) (node (lf 8255135827) (lf 1157560358258262098) (lf 8255135827) (lf 8255135827)) (lf 3482023)) (node (node (lf 118209782161559) (lf 8043618169236979400728) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 9150548930943806783542) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 115458116829196) (lf 1827037) (lf 1827037)) (lf 3506491)) (node (node (lf 8191210140627843072142) (lf 7822257242551085383708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270279) (lf 9371927890719907987540) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 115459861659686) (lf 17114718383) (lf 17114718383)) (lf 3457393)) (node (node (lf 1062952877965025420) (lf 9297996769550045495326) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 119861130461395) (lf 1157562552718147598) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979451) (lf 1144014369366392867))) (node (node (node (lf 43432789811215) (lf 6641584554839210524696) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 8855364991469339918380) (lf 3825541145) (lf 3825541145)) (node (lf 8389369947) (lf 1108016361022341230) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 8043744270026546003992) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 8043744288718243676218) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 137448483930126) (lf 66528037642313) (lf 66528037642313)) (lf 3490121)) (node (node (lf 99517413531813) (lf 9371900838335818137628) (lf 99517413531813) (lf 99517413531813)) (node (lf 22146662478) (lf 88520082333708) (lf 22146662478) (lf 22146662478)) (node (lf 68727597867093) (lf 134155988795496) (lf 68727597867093) (lf 68727597867093)) (lf 3506553)) (node (node (lf 8781505959783715618958) (lf 9371873817837565493278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2007253) (lf 17248239642) (lf 2007253) (lf 2007253)) (lf 68727732019293) (lf 1117024657037197347))) (node (node (node (lf 44531361898505) (lf 7600833261072361553944) (lf 44531361898505) (lf 44531361898505)) (node (lf 1414164371881811994) (lf 9371783754641110941742) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16980353181) (lf 9224065665972369047560) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 7379409283991684235292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 9371873840927309676616) (lf 2105535) (lf 2105535)) (node (lf 2056429) (lf 90170288537626) (lf 2056429) (lf 2056429)) (lf 3391829)) (node (node (lf 12215238823) (lf 7822176178857304195102) (lf 12215238823) (lf 12215238823)) (node (lf 61029271330831) (lf 1157555955245629448) (lf 61029271330831) (lf 61029271330831)) (lf 69827109511255) (lf 3408255)) (node (node (lf 16174686381) (lf 7379481348182792060968) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1157540564095877158) (lf 122609976533143) (lf 122609976533143)) (lf 69826975227967) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 872488965) (lf 8855193839290336739344) (lf 872488965) (lf 872488965)) (node (lf 1491124) (lf 7600869298665473605672) (lf 1491124) (lf 1491124)) (node (lf 9076770979996205891734) (lf 1157560355305472038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 115457138711701987074490430)) (node (node (lf 82209907429036952849055752) (lf 7379481339386699038744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325083) (lf 9371864819434403758126) (lf 12819325083) (lf 12819325083)) (node (lf 6376087583) (lf 91268592222216) (lf 6376087583) (lf 6376087583)) (lf 3178789)) (node (node (lf 10478164982626875817996) (lf 8043492070646436053020) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1515697) (lf 9372081006510169096264) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 91269800181786) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978771065200838) (lf 1157507577001721868) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1684415537923153974) (lf 1080943082922598416))) (node (node (node (lf 109961364504713) (lf 6198808653873847435288) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685058213) (lf 7822320299542938452008) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 1157552660871446598) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 1237015) (lf 7600878297068635340824) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 7527172400960118521908) (lf 12685107373) (lf 12685107373)) (node (lf 778333) (lf 84671790792716) (lf 778333) (lf 778333)) (lf 3440941)) (node (node (lf 52228882882575) (lf 6715398554930970476572) (lf 52228882882575) (lf 52228882882575)) (node (lf 179226167279687) (lf 8855392031758801862734) (lf 179226167279687) (lf 179226167279687)) (node (lf 69826572574799) (lf 91270471270436) (lf 69826572574799) (lf 69826572574799)) (lf 3342691)) (node (node (lf 8560118005452542083208) (lf 8855256897381701435422) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448465) (lf 1157516373229092878) (lf 14027448465) (lf 14027448465)) (lf 66528305946681) (lf 1080958476085461027))) (node (node (node (lf 13758505101) (lf 7526983234382605828120) (lf 13758505101) (lf 13758505101)) (node (lf 16577388711) (lf 9372080988917983051816) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139091) (lf 1157555961688080488) (lf 138003542139091) (lf 138003542139091)) (lf 3211535)) (node (node (lf 963870386419859607) (lf 9371846792941266337816) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341871) (lf 9372080996614564446262) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 137448349712396) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 270353) (lf 9297996768450533867548) (lf 270353) (lf 270353)) (node (lf 128107668906183) (lf 9372081014206750490710) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 130855172161606) (lf 62129856946281) (lf 62129856946281)) (lf 3277173)) (node (node (lf 11142328850567662002214) (lf 8043681222930297585694) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1531274456747122770) (lf 1062938032812687382) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 1702429936633724986) (lf 1080976068271767587))) (node (node (node (lf 13892722831) (lf 7600815246673852039192) (lf 13892722831) (lf 13892722831)) (node (lf 12416639129) (lf 9371927868729675431980) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 1126035157578367094) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 50031738740763) (lf 9150666008041444212760) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056831) (lf 9298239979323086733370) (lf 1056831) (lf 1056831)) (node (lf 1621361843598065704) (lf 8781343815899115896854) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293515)) (node (node (lf 12081004709) (lf 9371927859933582409756) (lf 12081004709) (lf 12081004709)) (node (lf 7315496973) (lf 141303619682337) (lf 7315496973) (lf 7315496973)) (node (lf 1675407239156768820) (lf 137454926381166) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3244411)) (node (node (lf 3288703017) (lf 9371909846634584522782) (lf 3288703017) (lf 3288703017)) (node (lf 47834326425623) (lf 1157555956453589018) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658419772) (lf 1144052852273938467)))) (node (node (node (node (lf 13745036271621) (lf 7600842263873569800208) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299813) (lf 7379517376979811090472) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401685) (lf 17248698450) (lf 5973401685) (lf 5973401685)) (lf 9445881518900173848766)) (node (node (lf 7674638256168252850312) (lf 8043564126041450856472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 129751499767816) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 10537361549) (lf 9371657643955939688476) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 9371873843126332932172) (lf 2105521) (lf 2105521)) (node (lf 1639378441399271468) (lf 127553684439066) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3375457)) (node (node (lf 97318121824421) (lf 9371720695450234617886) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125265038) (lf 10805673996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204444672183) (lf 1116976278524944408))) (node (node (node (lf 1171597) (lf 7379400274593406222360) (lf 1171597) (lf 1171597)) (node (lf 65424767508503) (lf 9371846801737359360040) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564270233) (lf 1157559257941311558) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 47832447049751) (lf 8855256894083166552088) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 7748371178268217606156) (lf 761945) (lf 761945)) (lf 3457327)) (node (node (lf 86441664369572614550765582) (lf 8043591149838238384156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362935495) (lf 9371927887421373104206) (lf 14362935495) (lf 14362935495)) (node (lf 1648379043718479918) (lf 129753378816036) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3178861)) (node (node (lf 59926403915789) (lf 7527109338470707314718) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1157540562485264398) (lf 1728595) (lf 1728595)) (lf 136905775554793) (lf 1080959575597105187))) (node (node (node (lf 95118293082253) (lf 8043492068447412797464) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 8043618180232095678508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1126027460996972648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408145)) (node (node (lf 48929945346057) (lf 7896134288639582126104) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 9298077849736501100602) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 90169483231246) (lf 2105561) (lf 2105561)) (lf 3211591)) (node (node (lf 1319057) (lf 7600977378459460927516) (lf 1319057) (lf 1319057)) (node (lf 128107132035209) (lf 9298276025712291807322) (lf 128107132035209) (lf 128107132035209)) (node (lf 111225898279994892218925104) (lf 127557442535506) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277175)) (node (node (lf 131403519221927) (lf 8043699237328807100446) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206611) (lf 1157559254720086038) (lf 134705007206611) (lf 134705007206611)) (lf 17114816699) (lf 1135020364117164067))) (node (node (node (lf 13892968591) (lf 8855193843688383250456) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 78074452492296) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 10671595675) (lf 9372080980121890029592) (lf 10671595675) (lf 10671595675)) (node (lf 466993) (lf 9372080998813587701818) (lf 466993) (lf 466993)) (node (lf 136904835670185) (lf 108861718052886) (lf 136904835670185) (lf 136904835670185)) (lf 3490125)) (node (node (lf 1324083581899038754) (lf 6346436652957855711262) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1062970472298815628) (lf 725162012505718792) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104664330421) (lf 9076743949046417866822) (lf 139104664330421) (lf 139104664330421)) (lf 3416479)) (node (node (lf 7583703081) (lf 9371927861033094037534) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151174) (lf 11006148641) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345131196) (lf 9371630615761105649680)))) (node (node (node (node (lf 40133852274697) (lf 7600977371862391160848) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136868) (lf 9371765736944066543656) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385241) (lf 17248911468) (lf 5973385241) (lf 5973385241)) (lf 1056889)) (node (node (lf 14295670937) (lf 9371729699350954491928) (lf 14295670937) (lf 14295670937)) (node (lf 8389107771) (lf 9150666020136072118318) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 9224263824355973709832) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 1302559) (lf 7600815248872875294748) (lf 1302559) (lf 1302559)) (node (lf 14228750536) (lf 9298140910026889052236) (lf 14228750536) (lf 14228750536)) (node (lf 16980484269) (lf 135250265948186) (lf 16980484269) (lf 16980484269)) (lf 3490145)) (node (node (lf 97318121824393) (lf 7600842271570151194654) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965261) (lf 1157540562351046668) (lf 7583965261) (lf 7583965261)) (lf 139654621749430) (lf 927828389891694622))) (node (node (node (lf 1155085) (lf 9371648634557661675544) (lf 1155085) (lf 1155085)) (node (lf 11437260579666835849238) (lf 8043744278822639026216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 67626206978075) (lf 1157554860700041298) (lf 67626206978075) (lf 67626206978075)) (lf 3350935)) (node (node (lf 1252047979033116695) (lf 7379535382582227583000) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341815) (lf 9371873831031705026614) (lf 4228341815) (lf 4228341815)) (node (lf 1056857) (lf 9224110704167666089996) (lf 1056857) (lf 1056857)) (lf 3506485)) (node (node (lf 8191075032088930599054) (lf 7379535384781250838556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 9298276019115222040654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203907735727) (lf 137449960325156) (lf 140203907735727) (lf 140203907735727)) (lf 3375473)) (node (node (lf 130303739076749) (lf 8043618172535514284062) (lf 130303739076749) (lf 130303739076749)) (node (lf 185823505580115) (lf 1157559254183215118) (lf 185823505580115) (lf 185823505580115)) (lf 9445854496202495295672) (lf 1116991671687872547))) (node (node (node (lf 918828892453732493) (lf 9371657641756916432920) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 9150503889449974857772) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 1126029660020228204) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 10330573028833030774792) (lf 9298086838244058185752) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 9298086856935755857978) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 127552879132686) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 29140078370853) (lf 9371864809538799108124) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459019852) (lf 9372063014101892137072) (lf 181425459019852) (lf 181425459019852)) (node (lf 9445818464106941382832) (lf 135254024044626) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3424633)) (node (node (lf 1071961176731410598) (lf 8043708244528061857822) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416787) (lf 1157515274522755098) (lf 16443416787) (lf 16443416787)) (lf 2072701) (lf 1144031961552699427))) (node (node (node (lf 26939175854093) (lf 6420241640352802766872) (lf 26939175854093) (lf 26939175854093)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 7305604282303086018568) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 12550660251) (lf 6641539521041959993372) (lf 12550660251) (lf 12550660251)) (node (lf 1564857) (lf 9371864833728054919240) (lf 1564857) (lf 1564857)) (node (lf 1117024664621220008) (lf 137449020801046) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277139)) (node (node (lf 100067236446375) (lf 6862945487022662680606) (lf 100067236446375) (lf 100067236446375)) (node (lf 6375989263) (lf 1157552656710696968) (lf 6375989263) (lf 6375989263)) (lf 138554908508340) (lf 3539325)) (node (node (lf 11879702673) (lf 9372080983420424912926) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631495) (lf 1157552658589745188) (lf 122609976631495) (lf 122609976631495)) (lf 2089087) (lf 7895909104260166680592)))) (node (node (node (node (lf 110511187435657) (lf 9372026932528314974224) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482917) (lf 9297996775047603634216) (lf 1482917) (lf 1482917)) (node (lf 14564384981) (lf 17248993398) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 116560313417880) (lf 7896017195049270280216) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094009373) (lf 9372062977818008420398) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 6051207673089068548108) (lf 14967038111) (lf 14967038111)) (lf 3506473)) (node (node (lf 34636696870927) (lf 7600833263271384809500) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 9224263834251578359834) (lf 132507057627309) (lf 132507057627309)) (lf 3195235)) (node (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 1157560353560641548) (lf 7583965201) (lf 7583965201)) (lf 66528440393833) (lf 1144001175226703902))) (node (node (node (lf 42334217805837) (lf 6641539518842936737816) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292327) (lf 9298239969427482083368) (lf 12819292327) (lf 12819292327)) (node (lf 6107586587) (lf 1126015366369067090) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 118209782210711) (lf 7600959361861928157208) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9371909859828724056118) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 127552744914956) (lf 1827033) (lf 1827033)) (lf 3350935)) (node (node (lf 1318945) (lf 7896044218846057807900) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 9372026969911710318676) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 130853024677926) (lf 16040714415) (lf 16040714415)) (lf 3482023)) (node (node (lf 8707709976289488437388) (lf 9371783745845017919518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14363033811) (lf 10805755926) (lf 14363033811) (lf 14363033811)) (lf 68727731871803) (lf 963872580610506787))) (node (node (node (lf 43433863553039) (lf 6715371531134182948888) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 9150512896649229615148) (lf 8120639529) (lf 8120639529)) (node (lf 6241869853) (lf 1157560360137310318) (lf 6241869853) (lf 6241869853)) (lf 3293463)) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 8855419042361449857082) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66528037642281) (lf 9224480000436622770190) (lf 66528037642281) (lf 66528037642281)) (lf 3539273)) (node (node (lf 98967590600869) (lf 8043744272225569259548) (lf 98967590600869) (lf 98967590600869)) (node (lf 1679437) (lf 88520216551438) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 137454523727976) (lf 68727597867061) (lf 68727597867061)) (lf 3539321)) (node (node (lf 1071961176664227982) (lf 8043735266125826129950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 891801247240732698) (lf 1761367) (lf 1761367)) (lf 68727732019261) (lf 1135039055815114787))) (node (node (node (lf 44531361882121) (lf 9371720692151699734552) (lf 44531361882121) (lf 44531361882121)) (node (lf 1414197357364871227) (lf 7600959373956556062766) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1826911) (lf 90169080578056) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9298140907827865796680) (lf 1548473) (lf 1548473)) (node (lf 2056431) (lf 7305649328194964455450) (lf 2056431) (lf 2056431)) (lf 3424597)) (node (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1098966828892192776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827109511223) (lf 3441023)) (node (node (lf 11879653521) (lf 7600842277067709333544) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 1157552658723962918) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711704186634747998) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 2483101701) (lf 7600833256674315042832) (lf 2483101701) (lf 2483101701)) (node (lf 1523892) (lf 7822230227550390878248) (lf 1523892) (lf 1523892)) (node (lf 9076798002144061472918) (lf 13288874054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578889967)) (node (node (lf 79724190736521) (lf 7600842268271616311320) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845889723) (lf 8043708253324154880046) (lf 16845889723) (lf 16845889723)) (node (lf 8523604055) (lf 108860778528776) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 10478164998020239958042) (lf 8855148809891132719132) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515681) (lf 8855365009061525962828) (lf 1515681) (lf 1515681)) (node (lf 62129722466349) (lf 8781397861293667696666) (lf 62129722466349) (lf 62129722466349)) (lf 3539287)) (node (node (lf 89462576903014139050622984) (lf 7527046288075924013086) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 999913480378695822) (lf 1157509776025010188) (lf 999913480378695822) (lf 999913480378695822)) (lf 1684412239320891446) (lf 1143993478645309456))) (node (node (node (lf 109962438246537) (lf 6346382606463792283672) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443154597) (lf 7896107275837910876200) (lf 16443154597) (lf 16443154597)) (node (lf 16711885013) (lf 1062958374515998790) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 30238650343447) (lf 7822239225953552613400) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 9371864822732938641460) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 6125057699778824273932) (lf 778329) (lf 778329)) (lf 3457325)) (node (node (lf 52231030431767) (lf 6862972507520915324956) (lf 52231030431767) (lf 52231030431767)) (node (lf 179226167328839) (lf 8855401038958056620110) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826572574767) (lf 108862657576996) (lf 69826572574767) (lf 69826572574767)) (lf 3178857)) (node (node (lf 8560118009301034123400) (lf 9150404802561591132190) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432137) (lf 10805690382) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445950812216) (lf 1116987273641295907))) (node (node (node (lf 11611119757) (lf 7600770210677578252312) (lf 11611119757) (lf 11611119757)) (node (lf 16577388695) (lf 9371756731943835041836) (lf 16577388695) (lf 16577388695)) (node (lf 138003676356819) (lf 1157559260223012968) (lf 138003676356819) (lf 138003676356819)) (lf 3244303)) (node (node (lf 117659959279767) (lf 7600977376260437671960) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341855) (lf 8043681238323460374586) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 9224263826554996965388) (lf 2105565) (lf 2105565)) (lf 3506497)) (node (node (lf 1319071) (lf 9371783744745506291740) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 9150666044325327929434) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722499121) (lf 134153707094086) (lf 62129722499121) (lf 62129722499121)) (lf 3162487)) (node (node (lf 11142328850567662002190) (lf 9150485867354883948574) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12544308438262711230546) (lf 1157554856673509398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17114833147) (lf 1135019264605519907))) (node (node (node (lf 113811198713999) (lf 7822176175558769311768) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 1157562559697469558) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 1270046982769180699) (lf 9372026936926361485336) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 499769) (lf 9372026955618059157562) (lf 499769) (lf 499769)) (node (lf 136905372803273) (lf 9002704744784033169430) (lf 136905372803273) (lf 136905372803273)) (lf 3342667)) (node (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802504204) (lf 134151224172660) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104933028053) (lf 137455463252086) (lf 139104933028053) (lf 139104933028053)) (lf 3277179)) (node (node (lf 3288702993) (lf 8855419026968287068190) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003799) (lf 1157559254988521498) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658288700) (lf 5756068777307456864272)))) (node (node (node (node (lf 22541129293829) (lf 9371765723749927010320) (lf 22541129293829) (lf 22541129293829)) (node (lf 1387141674337476644) (lf 7822239234749645635624) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 8120901719) (lf 15570575464) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 7674638256168252833928) (lf 8855220865286147522584) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 9371873826633658515502) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 130851011411976) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 12684861581) (lf 6420223628153316507676) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 9371900864724097204300) (lf 2105505) (lf 2105505)) (node (lf 16175177933) (lf 129752707727386) (lf 16175177933) (lf 16175177933)) (lf 3408225)) (node (node (lf 101716168335525) (lf 6715398556030482104350) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998018190) (lf 17248124940) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 136905775308983) (lf 1143997876691820568))) (node (node (node (lf 1269901) (lf 7526974227183351070744) (lf 1269901) (lf 1269901)) (node (lf 34638307581975) (lf 9371864816135868874792) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 1107994370789785670) (lf 16711884953) (lf 16711884953)) (lf 3293443)) (node (node (lf 1252030385236410391) (lf 9150404799263056248856) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 8560027917512914272268) (lf 761937) (lf 761937)) (lf 3506479)) (node (node (lf 87421577519247) (lf 6863008536317934354460) (lf 87421577519247) (lf 87421577519247)) (node (lf 14362984647) (lf 9150666037728258162766) (lf 14362984647) (lf 14362984647)) (node (lf 1648386740299874350) (lf 130852890460196) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3211631)) (node (node (lf 11068316686594672459788) (lf 7600896314765679738910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033618231379) (lf 1157552657113350158) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812360920) (lf 1116988373152940067))) (node (node (node (lf 112710479126669) (lf 8855148807692109463576) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051418) (lf 1157562558757945448) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3440913)) (node (node (lf 10330428900450345598984) (lf 8043708241229526974488) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17114325179) (lf 9371864826031473524794) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 91268994875406) (lf 1777825) (lf 1777825)) (lf 3227975)) (node (node (lf 303139) (lf 8043699236229295472668) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 9372063002007264231514) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192107241) (lf 129756465823826) (lf 132507192107241) (lf 132507192107241)) (lf 3309943)) (node (node (lf 131404458746023) (lf 8855355976573503766558) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832804051) (lf 1157560354231730198) (lf 14832804051) (lf 14832804051)) (lf 140204578660539) (lf 1144027563506122787))) (node (node (node (lf 927837191354318991) (lf 9150341748868272947224) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 9372080991117006307372) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 9076437670186895654920) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 102815008792731) (lf 6198817663272125448220) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056825) (lf 8855355999663247949896) (lf 1056825) (lf 1056825)) (node (lf 136355549880520) (lf 115458787917846) (lf 136355549880520) (lf 136355549880520)) (lf 3359055)) (node (node (lf 1324087979945549858) (lf 6420223629252828135454) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1695823) (lf 10805641224) (lf 1695823) (lf 1695823)) (node (lf 138555110105300) (lf 9224317901636362715206) (lf 138555110105300) (lf 138555110105300)) (lf 3441021)) (node (node (lf 7583703057) (lf 9150666011339979096094) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 11007172644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124) (lf 5829873768000938803216)))) (node (node (node (node (lf 40134926016521) (lf 7896125277042280857616) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622757) (lf 7822257249148155150376) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 15973228654) (lf 8120901705) (lf 8120901705)) (lf 1056881)) (node (node (lf 14295670941) (lf 6715425574329711493144) (lf 14295670941) (lf 14295670941)) (node (lf 4094074925) (lf 9298239972726016966702) (lf 4094074925) (lf 4094074925)) (node (lf 14967070879) (lf 9224479997138087886856) (lf 14967070879) (lf 14967070879)) (lf 3408169)) (node (node (lf 17044242358287) (lf 8043537106642709839900) (lf 17044242358287) (lf 17044242358287)) (node (lf 1671368) (lf 9371927886321861476428) (lf 1671368) (lf 1671368)) (node (lf 15906480301) (lf 137449289236506) (lf 15906480301) (lf 15906480301)) (lf 3514795)) (node (node (lf 128104984289447) (lf 7895990176750040891422) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448785) (lf 1157552656979132428) (lf 5436448785) (lf 5436448785)) (lf 1144050661371592886) (lf 1080950779503992862))) (node (node (node (lf 24740957921293) (lf 6198817661073102192664) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544570728470) (lf 9150566937645734903848) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 6376087579) (lf 1157555960211685458) (lf 6376087579) (lf 6376087579)) (lf 3416479)) (node (node (lf 100615985504407) (lf 7600896311467144855576) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 9371900852629469298742) (lf 4228341807) (lf 4228341807)) (node (lf 729121) (lf 91268860657676) (lf 729121) (lf 729121)) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 7527109337371195686940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098593320968) (lf 9372062995410194464846) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507191861423) (lf 9224317882944665042980) (lf 132507191861423) (lf 132507191861423)) (lf 3408241)) (node (node (lf 846773498580074636) (lf 8855274911780210950174) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505596499) (lf 1157560353694859278) (lf 185823505596499) (lf 185823505596499)) (lf 2056315) (lf 1144013269854748707))) (node (node (node (lf 1171471) (lf 6346436649659320827928) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 9298077842039919706156) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 1157562559026380908) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 10268893321) (lf 9371873814539030609944) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 9371873833230728282170) (lf 12819226783) (lf 12819226783)) (node (lf 2900002) (lf 129751902421006) (lf 2900002) (lf 2900002)) (lf 3424585)) (node (node (lf 10773096719422698307588) (lf 8043708243428550230044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 22146564172) (lf 9372081028500401651824) (lf 22146564172) (lf 22146564172)) (node (lf 9445818463007429755056) (lf 137453047332946) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3449251)) (node (node (lf 1071953480082833550) (lf 8855364983772758523934) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1777877) (lf 1157516374034399258) (lf 1777877) (lf 1777877)) (lf 68727732084845) (lf 1080983764853276707))) (node (node (node (lf 44531361898509) (lf 7379472332187444281368) (lf 44531361898509) (lf 44531361898509)) (node (lf 67624059232283) (lf 8043618181331607306286) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832803997) (lf 8559982879317617229832) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 14698143899) (lf 6715326497336932417564) (lf 14698143899) (lf 14698143899)) (node (lf 1564849) (lf 8855365006862502707272) (lf 1564849) (lf 1564849)) (node (lf 1117024664621220008) (lf 8781541974282720559126) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293523)) (node (node (lf 11678318759) (lf 7379454321087469649950) (lf 11678318759) (lf 11678318759)) (node (lf 7449731087) (lf 1157554855733985288) (lf 7449731087) (lf 7449731087)) (lf 1135043461982617780) (lf 3359103)) (node (node (lf 16174686383) (lf 8855211866882985787432) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164807) (lf 11141390374) (lf 135804116164807) (lf 135804116164807)) (lf 69827243729007) (lf 8043483056850111528976)))) (node (node (node (node (lf 110512261177481) (lf 9298275985030361579536) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154597) (lf 9371783751342576058408) (lf 16443154597) (lf 16443154597)) (node (lf 14564384969) (lf 16778535034) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 14228553880) (lf 6863008534118911098904) (lf 14228553880) (lf 14228553880)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 17114587343) (lf 82472767504396) (lf 17114587343) (lf 17114587343)) (lf 3522857)) (node (node (lf 52228882915343) (lf 8043555121041219354652) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 9298276018015710412876) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104127393965) (lf 9224416956638909235226) (lf 139104127393965) (lf 139104127393965)) (lf 3228003)) (node (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 1125988426924900364) (lf 14027448525) (lf 14027448525)) (lf 66528440295481) (lf 1080956277062172707))) (node (node (node (lf 9887797112474236461060) (lf 6715326495137909162008) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819292311) (lf 9372026945722454507560) (lf 12819292311) (lf 12819292311)) (node (lf 67626072694811) (lf 1157562557281550418) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 100066162573463) (lf 8043681219631762702360) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309023) (lf 9150666024534118629430) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 130851279847436) (lf 1827025) (lf 1827025)) (lf 3375425)) (node (node (lf 270367) (lf 8043618171436002656284) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 9372081013107238862932) (lf 13490512009) (lf 13490512009)) (node (lf 140203773255855) (lf 115462009143366) (lf 140203773255855) (lf 140203773255855)) (lf 3506545)) (node (node (lf 1433647) (lf 7527172388865490616350) (lf 1433647) (lf 1433647)) (node (lf 14631469267) (lf 17248206870) (lf 14631469267) (lf 14631469267)) (lf 69827243499579) (lf 1080966172666970147))) (node (node (node (lf 1216014783430770703) (lf 6862945483724127797272) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 8855419034664868462636) (lf 8120639513) (lf 8120639513)) (node (lf 6241820749) (lf 1126030759531855982) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 32437673631771) (lf 9150548914451132366872) (lf 32437673631771) (lf 32437673631771)) (node (lf 516157) (lf 9150566947541339553850) (lf 516157) (lf 516157)) (node (lf 62129453998121) (lf 84672461881366) (lf 62129453998121) (lf 62129453998121)) (lf 3195211)) (node (node (lf 98967590600869) (lf 8855419025868775440412) (lf 98967590600869) (lf 98967590600869)) (node (lf 7315529805) (lf 88521021857818) (lf 7315529805) (lf 7315529805)) (node (lf 66528305913909) (lf 134156257230956) (lf 66528305913909) (lf 66528305913909)) (lf 3187075)) (node (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 945844442769276954) (lf 48934106587159) (lf 48934106587159)) (lf 68727329366109) (lf 1144046255204073507))) (node (node (node (lf 44533509398537) (lf 6641611576436974796824) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751533025091610) (lf 9371846805035894243374) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087639) (lf 8560027915313891016712) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 9371927884122838220872) (lf 1548465) (lf 1548465)) (node (lf 16779165932) (lf 7748371185964799000602) (lf 16779165932) (lf 16779165932)) (lf 3473749)) (node (node (lf 22542605918217) (lf 9150341752166807830558) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967751) (lf 1157559253780561928) (lf 131405666967751) (lf 131405666967751)) (lf 66528440148023) (lf 3473791)) (node (node (lf 16174686377) (lf 9150368779262130241576) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 1071947981584711718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457138711704186634747966) (lf 7526983229984559317008))))))
set_option maxRecDepth 524288 in
private def p26558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1334214842d014225dc4c9c2ab03f20c423b0c2f900ae04d416b84bd092e12842e0888d00ba233a396c14702651bce17c8057026a0b3416b84bd0942170445b805d11051a364ba826f108118b633d82f10c7a1b1a258c8710c0a28aa111cbf717f20c420c7c223031e058a255c099095602821f6c9930c0a20ea13ec27d02d603f408b800d00ae1a34258805d07d912c606e80a5001a003c0388007096208a405786570c4a19b436f80eb04ea081c3b08261055634945f78bf3047a04cc37983108963037400780710412081413a84b101d619c431686e30e5a1d8602a835d06b11cb615180070de634d45f78bf3050e086418846f383e207e44b7468d84fa045c0068621045202bc32b86250cda03ac13a868b843a081a255c4290b8109f621e843104fa001c255427d81fa05ac218843d014a18846c6800b00960c6c18b842504fa08e42e0865b843a0262302c14b085a036a2e0c14b01b512c60a382cd026509f66eb8d3a845f1b84379416b82d6003c0068117045e03f40528005000e002c13e43ed86b6375436f82750c4a082432b8229015d0f861508de084fb2e346618ca9043a08140508099047610a406d422b80be1a3c0e0c74b0c8d05ae007800d022e08bc03c814502d6070c0e0805d07da09f40028dd506b60a4c36f86e30c4a18b432b8767016202bc11584b11bc219042e087770c22121c302427d801a051413e835a87bf0f841ef84b884fb001436f86e30c4a18b432b867104f90fb6218843d08820fb2310c21d040912ae6eb8d2887db0fb46eb8d5687db13f46eb8d5084fb03ac057829304fa12c43bc86b8845f00041198dd282d7003c08b80010d1a08bc218800f001a045c07e8071000e00041b7816b06e610f40b686910c5a196c05883dd07da01541978d27036a350a1f6c36b1bae353a0b5c00f000205ac39686210d1505ae1f682a1045e001c002814500f2003c006811702d637641a8850c87db08bc22e8005028a01e4007800d022e05ac258810b0c8219d438186370d823734007811700021a3425a84ab001e003408b816b046600041f68dc101610fb61b9843d07d91a2e345816c845f003c08b8001045e1a3602f86470c521a3c0b6422f801e045c000822f0526373a117c00f022e00046e78005028a01e4007800d02d612c432087770e061ae4115822f1bc208cc000827d185a0dec1bc816d0d1a1a44312862d0de21d8432d85c10162184417886c10c6e19d408584ad08c6370a616c16b045e08cc0008de50b8230b43b04de58c22122c3024dcf9b9e03aa6f1c6110c0912c633986bf09613786309846905e2042c3608ddf8eda19d26eec6170a96376e178873b0e7a1b126ecc29d035e1a8c35386370c761b0433c84b1896237326ebc3d3077d375607586710c5a1b8c1ad4dd3815e196c316869102dd37463b687368ecb1d2c3b24dcf985a19b26e6c22b045e0bc26e5c7790e051bbe3bc86ee9b931d7c3964dc7844e05926e2cda502d91c7638e84d69b870ed41f64dc18cb618b4348816c9b7f1ac435986370c721b0433b82f1096312c4085416b800205ac05786910e66196a6dec61f0c36186459c852716611c7e27e871e8da71c2c36946278c4e000a34ac6850d1518c6001862f8c6218ba31ac6350d2936ee34a83270c6a1b52322c7630c8936e61b98d969b6f054430f861d09de13c4198817d064605b46dac6d30e161a4a6d9c3e31b630c9c1db8daf8d9a1d8c37846e18e961b82344c6350d1105c60a881708def1c2c37b47218e42135a6d6c5611b57135c1da87218e4236a639986f49b4f0cf42774da589ae1a343b1871c82e3070c0b84da3830205ba6d0c3710a8a2c1a6cfc72109ad1a163af868495272a4c3704d9d8c3a186c1ea856e9b370d6400186e10e96189a6ccc3d30635087e30e861b043e15c26cbca7106b51b9638586e49aef29c41ac4c2d8c4a1a340b64a71985a1b8238fc61b0c3229c42e984c70982112c6bb871f0c521b842188c1906b20d6c1ae836f06e230246cac31b07720cba55fcd910dbd0fde30e861907ee164a538c4fb0ba229c45ed8d81157d363610e8164957f186430e859502ce0bec18681d502a2306c60e8c19182a135c38e871f0c4a18a434686e1157e36545c7836506b20d5c6c683711812361c5df823302dd2afe30f861d02fa13c460885450b3a2afc0b48a949b2b30640a8816d038600b45d44d818c3a186c6bdc2210ae135de0a884d694e308045388bdb02ce0c2417d80a5049a08a430c861d0b260f746bb83f7181a10f46bd4d7782a2187c30e8d810c621a4c0b7817d09e2058c6bb4a71840205445388bbf1b1e0f046c383dd183230246c584d7064e364e38e8d918ec61b326c7cbdb1b1b10f46064be597ca10f461b4d8b86e23022616c62915231c7c26b4a718c3618742b8816705f60c340ea84d109822a441c28d8b14e22a1c616837118b1362e26084d1070a306430f861918120dc45968527165136262c9824708012a460b3830905f62a441268d7b1b0f0fe41e04d858a0e14245a44d7b82a2135c38f87210c5218b437086f506b635ec6c1c36f07ba0cba538c61d0c3629c2549c74b0e3d2a461238bbe94e32a44549855d14e1360660486d3064e35fe1b88c189afb1d8c3464d7b876e30326bcc15117f135de608818117e535d60a881709ae70c3418481730341) (q (ReplayFast.packedGroup 6 0x214c16782cb0cda21541f6862500ba195c42380b1090e0ebc42684930b96113a1e4c117001a002c0038005028a01ec03c800f002203740b5827d0266208c08782f305bb05246f840e9812e037418d8053829211e40298112815f002c0038005028a01ec03c800f001a004406e811702d609f40998843014a043c41e8df307da017442382fb05ee0bcc4118149106e02bc41c829701d2213c35089c9022611dc23c88491b822112074c4eb02ca06a2057c10f05e6045c006800b000e00140a2807b00f2003c00880dd02d609f40998823029237d442480af02261154238847908f6213442288531baa184c2b08df70b7a179c3b786390dfa10f41e440af822e0034099800b000e00140a2807b00f2003c00880dd02d609f46fa8849108602940878df307da017442383a105f6208c0a4811100a6211422f8dd51bee09d46fc885505ba184411480af0cae189433680e909060ebc425841f093213521d7c40d075e12e41e28dfb8e1e1bee3b686fa9bf30e8417d82b305aa127c41f84d5130210ac30a88509bef0acc42080e705920b3c336883f10aa189412886110cae0bc405886c7081a121c38ac63d0e2a12e26f9c2cb1be621026eac45f021e0acc099800b000e00140a2807b00f2003c006801101ba045c0b5827d014a0bac147884101ce0b2416782cb0cda20fc42a83ed0c4a017432b80b1081a121c2c084b90e1a19043bb8601088237526fac10f05e6045c006800b000e00140a2807b00f2003c00880dd02d609f40998823029211dc02381129be70acc16882d9107e21546c6c6111301043e08b800d0016001c002814500f601e4007801101ba05ac13e81331046043c1568149106e025c424898510721a9418881ff109e36346e088451be311e402481129b83117c28386ec9b1b0034007883710460ab40038005012e261441c829f10a611ec11085f309f617ba352c61b0c3a187c4298851109e118414f855b082614141e581b30dfa1d5c35249859bb2014c18d410f822e00340058007000a051403d8079001e004406e816b04fa04cc41e8843106e208c4c2828d05fe0abc158810f1072214c69b8845062621240b28561035232c427685769a6f119428486ed83660d9c35487170dd926160a28079001a045c0b5800b000e001403d800f0022037413e8133107a26144118149108620dc052831103f207fc0f98839109e0fb414b861700ba211c35089c90226115423b847908f6212442288530ac214240d985eb0d4e1cf43b849c9829204444e446a18c2e0a5c002800708fa124c24f8499109a215442582c50a4e34dc05786570c4a19b407385bf035e180c61686a09a6f09442c08cc385e2378c653c6bf185b1de43bb49c9874213544e1c425013d2616003860f0c32186c30e885510a6214414d855d04b2085435886370d820bc415d82c101ce02bc418c66d10531d8c32b46f38c1e186430d861d10aa214c42882c505b70a6c12c81358aba30b2099c00b000e00140a2807b00f2003c006801101ba045c0b5827d014a015c0a38133026a0b4c16b82db0de60acc24e84a11062261430889811052271c4e1885900ba21924e3c88500ba22f24e1c2f7001a001c005821d035213b42cb8d33138315f42c088de937f10f469b499d80920c6a4c0c28f04a20bc44c0820e930b225402e88d69063220402e88a4905321fc02e889a885b20a402e883084fb029402b814b0b82102c25e84c5099a10a4216842f084604d44bb89c31382271c47d8615012226742af825904fa1a3422f8461137e2724158831102260acc0298985052e30b610a82f113031ac43b686c08d1b18541e586fb0c6e1c3c3a984b907d2169a13ec1f9130a0a5c10a86b30c721a940d7416b822e0374052800d001e01e40a28057000a001c0b585b704fa093c17a82fd0e5a260441b826904c620f441f8cc305161a324c0c2fd05ea09bc6c6828b12e91d8621585b28cdf1d2c337427d801600340528761022e0044002814500f6003c0b58de9108620dc13e85b701fa026c17d82f705e60f641ed8c2d0bde0a84429427d801600343b080fd0132086c2db80fd013603741e983d90516114442080e3109905ae08b80dd014a0044006800f00f2051402b8005000e09f40b582f50e5a03f46e08309060a0bf407e826b04de09cc4bb897f12e20a640508ca702ba25b41ec831307b625e465884670aba042c4c086790be618ec28086a70365329e0b181b6985b0f6418983db108a119c08586790c761bac1b385010be6214c281884f075213ac2ab416b8016001c002814500f6003c006801102d609f40528761185a03f46f48ca7013137be14e83d906262114233810b0cf218ec35381b30a0214242f98852994f087465a8deb194d37b607e80989bd70a1c11e82089bd302942e08429085a0c62616c1171859379e27685b4985b03f461688370132379c1128ca89bcf2e3c65b8b8d062206346544dd983f20aac0ad8dd397162e241884dcf83f20aac0ad81b6985b03f405285c1185a102c214842d085e108c4c289c31382271c14e84630c2a042c33a86770c6e18e438786fd07be0f12661c299198537360a585c1099a0c426e1c10b042a19dc3ab86b28ec3037402b81470266037437980e30ec1370641b8dbf84d202626c6c293049e09ac137826512e225cc661c2b51b7e083a616c14b0b82) (ReplayFast.packedGroup 6 0x16c42c810510c908b61658310820b02943028825106e08b4142809b0626218c23381050cf218ec37583670a02026c04c882507b20f6c17e83010606231217ec2fd10ae058414e8d37171617cc43842fd83e206ea142cca3043a058a116c0a50c0a0a14017822c850b0e84168885d015a21a413fc49906520e1a116c0a50c0a209404c822d10be0a4c08186750c6e1b0438780a50c0a209404c822d10be0a4c04d8625009609fc1ed88630c1e18745f3846705e221bc2d284b884ff0e840f882ab009625b418883d310c60e1c5ef8b5f08ce0ca41ef8868845b0a8c04d821d17a62f54188831303e20152112c0ef00a600440068079028a015c002800705fa128c112884300b2048c092805b110a22f44168099005e08b417982fb05b20b2c168827e845b08b46ec8876844b089417d82f909460bf40778011001a002c04d8425050a0b2c07d846b10f60e84450c49309a921ee17e84a3013603bc112800b000a003400888a1005e0a1416580fb08d6373c21282fb05f20bdc1798079028a001c4bc81a906920cf41e983db11d613546558cad00b6124443d4979843a2282475c8231bde20e2142c42505f60be405288bf07420a1407d849308d6135245fc8eb117d231615180fb0ddb124c462862c844b228425182fd01de00440068057000a001c005809b005e25e44c080fb08d625ec04d846b03e6109402b822517162e240d48dd306921bb44c9c49109a908960f981d908d608944b683d309fa11224c0c1f3000a0a8c5c68b8f062125e604d802f014a015c47588bf12f203ec235897b892608745c58b890c5925e604d802f084a015c07c897906160c3410e83d307b20f6c656862d1bce127c24c82010512165c4408cb5196610ec4e088e292f30a8c1d0896d070e0cf410e81a892db13042618310922b124c1d082fb05f211b426a838b070e0d140e781a68aaf187c2ab48eb80ba016c1f648c588d611b418d43c985b20b2c16883c8917f211c02c8886916b1b0417844a385fa03bc0298011001a01e40a28005000e128c15982f305f622d44218059110a0b6416582d104fe0f2245ac2fd1142128c02980050016329404d88b505960b4410448b580e20bdc189805502b6067c11e813291430bf404c47098a8a14b2339c0ad1149128e17e80ef00a600440068079028a015c00280070e12210c41680590246049402d8885117a0264116887702b62f54251422d83e60a7408186730cea190431b87770d82074c0ec81730a4614fc45088c50c22378c11682f08e130bf40298005000e1c2404c462d874218b426a470980e2026c384821d1945220641f805911011c2645a870917a922d6251862490f70f94466470982b6189618980548947056c5e9899285fb002c6f441af865a0e1a077c053014a0034007807b00ae001407781af05ea1cb407682fc892f1804221cca705e10bf60528057028e0bd409d84a3093a125c25d847d06120bf40a28dbf104a21cc43588690c221174057810510ce19cc33a86410c6e1c2438784b907be103c221886f0b6e16e43128870835f06bc16982cd04111ae60ad81a88d4f025c18d427f905a231445a88a10c220a4c08186730cea190431b86b90d820bc412a88c104fe16dc2df85bb117e230c2b4846f0bdd0f261e488c48c5b0cec1c341af814a015c39680ed014a015c0a3813b0946127424b84c1097611f40778053001a003c03d8145000a18b40d7882510e621ac434861108ba02bc08288670ce619d432086370e121c3c25c83df081e110c43785b70b7e16e42b5885f10e20a8c2f741af80ae02940a3813b098218b425080ef002200340d786a7138d06be0058007000a01e400680a500a603bc31680570e5a051c09d84c1094212744c98145035e00bc18886ed813608940d4833d07a632ac65683e506e62332353c1f304360c42216c4ed0b3216ca0d7c1f3085a1bb414e81030cf218ec35381ae8ddb21d402e887a8d43184430a88ea8caf18fc38c462d81de0262312c5670bdd0f26308820f9142226407388b481df051c052800f00f201ec0a28057000e002c6f4824f05ea0c14135826f04ca09cc396813b092e127425084a30792083c07780930c4a18b40738a13142202bc507462d9432286c0578a168c4b282c50380af1411083e007805300ae0014003820f0b9705e40e943c98c22185452143af8c721d52175c10504fb12e433a876d0e1d083e0a2827d05d60a6408186770c721acc10742eb922a0174487427d93f2017450240af88ae02ba118c62d020505ae3b686a2826705ec0cf411188aa11c423b884d109202be23f83ae80a7051403d8079001e003408b816b015e015c05280dd05ea1cb40298837021f09a4131820481cf0ad44c0405385fa093c06e800704d609bc132827311de25cc4b8897f012625ec2af841301d20a5c147896d01ce014c33689790c4a117c32b868d016103a630a82150d6218dc360875305e208c42d340af815e043c17d82f705e6045c006800b000e00140a2807b00f2003c00880dd02d609f409988230292210c41b8097109203a441c83c9108a0bac14f811110a611ec08942eb88be370442783a909d6155c28086ec82230f240058007000a0034008814500f601e400780dd022e05ac13e81331046043c17980af01d2044404b8849108a117c41c80a505d60a4414f884101ce))) (q (ReplayFast.packedGroup 6 0x15c09a82310c1e186c30e809704fe128c46988d5119608b6209822c84ff125c30e86190b2e09fc45488e113821bca13fc61d0c32131c05688b3115e15ec376862484a3229c05688d8846307cc156814906220b6416582d104621a8412884a311ae22dc45288d30afa095404b88cb082619cc4678471092213541d383a9118e234422f84b90e1a1c3c38886410c6e18e43bb86e90eaa378c1ef836684a30ab40a481f306220b6416582d104621a8413983a10222025c12788a911be238445c88d911b6104c4e08672849f02b445380af115508c62768de70ad610b42d985590ad2128c2bc88d511ae22dc4658613046104d60928059014a051402b88bf049e222c04b8889081a04d4307861b0c3a224c448822d8ab6118425c8dfb079504d61d08111111a02bc3098615112622442b48de681d3051402b825104fe125c41f82b3108e128c42580e910a215fc116813510950ace24b883f03e60acc30786190c36187430f885510a62144427848b058209542be85251bc61ddc32086bf0e6a0bc42a5829f09b21ae441c42b3892e20fc0f982ad02920c4415982d905962154420848b0c8e1964428857d012e212420985cb0ce6213423889928ce7184422b85bf08f312e423c86008cb318442768de70ad616cc2ac8569109215e44298231852a16ec23082308c8f0ab40a481f306220b6442a86111096025c42480af109a11c40798625855a05244ce81128b97122c30883a707522114427845f0a4a12e46f18479985a1c32128c14500ae22fc128827f897a131420f842b084a212c42888490c2a02bc426810581e60412128c3a1049e212c12888510c2a025c42480af109a044417d86a5130a20e2128c3a10c3a379c2b581110ad2212442688530c2602ba116c6190b2e1bca09ac8510c2a0e84088884d015e025c424411182921962074c3a1029218746f3842d0ad6127c073c31b08f21352058c00b000e001403d8079001a00440778071044a014c0a280570162048c092805b022204d420584cd083e10ac21285cb04e6125c0f9814904fe22a446f88d904a218542af80e701d222e4146822c84ff07cc0a480ad115e229c30a82590c8e157c05783110d1a22ac22f8915114509ce46684970ce504d60f98625026a0e8413984a3092e052413f88a911be185407388b9054e0b2c18886190b2e23842be86f284ff02b4457864704fe186445985970af61bce5f486ed821a2e7213fc14906220b6416588b3113e15ec13f88ab0cb311c4450464784b2185414682b105e222c4360855d0c5318dc1f6c6b1042904d60f98149092e2294128862907da234c30a80e7116e0a9c188861b026a2352314c2d90596235c6c688b68c4b226c25185cb913a02b444b849785a2125a251c3a109320ca429e838c84e707cc30e84ed07da09cc2d982d905a21662088c0590292029402b88bf10fe044425e84c5099a18b2088c3a100b20494091814500ae0444448861504b2093c44580ad1102172c251861b112604d614d81348947052425184d48b9711c423b888d015e2222251c40f04b21854249849f111a22542bd827f11060af40fc81ff10ea223c14b845585e21afc36086c30c8218dc31c87770d461d546f181b307bf15142d4427f84b218541ef424f874209fa088c059024a048c0a4814500ae18742768de704e616cc2ac888b0af202b43768881111a163444a8611015e22242b3824f112502c6005800700f601e4006801101de01c41128053028a015c41e8111037e07cc6f98497107e02c41f68850816301c40a480ef001a01e40a280070c2a096407384551082017c1538647062218a430d865910a602c414d855d081e03a224bc1f308fb05cc0e9445584b218540a480e710820a9c18886190c36187c42a8853109e0b042be829b0a4a110c6f243ed82921874276831103520a161578164822302940a288bf02220fb2127c29b08b616e4118c6010bce1ddc3bc87688223270c0a4883d0de608c44288615074209cc425824f050a044426a428584b2185423e8493093e213442a857b058a0a1415e884107bf0a3c2df8496857b052415382c906210a1616282590c2a07e40ff8839109e0a5c2938cc284e70e840a4849909aa11dc23c831a849f20f40a486f30462214430a883f01ce210412c83a11096103c12788490abe1a34057845511422132127c851107e212c2bf83a1029211dc26a849f0b2e0a9c07884770292044c680804702c908c62158de707b6027a112c0a50c0a024c18c4105877a112a038c0ef00a60044006800f00f205140028071049e0414118886112ee244c13582730246280c1128a288463093c134826f04e22264421882d050a2302082c071060a0bd412780ef00a600340078079028a015c0028105057a20dc41280590246016c42c886505fa08c414c885b04c2172a17ec3a106120c1430886150c2e21cc437886d0a7e0bae2738554857b093c02b826b04ca09cc15e830505ea172a15ec145057a016409189f9121e08944ff42bd91de25c44bf897312de0a6430a82bd04610a16091822585321854118410580e209bc6df407181de014c0528011001a003c03d8145000a002c112807110c225dc48985c1024a102c214842f144a28a4231861505d501c611280ef00a60294006800f00f201ec0a2807100ae0014003800b0c0a20dc02c8123024a) (q (ReplayFast.packedGroup 6 0x1d4c0de863702a60fb223bc4250c321874561861b08ee2b12245c455084a186430f8ac10c3a2b0c112861b158a29242828c5308ef157423b442d806a186430f8ac10c3a2b0c1758ab109b6105c30d8ac50c1e0abc2168503101e01445594477812a2a8222ac3db084b0bac18c440b8c3e187427742eb89a20bac00584cd08aa0d3c26c86190c3e2b042058ab3072a186c562850308ca183c187830d084a00d41b386e90c6e1cdc2a681ef101e117e016808c88ab1154212c61908162acc175800b09a20c3c186808f084a203a22ac6190c3e2b0430d8ac508162acc28182eb00160894268830f061a00bc016801117c602345d889a9101e045c02d8bc7156a0ca4063440b8816089422a8c530626187430d856e88ab186430e8ac30c362b142ad8313156d10b630d8619158a0a84234861f15820e740f781450c3a2b0c307830f0b561d4c3aa86370c7219d432787110212020425c80dd023e015c00889a88817186c30c8ac50c3e2b042828a4907bf08941868303009606ea175c2250c321874561861f1582186c562830d06120bac26c84dd142a0f7c5bb81a90a0a140c5248ab302b60c4c55085770aba2dfa1efc6190c3e2b0430e8ac305d6137450a861b158a0f7c010801f1166203c0a1839d08162acc2328503084a00d4042864d0c6e1ba41b344258c32187c560861b158a140c112830d06062e6401d81bb1491102e30c861f1582187456182eb09ba285400f880f004222cc20583df044a1344263836d0c32187c560839d0c3a2b0c20d8143006a0f2604282fd8c9e18e433280d4824f029430d8619158a183c260830f05f611a415084b902120bc409380dd026e26a2175c2fd084a0f2417544258c32187c560861b158a140c55985051492089430e8ac3061a0c0c12e8259142a2a840ad804b03790bae30c861d15862adc209861b158a156c30f8ac105fa140c559850514920894307830d060616ac3aa86390c9e10945ba827f16fe203c0f7857705d606f40ad84f0884b186430e8ac3156e104c30d8ac50ab6183c2d587590c761a6c3aa86390c9e187c56082fd0a062acc2828a49044a0c3418183df05d606f41a58153188e062c2bb815b14290bae01a8051101e051417542fd844a0bf2205c25d04be285401088b287bf07b40f78a15003e203a1e4c2250c32187c560861b158a0c4c559850305fb2ddc1a58c4085d70e7404242db83de0e742a642b3853617aa157c2a108d216ac2f582978ea60a363b6876a84ff1344187830d00a2023a13ec61d0c3e13c2128c63f0cd5084631b86b10421089628086190c3a2b0c30d8ac50c1e08940a98251154205942ae829b04b2145c10a8ab30d66119431c876f0bd50946112821f0c321874561861f1582186c5628c1b0ab62adc12883130a42056c50a84f104e7137460842518c321874561861f15822ac4277824f89b63042118c55d1835089630e861b1af6306c27d86190c3a2b0c30d8ac509a20c3c186830906060bec2ad855d156e2a8404a8097041222cc499828b0286097c20d84690542037408386750c6e198c06a800b005e089404781a9101e004c50a422d88d2042a112c6190c3a2b0c30d8ac50c3e0c3418181b70a4213bc189856f156e156c60d420f851208220aec61f0c3a2c4c2818b46826b000c37a87330c55043e1fc832e820b11c4079811281df0b3407a813881d313a42da40e788ba11fc03840b181620a5414889208163246414f894480e309f4085405389820e1a008c2fb098204e2007c011001a003c03d814500ae03bc038814900a60c24058810f106e218402c805b10b2219417e80e901ce12f4262862c81d30e84184814908ee109426a849910d202b442e830505ea08e40e940b184ca02be135820480a701c40778053014a0044006800f00f201ec0a28057000a001c00580b101d220dc43080590246049402d885910ca04d4057860f0c361874258886f012e08b443340af82ba025c43380e7097a131420f8869015e04144354135814a216c09a860f0c36187425882db10dd04d643083a102ba04d407384bd022314f41c540e790ce0e8408880e710d602bc434413590c2109409a415d8c2a057443740e78742052424c80e682bb0e84308861710e621b429f81f705d504d642d886107420524052847709aa127c24c887310d21844056885d05a204d418881f103ee057442b886d052e083c43782590af6103c22a420f841e04341ed83d30b6a32b419e83e51955083e1e983db19fe16d41f2833d19f904d6430828d055e0ac442b84b11a6e0c4c43140e9829202940a280570b8218140488093081612f426584cd085e108c4bb8a03144a28a4513805900b6157c12c80ad13f6288c3468a0d08c20b4451582b106220e2c29f81cd0b260932058c07101de00440068079028a015c003800b044a02c44218059024622140748097063103a60f9814911320f2407483110c1e186c30e88c305b62302074c3c903e60a9c15888c30c2611f410740b18016001c002807b00f2003400880ef00e208940a48053014a051402b80b1055a03a4091812500b604d420584bd098a133420f842b084a08c40f9827306220b6416582d104a2093c45488e111722704339827f11b5093e16c82d10d4207cc127827f922a1a9a118c059028a222c44888890c2a02bc082888c826b016c0928123028a) (ReplayFast.packedGroup 6 0x13e40dc41298c3e186430d8b5708d20e6c307841702821c3c25c848916861b0432682a1099a0c2404280810016005409488e705e2170412a80bb024d1a9606a875b0d471c5c334449f89be127a350c0bb0b811a36150810a8567157415944f78c7a050c33480d48963187c30c84b109b613da258c61f0c3212c45814673861a0c2435c431f89ba0c7a32cc4b90c8f19943ab87108c7f0f0c04d463b8c761942316c7790cfd18ae06a83df021518963b1874880d30c3c0bd80bf00d21892314c30f065e0304035862581da0042302c19102c5172e3158002891700bc00840c381ae030a23bc61f0c36186423b848b16ad13de2708a3e8963137451644a38c3a186c04980910aed127e00b8b74892f187430d861916b215fc5a2448b8a0e29ba23bc61f0c32140c2848a6888bf0d2c18b41e98c3e18740cd84f0821b18fc32a404d861a043430c804d0c362c8c30f8b1d060606f40f4442d82fe2ff218fc01316e909fe08b8bae845b0434116804d04fd08b602686190c362c8c30f8b1d03d329642828c1483670c7c0cecd9309ad043630e86191642187c58e810d145e1374608861d0c3e13c4086c19d006a054c30c861d1642186c591861f163a183c0868af5082e0e6426d81b314b2056c553855d053609642d586290ea506ce0f48505053e06cc2a68dd10d4504360ce803502a6186430d8b230c3e2c74086800b003e20640a281ef073a021432686370d4608b4553815b14b2141414f81b2845b186408680211192007c40c861d1642186c591855d085904360ce86190c3a2c8430d8b23021a15742ad8aa7161e056c04b84d1061e0c3422f8054821b067430c84d1061e0c34086845f1031089e0a08dc2821b013430c861b1646187c58e810d02b62964282822718a5043630f8619163a0e740f78145033a00d40a9861d1642186c591860f154e0a6c12c842d1192085435886b30c6e18e432686c10cee0204178810d045a2552086c0570c3a186c30c830f021a024c008857713a604745f3442d8c3a1864590841b04b2186c591829b0c3e2c741ce81ef028a067401a81530c1e130418782fb042a1ac431b864d0cc61b0404080d105e2015c05281230276274a0cec04d061a0c0c0dd819c844b106c06a419d833a186430f8b1d009a186c5918a590a0a371c629419d8c321874590861f163a067426d8af509ba28bc1f68819009a186c591855d0ab62a9c587815b14b2089423b43ed89a20c3c186801f011d0676026861d0c322c8430d8b230c3e2c741f68aa7085a122c0ad819d14b225542828c53012e156c587448b809a0c3418181bb02c110b630c83ed044e2a9a0cec61907da2a9c216804d0c362c8c30f8b1d09a20c3c186815b033a296404782251031115630f861d032613c21f6c04d0c3a1864590861b164615741f6821f18a50fb630c861b1646013430f8b1d061a0c0c1f6442d8606013418686190c3e2c7430d8b2318820fb628281bb14b10bae38d84d68463135c5498356809b187430c8b210c3e2c7430d8521009a08c46e784f104e628ba118c61b0c3218745908b23154e115411841b585d61482026c61f0c3218745908b1d006a06d400583ed009a10b4553825908aa311c5b284db09ba2bd4517801f0042206446481ef073a106c1e444558c3a186c2b8442d806a186c0da800b07da140430c861d08aa13ec2b7842d08ef025c4aa4455806a186c30f8521036a002c1f6804d0c3218745908b23163a0c3c6238b6509b6137457a8a2f003e008440c88c9005e00b402381ef04be00445f38bb512aa0f8408e89d287db187430c8b210c362c8c2ae855b154e2c3c04b809512aa23240a084690542042c20d825f01aa0f7e33a876d0cc506d630e86191642186c59181b50aba0fb455341b58c36187c29081b50c3a18645908b1d061a0c2402681a9145e137427d83df189d013630d861f0a4200d42808619163a183c26884c1061a0bec26c84f909f610b44aa804d103205140f7839d0a9a1cfc31e86530102015c0ec838b150a0174586442d8c32186c591860f098e130418182fb028211a415085eb0ee618f433d810901ba0a2c2278acf01c62c5a212c63b0e750fb630c861b16461874590855b161e025c4aa82a10a0211a43078141006a042c33d863d0ee617a41efc02f0b6e186430d8b23098e130418182fb0516113c56785bd162d0bae1868303036d09fe18683030371089607e81ab0a0a00dc02a8b98824f187c30e861b0c32183c5628ac115860bac5588399082e136c1f688b30286097c13f8a4903d214142a687390c72199406a8127006a18641f688b305d62ac4268830f061a002c00a808f101d049e30c861f15820bac55883990c3a2b0c26d861b158a09fc52485050c1e07a42a6873b0c761c4c36287390c72199439b86370cea11541128c530aba2a841f688b304be050c2128417012e0344093893284ff186430f8ac10c3a2b0c1758ab109b6089430d8ac5061a0c0c13f855d15420f7c5598503188206e430f861d02b613da13fc6190c3a2b0c1f688b304be115430f8ac105d62ac426d84170732089430d8ac50c1e314c2d585030eb22acc31d86d9066e18641f688b305d62ac4005801504fe203a1f6c4250c32187c560861d15860bac55884db082e089430d8ac50c1e0c34181848b08ee02540498aa112660a6c12c85ab085a)))) (q (q (ReplayFast.packedGroup 6 0x1a5c04a8aab020e19dc33d86390c7a1acc3b9807b0bd6054c28081bd02510f1e02680a50c3e186426384c1061e0bec06e813713e2037c0708ae716960a5e2e8844e836b0134052861b0c32187c5ab82a108d218745aa860f098e130418782fb0ab6104c14b80dd026e27c40708b4b089e112c2db83ad0bce1dbc31c81b4852f186430e861f16aa104c30d8b570ab60a842348141020e19dc31c86fd079508d60a0825f044f03541ef8106842b016c5d841b58dfa0f1a093c2a108d2179c14b85a6812f0c0c18681b70c3e186c376404d8c32187c008830d0606025c02681b714d1013630d86190c3e2d5c2348141009a18dc33a876b0d1a06d400884d1061e0c3401b881d024e022a0dac0970022187c30c830d060608b40da81bd14d211dc01e8b98836b025c30d861f002206d20f2c50109a2131c1868303037604a61b684770459049e30d86190c3e2d5c15084690022183c26884c709820c0c17d803106da14042f484fb089e0a2c35c409782a6013431b86b10c36186430f8b57054218745aa807b043a2aaa03dc55d04b2085203cc46900eb0504085404d8c32187c0a0861d16aa198c02688e70836097c068404d8c32187c0268aab00ea1a5c1108bcc80eb004430c861f09a20c3c1868075103a035c04740758c32187430f8b5500f22d0c207870f0d02186c5ab846902820044307807505c2095409380b701ae27c424484b9025a01ec03b8b6a80eb1d4c30c861f009a2aac30e8b5500f22d0c20780750d82186c5ab82a10282183c17886970b4e15fc09380b713e20ae41008ae680eb187c30c82ed03d6079c51f8a690c32187430f8b550c1e1a5c06b80750b5501e630c861f009a2aac3a986c10c362d5c1508141002218745aa860f09a20c3c18680b9017627c40938255057e0bc434b80d7012a023c59e881d082607ac0f385ab147e29a403ac4d90ce5013636086810cc6186c30c861f16ae0a840a080110c3a2d5430784d1061e0c342ae8259012e239c02684a7081e105c5a18b0303ca02e405d89f1024e0afc178812d00ae022c40e80790c3e1864266830905c607ac03a8a3f025a00844f880b90b8101e630c861f0c3a2d5402684171606103c5a184a70cc6025c47382590d821a0430d8b5705420504008860f170a02e405d89f1024e0afc178812d03d601e451f802116d5013630c861d0c3e2d5412c861b16ae157430787530b56198c04b88e70e1e04a430d86190c3e2d5c30e8b550aba01340f2cd811799013626c86190c3a187c5aa82590c362d5c2ae820b054211a40a080fd0022183c26884c709820c3c186830901ae023c40e8039009a079458184b1073606a425c81530142085435983d30c7219dc3b781070bce037421c844c83cb0c4c050412989b2186430e861f16aa096430d8b570aba0a842348011061a0c245c2822701ae054c5b581a9030a28fa04bc2590282106c06840118c36186430f8b570c3a2d5401a812911ce050c20d825f00221bcc30d86190c3e2d5c30e8b55012e2aac2ae8047009229a4290822d1b020792008c61f0c3204a4473848b13e202a45a180a50c362d5c30e8b55012e2aac2ae8011099a13040f484031bda25a4023804914d214846ce81e5045907a630e8619048a165204bc1e90c32187430f8b550252239c12f841b028600d430d8b57043a025c016823501aa198c33286370c7219d4327868d12d2011c020804914d2207411681e7072e021211ac61f0c321344187830d0612002c0d4808d147e004c40e41e98c3a187c00884ef03d20cf430c861f09a20c341878221005a023440e8097091627c430e8b550252239c20d8143006a186c5ab860f098208d41c38b33091a016c25c8bb50e1e156c31b84a316791ce6333869b8e7a1a6a315c1430c55025e30d86190c3e2d5c234846112d2025c59e471b85e2034c36186f58eae1992033c4d1061e0c34033808c8de725a4234868d07be0342374c6c305e1122e187802d091511362db844d1695004630f861b0c320c3c18682fb005a00bc37481d300222a644f88059103a011402186ed845a148423b8c148dd3186c30c861f16ae131c260830305f600b40178ba50e3e0a2c2278bbb0d732b9c2de8b4a80a7187c30c84d100a615021e4c14307911ade33287570c9d1a9e59e80971555128e04b86750d1a25a211ac6190c3e1344186830f011a20742608393070e2cca094c1290c3e1864016802f094625a434b8d8104691a5e30d86190c3e2d5c30e8b550ab6157459e8095155519063bc86b6846b186c30c861f16ae0a84234830f002227c4052861d16aa183c26384c117ce2ed4070811d1696113c2db871f0bce300c3b482430c82049c35b8255046904a6186830906060bec0948dcc8947186c30c861f16ae18742518b5482530c3c30d86190c3e2d5c30e8b5509820bec016813b13e204a44b484a38126128c0248047167a08b42908a690ab607962848c52825304fc016800b006a186c30c861f16ae18745aa860f061a0bec23482a10d1a19d431b86970d821a9c5348129147e09740f282f105860afc15c8a99024e2b9c0e981670402061c0aa8aaa8253186430e861f16aa008400d8b03103a079c09446a78c36186430f8b5708d204fc01a868d0cea18dc326802d00160c3418182fb0086012c40e822d072e02140f181eb153228fc0ec81d30322) (q (ReplayFast.packedGroup 6 0x84476825f0449095612e818a8207006c04b8347061a0bec081819103b205da081cc45175e186c30c830d05f6040c5fe40978016006c18e861b0c3218745ac80110c1e0c3417d8b050732136c20b83350db61c5c39f840b175e025c410802703de06442a58bfd042b148c081c1c30cc5025e18784d1061a025c04540538036014c1964097808a0c5a029c01b0816004430d86190c3a2d6458284db07f209fc5e1401b8c32186c268830d061e006c04688210c3e187410a844d012e014c2774097861a0bec30c861b09a20c3c00d808d104213041c681d90c79014e30f86190c361344186830f003602344108215089a187414b84f109b2040c008839d03de05145ac860f099a130429180530a9605cc39d8ac50e7a095404b87590cce1bfc1898b3f082616a42d58579092e157c20383ff155a02941d680d1078a23b4231809112d50a5e30c861b09a20c34187801b011a2084226861f0c3a0c240cf84f0842b186430d84d1061a0c3c00d808d1042133417d8215069e115433581d300a5085608186190c361344186830f00360234410861d16b2004458284db08162ebc5ba8073172d040e30d86190206122c4fa41038c36186410a896b006a0044268830d061e006c0468821073a07bc26384c1070e2ce408180dd01c2037c5a8829715d909f620d839d03de051426d8015010a0cdc32a86cb0db9085630d8619091627d430c861b09a20c34187801b011a2084008861f0982011c024838714de14845918b390a0e085200dc61b0c3218745ac80110016006c26d84dd160a29140f68021003e23b4410825f08360e741e486190c36004430e8b590036136c58284dd148a007c410802103da002c13e81910cd6148c01a8011073a186c30c861d16b223b420d825f0286183c06a86690e2e1cfc0f2854884fb00d400886190c3618745ac801b09b62c1426e8a45003e20841ce802111da106c12f814309a207b4005830f098e130418180d50cca1d5c327808304fa026c089838701da11dc59c427d806a186c30c830d06060c4c591803b036e29ba00dc61b0c3218745ac801b0962006c32886190c360e5441081450016127c38b86690c3a2d6413e8a4500420894476427d82fa09f224fc6190c360e54410801b0ca2013c0f6800b0c3a2d64008860f0d3a1cfc2a585230cd6059c0cd8a4504ba06221cac01b0016186c30c861d16b20c3c268830d0116007c00e8a4511da097430c861b008a2c8c30e8b59083600d4020804312d629bc233849e809f002c30d86190c3a2d64008830f09a20c3425984af073a0e544108b230116007c00e8051009e00d452288ed14de25ac12e849f853a18aa0f6c0110c3618640f681ef148a007c410401b8c36186400d84f5093d19ae26884c1061a0bec33a44f58036004430d8619160a0e64005861d16b2105c052814304be034c33586cb0dba0cda00dc61b0c322c14005830f09820bec09d89f5003623b4205867b1785006e30d861909820bec187813b13ea187c30e865109ea066c00d88211752186c30c830d05f601640e98a9e8ca3186c30c84c109a22ebc3288c248cf704fc30d86190c3a2d6420b801109b6183c26684c104be02a45a284070af21a942d44675871a076c31e466383b62a7a328c38706e62ce231ec61b0c322ce40088a9f0a52186c30c8b390c3e2a7c2a0805d176518e638b86528c6f07bc1ce8080863f208418f8a4484ff186c30c848b005e00b44fa827f17c115fe2258be1087a2d42258c25d04be2914251c02111d9093e1278b04893f035c4764227958a165c1134103828a016c24680810c9619443bc873d0cfe19e409582df020511de02d89f4889b004430d861909a21334186830903520d3c522849f16090f1e234868d078e17aa1f4c33f062d089e30d8619092e089c5a243c78ee608d638b867a844f02ac5e7407d80fa25944a380e5121901f603e89bd01c22b8a0dac221040d01ee30f861b045a148423b807a820f376c2a640a38022187430c8aeb09ba287a03ec0e301be27b203dc619061a0c0c5cc81bb00f61fe401e880a80f700e401d8922809b0cfc01240119b020c0c00884c7061e186430f804d12d201ec089861b16ae03c40f2810515ce314c5a585bd09f6318a03dc6190c3e01344b4861b16ae18745aa855b0aba1a9a026c0110c36186430f8b570c3a2d54268830f061a0c2418182fb009a029403d808f1b9a2074473807d045a00e45b58013147e36045cd855d1556373c2908477173101f630c861d0c3e2d5418682fb06060c2402680a500f63734473825f083613441878011011e207430d8b57054211a403e855b167a0f1c1898b03002a041a03ec07d09a20044263836d0a02186430e861f16aa0c3417d830306120134052807b1b9a239c12f841b061e023c40e80fd0c362d5c3078b7f055e2e6c00a801309b200dc5818a3f14d20c4c33980a280fb134400884c706da140430c861d0c3e2d5418682fb06060c2402680a500f63734473825f08360c3c047881d0c362d5c15084690282183c26684c10ab236742f5876b0c6e1c3c3a985a70af2100c5a183e707d22e545b9807d097101ee30d86190c3e2d5c15084690c3a2d5400581b5167a0f1c03d88e7083608d2094c365170d041e0a0822680f70f1c30d86190c3e2d5c15084690282004430e8b550c1e1344263830d0606) (ReplayFast.packedGroup 6 0x11d63a58730889b000c3178692885b135c001862f0e45103e59b8a8b0a4e2cba063c243018d0bf630f861d0c360bf21fcc32700061b343b1862287e31c841db43c59b4a05ba1d3ca311466136c51143998c3e18745458a8909b629f21cac7630e5d0c7e6308d9d18750c3e39284d685fb2d4c51e84e116010b362df85bd002d0a5e13f8b2d0b762caa0aec15d169909fe30d861915a22b5c2dc8ad484e7186c1168acd0b722b22127c24f088208fa12eca4b0b7e294a127c12917c5092e52685bb14c508fe5d0836518ad089e2958529002108960a88dc4842b016c02e8998841b187c30c89db13ae149c4ca41ed962a2c442828a5283cb135c6c98322821708b430f861b160e149452885051615040e245861f0c362a244eb8b3100b2206c0228043160e142452d40f78b3a306a07ac14104b60352073c4950c19036e11f8209059a02fa05cc3a708da135205bc6170a95025e2b684750bdd024630d826d0ad216c2047c2a10bd102360a2803908ce042a039c141053a00dc085406987aa0efa00ec25f083612e432380d0802f186430d84c7002e00c4181830f005a044c4b584d1061a187430f801d00d2023c41080110282015c30784d9011a140416d873f0e2e194c31b803714de00e4591807309e20c4c6e780a0811b1344263830d060606ec1b6807a80e7102c00e4069869613ba00ec01d002e015c30d86190c3a2d64008830f09a213342638303005a00c4089896b0282304426d84dd160a29141a7801f001607b4010882111da0e7412f841b05fa020a00ec01d0022186c30c861d049e2d6200ec33f06120c3430c861b0c3a2d640088c1109ba29140d38017003a0c3c2638303005a00c40898309043a12ac027c2430409007630d86190c3a2d64008830d061206a41398a448037187c30e8da6802f2ea400d8017067a005c00e801b0c36186430e8b5900220c3c260830d06120bec03484dd148a06a400f8021104223b4027813b13ea016402d8a9f167235cc1948226809f004400e830d061206a430c861b003e20840f6804f001618745ac802111da106c12f83c903ca183c0a280d50cd21c5c39f85490a46068417d824303b205ea034c017003a186c30c830f099a0c341848bf500d223b40398b7501b606a4046842d1489023600e861b0c320c34184824302f206a403484a280e7005c19f801a80d301cc005806880e7007430d86190c3a2d64008830f09a20c34184808d03520c7a034c01b067e2dd200bc01b063a186c30c861d16b20044582839909b6105c00b83350db21cf4333840b16c601a4476825f01a901a630c861b00d22ab4008861d16b22c1426d801708162d8c5ba8399082e006c18e83350dae1d5c388860f061e130417d80d7012a024409d8bc3167e25ac4fa812508c612e2034c0170022186c30c861d16b22c1426d840b16ea00745b18d81188e2fd41cc841700360c7419a86d90e7a199c36d87170d8e183c18784d109820c3417d8259041a035447680d702762f0c13f89f50246022c17881ef1041014e291838a802f186c30c8b05003a187430f830f09a20c34184800b011a208400b8a4509de06a200ec61b0c3218745ac8011061e134426384c1061a00740468821012e01a4582840b09b62ebc0398b9700a600bc2bf8c3280d3006c19e80b700d2186c30c809709a20c34187801d011a208430e8b5900220c240d38a4502c6058426e8095175e0c6c039804b172d02de034861b0c32040c04b801109a20c34187801d011a20841ce81450036360430e8b590c1e130417d845501720ca45a2840f044a04e407680f5016e03dc4b58aed0b2e2d44149821500e6039a112c45500d2186c30c8103012e1344186830f003a02344108d810c3a2d6400889f5018e092c10a807300b22a7c0b98a4502c6058426e8095172e012c18d40b988aa006c03481030c32186c268830d061e007404688211b0218745ac8b39065e02e41fe89f500b608565da8baf0b3a2eda034c61b0c32040c04b84d1061a0c3c00e808d1042006c476801500262c14522821503260974194863d02e602fc034822484bb1344186830f011a030431482258916026c04c83130ce601ea10ac6190c361344186830f003a023441081450206029430e8b590836097c06886690e2e1cfc04b8013148a00441ce81ef0c1e130418482fb034e13642a5852303b60e2c31e4103812e186430d84d1061a0c3c00e808d1042051400d831d099a130418482fb01b604ec47689f5002a004c5828a4502060ca459c863d00b62e8c053847d1589040e30d86190c3a2d6420d825f1b020c2417d8b45015212245e680d10cc21de438183f10af2167424b8bc3158a1154126409796e200760a9861b0c3218745ac80110016025c0f68103003e007452288ed09ba097412a814308361ce406a4103812e013c0f6800b1b02186c30c861d16b20044307830d05f620840a2810309ba2914010819111da0894601825f083603541e48bb50cd2079438b873f042a1522112c6190c36025c30e8b590022040c26e8a45004223b40c88821028a013c0f6800b0c1e0c3417d85a30b4203541e486690cca1c5c3ab873f0c9e020c0f285490a46076c54f81c317f1079601a81e48207186430d8821028a025c02781ed0016054c30e8b590022183c08185230a961cec3a0873d0d96199c34f8255148a))) (q (q (ReplayFast.packedGroup 6 0x19fa3a2c4fb184109fe00d8c1082d309fc00d8c1110ae187430c8595183a215c416884b0c3a18642ca827f02f635e427d859d10a2209438e817b02d221143ab41698c4a1a9442281690b061d14272440f9072187c30e8619081d215e13f84fb0c3a186442b83f70b2609141ee8c211af2367c6d48c0d10b310ec1db485789f23064114884b10a309fc00d8c1109f630844288c1c90a7149454b48518c3a18642ce85f70b0a1f8c2908d9e9097360460d484982a22a423abc01b0c3a186454e8011061a0c2426e84db14021d5c53f4847915a02a44d24845984217dc60e446b8d4a139213fc4f904fe306214bc4b308d509fe14b861f0c3a13bc198827f08aa3024421c37103c9127e1ab849f0dbd07965f9814f03c909fe14b861f0c3a13bc13f834b066235e46c58c0906462dc45c786d5000a000a335c37706e22eaa258c30d06120c0c17d8c091752088c235c4b11b6d09fe27c836b063613ec60484d109820e141b8802f09820c0c17d846b051609fc610429789f20a5c60c4647884a1dfa14bcd8b09f60a5a1ccc19102ed0a5e1cc84d109f213041c282971812308430c86470f9e0792323c66b0c3e0c0c17d85270c8d20fe327883d8dea03521ccc4d109f213041c284fb0732308227bc4f705e10e6630d8a8d0c322a3c18182fb0b7616e453a883d150d0a5e26884f909820e141988c0906e20a5c1cc8c10852f304426884f909820e143358c0906e20cc430f830305f60a5c29384fb1842191e2dc8647165220f607c828a9073089c30f861d0c322a542928a9c906f1494541482d89f2306207bc0f718392096186830906060bec1114821828a1a5c340863b0dea020c17680d488d711ac227481d93a2037c4a9481b83ae07640f9817890330b5c09c480f8b3a138a3bcc37106ad1dde5e18bc106211db62f3876b851a22d23b3c23302dd1d8e15581f106211d865ca8b9306211d7e2ce85648eaf0cfc0d341fb83f6154a348c5210d211d562f0845b0cad1d4e06b80248e9b0f8c192474b832605da221c4430c051d262e485748e8b0cc41ee832c8e870cc418c473d826605d219cc37f0671099e13385b08d8f0dcc363832286830d041a2844507820efc1fa83cd09a9111e1e98318888b111422384d48e773724175473986620caa399c6d306491b6e21e86da8e630d2c18c472f84be195a19cc33906551ca619e832a8e4f0674392c371064d0c861b883208e47001c3184721846635d238cc68305e11c5e55f835a8e270cf4196471186ba1c3e1e1831a8e1b0c6418b841d08e61352385c33107860c62382c0d700511c0e19983248dff08a40be81788dfb06440af46c98d92135a379c37306ae2afc19346ed87860c946d783b28dd70a0c103442f885e027a36ec43d06560cb41b783dd0db70d6c11786c28db307440bb46d786de0caa368c24302f5055e00481568d9f035c04d46cd8e2a1e02356c6ad0c651b2e14482068d931bdc1d946c786ae0cc4362c35d062d1b0e21e83b68d830dcc19346bf8a920506212869680e3050403841278c26049a00ec14300390f1e0a083c6855f184c15746bd828237820d7c031035d0f860a083e081eb105407a408f8c26023a159c61505651a360a0868c81d3187407446b98c3a379a2d5c6150b5516a630a85a88213050408446018c221802301c6110c0517f630885fc8bff18442ff45a78c2a169a2f2c6130bc9055e0a7815682b3053c0ac4085828a0212040c1450101153630b854c81ab050c06a40d182860342067c143019d034e0a180d28bcf184c2f345eb8c2617aa2f1c6130bc517a630985e88a93185c2a4467d8d9619f2359c7170db51a0e38b868280071af4001465f8d7a197a32ec70b0cb9190e38586428d631cf437546ad8e7a1ab2355c7570e091a9e39987448ce31ccc33846a58ec61ca234fc75f0e851a663af872689af1c8c26b44b98e3212e234bc71309711a0638884b88cff1c3c25c467b8e1a12e2178c6c705e118ce36282f0800718cc00146238c46000a095c13f0255020e0a2808282df05440b7416d82a205b2096c13f0259039e30c80e6812f186c04b46758c3a1d8231bc1450c6d0b6e30b82da820b052408240ef828e03ba335c2271b79022e0a6808a82270524089413b828e04ea09bc147026d155630f85548aa7187c2a945518c3e15422f9c61b0be516d630e85b48c1b186430645b38c3a16ca2d8c61d0b6116be30e85ae8273051c09c460b8c32182a304c6190c1117c630d85f08bdf186c2f745ed8c3617b2334c2f10d8619963ab86988caf0bc425c86570d91198e35f82f08cab0bc436586c88c930e0c197438f82a2368a1c4c3e30c9107761c784bf0711075e0eb82f703b9194e08b89948ca31de43554649887636c2314c61d0c3213342608628852f187430c8011166e136c57d427f84fe0b3414b46478022187c30d8646852f186c30c82968c8f2b4c2dd8b308c7b1c2c324462f87d60c9a314cd890b29165e6158545185115fe2ce8586874f187c1d3857f09c2137457b457f8c3e187459784df15f1152e193852d8b0e1b44290c7330e9913d63998766874f187c30e83a68947128c60e44b386ee0dcc61544b197f2070c60c44a3981a0f8c604449f8ec61b3419144978c3a18640088b4f09ba28ea245c61f0c3600445a485bb15b911f6193852d08ea1b3a23bcdbb1ae9) (ReplayFast.packedGroup 6 0xcc430c84550b0a15040e88c0917520dcc0f2458588aa187c30e84ef066230244218c188adf022c60843ed805a0fb2285cae101be258a139c61b045a2c542dd827289c703844c341ed8c3e186c0f644e1848602fa251c61d0c362c7c2828a5488eb10f41da4447875e1a0220bc0170c3e186c4298a8c87e3004428180168643045c075883101690c7e0a88da502e10bf61f383f0853f26cc4d080ab1081087e2dc89bc83c3141c2828acc836713441ae84c10716187c0d9854510c506ce1ae861f0c3a304400d84ef18120cc410f410b82d21344263830d060606ec1b68b8f06ca042c60c419d86ee306207bcc5d07ee30da045c0530e7603dc0d9808b1812078427e802d1842186c2eb8ba906e60c8c3e6819c843f0dcc24f41e181161344260802d070d022e0d980f70e76014c0b484d1098e0db4045836f1812078424f408b8c3e18642a081bf09fa022c0f0c365171d022e26c84d1099a022c1a781e10bae30820f0c30d060605a40dd861f0c3a186c18482fb163e295c58d84dd105a102c112822283671344260838501ee1cec02981b3181230641b1835f02d2187c30e861b0c1e0c34181854506e200443e48b2f1662168c2d085090aba178452d8aa915221c740dc815b08ea3644518870906420784162848716c2195a0d9c61f036630246d08c188367302430f861d0c3630642a28371165e2cc457b855b06262c9207bc1b31835022e0b4861f0c3a186c186830315de2bcc57880f70aba1374527808b154906ce0298c090c3a186c6ce8c0d0c5215bc25186ec81ef187c30d8aef0a0a2bca045c739144101b62bd81b280a701b426884c10d8a13f41c280530662187c30e80f7165e087c0458c2a843f187430f8d8b165d03de268806d09821b1427e838500a60cc40b484c7061a0bec2cb808b01ee103c42f81d9022300b41b640f78c36187459a816909a2131c6288505062e2974025836c811705a426884c709660dc45d9802d0b2501b618f8c2109fa306439d805306621344260832b0716187430f85450fb61b5c548871d08ea1a9438484e3037e05f40bb882500cf00c438f405380ce014c2858447063e0cc461084310c3618642e9806d07ee0a2438f8bd7087a2fea036c06d0e3e301410f859d0b0901b626884c1065613f4018838a80cf142c198832b063e136c02984d9061a0c240d084e10c3e0c0c0b481b913ee3084416806589a2130427e802d0715014e28584db0022111c241841709c20c7c19884d902d2187c30784d109820c3418483030656019403681a903720bf40bb89f708b60a7c033882d100a00d40a2839b03ce19fc25c8715051a04343c085e70102167402b80530bf901b6285833106561344260808b0222022c285833100da0caa045c50b06620cac26884c101ee022c1c540f7863e2192045c17b088e10c418f861b0c3230842e9808782d20c34181820102ca00b40dd406581ee0cc4285832b063e1344260802500ca021c432838a80cb0c3426880650115137e2bc860081ef0cc4285832b01ee137c0bd482d982a2fcc0d68b8e81ef0cc4285832d088e10c4416861d0c3615c407b486589fa308229ec4c7060600b4018811289bf1344260853d09bd20b605d84cd098202541df81e90805164e1b683168a17302426884c10d8a186428584fd070a18742c983dd09b60cc418b816909a2131c1ae836d0c3e1bcc416837110c71f24118482d805a2eca362c31f1841142e18f8c211812136c00884fd183a15ec2ce84d109820e1430f84cd1832306c1b88d9d07fe2c9a223c3310d8a0cc42238d9f1b520c641e183b507a63032223c35906321b8c1e18da9076a30346bc8d9d01ef07a407b431f866216dc41680110e76142c2dc85d7088e0c644318c1b0c3e1f5c6cf8da90786367418f83dd0762303218fc0110c3e187430c8b410af6164c1da831e90c716dc26384c1089221866ce8c1a888f187c30e84c709822d1c22384488a171cec41683310c3e186c3ee82eb1b921b14285485b87ba0eda416c82d02d2216c60a485f86620c5a42dc4db0a0a175c42d85b9183616dc0b4861d098e13041868303043e06e45308d9d0891216e0b4861d0c320c341818a6d0372087c60d482d89b616dc198861d0c36131c2608319105a11245a6884b88763032416c3c30c3618743f08d9d05d61a7c2b18c1a8e7705a460a450d8e76143239cc15b037105a627c81688b0b300c38f8c62874f06040b6416982d20e9c2c284d10982137e036838a85fb0cc430e861b05fa137c26d8a408b0b1ce42c243a7981213e46bf83a6881706440b043a7905a212c20585850662304418b833306ba2dc41d3819117e6053c118484b89a2130427c8384905b05a418682fb0e8b13e40ea440b8b0a0cc420545858c3a187c2c284f102d20c3417d84f903aa05cc0ec84fb06060bec018828b04111616608858502d20c3417d84f903d2075234ac69502d916162c28744892f08a4166c20b0409028e41680a3059a125a416c61f0c3a186c41682cd0b722b9457484dd143920b630d848b105a137451c85bb143520b630e861b169a16ec56f4585983a212c2c285f7105916162ce81690c3a18643f18d9f0e3a1484352858509ca08a40be84f9061a0bec0bc81d490af186c30c8ac715fe16ec57e46478c8e1522428c59d0b05211608b805e907313d42e24757851a)) (q (ReplayFast.packedGroup 6 0x1444f98125061a0c0c0b4873b00ca187c5a9850714d606ec27e82fb005a010c08481d9103e2ecc02c8a9a80a701941ae806707d20294092861d001e187c032873b0a060c3418181690a12299c0dd84fd099a0c242e0812300a6042c5bd405382861874007861f00ca1cec281836306ca0d7c1f880530c1e033402889ef091e0b1c38a84b90f0219f4301868d021214f44b34127891e0b1c23c412580ca0d74007873b00a605a430e861b098e130411f831b005e0f4c5f5844f187e10f40ae41238c3e187430d88e50a0623a2088c2c70c050196008806509fa3062032c4d1098e05a4032836d021700b4084c523001e1344260830d05f60e2c0ec840e81270ddc0d94065801e1cec30f861d02fa2c640328b090a4a004403284fd00ce0cbc30e800f0e76187c58c84a3061a0c0c0b481bb063600bc1e9809317ca2c4a032c61d001e1cec30f8b1909460c341818169002201940dd4087929e273406f8ac8809313042258d8f02a9003e0528051001e01240088087006213f4082c4d109820e2c5d4873b033a042a043c16909a2131c1b6861b0c32130404385d31b32112a07bc61f0c3603dc08281e11595041630f861b103a14144e780df12a103de525891b01be261a043c4fd00661c7c18684cd09820bec2e880f7010e07540f48dd70805021e5ed830d060605a40dd873b09a2131c1b6815506120bec5c7822306ca05ec082808710590416271891a81ef0c34181816903761cec26884c706da05541e08d8e8093014c432804881e723c44c580e3130501260248c188127131c26083b908950126016830d05f6076426884c1071600bc0288047041a2ea408b8bda808f0ddc5d4400f80ce134426384c10606004429e800f020a03cc024844b09fa0e2c6ca400f8a7a0144007873b0c361864263830d06060bec2e980f102260124023815509fa07645ed843d01260d4460c861f044e20da049c4d109820e2c39d80f7022e024c4c440f79bae2eb2049c61b022e040c28289d880a3029426082fb0276012e0188136803705a426884c7022100460298c20801f029426082fb0022003c09b816909a2131c39d817d002f00bc1b6401189a2131c0b4873b02fa0db401a8011002e141402980670c320c34184830305f6373419f83190126025400d82a108d201d411a87730bce15740258a468037012c491400f82d21344263873b02fa0db401a8011002e141402986190c1e006c07b800f10aa20d443e813f054211a408480510cf208d46ef87ed0c761dcc0f7839d0c6e179c091812505e2169433f400f81ee006c0b484d1098e1cec0be836d006a004400b850500a61864307814304be106c09381ab0246049400781e5054211a408482351bbe0bc42a3867e83cb248c02887f8801f0494091841b04be050c26884c702d21cec0be836d006a0fc400b80110c32183c0f7839d04fa016c1ab86e703ca1a5c32b863b054202143c8800f00050796234846112960c4c4ad41ab806a26344868051054211a4401810904fa08d44e587730626179c2ad89de824f03dc00d84d1098e05a439d817d06da012c26884c702d21cec0be836d006a004400b85050c32248c1508469021219e431d8637008a202a07bc4d1098e05a439d817d00920db200dc4d1098e05a439d817d06da012439d801100a6049c6ce801b01ee16742a28c6309fa316207bc27f00cd006e03383f7075a1cec00d801100a6319c625854509fa03da093c0dd002e131c260844b03ca049c2ad81ab0e7605f403386190dba10f41898b3a83cb029403384cd098215e4201832f06de06ac0e9c3e70db5049e26380dd0982112c00b80530c32049c21e81aa824f2594471825f0836049a0d5c0670e76006c0088053187e30cc27e8545186d060e352862509ca1bfc2c3405380ce006c029417d87e208b20aac61f0c3605545298a630a06297a0aac1ab0c3e186c6c281ec80f705441e2405382d23054029886100f5028e0c1816c80a7019c03d83f71822014c30e861b0bae30742ce87e10e3a367c35286a709ca1d7c0be820b02c605a430e861b061a0c0c0dc8bf302aa29aa03dcc1102d2305402981e5098e16dc260844900ce187430d8619181a10ec0e980a30916215c03d85d70a06141460d8273067e0c4c2bb86730496299203dc0670c361f646d583c300f60d7418d407b95221b846cf8da900f60d4a0f2c4c70b6e1304224816909a20db442581e5182a05a426884c706da187c30d824f0e1e36ac3ec85030fad093e0b4830d060606ec0f641e582d20c34184830305f630d43b0836506b21f0c53841d386060bec045c02f051501ee1b7885b065d019e0458c1100f6187c30e84f102fa019c0df822480cf019c0b481d30a4613fa0e9c61f0c32074c1b785411831074e03381d30062187c30e84ef066230246108bdb0646110438b41d380f6059c30f861909a2130418682fb070e074c2a0856f03ca12c2033c06700f6059c27e856f18120a5c5d441e58cd612cc5d9406780ce01ee26884c103ca0e1427e8c210b0a187c30e856f09de13c426884c103ca0e1c0b4830d0606209422a83ed037200b4018816909a2131c1b685b70c36130418182fb0516113c089807b04ba093c12545858ade134426081e5070e0c34184830305f6088c0b48455005a20b20f2c08b18220c34184830305f6088c30f861d09de) (ReplayFast.packedGroup 6 0x51c09e814909a60c2c20d824b0e2a13643ad873f0aae169c2eb8549136e03844a0406d8b6e130c17c80110c16148c304857909920c042f8814d028e04f4269830b029601b42ab84c7088e26d44088ae111762b7c56e86130542097c20d81ef073a08dc128865502320342223c14d028e04f413b82790652037c4f489eb1002111c4f344c7829a04f40a4814b127e258c4b087f71066257c13b8279088f184c12f841b03de0e7432a82378eba1d042d385d70a9101b62db84c305f2004430485790c16132418085f1028e052426c806d04ee09e422382370983258406f89e8846f0ca42bc814d027a052430a825f083616a43a887590eba190421286550982092c26380df091a122408d87f712ae257411b81e30a7e164449244c78a4605340a38801070a078c4f3853513311306291814d028e12dc06f8801070a0e4c4f3853313a912de291814d02921fdc1c2839312be14cc4ab444789920c042db85f1028e052420689630bb6304a206c0df08d227aa194c1470292052c42680df1065092e30a825f0836111c2d4406d8a4605340a3813d0292052c4da881115c224fc45d8adf0c2611a412f841b0b521d643ad8425070a2b742998ad1091a0e4c38a401189920c042db85f1029a051c0a484d30616052c03e86110962128c4da881115c224fc45d848f08d212dc03681e703de07ac0f1824b15ba286c00881fb0aae13a4275853715be2b1c568841b002a0e6c02d882080db052449f84c9060216dc2f88ae108d20a840a389b5091e0b1c0a588bb029a2044308813d09a60c2c20682f10caa1e0c3ae8de30af2130456e855709b201b456f84e7158e0e6c20c865680db052449f84c9060216dc2f88ae108d2051c4da848f029622ec0a688110c22079409e857b08362b6c38a85ab07360e4c2eb8ac700da2b441948c26898304f432a8741029622ec0a68811099e0c1c1ce83850cae136420d85b315bd10360a389b5091e0b1c0a588bb029a204430884cf060e04f412d825304be095c50d8aaf15be2a8c25e8add073a13042d984790af2163c56c8de315b6103436644c189b213b405b8ac70e7e106438a44bd89a60c2c2748556896f132418085b70be2051c0a4807d0962128c49f8ae1054226d424782c7029a204430884d30616148c2a98add0a4e07bc1ce8011029622ec0a68811028e26d409e830b05f207540ec8057025a2abc0b98a1b0026096c259c0830c7618ca096c0a704a61c6409644b1828e05242df85bb0085128e0a381490b72006e00d89ba892b0a0410344138826156c2d3448b8c1213f430640bd817a127409b447984da15ac2da446f82a2000a1d0c32d07420cba143c33f0659089e1648165044e058a120c28704820822236c33d09e5055e0d6815688ab05340a58024888b051c0a58ab913c6029c46e4417828e052c55e89e5014e2382207cdb5064510262eb850c85bf034437a86e882070b7c170810300e9101615085e687f30f0c04e431184d20c421fbc43f076d0fc6140804887db0d1c19543df840a0f16151820887530dcc1fc426184c2058a1d1c1f303ee13c21c2c1ef073a02da1b1c25f0836034c35b808286bf102425e840486a7107c1ff435180b20b0c09641a784c607cc0b981a686830cbc2a084fd021d0c461308178861b10842d7430987ca0eca124c24902f50c0e1d1855085f705e41688261001d0b561e1809e857b11bc2f8422d8f0a08b43cf427f84fe0af43d6852b0f910af629385250f550aae2eb859d0fc10a5e24a85cf0c1109fe3e787df0a521ec2032c49100c909f63ab85e684e710ec1da42598322096212ec1d102f509660b082ab02c5093e12787c50f4614143e3424f849e141c28187a8849f1e9428487dc847f16542cc84210b6905a62ce816909c908be21d822e82ab055405941878cd2061a032c41f00c908be1ad822f076d08b6009878a844f098c106413b85a612840ee838b02760e8405e832c841b07e4152804883d305340a581e883db051c0a584e083d3064401141e5829e2fbc0f0c1490296196a0d9c3e51b6106ae0a4814b013506760a6814b004505f61d1853703ee15520b4c6d30e5505761d4855082ab197c36a414388820d6a09fc4210b6504ae25684b5096e16ec15d876c825309c435c412582d606c2091c2590aba169a087c49b021d012e037849d017a0b4c025410f85aa1644304410b8a2214c42a941098aa6041627e85f082070f7c06840778d061c5403b812a81df127407740f786d60c5a066c46d08e60efa05cc6451052017c6c180b4801f003c3b14093801e0d02035c00f0e19019e007844480cb003c05c4053801e0af2028c00f09a901260078310808f160429740438a1627aa00dc0e11289004653c8a7b0b7229da007c01100361cec0b484c709820c34184830305f6010c01680310376003c1b2812906360f4c2258761087a0552007c067008600c4186830302d200b40dd853d0e76006c0078047021e361c03585d101ee2f6a023c04300620c341818169005a06ec39d801b098e0122021c4fd0036003c39d84d109820c3417d838b03b2014438f8043008e05f429385251502140c20b4051805e0412021c00f061a0bec0ec871f0086011e3688c00808700cc17d84c1061a0764268838b0e76011c0818ba8803713f400d8ba90e76024c60c400f977e003c029861d0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x15642b384d48967130c17c858b091509560a38149056a0aec4d1823589ee01f2085c14700da037c0a6880105260ca409e8149021625f400981eb04b608d403e84b313ce185c1ce829f056a268c27b89e909ba0f2412d81eb0026051c0a48301061600d401b80f301aa06f433381530d36095214fc25b053d12ce0a68147100204f4269830b0aa614cc0e389d500de26641c98215056e2d7425942358652096c0a6814701be2004149813d0c220aec14f410b828e01b406f814d10020ca4008813d02920c04264823502160b84129825f04ae268c4f4899f097a279c1ce84f700fa13fc2bc858f13c2121c30087810e2a1034283c5690be513fe0a3814901be13dc03e814d10020e7414984cf060e04f404885b304ce10344f585d309b2156463285e70ee21dcc21287150bf20e1227bc4c305f21634245410b80da037c0a3814902160adc15a82bb1332268c03e84e382e614ec18582f903a9138618084c909a3171c2f841c789a60c2c29a8552821701b406f814d028e20040a484d30616071c0f381e303de03cc4cc810b13cd071e03680df046a05340a3880105260ca400884cf027a195437487750dea12244e281c7133e13444f481290ab215a420684d58bce27aa268c06d01be051c0e3899f06520534400813d046a0a4c37486f50912271425b89e70caa1c043ba8301099213442f985590ada277423183ca838f04f403680df046a0a4c37486f50652071c06a44d180da0a4c06f8011028e0524180830b081a27ac04785e70aba14144cf873901e512de269830b09d6155a244c01501a908d60a386170c2a279c25e89e8838f051c03680df0602134c264830b038e185c30989e7021227aa0e3c06d028e037c194814d100200544e2820b052604f40a482f1046a023404381c708ab0c4c4ee41c78292052c1fc406d82920c04264814b00da258c2f981c7082715a42b3809c853f004c0f584f6838f052418584d300da258c194896104be106c0e3855712be132418085f109fa07ee60b8c0f0a8a304a0e3c14912c2185426483010be217cc2ac8147120a0ae40a687f7027a134c18584d909fa16ac2a9875d12be07bc32a8291051e247c496873909e101b60a38149120a0ae40a687f70652134c2ea829500da258412f841b0826174c14f84d9038e079c0f181ef123e24a44af853503f5071e2ea85d30836097c3098149029a1fdc0a38905098604f417c86550cc61d743a086510b5215e43068523096e37744af85330a6a255c494805b038d0a7e2ea825f0836104c2e98613029205343fb84c3027a134c18582f90aae257c0f7839d0caa0bc43ae86a3053e16a46ee85790a46183214fc77502920c2c269855712be00440a384db12920a7c2f285e90ab611944ac8313010d0a7e0a4830b09a6155c4af84db129205343fb839d0836097c3098147120a04f42818087053e12e421fc11b01a10a7e0a48461053d104e3098149029a1fdc0a389050022130c09e84d306160be462a84130c1201f4247843f09b2155c4af81ef0a8a110a21fc147029224142478613029a1fdc09e843f12be07bc1ce86550cae1d742ef85aa887f051c0a48905091e184c0a687f7027a134c18585530a46180c3be87810f060ebc32a85ab03c6177c49487150a6e0e4c4ab44138c2605240a687f70022051c09e84d30af2104c26c85a90ea21d74616865503ce078c0f7891f1252257c0fd85350a4617fc03e44138af2004462a8613029205343fb8147027a134c1858557189a257c0f784db0a0619544a480870eba104c14fc31312b101b614a86130baa051c0a48905057205343fb83290022133c183813d09a60c2c03685d300fa315414f85570b6616d4626895f0af215642a281ef0bfe1dec3c1828d0caa179c12b8461125a0fbe2b58958853f00440a4814d0fee008c5c18015002625242768916804705340a5845509da008a11bc02b00262e0a036c4c305f201b4245407f89fa1822036c14702922414194814b0b1a162c49880c5014e2ef2008c4c3028e052417c814b0b6e0044304806d0b1a162c062807f046e0ca414f80df12ba24c40568bbc853f051c0a580c5134627840558bbc846f051c0a580c509920c042db85f1029a04f40a484d3061626d44088ae1127e22ec56d8aaf0c2611a415080ad0822122412982bf178a175c5e585ad0aae2b740f7839d0cad01fe2db84c305f218242bc860b09920c042f88147027a052c21a843f087208dc172801b0c2601fc0708447053e26cc20886810d560fba03fc613028e052c062814d027a052447c87f1125e24f40538253057e10441f78bc50e0e372c2ee82510cc619ec03f80d2846f051c0a484d080db004426483010b6e17c40a3814900da08dc268c0e501c616f448542378b6e130c17c86090af2182c0a68149099a08dc268844701c21fc41ce8393128214cc49c44d185ca106c12f84c9060216dc2f8801b0c2610e421a814d027a0524269830b04961c5426c875b0aae169c2ec8657098e03843f881ef1281131e0a681470ffa07bc4db423789920c042db85f100360b9426182f90c16148c3048579098e08da266c147029226e407089428037051c0a4801a898f05340a4844701c20b0c3f88927073a14d44a04447829a051c3fe839d072626dc29989ae85cb051c0a4814b10560384420423785c60b841728439086a) (q (ReplayFast.packedGroup 6 0x1e423f8483136612cc03e411d828e008c00881490c22184c5b4807d0b8e26ea085c1470046052447c806d05ca133c1838415082210644d889b3135612cc03e80c5098e042c08e85b30b6a11e42c785671336268400d829b04ae0b0435e411d818a131c0a389b701ea05343fe830b05f2136427689750026096c042864f0c72199439f8189016e059c291852703aa2642085c147029a1ff40a488f900720c4c4d640c589a60c2c06240f5828e05343fe84d306160e741cd89b713560316273855680f301b40a38149004623e422e814d0ffa0b9409e84d306161c5433f84b90ee61a746ef86fb04a201e44db8557097a139c4ba89ab04b6122203cc06d028e052401188f908ba05343fe82e50022133c18383010992150c0f780c50ab217cc2da801b09b2023c2818505135a03cc07a89b100f2266c12b8489062626aa03cc147029223e4150810b006a01e2085c301061606f40ad831309e503d60a3814d0ffa052447c830106161584346899b006a06f40a9815b12ea004c12d818a818b051c0a488f90602132420289bb0be6159c1e589b0804701b40a483010992052c01185f3018a104c26640c5829201b4070810b128212140a380c500fa18442648301004617cc2ac82e504be106c07a811d03f503d62cd814d02921fc44a0839d027a136427785ab0eb61c5422c8457126e0c4c49d4023823a05340a4806d01c21fc40858941073a07bc0a380c500fa184407a848505ca004409e801b0ba6116c62a8c5f0a8a313401184cd04be106c32b87150bc21d6c2d54023829a05243f8802317060054009893509da244208ec14d029201b407087f1021625041ce81ef028e031403e861101ea12141728011099e0c1c09e83010992148c301877f0f02109405b84d909fa17c400d845b0e2a106c26685b50ab21dec1468781027a052422d85e70e2a0a6c20a892b0ad624ea085c1470292031403e861101ea053403680e10fe21214172801109a60c2c0a585530aae148c26c81050c06006c2e9877d0f021e0c22d8c55075e042c26684bd09ce08dc488410b829a05243f8813d04be106c2d587150bc20e4c32a893903c614dc49340c5829a052403680e10fe200440a384d3061603144a08553038e14cc493806f00b213f45dc40c581ea052403680e105ca0044261814705f2052c08e810b024e133427b84b3125e03140538bd10c0e122a093c523029a052407087f1124e01641ce81ef0c2e121417281e5027a106c09387150cf612e4357873f0c5a04340e480b706a2020c26e80a702de0034226412782920c04264845b09a22512085c06d01c2052407a84c305f2042a08ec0f500da0384261814905f214ec085c60d0c1615e408584cd023a116c2e38944823b01b4172841b04be05340a480e10fe20e740f7861701ea121409e830109920c2c12586570e2a13743ad89110b4e15642f9801b01620a6c39c892a8217130c17c860d029a052407087f1073a07bc30b848505ca0c1c0a3813d06021324185814b09ee12cc49780c5127a029c1298bc508222f242a287770b5a17cc5e58755003503d60a6814900da03843f882e5028e0b8c163811d02320b0c15f807d124e24bc0e384f7128213341ce83630026138c488406d828e052403689b5024e2b7407a82c7058601f40e38a7681eb0524036893f028e26d4269830b024e2b742a981050a160a842348523029622ec07a8adf0836097c085814d1022004409e827d00fa123c30187810f061c5432a839303c62b4429b8a7684fb134c1858553029a20440a389b5027a071c2998a7715a2078c24683930cad04462478110820b0c042648104824f052c03688bb01ea2b7c20d825f0216052449f814d1022051c4da813d0602132418581ef073a007428585f1024e048414c829d01fe2a8c52683c900261ce450d4127828e26d40a482c70b8e01f2090c121073a07bc32b82f1020218e43518637022e0342090c1ef024100760f7841b04be0a8400e81218242046c16f401d854211a41ce81ef0836097c32b8119003903d6085806d029622ec0a4893f029a20440a389b50022133c183813d0602132428380f504b6094c12b8a1b155e2a8c25e84f715ba01f41ce848f04fa17cc2d881290a1615e456384690832049a13ec14b1176052449f8147136a04f42ac856b0ad22b642858463082a09f2085c06d028e26d400881490c22184c5b4807d0b8e142a07ac06d0a56141c085814b1176052449f814d1022051c4da8011099e0c1c09e830109920c2c17888b50dd218e43518529051a1994563843f1436004c07a8ad9096a17cc2da850b09b2139c234808f03162b740a9839d0a0a02145268035037910fe036852b0a0e042c0a68811002212f421f839d15b914ae0a389b502920b1c15f807d09ee2aba283c14900da24fc0a389b50602132414c82a11546141c285443f829622ec0a4893f029a20440a389b5099e04f417888b50d460a342948ac7025212d456c8463082a10fc32b45298d46106424444b58ab2159c28584690bcd042e0a6881103d607bc50d84bd15b901b6008814d028e04f40a4832900da037c14988010216129c25a84ad082a104420c841b13ba27844e289e904aa12cc03e84d50a1219540f581ef12fa12dc4f34509899e051c12d825712fa267c2b5812889ab133c18381470f061dd430085790b62) (ReplayFast.packedGroup 6 0x1bd4068408d857e010c0a68811028e26d400884c309a6007456e851d15920e5c01c808d0c76020402b805900b629dc5688537071502360a6881100220afc021801d15ba1474564829b0cf2023200ec4690c260a6c0a68811029622ec0a389b5016e004428084cf060e04f40a4801d073a048c2da852b09b20b6c39f8741084a18e432a80ff04a6286c08e812909ee2b1c03e8419091e1a5a15fc29b029a2044008851b0a3e2b74564803908ce0afc33c8074857f0534408839d03de004428084c309a618ec21286370a92015c1bb852307162b4214dc29d05422b84526851500210a662f583970ead041e0f7839d020d09f628c84a282830e740a082da843f02dc125801109f6156428081470292052c0dd807d0826051c0a488f9058e12140a687f105ca133c183814b0036128c22d85e30ed21dc461684250c02180c2bc85230b66136416d894109d2139c10f89108497004427d8559016e14042678307029a051c0a4814b01c603943f78823037601f42df8483057608dc48582950bca1da43b88c2d084a180430185790a4616cc26c82db120e13a4273821f11dd08de0a58149082508460a38149016e004427d81bb00fa241415c83290ab204f413b84b10ad224b412b8211116907ee0a3814912be037c4f34019828e052405b84c305f2182403e84cf060e16cc1948011029a052c2a784e909ce00ac11881fb002600644094231828e052448b80df12f907260e4823081ff004c12d808501fe1952118c4cf060e16cc0a68811029622ec008854f09d2139c50d821f8056004c0fdcb83170217dc5bc41c989a60c2c2d681bd89f215520ddc4c305f2060e27c860a824702dc0918ade808702dc0a38149008504ae15d86008247051c0a484c0823b02dc0a38149155e2684070892e821716740c140f589f6004205bc147029203ec5ec409786de365a03fc1ef0a9101e60f7839d0d7d01b620d872e806b081c04b83be8023051c0a480fb00222f62011c0230b7a16ec4f64023843e26d2008c4cf060e05340a3813d02920c04264814b002201b401180e501c6208c3f78079120e185c0f7839d021600d4291807f00fa13f415d85f10c06242c3bd877f185a116c14a828d084a19ec2f380b70836156426c85b5121101fe01a852302160524036802301ca05340a380e30fde01e4483839d0c2e04f418084c9020a01fc1c2873f0e2a116c268890a80ff01b401180e501c6041401a810b029205340a387ef00f2241c1ce81ef0c2e052c4118011099e0c1c09e830109920c2c26c807f0af2181c2f88c551216116c14a85050cfe1a0438a80f3051a0ebc2f385590b6a242412f84dd02460bc447788f5056a056c47b8245034101fe26182f900fd031641e8680806b042c0a4806d004603940a6814701c61fbc03c8907073a07bc30b814b1046004418084c9018a17cc485845b052a00d403e85d30576315428188fd01ea105420c890102130c4c47d40f5828e052c0a48823099e04f433d8657185a094c12f860111ee24242bc8266806b0524036802301ca051c07180f511ea132418085f312160a5422d810b029a1fbc03c8907073a07bc30b814b1046004409e84d30616041433f8697051a18ec2f485030a0a23f4079836d037200d40ad8085002623ba07ac023028e01b407280e30292132418085f312160a5422d810b029a1fbc03c8907073a07bc30b814b1046130c09e82f904ae03d43068579020a1a0432b83af056a048c47b84f7121104160a481470296208c208841b120612cc48440f580da008c07281470292038c26483010be6242c03c89070022079403e85d318aa317c281852504610316085814900da008c072814d028e038c3f78079120e0e740f786170296208c008813d0ab20314485845b052a179c3b98715082a104420d8901120624242b584b311ea01f412b812a818b1564085814900da008c072814d028e038c3f78079120e0e7430b814b104604f406285690ada2424480825f0836115c34083af0b5613640fd40c589920c04085814900da008c072814d028e038c3f78079120e07bc30b814b1046004409e84d306160be447a828f04ae138403e82bb05e2195431c87830c06149c47981d900ae18dc01a836d037623f401d80f280f301b401180e301ca051c0a484d30616154c03c8483090201f429988fe80f301b401180e501c603d403c81470292134c1858553020a242c14a845b0c2605343f7814b104600442678307027a1c5425c877304a2179c2ac80c511f600540848909097a16c40158b830c0e174a084c14702960524411825f01a9031607a8147029205343f7814b1046031425b890911de097c00980d481eb051c0a581491046106420d88fb018a242203cc023028e01b407280e30292134c1858553020a242c14a86130a4605343f7814b1046004409e84a907260e6c47f88fb01ea14dc062807d11e6242415d81e304be110a011c06d002205340a3813d02920c0426984c906160b9401188f90ffa047403c84cd04be06f4254839d072626dc4d7855301ea14dc084852300fa264400d82c503c60a8422141c7801a079421641bd828e008c08e806d05ca01e4266841b029223e422e813d021612e412f814d0ffa0794093818b801a10b2093c25101a9042e21b806c81eb134c18585330aa501e608e8147004601b40a480f50216))) (q (ReplayFast.packedGroup 6 0xae40a58833002204f430a825f00fd01ce0a4814d00321fdc01180830c9630b431c893f028e241415c814b106602dc2bc807302460d8c05380a9023624c44ae86010b2201f2039c0430292006449f8147120a0ae4008813d00da01cc03fc2f10522145448f4073802213ec5b4406d8296052400c883304ae01c449640438046052400c893f016e051c48282b9029a1fdc021806d094a1194230808712b201cc040807d011a01fc041864b01be30b426f407f82960524419814d00fe1fda06fc0730292006449f8043052a184c0a389050572052c41980110a02133c183813d0c9a18e414682f10bca097c2ac85b1024502360a38149003224140a687f706160be402b80591252076400c8149028e24140a687f700b6255c02c8929016e020403e8073004624fc00885010a4614dc088864703f502060a48147003224140a687f709860be4046895701020164494853f01ea182a040c0190292010c036846112b2051c05b8465010e129449f82950c26008c48282b9029620cc0a687f7027a0202046c1490032010c036846112b2051c05b8465010e129449f82950c26008c48282b9029620cc0a687f7027a016c040c12d126213dc091825f0c6618ec041807f802a0c4c4a440738086051c0a48019127e02dc00884c305f216dc2dd818300f901b60a48019127e010c14a86130046051c48282b9029620cc0a687f7016e04f403985bb00fa01fc4ab805b091a04b4036893109ee048a03fc5b709860be40a38149016e010c00c893f0b7601f429c860a80e7052400c893f052a184c0118147120a0ae40a58833016e004428084cf060e04f42f487690ee61dd4616865504a6097c12b8931024624b427b807d091e180438a8579082a0fbc2d840238292006449f8147029a1fdc05b8011072e0e74043850f03f5007603e85330c15006605b80110a02051c00e832901be008c039801905c209e412a8123083601fc021840d011e1dbc37a80d5016e007406f8147029a2004194802300e6006417080110a0209e403f840d0086023c3b98529138a1dc421282b713320ad44d1800b002625f40d384d909d60b6c0fd407f816e007419480df004601cc00c82550246106c0a38149057601f415b8999056a268c0a688010526004428084c3027a134c04681fb073a03fc079851f139a00e4233807f0e7e18e438a808106ea015c4ea853f071501fe0a6814710020e7418582f90a9a01fc26e852312fa05cc0ea40ff873a00dc0d886a902d618e439b80850a9a002c00984d9034e25f2046c147029a20040a485190a36273402a8039171901ce0a68147016e007406f88010022052430b861303f627ac28c851b139a015401c8b5a804705340a380b7003a037c40080110292079c0f780f30a2207ea00cc147016e007406f8293065204f40a483010992006425384ad0822105420d841913c2277409189c50966142403e865509aa16dc25885670bdd00660a380b7003a037c19480110a020524011825304be095c4d18123133e13dc03e8071008610342e984b1011e1dcc3b48c2d00e6121c4f0858f003213fc0fd4073829a051c05b801d01be200409e8715073a18040fd8579003101c60088301099215a403a4023829a051c05b801d01be20041498329027a05243198655116a0bc421287751bbe14a44e28071053e0234011865708ce118c22a8086804702dc00e80df028e25f44e2814d10020a4c008850109a60c2c25280ff0a9207ec275855500e6010c2f480230a6614d410a89d480e705340a380b7003a037c40080110292146c03980f281ff015c0a380b7003a037c26184d30a460dec1c589d4811b04f400e8293116a01c432a87750c66109431d814d028e02dc06f880100221404261814905f2040404084a5006e00e407980870a3e147402181fb0bd201fc2db80230a46182a038c14d028e02dc00e80df10020a4c008850102920e5c1ce808703f6147407980370249007605b8011029a051c09e814909a60c2c0a589b51176204414d8071003a02340918615083613ec0dd807d058e048456e80ff09b206f2080c6330cae18ec0808080820713ec30540ff8c2a140415785ab15c21d7428d865503ce2932046c01d00e20a6c0a68811029622ec05b80110a02133c183813d0a5602345b385b509b2041c56e80e909ce286c015801316f9023605b852b003a01c414d814d1022052c45d8147136a0044280813d029213ec0dd807d0c22023456e81ef0242195425684150eea2b642f5856715c102360a38149016e004427d81bb039201f200ec07105360534408814b1176051c4da80b70022140409e814905de094c12f8257023a048c55184f700fa123c00e85690ad6010c56c8469082a17ac1e38773006e00e438a8a4d010e0e7428e8adc803b052c45d825f0246096c50d82ed0022133c1838301099203a427d8add0bde0074021407180220c04264855900e22b8403ac4fb0bdd01c60a6881100e2293401b81e7029622ec0a389b5016e11a403a81230836097c1f08119020501d62ac814d102201c452681e7003a2b74309829b029622ec05b84cf060e04f42da852b01d2139c50d8ac704b614a417840718ab20a6c0a68811029622ec0a389b5016e00442678307057e010c3098469011a0bb40f581ef14362b74074851d02462b2420d8397007201d403886770236) (q (ReplayFast.packedGroup 6 0x10c25c810d010501b60a681490fe2140409e84af072e24dc28e85190162006c32a87750bd1017628e80f3053a00dc315402b828e01744ba814d0ffa008c00c80b7002200ac1cb839d135a143c4db402b85ca051c0a687fd0026052447c845d04be106c30a8501027a0c0426481270eea12e421c802a80bb051c0a687fd016e00440a484d30616017426381e703c603cc4c8851d135a0e5c03c80710a6a155202ec019028e052447c845d029a1ff401180b705ca097c20d86150022140409e805d00fa120c03689ab00e601d403c8397073a0e4c4d689b7135e147428c817d01e6006c4c8829d0bd20b143b54079816e00640a3814900fa01d424188f908ba008c172841b0c2a0044280813d0602132438a8773005501d618084c90b6e17bc2514073828e05343fe813d09b213ac039406d802a0e6c062405d8032051c0a488f908ba05343fe8023016e0b9412f841b0c2a0044280813d00da017426c807100e705044db407189860be42a7810280bb051c0a687fd099e04f4269830b00e226dc2aa80590a46111c29a89af0cf612e44c886ef04a2049c02e837d0912002c18e834f135501c628084c3027a0be403c8523020501b605b843700310166269830b0a661552015c08f00ea006a011c019016e004428084cf060e05340a3813d0292052c01180e108ba038c3fe88411372016403681290b6a03a44d584d9005626dc20c861705b61cfc294871504a6120c11a811c80db016400c80b7004603840a380e31372117400885010292134c185855909f606ec11b807d0036120c25182a10bd61da4616806d05c6131c30184e90a461552036c559004602dc00c80e301c2051c4dc823700360a8422e80110a0217ac3b884250ed230b40a484fb037601f4251848300b205343fe84cf060e01b417086010af216cc26c84e9005615344db406d8ab2008c05b801901c603840a389b9046e006c150845d002214042f58775029213ec0dd807d0c22016409e865500da0b0408e406d8c22051c09e830b05f21954162899102e61d1202cc019016e008c070814701c626e40a58841029a1ff4008814912ea004c02c84fb037608dc03e84a3033a2e0a02cc0b70032008c071814b028e0384420814d0ffa004c0f589b9002214042678307029216d40158059010a00dc01c80f30a2e26b202cc147029a1ff418384cf0b6a00ac26c814b1082004c0f5825b0c9e18e437a873f0a9a26dc2738073135500ae1ce839b136e139c4d54023803202dc0088501099e0c1c0a6814900da087c02c85b5004601c417287f1005602041ce839b1282139c49a4081829a05243f88911002607ac0408082805705340a487f11222004c12d814711f20c1c26785b509b2140402b811700b624e4015894105b61cfc35180ce8057130c0a684d30296139c2a7802b071a2db41fe832c810305340a487f11222004c0f5825b060e133c2da84d90c9e18e437a873f0a9a2504273893500e7106406a4071860e133c00c821f0b6a136402c8579016e00440a681470292052c07287ef104601c4477825b03d6004c039890709ce153c01588fb16f210641cd80810d3a0624043883f0105021e0b3814702920c2c17c80570386076c4794081829205340a387ef0736052c41184190986134c31c86b301060cd402b831d06f20e3447f4073828e052c0a480b700320394411814d0fde004c008850105b61cd439f8c2d00e6041403e85bf025501ce351825b01a9008e05b801900da0c1c267821f0b6a13640088501004604a4040814d02920b943f8894100e624d2040c307099e006410f85b509b202dc0088501029a051c0a4814b01ca1fbc411890711f601ce1ce82db0832005439f86b3066d01c600c80b7028e0524241847f00fa12cc481406d828e052426680e51211016600c84cf060e087c2d840238032133c18381490046250c10f80e88047006405b84cf060e051c0a480e51212092c07440198022006401180b7029224fc0a687f703de07ec0f38511123d010e08b811f0cb2034a011c14702920064482814b106624fc05b804300e6045c03682e7051e24b403881230836034400881490032010c0398057028e24140a687f700b224a402d8957012224fc036828f125a01c409180b70522247c28d81fb00fa020408f8023057214043308667185a1094043854d09ba08c2036c147029202dc00c804300e6015c482814d0fee0164494805b12ae024403e86110102047c08b893f0572052c41984cf060e04f404680df024601b433186e9185a1bd430080d30af210542d8856712b1037e20d825f0e35024618582f90a7e0762046c149003205343fb814b038e20ca043c14906160be430086030afa148c498817303b502060a4814d00321fdc0a3890500e602dc08b8043127e0ae40a588330022079409e8301099216dc13b85ef037601f430882110246106c12f86e90dea01fe0c580d280e7010c0118149003224fc05b8147120a0ae40a58833029a1fdc00881e5027a0c0426480730b6e09dc2f781bb00fa1844108812304be18cc31d818b010501ce0a58149003220cc0a687f7038e01ca006c00d0c62079426b40738086008c0a48019127e051c48282b9029a1fdc00884cf027a020c31c807300fe048c036809109f624b45b4828f05e101fe0a4814d00321fdc01180830c72010c49f8147120a) (ReplayFast.packedGroup 6 0x7c40bb4089829e349c6998ceb1a6234ac1f5859d0fa1009e10383c101f20794013832d01b20124145808900cd03660a782a9054a1bf46938d3319d634c41f587d30fa215743d94063840e090c11481e507ba046406c802700c605da06cc14f0662058c6938ceb02aa0c92031c275048608a40f2814f01b2018c14182a505021bf46758cfb199a34d4220832082330fd408c805082d7062c1038179048a090c0f283bf077a1244211816b080e02840bb82a708e203640288343004d062e0bc8245048608a406481e5029e02541df83bd09220f742118407043a086c1108d3319d634c4059865d0e9e15fc695816b02ee0d1c06c8026826f08241658136831302541de417d829e34a410e817c819f10840674187859609220c1c20d02c905f60a78d290237079408d4139827235bc2208d18827310f421d8d1c81db03b409c40d985a203620bac285009105ce1e683be82d709943504161847604b20adc24302f10516003817f0d2a05620a0c1411a0610ec67f4141888226fa09dc13b094220640bd413d8f261e642be879c826f08f40ba4135848e1662096c219040904ae122859882531e743ca85250f2d049e3e987d50b761ef2089c47b0225049610d80488247090c0ba4121829e05440c3411f81ae030208ec13700dd046e1028227040d04661a18027074a0caa032c319063601941df41118926014202fc11500bd010620e8040821b032416a4109822e3332083c197074605da082c3710711040e21e835a8173045c05c409789ae1bdc04b41018896003204bc6c3087a025a07fc11701d5025e1ee8097065d03be08b80ef0b9503d60f4825907320644205817902c607c41688311009103ce3a5819302c60bec0b040df87ba0fda025c3771b2d007e324838303a2097436c801f01be012a00fc6490706074412e86d90096007c19540ef8ce203aa074c3730e2e1b02071c3e50d850056296801481bf07f406f40e18416056206fc17702f6098c0d44077830a01da040c3e5010101ce21e807281b307d402440d587ca0c9a069c43d00061be41d840d187ca0c92020c423083e026c0208024819f09b42da40c584d6108c2e040bd8596065c02440bb8bae170a05bc19b02f102c6164808e8123035c06c80bb02f205ec0f981a8811f0b2c0bd408d833205e2043c14b02920262042c3f3068a0cb2041c245040901fe0c0807e8103000c37c86c280ff08cc0b786910afd01f61a3832c80f310f46cd407782b2157c2724075887636aa039c135076901c60a2807680db0b241f8405d829e1c8a02cc26304c1010e0d28305034500d616980bc80570b3c14b402386f2070c23b401d88a612ec228401b839a05ea00cc0d7018603bc05f401587d60c92008c247040900360a38149016e003403e801109f606ea006c023016e006400680e3028e052c0a480e51046097c20d814d0fde18540088501027a16fc24182bb002a242c22d82950bd21dcc3ba87150caa0e5c1ce81e711fa241c28e80f2802b003415d8019004602dc071814702960524072882304be05343f786150022140409e801508b2115c47e89010a32147c48380f30522041c26d8108802b004405b8019001a038c072801b0576120c2df8023028e052c0a4882304be106c30a813d060219ec25c8c2d04a218042bc857b120600540a3814b0292208c0a687ef03ca133c2618403014a01fa00dc149029a051c3f78397073a23f428c8906802b13ec01a400d8032051c0a480b70022005427d800d01c206ec03e8483029a1ff422e855900460b9420d86150a0204f400e835d072e00e438a84410ee62e7c2f180550a2a006a00ec019016e003407081470292004427d81bb00fa120c0a687fd08ba008c172825f083618544d6801d00ba051c0a687fd027a26dc1ce80c4803b051c0a681c70ff9003600c80b7029207940a687f105ca00340a38149016e004400a84fb037601f400c88f9090a05343f8855900460b9412f841b0c2a140409e801d0056250402182e903ce246428e851b126e0a6400d4043829204f4172814d0fe2051c47c8485005625041638071072e01b413e8936805707bc1ce8070803b02dc008801509f6006421a843300d230f200ac149003202dc01580e10022005422d84590036144c49b4015829a052400c80b7005603843f8801512820e740f7848500460b9412f841b0c2a079409e84b9021a062c0218082802b05340a48019016e00ac07087f1090a008c172825f0836185400885010986051c09e82f900f20074488805909721a5c38a82510d621dcc00a891903ce01d449b851900e6006c05885b70b72195c03e82c30c1614d4493401580f205340a487f105ca097c20d8501060e0c2c28d801b056624ac0ad80d5001600540d484eb126901d60a681490fe200ec1b3407380f214040a4851d0a3202c42f4801a80b3006405b802b01c2052400e8911029a1fc401182e504be18540088147072e0e4c1cd8937127224d428e84eb123201640f3807d058e01d4036401d802202dc00c80e100f205340a487f1090a008c172825f083618542618147027a0be40398397072624dc49c8519003602042db85b9003902060708149029a1fc409e82e5090a01e40398397126e146400d851d0162004c0f5850100da17a408c876f0dea034a03cc14908b6116400d8519126d01ce00981eb00e3)))) (q (q (ReplayFast.packedGroup 6 0x41c02486eb1a6a008437888588043003c1f38229075a20a431280b30b1203242fa8099013e014c15883d7024e0d7c20184990e5100560f2814f0432086c1108d31002a08f412280491a6616740838d2a802b053c1108d31043608640f28021002a08242ca82cf002e012200ac14f1a66167469580b7029e33ac00783e703ca00d4015817b00920b640e78deb011e04f46978d35018a17dc03380148043086c10c81e5005601a4024400180421ed410c821d0436000401f406984120bdc16580db0246035c099403f82a2053c69281e5005605ec02482cb041100d6015817b05ae0122000c7b5043a053c1108d3117e22fb40a88d25001e00041148243048a08046758d330f820f9c2c3874f0e8e190c32e86f70d3e02cc05a83b70766159406482b901ca12141e1841508ae0a5467d827b013600bc35d80fd19521c540388361007d00861058021006a0264166826502a2053c69282070592058c0a8814f1a4a07940c140358042082c0f28035031e028404c842900d2080c0b1816501ea08340c385c080d3082c12186050b8100d610580830042003c0a78d33059a08a41218ceb07ce161c3a7865d0dee02cc1d980c907f10086105820504160084041814f006a34cc0078229048633ac1f380638b0e1d3c32e86f7016604341d94059812205ea01ac20b0042063c01a818d02c500d60f2802704060a9c0444027847a07940ba40218416053c0a8811b1a49003e0108151029e003c692821700b20812010c151001e053c692821d02a2053c0078d250042079400f8206804305440a7800f1a4a18840a8800f029e3494164868a803f060c0b140158f121e342be878e801f05f40f28027001e00540cb801f009208f40368204803f00540cb80270042086c103820500a6026200ac02703ca053c03180350126012405e8015010a05dc0bc801f199a074469780af029e02f469980270042086c10386eb00a60aa469a809d0bee0f543f287b71a6216c42ae87e2803f00540bb81bf02f207940318027012601240a78035003e015c0ec84f91a5a086c02b8229029e33ac0f28049040e1bac24a8275055234d467d872d022e02e43cd866d0bae03fc698843100d1005601a814f1a4e025400a8176812b053c01a81e500c6009c0498049017a007c67586d909fa025205ec245078a020a00fc01f009d02560a78d331a6a333427c8d2d1a4e0fac0a786f301d20d942208ca9005e33ea00ac1bf006a053c69781790452090c1228ceb1a660fac00a83710a8611f2049c02b006a053c0bb81cd1a5e07d40fb8063004e00841148243048a33ac057814f1a66079400a84f309e2349c21583470b6231f40498d350bee1e3c3d080130f0d00561f584f309e20cc42cd801480c708f409b403583ca03ca007c17d001e00d40c6811900c5023e3e887b90afa1f52031c21d006a06340af4035843a0814103802700a6008404c400f82fa009c0078035048a020c00b806c806b16cc09f84270779005e122802a801f009c0f2800f048a020c2ca820905460b3c01a400f82fa009c0f28017001e023c036401f848601b2007c14f02fa007c69680171a56077c17b814f1a662fc45f68027004207940158243040233ac0318177039a003c0fb81f51a5e02bc2a287bf0fbe1f6c3d2879f045a17ec2cf82910241018e0ef814f17e22fb40f981ff03f2065463e806302a21e343e087af0fb61e9c06582b70a8a0a4435681c4803f13e400f408f847a0492036c02703ca025200fc017003e082404782090546009c0f28035809200ae0bc81f302f5007e0a78d2b002e053c11e80af1a5e34cc00f85f709f634d200fc14f00c61f8a00bc14f004e07941038205009e0b24675802b1a4e005c1b7832b065e007c36586eb19f600d402480bd09f601b205ec1cd02ee07fc1a0406d829e34bc057815d04fe04a40e58108803f053c69580bd029e34cc695814f1a6a081c27c8d2d003e0aa407c401f829e15c41558d30802f053c0158d27009e33ac1028207059209d46998d2b004e079406c8d35017a13e4696801f19f6125403681cd02ee08340ff834106fe03e412780cd002d03e62f682bd02e617c205ec14f1a6a081410382c91a6634bc05785f7017a1f8a06cc14f1a56172427d84fd0ae234b46978d310a8a16743e583030fb5007e0a7814308821b8c33884f501fe171466685f7003e34ba015c14f009e33ac6998d2b07d600ac06c40e785520a2a015c14f00560dcc666402b86de0814103804f004e079407381d10db213f427c80f90a8200ac08783c081f30b240ff806d0aae12fc1d5811c81cf053c1b88d2e81b30814114814f0a9602f62ce8d3107a215ca057c60d01ce126c1e04067814e1eea031c59d044234c2013c239025900860108239015d008603181e5004e0084121804f04120a8c03380bd02f50246165804880cf018c010804f043a024403180210312013a031c42308520ef2010c027019207940a785c103220654010819b19d634ac03183dd00ce081404ac20904360226058804880cf07940a78229047a091405980491a66197410d874f040e15fc0298d3107aa0282031c3bd065a02541ea8083040a099c0444027819207940bc823d048609140c5816b085217041ea83cf04ce018c1e08027065e0e840884027804e081c1e080f903ca0364024828b00ce0d34044815f0233) (q (ReplayFast.packedGroup 6 0xc37c8021061200ea010c021006e003407e8149028e009c21880fb184610ec1448c308043004c00680fd00061be4010814b0292026c18983c30986134c0d783dd009900de010814b0292026c189832a804301545d3803d002604640108b9101fa2e4c1f2809c804300f402a80c1099e130c2698021070e048c01c805b025a04640918037015205340a480c8807b0c74013803b0862051c0a4800d01f610ec1448c1e807703f46054037829a052c01b8127024900e60a4812101d200ec01c891c804f004c0018027007a1be40a4814b01fa03e4611403d87ba003408c8149029600bc010832d007a02a45c68107024500f61ee832f06de0034010802f02960534009814900ae1f9c3f480030dce2e3401e835480af130c269800d00620cbc1c5836f004200bc5c684d30992015c09284f906d9015e009803901b10156018800c804f03f40d583c31816004c079402586e60d5a006c0fd004e0f0c012800d0026046402a8c2f18462f741f380b680ab003408c80e5002602246d4804d8766302a013c00d099e03042618025080e04cc1dd8c070232003400980e5011e36443a18324804b078426180c1099e003407e840302960534026830706160474012819f09fa0c1c17c80c1049a130c185860d03aa021c2368055014e01bc02b8527004d029e26783070b660be4261860d0232029c20b8a731576284429384dd1885029e26783070b660be4261860d028e029c4c789a9134e149c2bd8c5a814f133c18385b30232052c054811101a6217426e8c4880ab04640a3814b00aa211c222408789a60c2c27d8552804f04640a3814b004e029a02bc11900ae2ffa037c119028e052c20b80ad0156215202bc23318b5015608c81470296111405680ab109d009e08c81470296032a012c4c301fa1324080800d0986030426780fd0806052c0a6804d06161c4c18381a9010e05e2006c0fd17b2302c02b84c30992112c27e843d001a0dbc00980da801b003406084cf09860c1c0a6814706160be40a5802500de07541228179004e1004026872903c206a2013c5cd0255009608c800d04ea004c21e8027174d004e09b8133001a021c09481e1029a015409b80570026052c0d58313004a046c0624137805e04a2099c4c3099203f4225401382920534094830b00aa078409983070296026c1898025033e004c094802f09fa015a099cba7005a04a60f08128825b03f4200412997de00245c640d981b20d52053c997014e222a093c03d0fd104960a68149029600dc413803b0fcd01560a6814900a9048e0928122806f05240a5882f029a052c43c80370fd504960a681470292049447e80370ffd04960a68147029200f401d87ee823b0c0417c828b0239048e0a681470292261c47880390ff504860a68149102a294401b894c823b003426184c90891046e18582f909fa00b40ec411981822ef2088c8af01522aea087c377020503060a3814b017e030400680878402021a064c7f5101200f440b40c183da133c26181470992052c064844b0892083c114824701820ffc1ee81ab17ee0f0c218814d0296302c1d886f11afa07840b78bef02fe01345b7410d9b5201c2084cd9100c5041e189809a81e703cc1d840ff81e60eda064c1470292052c06440558042015207ec14902960f4c04d40bd817a056207cc63f076903d61b8849e81e7000c37c40ef86ca013a074c14d0292201c01e87f281cb0f941f58c3881b70d6c06cc6e10115034e45788a90af622ca068c57f0a4201c2009c013182d032e05580ad1075015e261830109920be4145844f001900860f080208027130c269852300ae0e2c18582f903aa0c1c1808b6f04460ddc0e1814d0296221c406801313f900861858301036e06e401784fb0041032606083b90135008626184c9089e0082062c30706161cf205ec0590d0d00060008726812f000404b4075800201d205cc00105f9012e000804a80f3000403c40b78002034a039c00100e502060008080816b000420440b380021432057c0010859027600083a8812b00046d540938002365a048c0010d91023e00086228117000431340898002172a042c001061d01c60008d9e80db0004175406980022a42033c00109ad018e000871c80b3000431840038002000a029c0011b71013e0008d76807f00046d64027800203ba010c00d06020be4045401f87ae0f640284015859e0a2a007c4990805000600a8001029e0544692800f047209c40bc400f8002007c0a78d3302a2349400780271a4e00841ee83e7065a33ac33a84ed02b500860a8814f1a4a0004010801f1a66166c0078205009e08a40318cea804f0004010801f029e34cc5f88bed02a234942cd800f075a0c741f180270ab20814027822919d60d7c2c3854b0f661d3c369865d0dee034405a80b3076e0ecc20c8391090a095c22b87150d6a084a013c021003e16c4213842e8043007c13682210b62109c2158318803f07940a7815102c2007c69282450106082410d8059003e053c0a880171a4900060008020803f08740f2820702c20814164801e804305440a78d25002b087408d4001800208740c781e502c6059400a82030162083200ac191031a08740c78243004e12aa000c14f000200540108d3107b615ca010c015040a053c00a80831a661674695814f010634cc007824319d60f9c11e823903ca) (ReplayFast.packedGroup 6 0x1b7c0238d50804f0064057800701ba00a46448d3f067e0ce41958033003f0a1c1c08041004e007c0804029815e00640038c8901ba059c01480451aa2070c1bb8cef108a0704322868f0dbe0e9c1ab835d08be3532022c033008a046c0518d6c805303740148d5106ee0154677402982ce027c01980450052046c1988d691ad606040564019815e006421e83731b66012c00384fd191e10f403e8cf30146358a022c45f06960112051c0cd002501f61b981b2803313f402580971a8900466a88cef0386004c12380110416051400c8c8880bf01f4033403b83020e9c051803b0d2632241ee863d00be047a072c0771a99011e0e183731b2235f41ca86c1008e05c206dc36500f10346654800518f903361238018817b002465c409d88be321a03bc18100b202f4349808280c30f8c000400f8656003c24c84cb0715010e1f280fa80170184005403f87c603fa005c03f00ee002c68a83ad01d203ec68b400b80ee00fc0058d0b07a6010a03bcd15013a0334068803f19f6345c6878d130bae02dc686859d00ce018c042806d0dee1a94344869f029604cc2b18c73066201da068c03f01cd033601f80cd1a1502760728cfb006e344c63980b71a1a0614091409587ce216201fcd15007e002c06580951a1100fe005813f013a34540658cdf07ce02dc01f82290161025627e8d1100ce1b4c0838cde80df00240574061802e002a01ec03d00ce0dbc37b812b065d010e06580da807f34340688d12802b0d7401f831a8017341409f806f0016025405080431a1a33ec0c0807b045208241ef8161002a08fa021c4fd00c2004c2e6804281cf0f6c11081b50222039c2ba40e587b6015c05a409d87b608843a481b4812b00dc0a38cfa80ff070c112406f827e002c0378cfb0286345c09e8c7280df02dc27e806f00c3342466f83e500c101be27e8013048e17342cc83dd00c334240008d108087004412380610269002e682800b1a2900fe1e18094803b021434488490eca03e4092820b0452080c13a803f0b85002e079813f075a007467d80e50142044c005806f010a10ec03186350c4a010c03f80850c6a1d9c031862500da1a641d6807b044a08a40df806b19c6339c670880f0b3a0e241f181050a86160c1b7809d0bea1502035c0bf018600a420f806a80ff01c46d48181026e346a021c04318ea31e40948c7707c60604096885080df31ec6918d1d1a3e0f8c0c0811d00fe0cc46748029822e00a2005c00b02fe001c021806f0231052613a82028233348c68e81191a3d044e67d80e501e604fc0a480a1022601c46d48c7302970cfc099411398f6348c68f8287067e0f74089807f19d1052667d80e501e604fc050800b0086001c0bf83ad003a0524037c08508760494344822900de05620a4cd231a3e05fc091c1230159023e047871100e9039609f8cfb01e602dc0a18149087601c46d4813d01ca31d209ec13d0e6103961f180e50e160ec20a4c0871a3900a605f80c3093a00a2066cd9907a6375c06683bd07ea113a079cd1519f604fc1d684fd00c636440a3803701d203cc684414798e6050e042868902fe001c092849702b104fe0018d0a827b0f0c03a413787c62162099c12b065901be105820304ea01bc096c57d0b0228dc1868a3482570f7442c40db877e036c1de4129871e31da093c18100f504960bf807a82470cc4062408787c6021a04fc0d707b60c6c367809f055a0b72090c17f010a01ec3448229059a03e208ec1690e99046e19f8112808b01143a9411987c60ccc0b48702814308840da83db01420a9c16e831a822f1d4c08b870482271d4c3828113022f07f413181a08227030c05f83fb005103d61ae833101e9044610382c90409028e199840f014502460d482f51035021e048870b010d04361ef828a81db06b465d40cf9aae175c6a9409987c61b02030c0cf0b2900a606b8753005207f403081a105ea09a40768098816b088405a405180a205da083c3710c5d04061b4831481fb0ddc36d404b887a012a07dc43b01e103e60c2800702b100de19f8036816b0f6c05a4077800e01da079c7251a2103c608683b681d334241f18d0a81cb1ccc03340db8922101c262844e80ab070c02a402387d608cc01140d982fe060464540cb848602c61028209054602c401580ca81a7086c37540cb86220082007c32d001e0caa05fc0d7017d032606180d7002e01941a9831880b70e0402d4037806e0a1a062c32d006f00dc19540c187b2027a04dc3730079020e24b816e807308741038039040901f636986e50d8d005e0b08083048a005c104809b02f5013603e873107d20fb420e84730932013401340bb80e213d405d40b78e261ca419e8036816b15d410380a1055203c408940ad8b3a11ac03140ab86560cbc19d83fb004d02a61b280b4814f0bcc17f81d8813b348467282331a0d026e15182cb0041023e21d804e810f04243a6406f907201c2035c49d07fd019624e80bf06bd016e1bf802680af0dac18d400387a6000a02ac721022e08aa028c19503320082026c39f06920c5a01bc499062e0e7c01b4049883a0ffa01ec43b0125000e00183bc807736ec0b640038006019200fc003003d00d600180348073000c1134037800601aa013c00300a1008600180488027091c104400d887a013a001c003005e0032001c013023205240a5809b0786))) (q (q (ReplayFast.packedGroup 6 0x336a009c08f1ab9002e662800900b1001e27c8006800b001c00284f90016005c6a8400b800e005400284f90016004c00bc37100c601a46c886e106460cc418b835d0ef1004e65f800900be01540208cd8800b001405b8d3e800b00140268046800b002c05b80048017001c07b8057067a0f0c00580f7066213e400980631b220dc41914013805a017c66c400b9a9601d469f4007800e054c0118026800f002c01a801502ce006c0428635000e35646b08d4f1a86357c21d8043071e33c4114801d191a01ac05f80a3002604c4097810c800f002c0368685006a00540038d4d0302055c019802a800f0054005801b00da1a1401a8007004a06040ab80711b52018c6c880850c6a059c00b843b0052010c1c780530452008401680310076329406f80c28043008466440299a8e02ec13a81270452082200bcd4b198a00b466d8373002e03540518cf4804b35046ae843b01de014c0398cd4800f01b4342801b006e001c00d8025087600f4029802d024231b2012c1211925001e06c806d0d0a35746ad800719150086051806a801700d400a801b004200a439883c308be0d740388da9004a00c400584751a9e033c05680b28053011401f8031011e00a201fc02b0092019c37280631b2200fc3638cd6809300fc6a14021806a0084016802580ce00ac372804708be0d7409e802519b5011e09e8d4a804300b40234007800e10ec0104047802a00d4015804719ae017c6a1402b805634fa023c01b007f019c37280631b2200f4363803e807b01b43428d4b1a8e321c21d817f000e00860708020806b005400d8035007a01166a78d571aa632ec05680a8807b01bc01e8cc4806f03640ab8cbd18d2331466080f90876082c0104035802a02dc01680351a9a334c0c0807f1aa20484644801f867e0ce400f832a800b352c65c8d3f190e10ec002808b01121b846d480aa805333146498d17000a0152013cd61011e353a00ac00f0062050400a8d28804700e40078031028200b402783651951008603d80bb0452052200bcd671aae00a46a5400181220002007cccd002e003a00dc0a1005e02d200bc0171a4e00d401b8022802f026400180c8801f000c69440018006005c000802700360004052800f00fa349a007c4fd001d006e0008d29000234cc000800f016e00dc010802f008a006c63880791939006e19c8243003605e406281a9067609a4137805a808b00bc05a83e709fa02bc0228095045e1bc41b7832b0662011c0858c81000a32c2023cc7f000a32ba010c00f00020084013c0cb19d500861f384fd008d003e00780011999003e00080490042003c0178001004703440574021806e349a007c0010092349c000800b001e0cbc1b7813b018e34a469981d319d5003e00083dd1a5203f469740018006003c057800119a6017c00740018096002402f80170002008418e8027010e33740218cca80030c740138001005e008a000c0930002326a011c00b010e008a025c04b000e3222025c0070096021c00b8c6e8097005c025800709fa00a404d8c968097001c6478061192100ae02f8cd2801f02bc00780171a7e35240158007009601440138077005e04e403240778012023c6634051811e3252025c021190d00ae04f80bd19a2009c017800b00ce027437286f7019900866f580b104720082007c0af000e00dc6368037015e001c00784fd1912001c004803d18d600bc03b400f815e02dc00b8007009600ac0078c88809702bc05b80170056003c0048007191e012c028400f867e003c143405b8182016a01ac097017100ae01586d1048602340538035017d0336361810f07ce35c203ecd3500fa34a2064cd35013634a205cc02f001502b60768d4e815709cc3888358813f001c643405b80b602aa04ec04b19ed008606980208047019c37286f701c6008c67c409989fa0122049c3e307ca3282048c091010200b40378cba812334a4040c0310032002a03ec04319d5019605c8cec8057090c01586d0809301f469740278486005c06b802701860194024407d80fa0f4c18d80f5063101f6694807d00be333203ec3710062002c21e809280f300140574077812e31ea028cc69005e31ca023c14101e100ae015809102f1011665a8005190500fe0a18c6c804300840e68050801b054c006402784860322008cd29001b000c0088027007e009c00680e4804f01140038009002201dc023802d004e004203bc02d006231a4005833f0db901ce0168cbc80ab01e43888072808b01dc0068011005a32f402080db09f63562013c045004d011e0168cb8808b10f4020c031001500360088031015e00340088003007f0024019c02d1975003600580110066003201dc02d193d00ce21e8009006600b4013c4fd004e32fa006c00b007602dc006846f0dce008c04084fd19e500ee005843d006611bc01f808b0dce19bc011803b0026091c13a80eb022a02fc0a184fd191d00ee27e8d62806702dc006c00d02860d7404e4011815e0024008800b006600bc64c4033815e0044005820f0452002418f84fd005e32fa014c1090131009e1b8809280470dc40814011800600446698019887a005600a804e802300640578007191213f400c802702ce075c18e81dd00460dcc06e8d551aa2028c120801103861cb4329402386e600a46a88d4d0386008c01d8cee80530dcc22f835d06ae) (ReplayFast.packedGroup 2 0x2e00280030072002a006c02f1a09002e0008d388013017c667400780023492002c003007200140088005001a003c018801919f500160018039000a0054003806d010a1a1431a800b1a9a35440c0807f19a600b465d800901060562005c007000a00540098017005a023c0058066802f06040478d6500fe)) (q (ReplayFast.packedGroup 1 0xc0a98001000a00340058009001e054c040400d80de003465b400f800634ea006c0031a76019c372800f1a7a0034016810f199d003e00f805d1909) (ReplayFast.packedGroup 0 0x3000200e400280068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26558 : (runProg 6 (evenMask 217) (s26558,get4 s26558 0) p26558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h89 h98 h101 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s26558 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4779,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u89 Z1281 89),Z5339,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2237,Z6436,Z2237,Z2237⟩,Z3234⟩,⟨⟨Z377,Z4967,Z377,Z377⟩,⟨(R u89 Z1498 89),Z5551,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2403 48),Z6803,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨Z680,Z5066,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5784,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2734,Z7409,Z2734,Z2734⟩,Z3715⟩,⟨⟨Z993,Z5206,Z993,Z993⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,Z3018,Z3885⟩⟩,⟨⟨⟨Z187,Z4903,Z187,Z187⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5373,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2274 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4992,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5597,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2436 112),Z6930,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3527⟩,⟨⟨Z740,Z5100,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),Z5815,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2786 u114 114),Z7484,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3771⟩,⟨⟨Z1037,Z5247,Z1037,Z1037⟩,⟨(R u112 Z2061 112),Z6100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3066,Z4309⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4926,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u89 Z1399 89),Z5415,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u37 Z2315 37),Z6656,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3341⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5018,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5144,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1850,Z5853,Z1850,Z1850⟩,⟨(R Z2838 u115 115),(R (R Z7654 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3832⟩,⟨⟨Z1165,Z5270,Z1165,Z1165⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6270,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z3126 u53 53) u57 57),Z4541⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4942,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1440 96),Z5500,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2360 48),Z6704,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3432⟩,⟨⟨Z622,Z5046,Z622,Z622⟩,⟨(R u32 Z1628 32),Z5745,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2648,Z7298,Z2648,Z2648⟩,Z3665⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5184,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1928 37),(R (R Z5906 u21 21) u85 85),(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2965,(R (R Z7681 u21 21) u85 85),Z2965,Z2965⟩,Z3867⟩,⟨⟨(R u32 Z1206 32),Z5298,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2202,Z6328,Z2202,Z2202⟩,Z3176,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4807,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5346,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2241,(R (R Z6460 u21 21) u85 85),Z2241,Z2241⟩,Z3260⟩,⟨⟨Z398,Z4972,Z398,Z398⟩,⟨(R u89 Z1511 89),Z5562,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2408 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨Z695,Z5070,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5793,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2754,(R (R Z7425 u21 21) u85 85),Z2754,Z2754⟩,Z3733⟩,⟨⟨Z1014,Z5214,Z1014,Z1014⟩,⟨(R Z2026 u101 101),Z6046,(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R (R Z3025 u51 51) u57 57),Z4073⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4907,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,Z5379,Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z6584,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨Z519,Z4996,Z519,Z519⟩,⟨(R u96 Z1549 96),Z5628,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3533⟩,⟨⟨Z744,Z5110,Z744,Z744⟩,⟨Z1796,Z5828,Z1796,Z1796⟩,⟨Z2797,(R (R Z7505 u21 21) u85 85),Z2797,Z2797⟩,Z3794⟩,⟨⟨Z1041,Z5257,Z1041,Z1041⟩,⟨(R u112 Z2073 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4361⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4930,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1403,Z5453,Z1403,Z1403⟩,⟨(R Z2342 u101 101),Z6666,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3388⟩,⟨⟨Z565,Z5028,Z565,Z565⟩,⟨(R u96 Z1599 96),Z5720,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5152,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1856 98),Z5864,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2864,(R (R Z7658 u21 21) u85 85),Z2864,Z2864⟩,Z3852⟩,⟨⟨Z1173,Z5275,Z1173,Z1173⟩,⟨(R (R Z2161 u10 10) u34 34),Z6278,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,(R u117 Z3140 117),Z4633⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4946,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u96 Z1450 96),Z5505,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2364 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5054,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z5750,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2672,Z7306,Z2672,Z2672⟩,Z3672⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨(R u98 Z1968 98),Z5951,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2985,Z7776,Z2985,Z2985⟩,Z3873⟩,⟨⟨(R u32 Z1216 32),Z5304,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2208,Z6344,Z2208,Z2208⟩,Z3182,Z4736⟩⟩⟩,⟨⟨⟨⟨Z154,Z4854,Z154,Z154⟩,⟨(R (R Z1330 u10 10) u25 25),Z5357,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2249 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z497 74),Z4976,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1521 32),Z5578,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2428 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨(R u74 Z715 74),Z5077,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z5807,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u117 Z2764 117),(R (R Z7430 u21 21) u85 85),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3760⟩,⟨⟨Z1018,Z5224,Z1018,Z1018⟩,⟨(R u48 Z2035 48),Z6066,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3044,Z4185⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4913,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1379,Z5393,Z1379,Z1379⟩,⟨Z2295,Z6598,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5000,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5671,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2463 48),Z6956,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3564⟩,⟨⟨Z767,Z5133,Z767,Z767⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨(R u117 Z2817 117),(R (R Z7509 u21 21) u85 85),(R u117 Z2817 117),(R u117 Z2817 117)⟩,Z3821⟩,⟨⟨(R Z1119 u21 21),Z5261,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6152,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3101,Z4417⟩⟩,⟨⟨⟨Z289,Z4934,Z289,Z289⟩,⟨(R u32 Z1414 32),Z5473,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2346 u101 101),Z6676,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3395⟩,⟨⟨(R Z588 u10 10),Z5032,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),Z5727,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5161,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1873 37),Z5868,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2887,(R (R Z7669 u21 21) u85 85),Z2887,Z2887⟩,Z3858⟩,⟨⟨Z1193,Z5283,Z1193,Z1193⟩,⟨(R u98 Z2170 98),Z6290,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u117 Z3151 117),Z4681⟩⟩,⟨⟨⟨Z353,Z4950,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5516,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2378 112),Z6765,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨(R u69 Z652 69),Z5058,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u32 Z1642 32),Z5758,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7338 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3699⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5195,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1989 37),(R (R Z5984 u21 21) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7792,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3877⟩,⟨⟨(R u96 Z1229 96),Z5309,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2214,(R (R Z6355 u21 21) u85 85),Z2214,Z2214⟩,Z3208,Z4757⟩⟩⟩,⟨⟨⟨⟨Z161,Z4875,Z161,Z161⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5367,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2260 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4981,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5583,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2432 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨Z736,Z5091,Z736,Z736⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5811,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2774,Z7454,Z2774,Z2774⟩,Z3764⟩,⟨⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R u48 Z2047 48),Z6084,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3051 u115 115) u121 121),Z4241⟩⟩,⟨⟨⟨Z262,Z4922,Z262,Z262⟩,⟨(R u89 Z1388 89),Z5410,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2311,Z6646,Z2311,Z2311⟩,Z3333⟩,⟨⟨Z545,Z5006,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5694,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨Z774,Z5140,Z774,Z774⟩,⟨(R u98 Z1845 98),Z5837,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u117 Z2827 117),(R (R Z7569 u21 21) u85 85),(R u117 Z2827 117),(R u117 Z2827 117)⟩,Z3828⟩,⟨⟨(R Z1143 u85 85),Z5265,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,Z3108,Z4489⟩⟩,⟨⟨⟨Z308,Z4938,Z308,Z308⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2350 48),Z6692,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3425⟩,⟨⟨(R u74 Z594 74),Z5036,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1607 96),Z5733,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2628,(R (R Z7114 u21 21) u85 85),Z2628,Z2628⟩,Z3656⟩,⟨⟨(R Z907 u50 50),Z5173,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5872,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2946,(R (R Z7673 u21 21) u85 85),Z2946,Z2946⟩,Z3862⟩,⟨⟨(R Z1198 u85 85),Z5290,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z6302 u21 21) u85 85),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3165,Z4701⟩⟩,⟨⟨⟨Z359,Z4957,Z359,Z359⟩,⟨Z1482,Z5540,Z1482,Z1482⟩,⟨(R u112 Z2389 112),Z6790,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩,⟨⟨(R u69 Z664 69),Z5062,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1646 96),Z5765,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 (R u113 Z2708 113) 117),Z7393,(R u117 (R u113 Z2708 113) 117),(R u117 (R u113 Z2708 113) 117)⟩,Z3706⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5199,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,Z2999,Z3881⟩,⟨⟨(R u96 Z1238 96),Z5327,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2230,(R (R Z6404 u21 21) u85 85),Z2230,Z2230⟩,Z3228,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z4783,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5342,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,Z3235⟩,⟨⟨Z378,Z4968,Z378,Z378⟩,⟨(R u89 Z1499 89),Z5555,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2404 48),Z6805,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3465⟩,⟨⟨(R Z692 u10 10),Z5067,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1651 96),Z5785,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2748,Z7410,Z2748,Z2748⟩,Z3716⟩,⟨⟨Z999,Z5211,Z999,Z999⟩,⟨Z2022,Z6026,Z2022,Z2022⟩,(R (R Z3020 u51 51) u57 57),Z3886⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4904,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5374,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2275 112),Z6574,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4993,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1546 96),Z5603,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2437 112),Z6932,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨Z741,Z5101,Z741,Z741⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5816,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2787,Z7487,Z2787,Z2787⟩,Z3773⟩,⟨⟨Z1038,Z5253,Z1038,Z1038⟩,⟨(R u112 Z2064 112),Z6108,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3067,Z4333⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4927,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u89 Z1400 89),Z5416,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2318,Z6658,Z2318,Z2318⟩,Z3378⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5019,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z5706,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5145,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z5859,Z1851,Z1851⟩,⟨Z2840,(R (R Z7655 u21 21) u85 85),Z2840,Z2840⟩,Z3842⟩,⟨⟨Z1167,Z5271,Z1167,Z1167⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57),Z4601⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4943,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u96 Z1444 96),Z5501,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2361 48),Z6708,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z628,Z5050,Z628,Z628⟩,⟨(R u32 Z1629 32),Z5746,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7301,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3666⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5185,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1932 37),Z5930,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7683 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3868⟩,⟨⟨(R u32 Z1209 32),Z5299,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,Z6332,Z2203,Z2203⟩,Z3179,Z4725⟩⟩⟩,⟨⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,⟨Z2242,(R (R Z6466 u21 21) u85 85),Z2242,Z2242⟩,Z3261⟩,⟨⟨Z403,Z4973,Z403,Z403⟩,⟨(R Z1516 u85 85),Z5563,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2409 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨(R Z697 u10 10),Z5071,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z5794,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7427 u21 21) u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3756⟩,⟨⟨Z1015,Z5217,Z1015,Z1015⟩,⟨(R Z2027 u101 101),Z6048,(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3031,Z4105⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4910,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1368,Z5380,Z1368,Z1368⟩,⟨(R u112 Z2285 112),Z6588,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨Z522,Z4997,Z522,Z522⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2459 48),Z6950,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3536⟩,⟨⟨Z748,Z5116,Z748,Z748⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5830,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2807,(R (R Z7506 u21 21) u85 85),Z2807,Z2807⟩,Z3799⟩,⟨⟨Z1095,Z5258,Z1095,Z1095⟩,⟨(R u112 Z2076 112),Z6136,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078,Z4389⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4931,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨(R Z2343 u101 101),Z6668,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3392⟩,⟨⟨Z573,Z5029,Z573,Z573⟩,⟨(R u96 Z1600 96),Z5721,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),Z7066,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5156,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1860 98),Z5865,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2865,(R (R Z7659 u21 21) u85 85),Z2865,Z2865⟩,Z3854⟩,⟨⟨Z1180,Z5276,Z1180,Z1180⟩,⟨(R (R Z2162 u10 10) u34 34),Z6282,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3141,Z4637⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4947,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1451 96),Z5506,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2375 112),Z6730,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5055,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1635 32),Z5751,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2673,(R (R Z7308 u21 21) u85 85),Z2673,Z2673⟩,Z3675⟩,⟨⟨(R Z957 u3 3),Z5192,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u98 Z1969 98),Z5956,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2988,Z7779,Z2988,Z2988⟩,Z3874⟩,⟨⟨(R u32 Z1218 32),Z5305,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2209,Z6348,Z2209,Z2209⟩,Z3184,Z4742⟩⟩⟩,⟨⟨⟨⟨Z158,Z4863,Z158,Z158⟩,⟨(R (R Z1331 u10 10) u25 25),Z5358,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u48 Z2254 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z498 74),Z4977,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1522 32),Z5579,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2429 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z721,Z5078,Z721,Z721⟩,⟨(R u98 Z1749 98),Z5808,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u117 Z2768 117),(R (R Z7431 u21 21) u85 85),(R u117 Z2768 117),(R u117 Z2768 117)⟩,Z3761⟩,⟨⟨Z1019,Z5225,Z1019,Z1019⟩,⟨(R u48 Z2039 48),Z6074,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3046 u115 115) u121 121),Z4205⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z4916,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨Z1380,Z5394,Z1380,Z1380⟩,⟨Z2302,Z6632,Z2302,Z2302⟩,Z3327⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5001,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,Z5679,Z1572,Z1572⟩,⟨(R u48 Z2465 48),Z6957,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩,⟨⟨Z771,Z5137,Z771,Z771⟩,⟨Z1828,Z5834,Z1828,Z1828⟩,⟨Z2821,(R (R Z7510 u21 21) u85 85),Z2821,Z2821⟩,Z3823⟩,⟨⟨Z1121,Z5262,Z1121,Z1121⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6156,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3103,Z4445⟩⟩,⟨⟨⟨Z293,Z4935,Z293,Z293⟩,⟨(R u32 Z1419 32),Z5476,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2347 u101 101),Z6680,(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3397⟩,⟨⟨Z590,Z5033,Z590,Z590⟩,⟨(R u96 Z1604 96),Z5728,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨Z883,Z5163,Z883,Z883⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5869,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2890,(R (R Z7670 u21 21) u85 85),Z2890,Z2890⟩,Z3859⟩,⟨⟨(R Z1195 u85 85),Z5284,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6294,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,(R Z3154 u121 121),Z4685⟩⟩,⟨⟨⟨Z354,Z4951,Z354,Z354⟩,⟨(R u96 Z1458 96),Z5526,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩,⟨⟨(R u69 Z653 69),Z5059,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1643 96),Z5759,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7339 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3701⟩,⟨⟨Z967,Z5196,Z967,Z967⟩,⟨(R u37 Z1990 37),Z6004,(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R (R Z2996 u114 114) u121 121),Z3878⟩,⟨⟨(R u96 Z1232 96),Z5310,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,(R (R Z6356 u21 21) u85 85),Z2217,Z2217⟩,Z3210,Z4760⟩⟩⟩,⟨⟨⟨⟨Z184,Z4879,Z184,Z184⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5368,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2261 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4983,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5584,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),Z6897,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3512⟩,⟨⟨Z737,Z5093,Z737,Z737⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5812,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2775,Z7455,Z2775,Z2775⟩,Z3765⟩,⟨⟨Z1025,Z5236,Z1025,Z1025⟩,⟨(R u48 Z2048 48),Z6092,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3052,Z4245⟩⟩,⟨⟨⟨Z263,Z4923,Z263,Z263⟩,⟨(R u89 Z1390 89),Z5411,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u37 Z2312 37),Z6648,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3335⟩,⟨⟨Z548,Z5007,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5695,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2472 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3595⟩,⟨⟨Z775,Z5141,Z775,Z775⟩,⟨(R u98 Z1846 98),Z5846,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u117 Z2828 117),(R (R Z7571 u21 21) u85 85),(R u117 Z2828 117),(R u117 Z2828 117)⟩,Z3829⟩,⟨⟨(R Z1145 u85 85),Z5266,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6168,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3109,Z4509⟩⟩,⟨⟨⟨Z309,Z4939,Z309,Z309⟩,⟨(R u32 Z1430 32),Z5484,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2351 48),Z6694,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨Z616,Z5042,Z616,Z616⟩,⟨(R u96 Z1608 96),Z5738,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2645,(R (R Z7117 u21 21) u85 85),Z2645,Z2645⟩,Z3658⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5879,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2958,(R (R Z7675 u21 21) u85 85),Z2958,Z2958⟩,Z3863⟩,⟨⟨Z1199,Z5291,Z1199,Z1199⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z6304 u21 21) u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3166,Z4709⟩⟩,⟨⟨⟨Z360,Z4958,Z360,Z360⟩,⟨(R (R Z1487 u21 21) u25 25),Z5541,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2390 112),Z6792,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨(R Z667 u73 73),Z5063,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1647 96),Z5767,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u117 (R u113 Z2712 113) 117),(R (R Z7399 u21 21) u85 85),(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,Z3708⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5201,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1997,Z6016,Z1997,Z1997⟩,Z3005,Z3882⟩,⟨⟨(R u96 Z1242 96),Z5330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2233,Z6424,Z2233,Z2233⟩,Z3229,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5344,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2239,Z6444,Z2239,Z2239⟩,Z3236⟩,⟨⟨Z379,Z4969,Z379,Z379⟩,⟨(R u89 Z1504 89),Z5558,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2405 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488⟩,⟨⟨(R Z693 u10 10),Z5068,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1652 96),Z5788,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,(R (R Z7411 u21 21) u85 85),Z2749,Z2749⟩,Z3719⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R Z2024 u101 101),Z6040,(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R (R Z3021 u51 51) u57 57),Z4033⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4905,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5375,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2279 112),Z6580,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨Z512,Z4994,Z512,Z512⟩,⟨(R u96 Z1547 96),Z5608,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2456 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3530⟩,⟨⟨Z742,Z5103,Z742,Z742⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5819,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2795,(R (R Z7489 u21 21) u85 85),Z2795,Z2795⟩,Z3774⟩,⟨⟨Z1039,Z5254,Z1039,Z1039⟩,⟨(R u112 Z2065 112),Z6120,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3068,Z4353⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4928,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u89 Z1401 89),Z5417,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2327,Z6660,Z2327,Z2327⟩,Z3384⟩,⟨⟨(R Z563 u67 67),Z5020,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),Z5707,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5146,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1852,Z5862,Z1852,Z1852⟩,⟨Z2841,(R (R Z7656 u21 21) u85 85),Z2841,Z2841⟩,Z3847⟩,⟨⟨(R Z1170 u21 21),Z5272,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2158 u10 10) u34 34),Z6274,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R (R Z3131 u53 53) u57 57),Z4605⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4944,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1445 96),Z5502,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2362 48),Z6710,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨Z634,Z5051,Z634,Z634⟩,⟨(R u32 Z1631 32),Z5748,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7303,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3668⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5186,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1934 37),Z5942,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7684 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3869⟩,⟨⟨(R u32 Z1212 32),Z5302,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2204,Z6336,Z2204,Z2204⟩,Z3180,Z4729⟩⟩⟩,⟨⟨⟨⟨Z152,Z4818,Z152,Z152⟩,⟨Z1325,Z5353,Z1325,Z1325⟩,⟨(R u48 Z2243 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3262⟩,⟨⟨Z404,Z4974,Z404,Z404⟩,⟨Z1519,Z5564,Z1519,Z1519⟩,⟨(R u48 Z2410 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨(R u74 Z702 74),Z5072,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1656 96),Z5795,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7428 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3758⟩,⟨⟨Z1016,Z5221,Z1016,Z1016⟩,⟨Z2028,(R (R Z6054 u21 21) u85 85),Z2028,Z2028⟩,Z3032,Z4109⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4911,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1370,Z5381,Z1370,Z1370⟩,⟨(R u112 Z2286 112),Z6592,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3324⟩,⟨⟨Z531,Z4998,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),Z6952,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3540⟩,⟨⟨Z749,Z5122,Z749,Z749⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5831,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7507 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3810⟩,⟨⟨Z1114,Z5259,Z1114,Z1114⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,Z3080,Z4405⟩⟩,⟨⟨⟨Z287,Z4932,Z287,Z287⟩,⟨Z1411,Z5459,Z1411,Z1411⟩,⟨Z2344,Z6670,Z2344,Z2344⟩,Z3393⟩,⟨⟨Z574,Z5030,Z574,Z574⟩,⟨(R u96 Z1601 96),Z5723,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5157,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1863,Z5866,Z1863,Z1863⟩,⟨Z2866,(R (R Z7667 u21 21) u85 85),Z2866,Z2866⟩,Z3855⟩,⟨⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z2168,Z6284,Z2168,Z2168⟩,(R u117 Z3146 117),Z4641⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4948,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1452 96),Z5507,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2376 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨(R u69 Z646 69),Z5056,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1636 32),Z5752,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2674,(R (R Z7334 u21 21) u85 85),Z2674,Z2674⟩,Z3677⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5193,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1974 u101 101),Z5966,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2991,Z7780,Z2991,Z2991⟩,Z3875⟩,⟨⟨(R u32 Z1219 32),Z5306,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2210,(R (R Z6353 u21 21) u85 85),Z2210,Z2210⟩,Z3206,Z4750⟩⟩⟩,⟨⟨⟨⟨Z159,Z4868,Z159,Z159⟩,⟨(R Z1333 u10 10),Z5362,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2255 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z501 74),Z4978,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),Z5581,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2430 112),Z6855,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨Z724,Z5080,Z724,Z724⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5809,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u117 Z2769 117),(R (R Z7432 u21 21) u85 85),(R u117 Z2769 117),(R u117 Z2769 117)⟩,Z3762⟩,⟨⟨Z1021,Z5227,Z1021,Z1021⟩,⟨(R u48 Z2044 48),Z6076,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3047 u115 115) u121 121),Z4221⟩⟩,⟨⟨⟨Z247,Z4920,Z247,Z247⟩,⟨(R Z1381 u25 25),Z5403,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2305,Z6636,Z2305,Z2305⟩,Z3328⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5002,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5686,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2466 48),Z6958,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3569⟩,⟨⟨Z772,Z5138,Z772,Z772⟩,⟨Z1843,Z5835,Z1843,Z1843⟩,⟨Z2822,(R (R Z7511 u21 21) u85 85),Z2822,Z2822⟩,Z3826⟩,⟨⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6160,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3104,Z4457⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4936,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z5478,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2348,Z6686,Z2348,Z2348⟩,Z3399⟩,⟨⟨(R Z591 u10 10),Z5034,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),Z5730,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨Z894,Z5164,Z894,Z894⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5870,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2891,(R (R Z7671 u21 21) u85 85),Z2891,Z2891⟩,Z3860⟩,⟨⟨(R Z1196 u85 85),Z5287,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2172 74),Z6296,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3158,Z4689⟩⟩,⟨⟨⟨Z356,Z4952,Z356,Z356⟩,⟨Z1466,Z5534,Z1466,Z1466⟩,⟨(R u112 Z2386 112),Z6784,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨(R u69 Z658 69),Z5060,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1644 96),Z5760,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2679 u115 115),(R (R Z7342 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3703⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5197,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u37 Z1992 37),Z6008,(R u37 Z1992 37),(R u37 Z1992 37)⟩,(R (R Z2997 u114 114) u121 121),Z3879⟩,⟨⟨(R u96 Z1235 96),Z5312,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2226,Z6380,Z2226,Z2226⟩,Z3211,Z4762⟩⟩⟩,⟨⟨⟨⟨Z185,Z4900,Z185,Z185⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5371,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2269 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4985,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5585,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2434 112),Z6918,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3514⟩,⟨⟨Z738,Z5094,Z738,Z738⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨Z2776,Z7460,Z2776,Z2776⟩,Z3767⟩,⟨⟨Z1031,Z5237,Z1031,Z1031⟩,⟨(R u48 Z2050 48),Z6096,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3054,Z4249⟩⟩,⟨⟨⟨Z267,Z4924,Z267,Z267⟩,⟨(R u89 Z1397 89),Z5413,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u37 Z2313 37),Z6650,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3337⟩,⟨⟨Z557,Z5013,Z557,Z557⟩,⟨(R u32 Z1577 32),Z5697,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩,⟨⟨Z777,Z5142,Z777,Z777⟩,⟨(R u98 Z1847 98),Z5849,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u117 Z2829 117),(R (R Z7574 u21 21) u85 85),(R u117 Z2829 117),(R u117 Z2829 117)⟩,Z3830⟩,⟨⟨Z1147,Z5267,Z1147,Z1147⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6246 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3115,Z4529⟩⟩,⟨⟨⟨Z310,Z4940,Z310,Z310⟩,⟨(R u32 Z1431 32),Z5485,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2352 48),Z6696,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3428⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨Z1624,Z5743,Z1624,Z1624⟩,⟨Z2646,Z7172,Z2646,Z2646⟩,Z3660⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5178,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1924,Z5883,Z1924,Z1924⟩,⟨Z2959,(R (R Z7677 u21 21) u85 85),Z2959,Z2959⟩,Z3864⟩,⟨⟨(R Z1200 u85 85),Z5293,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,Z3167,Z4713⟩⟩,⟨⟨⟨Z366,Z4965,Z366,Z366⟩,⟨(R (R Z1488 u21 21) u25 25),Z5543,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2401,(R (R Z6794 u21 21) u85 85),Z2401,Z2401⟩,Z3458⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5781,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u117 (R u113 Z2718 113) 117),Z7402,(R u117 (R u113 Z2718 113) 117),(R u117 (R u113 Z2718 113) 117)⟩,Z3710⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨Z2002,Z6018,Z2002,Z2002⟩,Z3006,Z3883⟩,⟨⟨(R u96 Z1244 96),Z5332,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,Z3232,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5345,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2240,(R (R Z6458 u21 21) u85 85),Z2240,Z2240⟩,Z3248⟩,⟨⟨Z380,Z4971,Z380,Z380⟩,⟨(R u89 Z1505 89),Z5561,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2407 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨(R Z694 u10 10),Z5069,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1653 96),Z5792,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2750,Z7419,Z2750,Z2750⟩,Z3724⟩,⟨⟨Z1010,Z5213,Z1010,Z1010⟩,⟨(R Z2025 u101 101),Z6044,(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R (R Z3023 u51 51) u57 57),Z4045⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4906,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5376,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2280 112),Z6582,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨Z518,Z4995,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),Z6946,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3531⟩,⟨⟨Z743,Z5104,Z743,Z743⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5824,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R (R Z7503 u21 21) u85 85),Z2796,Z2796⟩,Z3793⟩,⟨⟨Z1040,Z5255,Z1040,Z1040⟩,⟨(R u112 Z2067 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3075,Z4357⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4929,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u89 Z1402 89),Z5442,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2333,Z6664,Z2333,Z2333⟩,Z3385⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5021,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),Z5712,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),Z7008,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5147,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,Z5863,Z1854,Z1854⟩,⟨Z2856,(R (R Z7657 u21 21) u85 85),Z2856,Z2856⟩,Z3850⟩,⟨⟨(R Z1172 u21 21),Z5274,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2159 u10 10),Z6276,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u117 Z3133 117),Z4613⟩⟩,⟨⟨⟨Z336,Z4945,Z336,Z336⟩,⟨(R u96 Z1446 96),Z5503,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2363 48),Z6712,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5053,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z5749,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2671,Z7304,Z2671,Z2671⟩,Z3670⟩,⟨⟨Z936,Z5187,Z936,Z936⟩,⟨(R Z1950 u34 34),Z5943,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2984,(R (R Z7687 u21 21) u85 85),Z2984,Z2984⟩,Z3870⟩,⟨⟨(R u32 Z1215 32),Z5303,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2205,Z6340,Z2205,Z2205⟩,Z3181,Z4733⟩⟩⟩,⟨⟨⟨⟨Z153,Z4848,Z153,Z153⟩,⟨(R (R Z1328 u10 10) u25 25),Z5356,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2248 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨Z405,Z4975,Z405,Z405⟩,⟨(R u32 Z1520 32),Z5565,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2411 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨(R u74 Z714 74),Z5074,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1657 96),Z5801,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u117 Z2763 117),(R (R Z7429 u21 21) u85 85),(R u117 Z2763 117),(R u117 Z2763 117)⟩,Z3759⟩,⟨⟨Z1017,Z5223,Z1017,Z1017⟩,⟨(R Z2029 u101 101),(R (R Z6056 u21 21) u85 85),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3035,Z4117⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4912,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1377,Z5389,Z1377,Z1377⟩,⟨(R u112 Z2287 112),Z6594,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3325⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4999,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),Z6953,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3542⟩,⟨⟨Z761,Z5127,Z761,Z761⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5832,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7508 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3820⟩,⟨⟨(R Z1116 u21 21),Z5260,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2084,Z6148,Z2084,Z2084⟩,Z3099,Z4409⟩⟩,⟨⟨⟨Z288,Z4933,Z288,Z288⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨(R Z2345 u101 101),Z6672,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3394⟩,⟨⟨(R Z586 u10 10),Z5031,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1602 96),Z5724,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,Z5867,Z1869,Z1869⟩,⟨Z2867,(R (R Z7668 u21 21) u85 85),Z2867,Z2867⟩,Z3856⟩,⟨⟨Z1192,Z5281,Z1192,Z1192⟩,⟨(R u74 Z2169 74),Z6288,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3147,Z4645⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4949,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z5508,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2377 112),Z6746,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨Z647,Z5057,Z647,Z647⟩,⟨(R u32 Z1638 32),Z5757,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7336 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3680⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5194,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1977,(R (R Z5982 u21 21) u85 85),Z1977,Z1977⟩,⟨(R (R Z2993 u114 114) u121 121),Z7781,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3876⟩,⟨⟨(R u32 Z1221 32),Z5307,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2212,(R (R Z6354 u21 21) u85 85),Z2212,Z2212⟩,Z3207,Z4751⟩⟩⟩,⟨⟨⟨⟨Z160,Z4870,Z160,Z160⟩,⟨(R u89 Z1335 89),Z5366,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2259 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z504 74),Z4979,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1530 32),Z5582,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2431 112),Z6883,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3509⟩,⟨⟨Z735,Z5083,Z735,Z735⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5810,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u117 Z2770 117),(R (R Z7433 u21 21) u85 85),(R u117 Z2770 117),(R u117 Z2770 117)⟩,Z3763⟩,⟨⟨Z1022,Z5229,Z1022,Z1022⟩,⟨(R u48 Z2045 48),Z6080,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3050 u115 115),Z4237⟩⟩,⟨⟨⟨Z261,Z4921,Z261,Z261⟩,⟨(R Z1383 u25 25),Z5409,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u37 Z2310 37),Z6640,(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3331⟩,⟨⟨Z544,Z5004,Z544,Z544⟩,⟨(R u32 Z1574 32),Z5692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2467 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3572⟩,⟨⟨Z773,Z5139,Z773,Z773⟩,⟨(R Z1844 u34 34),Z5836,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2823,Z7551,Z2823,Z2823⟩,Z3827⟩,⟨⟨(R Z1142 u85 85),Z5264,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6164,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3105,Z4465⟩⟩,⟨⟨⟨Z300,Z4937,Z300,Z300⟩,⟨(R u32 Z1425 32),Z5479,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2349 48),Z6688,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨(R u74 Z593 74),Z5035,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1606 96),Z5731,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7113 u21 21) u85 85),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3654⟩,⟨⟨(R Z906 u50 50),Z5167,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5871,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2892,(R (R Z7672 u21 21) u85 85),Z2892,Z2892⟩,Z3861⟩,⟨⟨(R Z1197 u85 85),Z5288,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6300,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3163,Z4693⟩⟩,⟨⟨⟨Z357,Z4956,Z357,Z357⟩,⟨Z1476,Z5537,Z1476,Z1476⟩,⟨(R u112 Z2387 112),Z6787,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3454⟩,⟨⟨(R u69 Z659 69),Z5061,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1645 96),Z5764,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2680 u114 114),Z7366,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3704⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5198,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u37 Z1993 37),Z6012,(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R Z2998 u114 114),Z3880⟩,⟨⟨(R u96 Z1236 96),Z5323,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2229,(R (R Z6402 u21 21) u85 85),Z2229,Z2229⟩,Z3222,Z4763⟩⟩⟩,⟨⟨⟨⟨Z186,Z4901,Z186,Z186⟩,⟨(R u89 Z1342 89),Z5372,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2273 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4991,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5586,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2435 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3515⟩,⟨⟨Z739,Z5097,Z739,Z739⟩,⟨(R (R Z1786 u33 33) u51 51),Z5814,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2780,Z7478,Z2780,Z2780⟩,Z3769⟩,⟨⟨Z1036,Z5242,Z1036,Z1036⟩,⟨(R u112 Z2058 112),Z6098,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3061,Z4297⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4925,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u89 Z1398 89),Z5414,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2314,Z6652,Z2314,Z2314⟩,Z3339⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5016,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z5702,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5143,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1848 98),Z5852,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2833,(R (R Z7653 u21 21) u85 85),Z2833,Z2833⟩,Z3831⟩,⟨⟨Z1148,Z5268,Z1148,Z1148⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6248 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3121,Z4537⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4941,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z5499,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2359 48),Z6698,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3430⟩,⟨⟨Z621,Z5044,Z621,Z621⟩,⟨(R u32 Z1627 32),Z5744,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2647,(R (R Z7295 u21 21) u85 85),Z2647,Z2647⟩,Z3663⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5183,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u37 Z1927 37),Z5895,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2962,(R (R Z7679 u21 21) u85 85),Z2962,Z2962⟩,Z3866⟩,⟨⟨Z1201,Z5297,Z1201,Z1201⟩,⟨Z2193,Z6322,Z2193,Z2193⟩,Z3175,Z4717⟩⟩,⟨⟨⟨Z372,Z4966,Z372,Z372⟩,⟨(R Z1489 u25 25),Z5550,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2402 48),Z6800,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨(R u96 Z1649 96),Z5782,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 (R (R Z2731 u85 85) u101 101) 117),Z7404,(R u117 (R (R Z2731 u85 85) u101 101) 117),(R u117 (R (R Z2731 u85 85) u101 101) 117)⟩,Z3712⟩,⟨⟨Z992,Z5205,Z992,Z992⟩,⟨Z2009,Z6020,Z2009,Z2009⟩,Z3009,Z3884⟩,⟨⟨(R u96 Z1245 96),Z5337,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2236,Z6434,Z2236,Z2236⟩,Z3233,Z4775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26558 ok26558)
