import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 901158) (lf 57349)) (node (lf 720663361889681550) (lf 1144016570873266234) (lf 135247849963570) (lf 720663361889681550)) (node (lf 855787295642878112) (lf 9372026949020989390894) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 778321) (lf 1062924286098194440) (lf 778321) (lf 778321))) (node (node (lf 1812062219) (lf 3219847) (lf 891795194289373206) (lf 1812062219)) (node (lf 4094009357) (lf 8043483056850111528976) (lf 4094009357) (lf 4094009357)) (node (lf 113813212455051) (lf 738668412871671822) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826438094895) (lf 7305586270103599759372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837190414786698) (lf 981874339165716504) (lf 882790196742488090) (lf 927837190414786698)) (node (lf 64325524299813) (lf 7822257240352062128152) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 90162503909409) (lf 7583965201) (lf 7583965201)) (node (lf 140204578660539) (lf 82472901722126) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161576584) (lf 837764099630121004) (lf 111055640870950) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 972895731106496662) (lf 1126035157578367094) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490065) (lf 882783599672721422) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 13154238532) (lf 2483101701)) (node (lf 29139809902597) (lf 963882481382768716) (lf 1107993268392411204) (lf 29139809902597)) (node (lf 954875284611965122) (lf 88519813898248) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559941) (lf 3506559) (lf 8707745990788493377558) (lf 15944059559941)) (node (lf 8707709976289488437388) (lf 6862963493724590800912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458639373) (lf 1125988427059118094) (lf 51132458639373) (lf 51132458639373)) (node (lf 1126035163149394130) (lf 7231862344203410636812) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 114910844559503) (lf 954852741669879836) (lf 1107970178648227866) (lf 114910844559503)) (node (lf 65424633258023) (lf 7526983236581629083676) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 111061479538726) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792886373586534460) (lf 675618012786769934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421711769747) (lf 927837191689322542) (lf 1107994367903711270) (lf 87421711769747)) (node (lf 16980091061) (lf 7600842271570151194654) (lf 16980091061) (lf 16980091061)) (node (lf 1777877) (lf 639585916427550728) (lf 1777877) (lf 1777877)) (node (lf 3375389) (lf 945833994456023054) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 129756465823826) (lf 4764852231)) (node (lf 2751782919) (lf 963886881576763476) (lf 1098987168515080262) (lf 2751782919)) (node (lf 963883583378350274) (lf 891801246032773128) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16107765928) (lf 1098953083654619144) (lf 16107765928) (lf 16107765928))) (node (node (lf 112710479093893) (lf 900809545336029200) (lf 9003074039953478221846) (lf 112710479093893)) (node (lf 12752117902) (lf 6346382606463792283672) (lf 12752117902) (lf 12752117902)) (node (lf 936861435992506508) (lf 1056878) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 882782497342373900) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 878304192522305566) (lf 945846087204618276) (lf 30238650343447)) (node (lf 3825639465) (lf 7527055294175667142684) (lf 3825639465) (lf 3825639465)) (node (lf 12544308438262711230532) (lf 135250735710258) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 17114808566) (lf 738668406764765198) (lf 17114808566) (lf 17114808566))) (node (node (lf 8043618172539944263818) (lf 981883685752750132) (lf 137447141654566) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 7896044219945569435678) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 107761266884616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326245) (lf 10067230742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499205) (lf 3359079) (lf 7231817313704694988822) (lf 110510650499205)) (node (lf 11879653513) (lf 5756068777307456864272) (lf 1126015363751723090) (lf 11879653513)) (node (lf 14564270279) (lf 88520081588236) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091565) (lf 9076437672385918910476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789794827) (lf 734173610880778264) (lf 84665751093274) (lf 43432789794827)) (node (lf 11879686313) (lf 7895918115857467949080) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 1098966829831716886) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007225) (lf 7748524300655548481548) (lf 2007225) (lf 2007225))) (node (node (lf 100615985488019) (lf 819747502097350696) (lf 8707773020082839044132) (lf 100615985488019)) (node (lf 4228341811) (lf 7527172387765978988572) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003799) (lf 1098987171535028294) (lf 65426781003799) (lf 65426781003799)) (node (lf 3350935) (lf 78072707858446) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1098987168514752562) (lf 1302559)) (node (lf 466993) (lf 7379481348182792060968) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 9002686722688942260232) (lf 6241820701) (lf 6241820701)) (node (lf 3195187) (lf 11006263332) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 13153894450) (lf 1138821)) (node (lf 1318945) (lf 927851487487967304) (lf 8707755023276515573828) (lf 1318945)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 1125974681820905480) (lf 761889) (lf 761889))) (node (node (lf 5033385995) (lf 3342715) (lf 82470754369558) (lf 5033385995)) (node (lf 97318390243469) (lf 6641539514444890226704) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 78073983025166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323012656) (lf 6051225687487578062860) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9346855575561) (lf 734173611149213724) (lf 7748524308352129875994) (lf 9346855575561)) (node (lf 103366442524836) (lf 7896107267041817853976) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448465) (lf 882795697723179044) (lf 14027448465) (lf 14027448465)) (node (lf 9372081034555501002938) (lf 107761669537806) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673631771) (lf 954857689941966892) (lf 135247849472038) (lf 32437673631771)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 630578717172793352) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7748524301755060109326) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 111063962566726) (lf 4630814725)) (node (lf 1315079681179164676) (lf 1135019267223158860) (lf 8707773038774536716358) (lf 1315079681179164676)) (node (lf 954875284410613892) (lf 137449759055994) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 133056612024482) (lf 8707754990291166740488) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 24740957888517) (lf 734172510832263184) (lf 891795196973989910) (lf 24740957888517)) (node (lf 4228243495) (lf 7527055287578597376016) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114897932) (lf 11007172644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 204517015191604) (lf 8707601870102859120652) (lf 204517015191604) (lf 204517015191604))) (node (node (lf 114910844559497) (lf 981891931620196380) (lf 882795691481808932) (lf 114910844559497)) (node (lf 93696104730989123407757334) (lf 8043492070646436053020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 10805428262) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105000128748) (lf 7748308128972945932302) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 102814874558611) (lf 963865988708352046) (lf 1098989367538040870) (lf 102814874558611)) (node (lf 9298010295745849426076) (lf 9297942726354516951070) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1777817) (lf 7453124191697502322696) (lf 1777817) (lf 1777817)) (node (lf 3490077) (lf 1098956382189502478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3391835) (lf 137453047332946) (lf 1122313)) (node (lf 3691307015) (lf 1144030864524427348) (lf 945866979804856394) (lf 3691307015)) (node (lf 1646665) (lf 74775448633352) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 927848735286345744) (lf 1125982378402889750) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 7379400274593406222360) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 16778215457) (lf 1695823) (lf 1695823)) (node (lf 17114783959) (lf 76973196328972) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836371463) (lf 927848736225869854) (lf 1125990074983792676) (lf 47830836371463)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070630109380) (lf 909834887673495620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1056895) (lf 7453223274187839537166) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025421) (lf 837769597188259894) (lf 891820483057057842) (lf 33537051025421)) (node (lf 12819292335) (lf 9371783745845017919518) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 129751499767816) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424553) (lf 90170288537626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3375473) (lf 8707556839604143472662) (lf 110512261177481)) (node (lf 3154485259) (lf 6420151563962208682000) (lf 1108015258624966764) (lf 3154485259)) (node (lf 114912455598217) (lf 891801246301208588) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399415980) (lf 9395650572) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 81605370651179753903570950) (lf 878296495538143256) (lf 1062934181702844442) (lf 81605370651179753903570950)) (node (lf 16174686377) (lf 7379472332187444281368) (lf 16174686377) (lf 16174686377)) (node (lf 114363102445710) (lf 738675003700289562) (lf 114363102445710) (lf 114363102445710)) (node (lf 2056315) (lf 7748542315054057996300) (lf 2056315) (lf 2056315))) (node (node (lf 963870386017198226) (lf 918826693899681832) (lf 8707809048879858073636) (lf 963870386017198226)) (node (lf 67623924949019) (lf 9298077833243826683932) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 1098989370558283850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 882783596854001678) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915343) (lf 918841538850160698) (lf 1062960569982206002) (lf 52228882915343)) (node (lf 1056817) (lf 7822230229749414133804) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 9076491713382424199176) (lf 6376087639) (lf 6376087639)) (node (lf 3326259) (lf 115459727441956) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 901170) (lf 1204363)) (node (lf 270353) (lf 981894680869027912) (lf 7748542345840383574084) (lf 270353)) (node (lf 46734143692805) (lf 8043681238323460374586) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056849) (lf 945830694041829384) (lf 1056849) (lf 1056849))) (node (node (lf 13624254603) (lf 3473789) (lf 891795194289471510) (lf 13624254603)) (node (lf 130304812884133) (lf 7526983229984559317008) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 909815644944941070) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 7305604284502109274124) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849072140) (lf 783715955829489692) (lf 9076707896060143026202) (lf 82209907429036952849072140)) (node (lf 134153036538020) (lf 7896134288639582126104) (lf 134153036538020) (lf 134153036538020)) (node (lf 16174948553) (lf 90170758905892) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 1080958479508570156) (lf 107759522054182) (lf 50031738724379)) (node (lf 8389107757) (lf 8043555122140730982430) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 7453115184498247565320) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 9076689875064563744782) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 134153707094086) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 963883580894396494) (lf 9224281872839343685702) (lf 6641602578041397330052)) (node (lf 5839069255) (lf 10805641224) (lf 5839069255) (lf 5839069255)) (node (lf 974919) (lf 8707773004689676255240) (lf 974919) (lf 974919))) (node (node (lf 81000834017453136196747268) (lf 756694357259911184) (lf 7748542320551616135190) (lf 81000834017453136196747268)) (node (lf 7449468943) (lf 7896044212248988041232) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 13154656324) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549813) (lf 882782497342275596) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850312) (lf 756694358199435294) (lf 1062939679260983332) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 6862945485923151052828) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 108856349179937) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827243729007) (lf 693632411296284686) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120409073885339) (lf 1144009973803499566) (lf 115456103563302) (lf 120409073885339)) (node (lf 4228341791) (lf 7896017198347805163550) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 9002650693891923230728) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440927) (lf 90170020102166) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 137454792163436) (lf 22541666230281)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 1098989367538335818) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 639588115115261964) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68726792233005) (lf 639588116256112652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980976582788) (lf 963877532305375248) (lf 738675003834531866) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 8043483061248158040088) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 88520752775190) (lf 61028197556239) (lf 61028197556239)) (node (lf 135805995245751) (lf 7305793435686459179020) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777031044749778950) (lf 981874339568369694) (lf 882795694300626980) (lf 10256777031044749778950)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 12416622745) (lf 12416622745)) (node (lf 134154915848388) (lf 1098986072023400516) (lf 134154915848388) (lf 134154915848388)) (node (lf 3195139) (lf 9076536752677232869390) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958042) (lf 927848737836482614) (lf 107759522054194) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 8043699237328807100446) (lf 17114325167) (lf 17114325167)) (node (lf 137453651968154) (lf 137448081276936) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162411) (lf 108861986488346) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631236) (lf 3506545) (lf 738672804811276310) (lf 900812294115631236)) (node (lf 163831125213194) (lf 7895891089861657165840) (lf 1126035154961088622) (lf 163831125213194)) (node (lf 7969930299079227113608) (lf 88520082178060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523751535) (lf 115458116829196) (lf 8523751535) (lf 8523751535))) (node (node (lf 113809185431691) (lf 819744752580083736) (lf 882790193923768346) (lf 113809185431691)) (node (lf 168228903354419) (lf 8043555118842196099096) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465225) (lf 882794047985975322) (lf 5436465225) (lf 5436465225)) (node (lf 69827243499579) (lf 945832894944395276) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330428900450345598984) (lf 963862690173468712) (lf 1062939679395774500) (lf 10330428900450345598984)) (node (lf 138001528610971) (lf 8855419025868775440412) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748119) (lf 115459526344786) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 1062927584633176078) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 954870335869190202) (lf 1126010965704917042) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 9298140892434703007788) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 7453223270889304653832) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 135250937036836) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 108864805060676) (lf 1597587)) (node (lf 1319057) (lf 1144024267454660680) (lf 9076743947946906239044) (lf 1319057)) (node (lf 1459208065542299652) (lf 8855419042361449857082) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777825) (lf 7305793433487435923464) (lf 1777825) (lf 1777825))) (node (node (lf 1155085) (lf 3383707) (lf 82470754467862) (lf 1155085)) (node (lf 1062952877965025444) (lf 9297870661063897497616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 42336231399437) (lf 88520216395790) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 9076491715581447454732) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316511015053) (lf 878304192388087836) (lf 9224317877447106904090) (lf 97316511015053)) (node (lf 31339772796951) (lf 6641539521041959993372) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 10804936742) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419804) (lf 137448483930126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738707979) (lf 819750800632234030) (lf 945864778902454310) (lf 50031738707979)) (node (lf 12685107357) (lf 6715398556030482104350) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 78074452492296) (lf 14564384969) (lf 14564384969)) (node (lf 3244315) (lf 9002920913168100835342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 13556891722) (lf 1543577607)) (node (lf 810742502000967812) (lf 1135020366734786638) (lf 9224317901636362715206) (lf 810742502000967812)) (node (lf 5302181895) (lf 738678858701897736) (lf 5302181895) (lf 5302181895)) (node (lf 1974473) (lf 945830695921139720) (lf 1974473) (lf 1974473))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 945838392502534166) (lf 112709673787525)) (node (lf 12752126127) (lf 8043681215233716191248) (lf 12752126127) (lf 12752126127)) (node (lf 114912724033677) (lf 14093533217) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 1062926485121449996) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 878297595452440606) (lf 1125990074983694372) (lf 14161240211)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 7382384673) (lf 51132995625029) (lf 51132995625029)) (node (lf 115457138711704186634616894) (lf 7748326143371455447054) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 918833290969448500) (lf 1108015258624950310) (lf 120409073901723)) (node (lf 8523341879) (lf 8043600158137004769310) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 84671522357256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 108861718052886) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 135256305746036) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 1144034163059310682) (lf 9224480033421971603530) (lf 97318121808009)) (node (lf 13490512069) (lf 725162012774154252) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 7748272099076415275020) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204103) (lf 1135014318145765392) (lf 8707601877799440515098) (lf 17043571204103)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 891801246972297238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896665) (lf 882782500161093644) (lf 16577896665) (lf 16577896665))) (node (node (lf 118207768879251) (lf 1144003926154002462) (lf 891802893555384356) (lf 118207768879251)) (node (lf 1515673) (lf 8043618171436002656284) (lf 1515673) (lf 1515673)) (node (lf 52232641470535) (lf 909835987185123398) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 891790796242862094) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 981884785264377910) (lf 909835981346619442) (lf 87971467575436)) (node (lf 516145) (lf 8043744273325080887326) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 7305586267904576503816) (lf 8389369947) (lf 8389369947)) (node (lf 3326251) (lf 10335666202) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006739467) (lf 3309941) (lf 738672809643114518) (lf 1006739467)) (node (lf 3288702989) (lf 7379400270195359711248) (lf 3288702989) (lf 3288702989)) (node (lf 1486237360156401674) (lf 725164211931660302) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856700463) (lf 135249326424076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 900827138058944536) (lf 1062934181702942746) (lf 96217938911371)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 945844442769276954) (lf 7583965261) (lf 7583965261)) (node (lf 140204713140459) (lf 9076861010750892507148) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 101715094462601) (lf 1144006675268616232) (lf 1125990074984284196) (lf 101715094462601)) (node (lf 1126004373065261210) (lf 6862945487022662680606) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 1126015366369067090) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375377) (lf 7305793436785970806798) (lf 3375377) (lf 3375377))) (node (node (lf 105014032031895) (lf 981891933633462330) (lf 1126015363751493682) (lf 105014032031895)) (node (lf 1548449) (lf 9371765740242601426990) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 882780298319020040) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 13288128550) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 16375513126) (lf 90117)) (node (lf 855771900802187414) (lf 918844286085726280) (lf 137447141654578) (lf 855771900802187414)) (node (lf 1614019) (lf 7822239241346715402292) (lf 1614019) (lf 1614019)) (node (lf 778273) (lf 74774172975112) (lf 778273) (lf 778273))) (node (node (lf 122891) (lf 3244411) (lf 909809593067290646) (lf 122891)) (node (lf 7315234829) (lf 6198817656675055681552) (lf 7315234829) (lf 7315234829)) (node (lf 129207314784459) (lf 88520215805966) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8707538819708075819020) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318991) (lf 1080953530968047640) (lf 9076680874462378754074) (lf 927837191354318991)) (node (lf 11363716799950966136882) (lf 7896044216647034552344) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448525) (lf 90170758316068) (lf 14027448525) (lf 14027448525)) (node (lf 138005018534075) (lf 90169483231246) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 972878685320454280) (lf 900814494413422636) (lf 115454224252966) (lf 972878685320454280)) (node (lf 4094124077) (lf 6420241643651337650206) (lf 4094124077) (lf 4094124077)) (node (lf 1108004270019068054) (lf 5239505895649074839560) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522833) (lf 9076680867865308987406) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 134153572876356) (lf 4630585349)) (node (lf 29140078338053) (lf 963882483530252364) (lf 1126007667170328644) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 88520082333708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9076680864566774104072) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3539327) (lf 882787997719232534) (lf 24740957921293)) (node (lf 1433647) (lf 7600833256674315042832) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 10805755926) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 97316510998665) (lf 963859940924637212) (lf 1125984577426145306) (lf 97316510998665)) (node (lf 65424633258007) (lf 7600770212876601507868) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 115459526115366) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245805) (lf 7231799294908138962958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421711769739) (lf 927848737299611694) (lf 1126008766681628710) (lf 87421711769739)) (node (lf 12684992669) (lf 7822203200455068467230) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 639585917232857096) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 9076743918260092289038) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 14093762642) (lf 2617434119)) (node (lf 30239724199943) (lf 981901277938794580) (lf 1107994367904038982) (lf 30239724199943)) (node (lf 113263121064130) (lf 909815644542287880) (lf 113263121064130) (lf 113263121064130)) (node (lf 16846266603) (lf 1107960283043577864) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835717) (lf 900827137522073616) (lf 9076861016248450646038) (lf 112711552835717)) (node (lf 1450033) (lf 6420169582758764707864) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 16375513121) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783987) (lf 891789696731332620) (lf 17114783987) (lf 17114783987))) (node (node (lf 47830836387863) (lf 900809546275553310) (lf 1062939679261081636) (lf 47830836387863)) (node (lf 3825639449) (lf 7600842270470639566876) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 137449758998578) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204511772862) (lf 738668407570071566) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 8043618171440365453450) (lf 1080962877555081268) (lf 1108019656671526950) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 8043618172535514284062) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 108860778528776) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211559) (lf 134150485868566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 7305604289999667413014) (lf 92919001325701)) (node (lf 12416524425) (lf 5829855753602429288464) (lf 9076897078030818508882) (lf 12416524425)) (node (lf 119310502125705) (lf 88520081686540) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 82472767504396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750407) (lf 878288798956634136) (lf 882790193923670042) (lf 25840603750407)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 11879686289) (lf 11879686289)) (node (lf 114363102478534) (lf 1107974029086474262) (lf 114363102478534) (lf 114363102478534)) (node (lf 16443449529) (lf 8707754992490189996044) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782210711) (lf 837761900606865448) (lf 909817292064899108) (lf 118209782210711)) (node (lf 4228341787) (lf 8043681221830785957916) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907527) (lf 1126008769299300422) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 1098956382188912654) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 900822190994817082) (lf 1107994367903711282) (lf 17044242358287)) (node (lf 466977) (lf 8043618178033072422952) (lf 466977) (lf 466977)) (node (lf 8389369933) (lf 9076473698983914684424) (lf 8389369933) (lf 8389369933)) (node (lf 3227955) (lf 107763145932836) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 13288128562) (lf 1204357)) (node (lf 270367) (lf 954873083104755784) (lf 891820485741428804) (lf 270367)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 882780298319118344) (lf 729169) (lf 729169))) (node (node (lf 614411) (lf 3375485) (lf 1098960780235423766) (lf 614411)) (node (lf 130304007577765) (lf 6715326490739862650896) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 882794047180668942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132188794928) (lf 693631310979350540) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361898505) (lf 878288799225069596) (lf 891797395997245466) (lf 44531361898505)) (node (lf 1098981675520925860) (lf 8043681219631762702360) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 891802890870751265) (lf 14027432137) (lf 14027432137)) (node (lf 9372081034554964132026) (lf 108861181181966) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 954870334929666092) (lf 137447141163046) (lf 50029859676187)) (node (lf 4094074909) (lf 7600833264370896437278) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 630578717978099720) (lf 5973401685) (lf 5973401685)) (node (lf 3326231) (lf 8707754993589701623822) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 115462009143366) (lf 9463472261)) (node (lf 1315079681447600132) (lf 1144026466477916236) (lf 909835983762571334) (lf 1315079681447600132)) (node (lf 1630279) (lf 725156514947497992) (lf 1630279) (lf 1630279)) (node (lf 974959) (lf 891787500392595464) (lf 974959) (lf 974959))) (node (node (lf 42334217805837) (lf 878287698908119056) (lf 9002902903167637831702) (lf 42334217805837)) (node (lf 3154436111) (lf 8855220860888101011472) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 1318950) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675407238955171892) (lf 738667312084975628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 6493974569610265067656) (lf 1080953531236483100) (lf 891802890870767652) (lf 6493974569610265067656)) (node (lf 135802505322647) (lf 8855148809891132719132) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056162730178) (lf 8657944614) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105000128700) (lf 675618016813301774) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 120407060603027) (lf 981880387217866798) (lf 1107996566926999590) (lf 120407060603027)) (node (lf 1564735) (lf 6862999530218191224862) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7748272096877392019464) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 1107963581578461198) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3440987) (lf 15838593132) (lf 13745036271623)) (node (lf 10846928735012546469894) (lf 981902377450422358) (lf 9076743951245441122378) (lf 10846928735012546469894)) (node (lf 40136939708425) (lf 1098966828892192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 5682236762817187397644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046280383705464964) (lf 954852740864573456) (lf 9076897045045469675542) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 7526974227183351070744) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534087) (lf 16778535034) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114783927) (lf 1098955282677383180) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447049751) (lf 954852741804097566) (lf 7453367401470543560740) (lf 47832447049751)) (node (lf 12416639129) (lf 6863008536317934354460) (lf 12416639129) (lf 12416639129)) (node (lf 118761551708356) (lf 945863679390810145) (lf 118761551708356) (lf 118761551708356)) (node (lf 1056893) (lf 7748371179367729233934) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069837) (lf 900819991971561526) (lf 909834881834975282) (lf 51129237069837)) (node (lf 12819292319) (lf 7600959365160463040542) (lf 12819292319) (lf 12819292319)) (node (lf 137453652033738) (lf 9127706632) (lf 137453652033738) (lf 137453652033738)) (node (lf 3457321) (lf 10335076378) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 693636813369327638) (lf 110512261243017)) (node (lf 3959791627) (lf 6641512492847125954576) (lf 9076897092324469669996) (lf 3959791627)) (node (lf 14564270277) (lf 909815644810723340) (lf 14564270277) (lf 14564270277)) (node (lf 1080994218401956012) (lf 107761535320076) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 81605370723237347941498886) (lf 783715955561054232) (lf 84669777625114) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 7527046284777389129752) (lf 16174686353) (lf 16174686353)) (node (lf 113813011087502) (lf 738678859909857306) (lf 113813011087502) (lf 113813011087502)) (node (lf 69827377979483) (lf 8707773006888699510796) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963870386419859607) (lf 927833893154439208) (lf 945846089083928612) (lf 963870386419859607)) (node (lf 8254873627) (lf 8043708243428550230044) (lf 8254873627) (lf 8254873627)) (node (lf 103367511432038389123694614) (lf 1107996569813041226) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244301) (lf 891790796242960398) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431771) (lf 927843788759089210) (lf 111058056986674) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 9297969755648862617644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 738665108229881864) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 129753378816036) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3490121) (lf 16375513138) (lf 1335435)) (node (lf 1319071) (lf 1080973872671359048) (lf 909834884250943556) (lf 1319071)) (node (lf 46734412128261) (lf 8043699252721969889338) (lf 46734412128261) (lf 46734412128261)) (node (lf 663585) (lf 74774173073416) (lf 663585) (lf 663585))) (node (node (lf 10403045515) (lf 3506557) (lf 909809593067388950) (lf 10403045515)) (node (lf 130303739076749) (lf 7822131135164449013776) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 945844441963970574) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 7748326142271943819276) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 82209907429036952849072136) (lf 810737553593761820) (lf 9224281848650087874586) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 6198817663272125448220) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027399313) (lf 1098968479837356068) (lf 14027399313) (lf 14027399313)) (node (lf 68727732084845) (lf 9530359822) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673615371) (lf 1135001675037114412) (lf 1107993268392067110) (lf 32437673615371)) (node (lf 8389107741) (lf 8855211861385427648542) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 8707493781512778776584) (lf 5973385241) (lf 5973385241)) (node (lf 3473689) (lf 7748542316153569624078) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 135253218738246) (lf 13221601413)) (node (lf 810742502202319010) (lf 963883583041880142) (lf 8707809067571555745862) (lf 810742502202319010)) (node (lf 4899528711) (lf 9127862280) (lf 4899528711) (lf 4899528711)) (node (lf 974887) (lf 909801898902110216) (lf 974887) (lf 974887))) (node (node (lf 86321394720907) (lf 878294295977984016) (lf 8707773012386257649686) (lf 86321394720907)) (node (lf 61026049777679) (lf 8043618164838932889616) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 13288128545) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443416757) (lf 891789696731234316) (lf 16443416757) (lf 16443416757))) (node (node (lf 7674638256168252833928) (lf 774708756708950046) (lf 90167335764004) (lf 7674638256168252833928)) (node (lf 135252279746710) (lf 7379454319987958022172) (lf 135252279746710) (lf 135252279746710)) (node (lf 8929206034056095482002) (lf 108862456250418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69826975227999) (lf 7231817309306648477710) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102815008776339) (lf 819754099167117364) (lf 1108000964973576230) (lf 102815008776339)) (node (lf 8523341883) (lf 8043591150937750011934) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 9076437670186895654920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473695) (lf 10066640918) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 16375513198) (lf 40133852274697)) (node (lf 10920688686960707141640) (lf 1144031964036055126) (lf 1107996566927294538) (lf 10920688686960707141640)) (node (lf 12101460473106039078920) (lf 725157614727577612) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1639378441600868396) (lf 7231763265011608305676) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1171471) (lf 981874338628845584) (lf 738675004639838234) (lf 1171471)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 882787994900373526) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310192311) (lf 7453367388276404027404) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238889312262) (lf 981891931754414110) (lf 9076680879959936892964) (lf 10256777044238889312262)) (node (lf 1515701) (lf 7600896313666168111132) (lf 1515701) (lf 1515701)) (node (lf 1761367) (lf 1107993271278157892) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 9224110705267177717774) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 954863187500105782) (lf 1098986069003108402) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7896134291938117009438) (lf 17114325151) (lf 17114325151)) (node (lf 1126020317460381850) (lf 6051207670890045292552) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244331) (lf 111061009776666) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652502148) (lf 3539313) (lf 738672805616582678) (lf 900812294652502148)) (node (lf 163831125229578) (lf 5829873768000938803216) (lf 163831125229578) (lf 163831125229578)) (node (lf 1663051) (lf 1125988426924900364) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 129751768203276) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 837759151089598488) (lf 891797393312727066) (lf 96217938927759)) (node (lf 168229171789875) (lf 6862972505321892069400) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965263) (lf 891797393312587802) (lf 7583965263) (lf 7583965263)) (node (lf 1702428837122097210) (lf 9076743917160580661260) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10330573028833030774806) (lf 981877088682983464) (lf 9224434976534976888868) (lf 10330573028833030774806)) (node (lf 104466222637210) (lf 9298140883638609985564) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 1098993768604794962) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 78072707956750) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 963872585778118714) (lf 1062964968028782642) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 7822230230848925761582) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 738665113061720072) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 137449960325156) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 873787397950750852) (lf 3244363) (lf 111063828348996) (lf 873787397950750852)) (node (lf 1351843) (lf 927853684363739212) (lf 9224317900536851087428) (lf 1351843)) (node (lf 1459212463588810756) (lf 9298140900131284402234) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1712289) (lf 7748515291257270468616) (lf 1712289) (lf 1712289))) (node (node (lf 15944059559947) (lf 3408255) (lf 1098960780235522070) (lf 15944059559947)) (node (lf 1062946280693858444) (lf 6420223621556246741008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710733) (lf 78073983516686) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 9224065668171392303116) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059469) (lf 900809546141335580) (lf 1062934181837635610) (lf 114908697059469)) (node (lf 34638307680295) (lf 6715326497336932417564) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033618231379) (lf 107762944606246) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658419772) (lf 5682272792713718054926) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404224882845128286218) (lf 837765199141748782) (lf 1062958370958917670) (lf 10404224882845128286218)) (node (lf 16980091067) (lf 6862972508620426952734) (lf 16980091067) (lf 16980091067)) (node (lf 1777879) (lf 5534662808028219293704) (lf 1777879) (lf 1777879)) (node (lf 3277083) (lf 9076707889463073259534) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 134153975529546) (lf 2617319431)) (node (lf 30239724216359) (lf 1144027565989544014) (lf 1062958371093446726) (lf 30239724216359)) (node (lf 5839052807) (lf 88519813152776) (lf 5839052807) (lf 5839052807)) (node (lf 1974441) (lf 9224317867551502254088) (lf 1974441) (lf 1974441))) (node (node (lf 95118293082253) (lf 819744752043212816) (lf 9076743922658138800150) (lf 95118293082253)) (node (lf 11812593806) (lf 7600977371862391160848) (lf 11812593806) (lf 11812593806)) (node (lf 130306155323533) (lf 14094180434) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 76973196230668) (lf 8523800663) (lf 8523800663))) (node (node (lf 115459056910483) (lf 810737553727979550) (lf 882795691481907236) (lf 115459056910483)) (node (lf 3825655861) (lf 8043555121041219354652) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 10805428274) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711704186097745982) (lf 693632415322816526) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6862900449933387776138) (lf 927840490224205876) (lf 1126029657402867750) (lf 6862900449933387776138)) (node (lf 4228243487) (lf 7379535385880762466334) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 90169080578056) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227941) (lf 111060741341206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 137455329034356) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 1135039058432458864) (lf 1062964968163213394) (lf 101716168319113)) (node (lf 110514274869385) (lf 725164211797442572) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 8707502790911056789516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 1144003925214478352) (lf 738675008666370074) (lf 25840603766799)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 909815645481811990) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023641) (lf 9002893890470824935436) (lf 2023641) (lf 2023641))) (node (node (lf 100615985504407) (lf 774711505823563816) (lf 9002902910864219226148) (lf 100615985504407)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 945864784204152902) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 909805195020779534) (lf 3293443) (lf 3293443))) (node (node (lf 103364831715482) (lf 1080963977066709046) (lf 945864778902454322) (lf 103364831715482)) (node (lf 516129) (lf 8855419026968287068190) (lf 516129) (lf 516129)) (node (lf 6241869853) (lf 7453160220494521352200) (lf 6241869853) (lf 6241869853)) (node (lf 3506477) (lf 134150754304026) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812045835) (lf 3252619) (lf 9076536757075279380502) (lf 1812045835)) (node (lf 4094009381) (lf 7600761199080276983824) (lf 4094009381) (lf 4094009381)) (node (lf 1486237360290619402) (lf 693632416597884942) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8523735119) (lf 137448349712396) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198828687) (lf 927831143637172248) (lf 84669777723418) (lf 113811198828687)) (node (lf 64325255864371) (lf 7600878297068635340824) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 88521021702170) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140443) (lf 9224434963340837355532) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119307280507017) (lf 783720904101576748) (lf 9224480012531250675748) (lf 119307280507017)) (node (lf 137451571470490) (lf 7379454321087469649950) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804116164759) (lf 1126029660020228204) (lf 135804116164759) (lf 135804116164759)) (node (lf 3408145) (lf 7453367389375915655182) (lf 3408145) (lf 3408145))) (node (node (lf 105014032031887) (lf 1080966176089964602) (lf 129749754937394) (lf 105014032031887)) (node (lf 1515697) (lf 7896044228741662457902) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 891787497707978760) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 13556596774) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 16509747238) (lf 90119)) (node (lf 855771900802187406) (lf 918844288233209928) (lf 1108019656671526962) (lf 855771900802187406)) (node (lf 1630403) (lf 7896044232040197341236) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 1098953083654029320) (lf 761945) (lf 761945))) (node (node (lf 5033287691) (lf 3277179) (lf 945838390623125526) (lf 5033287691)) (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410282221707) (lf 78073982926862) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242032) (lf 675616917301673996) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 927837191354310794) (lf 1134996726496591896) (lf 9224254827052323602458) (lf 927837191354310794)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 90168610832420) (lf 14027448521) (lf 14027448521)) (node (lf 9372081034555501134042) (lf 9529769998) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 918828892922937388) (lf 129749620244518) (lf 1269787)) (node (lf 4094124061) (lf 6862963501421172195358) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270018969750) (lf 76974940848136) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211543) (lf 9224254820455253835790) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3440973) (lf 135253084520516) (lf 2483134469)) (node (lf 1315079681447624741) (lf 981896879892283468) (lf 9224480030123436720196) (lf 1315079681447624741)) (node (lf 918844288368394372) (lf 1319041) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 7453376393276635529224) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 734170311808974864) (lf 9076680872263355498518) (lf 42333143965709)) (node (lf 3288719399) (lf 6715398548333900709904) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947140) (lf 10805788698) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329169461) (lf 7453223273088327909388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 963877533110681628) (lf 9224480007033692536858) (lf 114908697043081)) (node (lf 65424633159703) (lf 7822131141761518780444) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 129753177489446) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245757) (lf 7305586271203111387150) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008792731) (lf 954858789453594670) (lf 945866977925742630) (lf 102815008792731)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 1777865) (lf 7231763262812585050120) (lf 1777865) (lf 1777865)) (node (lf 3440925) (lf 9224317870850037137422) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 134154512400466) (lf 4764917767)) (node (lf 3691372583) (lf 1080980469741125716) (lf 9076897071433748742214) (lf 3691372583)) (node (lf 117661167575234) (lf 945844441561317384) (lf 117661167575234) (lf 117661167575234)) (node (lf 15906726091) (lf 1125974681821495304) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 918823943845543952) (lf 1098960780236013590) (lf 112711552966797)) (node (lf 3288719405) (lf 6641530511643681980440) (lf 3288719405) (lf 3288719405)) (node (lf 1062962225558880396) (lf 16375881844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880279) (lf 945832893065084940) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447000599) (lf 918823944785068062) (lf 90167335862308) (lf 47832447000599)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 891820483057057825) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114808510) (lf 7231862345302922264590) (lf 17114808510) (lf 17114808510))) (node (node (lf 8043618172539877081226) (lf 1135006073083625524) (lf 1126034055449444390) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 111059801817096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 135249997512726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 7453178242589612261398) (lf 92919001391241)) (node (lf 828759099802157192) (lf 6198790635077291409424) (lf 9224480037820018114642) (lf 828759099802157192)) (node (lf 13490512009) (lf 882794047046451212) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 90169349013516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 756694357796782104) (lf 909811792090546202) (lf 43433863667727)) (node (lf 16174686381) (lf 9371657641756916432920) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 1107967980363235350) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1777849) (lf 891789699415851020) (lf 1777849) (lf 1777849))) (node (node (lf 819742003801809042) (lf 900812295390167080) (lf 9076707901557701165092) (lf 819742003801809042)) (node (lf 3959840795) (lf 7822338307344378200092) (lf 3959840795) (lf 3959840795)) (node (lf 65426780905495) (lf 945866983227408458) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 1107963581577871374) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 900827140340645946) (lf 1126008766681628722) (lf 34636696870935)) (node (lf 1056825) (lf 7527055302971760164908) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 693629111956094984) (lf 6241755165) (lf 6241755165)) (node (lf 3277107) (lf 108862657576996) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 14093533234) (lf 1335429)) (node (lf 270365) (lf 963880282359513160) (lf 9002902928456405270596) (lf 270365)) (node (lf 46734412161093) (lf 7527172402059630149686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 891787497708077064) (lf 1056857) (lf 1056857))) (node (node (lf 9597722763) (lf 3391869) (lf 1107967979624382486) (lf 9597722763)) (node (lf 130304007577741) (lf 6862900443329807499280) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058123378647646346) (lf 891790796242821134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177937) (lf 693631311784656908) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361882121) (lf 756694358065217564) (lf 9076689881661633511450) (lf 44531361882121)) (node (lf 134153036562613) (lf 9298059816646293913624) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948557) (lf 909817295487451172) (lf 16174948557) (lf 16174948557)) (node (lf 9298289549712696230074) (lf 111060204470286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 32437539397643) (lf 963864889196724268) (lf 909834881834975270) (lf 32437539397643)) (node (lf 8389107765) (lf 7822194193255813709854) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 7231754255613330292744) (lf 5973401673) (lf 5973401673)) (node (lf 3375385) (lf 891790798927478798) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 129755660517446) (lf 11074084997)) (node (lf 99517413531813) (lf 954876381639639118) (lf 9002920943954426413126) (lf 99517413531813)) (node (lf 47834058006599) (lf 630578723279699976) (lf 47834058006599) (lf 47834058006599)) (node (lf 909383) (lf 9002902895471056437256) (lf 909383) (lf 909383))) (node (node (lf 80999653353768227677749252) (lf 734173610343907344) (lf 9076689879462610255894) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 7600878292670588829712) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 1318962) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664576181) (lf 9224110704167666089996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674566190327676371080) (lf 1134996726765027356) (lf 909817289648685092) (lf 7674566190327676371080)) (node (lf 104465954168982) (lf 9297870667660967264284) (lf 104465954168982) (lf 104465954168982)) (node (lf 8043744303020015894674) (lf 135250735710246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105000063164) (lf 6051225688587089690638) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 102814874558603) (lf 1080959579020197934) (lf 1126010965704917030) (lf 102814874558603)) (node (lf 4228341815) (lf 7379508364282998194206) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 8707502788712033533960) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 1125977980356378638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666164743) (lf 3490139) (lf 134156257230956) (lf 22541666164743)) (node (lf 1384489) (lf 1080981569252753494) (lf 1062960570116702282) (lf 1384489)) (node (lf 44535120453641) (lf 1107974028146950152) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 6051171644292049518604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980976582794) (lf 954870333050617872) (lf 9224470997635414523926) (lf 7527046286980976582794)) (node (lf 3288703017) (lf 7600761203478323494936) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 738672804677034006) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 1107962482066341900) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832446984199) (lf 963859941058854942) (lf 7748515306650433257508) (lf 47832446984199)) (node (lf 1515703) (lf 8043600157037493141532) (lf 1515703) (lf 1515703)) (node (lf 134154915848402) (lf 945863684692525124) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056881) (lf 8707601871202370748430) (lf 1056881) (lf 1056881))) (node (node (lf 10478020867438799962124) (lf 918834390481076278) (lf 945863679390810162) (lf 10478020867438799962124)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 120410617757850) (lf 134149546344456) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506473) (lf 10335174682) (lf 3506473) (lf 3506473)))) (node (node (node (lf 756688309946753156) (lf 3457393) (lf 9076491721079005593622) (lf 756688309946753156)) (node (lf 1342104577880981514) (lf 6862873421732043227152) (lf 1108019656671527022) (lf 1342104577880981514)) (node (lf 13490495625) (lf 945844441829752844) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930401964) (lf 108861046964236) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370723245044522893318) (lf 878297595049787416) (lf 1107970178647638042) (lf 81605370723245044522893318)) (node (lf 8855234388183685070992) (lf 7600833261072361553944) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 88521021112346) (lf 1712209) (lf 1712209)) (node (lf 69827377979451) (lf 909804097925365772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386419851410) (lf 927848736896958504) (lf 9076743930354720194596) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 8043735265026314502172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1126010968322555978) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 909805195020877838) (lf 3293453) (lf 3293453))) (node (node (lf 86440483642843358226989070) (lf 927848738104918074) (lf 1098989367538040882) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 7527109346167288709164) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 738665109035188232) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 11006754852) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3539273) (lf 16509747250) (lf 1597579)) (node (lf 1319069) (lf 1135017068199903304) (lf 945863681269973060) (lf 1319069)) (node (lf 1459212463857270853) (lf 8043708259921224646714) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 1107960283043086344) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13624270987) (lf 3539325) (lf 945838390623223830) (lf 13624270987)) (node (lf 130304812884109) (lf 7895918111459421437968) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162635) (lf 1062938032275816462) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 8707556834106585333772) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849055752) (lf 819744752848519196) (lf 945840591525789722) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 1125990074983677985) (lf 16174948497) (lf 16174948497)) (node (lf 68727732084797) (lf 134149948997646) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50029859659787) (lf 1144008874291871788) (lf 1126007667169984550) (lf 50029859659787)) (node (lf 12685107381) (lf 9297933719155262193694) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 630578722004631560) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 8707773007988211138574) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 115462277578826) (lf 13221798021)) (node (lf 774711505958748292) (lf 981897979403911246) (lf 945864780781600838) (lf 774711505958748292)) (node (lf 5839118407) (lf 725162012505718792) (lf 5839118407) (lf 5839118407)) (node (lf 581671) (lf 9002920909869565952008) (lf 581671) (lf 581671))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 909809595483504662) (lf 95117487743115)) (node (lf 91277957943850287122137102) (lf 7527172381168909221904) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 13288874054) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 909804095509151756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10403111059) (lf 878296495940796446) (lf 1098968476816818212) (lf 10403111059)) (node (lf 1107989974287310998) (lf 8043537106642709839900) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 111061479538738) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634747998) (lf 7305604285601620901902) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 102815008776331) (lf 837768497676632116) (lf 1126015363751493670) (lf 102815008776331)) (node (lf 4228309039) (lf 6863008537417445982238) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 9224011622776840503304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490079) (lf 10066739222) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 16509747310) (lf 40134926016521)) (node (lf 10920724719606218145800) (lf 1144031966183538774) (lf 1126010965705211978) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 10805673996) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639371844329504812) (lf 7305550241306580729868) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 17043571204107) (lf 1080953530431176720) (lf 7453223280784909303834) (lf 17043571204107)) (node (lf 7583703081) (lf 6346391613663047041048) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 882787998994300950) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144050111280234678) (lf 7748515293456293724172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044239291965446) (lf 1080953531370700830) (lf 7453376408669798318116) (lf 10256777044239291965446)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587207) (lf 1126007669787672644) (lf 48934106587207) (lf 48934106587207)) (node (lf 3252619) (lf 78068681326606) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958028) (lf 963870386754863158) (lf 1107993268392067122) (lf 10478164998020239958028)) (node (lf 9371806279240076607646) (lf 8043708244528061857822) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 675614713446580232) (lf 6241869909) (lf 6241869909)) (node (lf 3260715) (lf 115459056353306) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900812294652559497) (lf 3178869) (lf 7453223278585886048278) (lf 900812294652559497)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 10805690382) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 9396142092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 878304192119652376) (lf 909811792090644506) (lf 113810124972175)) (node (lf 168229171806259) (lf 7600842268271616311320) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 1702429936633724986) (lf 9224317869750525509644) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107210760) (lf 1080956280485314600) (lf 1098968476817408036) (lf 84628054252200188107210760)) (node (lf 137451705696443) (lf 9371927859933582409756) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 1108000967859552338) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 1098956382189010958) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572614550765582) (lf 963877535123947578) (lf 115456103563314) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 6863008546213539004462) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 9076536749378697986056) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 409638) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 115461874925636) (lf 1089541)) (node (lf 1351717) (lf 927853686511222860) (lf 1062957271581818948) (lf 1351717)) (node (lf 1459212463857246212) (lf 9371927876426256826426) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14497218720) (lf 8707745983091911983112) (lf 14497218720) (lf 14497218720))) (node (node (lf 42332338626571) (lf 3441023) (lf 1107967979624480790) (lf 42332338626571)) (node (lf 1062952877965025420) (lf 7379454313390888255504) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388872717) (lf 1098956383061966862) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 738667307253137420) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015049) (lf 918823944650850332) (lf 9224434971037418749978) (lf 97316511015049)) (node (lf 34638307680279) (lf 6862900449926877265948) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823237144659) (lf 108856349081633) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672658288700) (lf 6051207674188580175886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404369013426366930954) (lf 900815593925050414) (lf 108859033698342) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 5682236760618164142088) (lf 14564384921) (lf 14564384921)) (node (lf 3293467) (lf 9224281842053018107918) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 135253487173706) (lf 1543626759)) (node (lf 3154452519) (lf 1144027568137027662) (lf 9003074066341757288518) (lf 3154452519)) (node (lf 12027664488512367419398) (lf 88519813251080) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16174882985) (lf 1062924286232985608) (lf 16174882985) (lf 16174882985))) (node (node (lf 112710479126669) (lf 878301992559493136) (lf 9224317875248083648534) (lf 112710479126669)) (node (lf 104465417232526) (lf 5829873772398985314328) (lf 104465417232526) (lf 104465417232526)) (node (lf 130305886822541) (lf 15839010924) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 1107962482066243596) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 819744752982736926) (lf 891802890870865956) (lf 1237015)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429731908) (lf 8657944626) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 115457138711701987074490430) (lf 9076491716680959082510) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043492070650799079562) (lf 954862087988478004) (lf 134148204118054) (lf 8043492070650799079562)) (node (lf 8523341871) (lf 7527109338470707314718) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 9127116808) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260709) (lf 115458787917846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 137455463252086) (lf 84122371432581)) (node (lf 12416524453) (lf 1144046257687216240) (lf 9224435001823744327762) (lf 12416524453)) (node (lf 14027399367) (lf 738667307118895116) (lf 14027399367) (lf 14027399367)) (node (lf 130307900154029) (lf 639588120282644492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 734172511369134104) (lf 9076536759274302636058) (lf 43432789811215)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 945844442500841494) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023609) (lf 9076680866765797359628) (lf 2023609) (lf 2023609))) (node (node (lf 118208171548823) (lf 783718705078321192) (lf 9076689887159191650340) (lf 118208171548823)) (node (lf 67624059232307) (lf 9297996768450533867548) (lf 67624059232307) (lf 67624059232307)) (node (lf 65426781003847) (lf 1062958370958917665) (lf 65426781003847) (lf 65426781003847)) (node (lf 3318163) (lf 945833992576614414) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 1135007172595253302) (lf 1062958370958917682) (lf 846764701413228684)) (node (lf 499761) (lf 9298140884738121613342) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 7748308125674411048968) (lf 6241820749) (lf 6241820749)) (node (lf 3457327) (lf 137449289236506) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106507) (lf 3449251) (lf 82466727837718) (lf 106507)) (node (lf 3020201997) (lf 7822122127965194256400) (lf 3020201997) (lf 3020201997)) (node (lf 120410416455883) (lf 738668406630522894) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735087) (lf 675616913275142156) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908618) (lf 963859940656201752) (lf 1107970178647736346) (lf 783713206245908618)) (node (lf 33538661834789) (lf 7379535382582227583000) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 1098966830100152346) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140411) (lf 1107962482066833420) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 828750302635278472) (lf 810742501865848876) (lf 107756703334438) (lf 828750302635278472)) (node (lf 137451705688218) (lf 7600815249972386922526) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804116066455) (lf 135250735710318) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440913) (lf 7748515294555805351950) (lf 3440913) (lf 3440913))) (node (node (lf 105014031999119) (lf 1135009371618508858) (lf 1126029657402867762) (lf 105014031999119)) (node (lf 1515681) (lf 8043618181331607306286) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 909801896485896200) (lf 778333) (lf 778333)) (node (lf 3473729) (lf 14093533222) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 141837671120900) (lf 3227973) (lf 16778215462) (lf 141837671120900)) (node (lf 855771900802154638) (lf 927851485340483656) (lf 7748524331441874059332) (lf 855771900802154638)) (node (lf 1663171) (lf 8043618184630142189620) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 1107960283042988040) (lf 761937) (lf 761937))) (node (node (lf 221195) (lf 3309947) (lf 1062931982679588886) (lf 221195)) (node (lf 90673421238059478307602444) (lf 6420178585559972954128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314800843) (lf 88520215904270) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 9076473701182937939980) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1187857) (lf 1135014318682636312) (lf 7453376403172240179226) (lf 1187857)) (node (lf 134702859460773) (lf 7822320290746845429784) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948559) (lf 90163309215777) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034555501134010) (lf 9529868302) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 17044376608779) (lf 927836092177694764) (lf 7382384678) (lf 17044376608779)) (node (lf 8389107771) (lf 7379472335485979164702) (lf 8389107771) (lf 8389107771)) (node (lf 1108003719927611542) (lf 6051162634893771505672) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 7453376396575170412558) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 137452107808836) (lf 4630618117)) (node (lf 1315075283132653572) (lf 1080976071694614604) (lf 7748542346939895201862) (lf 1315075283132653572)) (node (lf 954873085387358340) (lf 134151224172660) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1597603) (lf 7748524298456525225992) (lf 1597603) (lf 1597603))) (node (node (lf 42334217707533) (lf 878285499884830736) (lf 7748524306153106620438) (lf 42334217707533)) (node (lf 3288719375) (lf 7379481334988652527632) (lf 3288719375) (lf 3288719375)) (node (lf 100344827939109294114947084) (lf 11006148641) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 204517485223988) (lf 7748371178268217606156) (lf 204517485223988) (lf 204517485223988))) (node (node (lf 114910844559501) (lf 981874339434151964) (lf 90163309232164) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 7895918118056491204636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410953375891) (lf 7382286369) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067180221) (lf 7453160223793056235534) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194837147) (lf 954870335063883822) (lf 111058056986662) (lf 120407194837147)) (node (lf 16980091037) (lf 8855220868584682405918) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 7305550239107557474312) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 1062927584767868942) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 135254024044626) (lf 4765048839)) (node (lf 3154436103) (lf 1080980471888609364) (lf 8707809069770579001418) (lf 3154436103)) (node (lf 117661570228418) (lf 88519813742600) (lf 117661570228418) (lf 117661570228418)) (node (lf 16846250187) (lf 9224479997138087886856) (lf 16846250187) (lf 16846250187))) (node (node (lf 6346382602072256233604) (lf 927831143100301328) (lf 1107967979624972310) (lf 6346382602072256233604)) (node (lf 3288719401) (lf 6862891440528599253016) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027648652) (lf 16510099574) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577880247) (lf 1062926485121548300) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650327047) (lf 927831144039825438) (lf 1107975676205875236) (lf 30238650327047)) (node (lf 12416639157) (lf 6862999529118679597084) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 891820489163980868) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114775742) (lf 7305649321597894688782) (lf 17114775742) (lf 17114775742))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 1126035154961088550) (lf 1286173)) (node (lf 17114325179) (lf 9297996769550045495326) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 115457848393736) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375401) (lf 137449020801046) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 7748326147769501958166) (lf 110511187435657)) (node (lf 3959808045) (lf 6346364587667236257808) (lf 1099008059236008044) (lf 3959808045)) (node (lf 14027399365) (lf 891789696731193356) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416012) (lf 9395552268) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 81604190059559036492267526) (lf 774708756306296856) (lf 945840589646381082) (lf 81604190059559036492267526)) (node (lf 11879653521) (lf 6420223625954293252120) (lf 11879653521) (lf 11879653521)) (node (lf 114363102478478) (lf 1125988427595989014) (lf 114363102478478) (lf 114363102478478)) (node (lf 135256306548920) (lf 9076689873965052117004) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 963857191877664914) (lf 900827139132686376) (lf 9224281854147646013476) (lf 963857191877664914)) (node (lf 8254873651) (lf 8043699236229295472668) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151126) (lf 111061479833674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 1125977980355788814) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915351) (lf 918836589504331834) (lf 945866977925742642) (lf 52228882915351)) (node (lf 401441) (lf 6862999537914772619308) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 7453178234893030866952) (lf 8389369885) (lf 8389369885)) (node (lf 3309875) (lf 111061680865316) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 15838576690) (lf 1597573)) (node (lf 270361) (lf 963880284506996808) (lf 9076689904751377694788) (lf 270361)) (node (lf 42336097181701) (lf 7896134305132256542774) (lf 42336097181701) (lf 42336097181701)) (node (lf 729121) (lf 909801896485994504) (lf 729121) (lf 729121))) (node (node (lf 10403029131) (lf 3416479) (lf 1125982378402299926) (lf 10403029131)) (node (lf 103915460010125) (lf 7379409277394614468624) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 891801246435426318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177905) (lf 7231817308207136849932) (lf 16175177905) (lf 16175177905))) (node (node (lf 82209907356971112272592904) (lf 774708756574732316) (lf 9224263834251578359834) (lf 82209907356971112272592904)) (node (lf 134152768102564) (lf 9371846792941266337816) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027432081) (lf 1062939679260966945) (lf 14027432081) (lf 14027432081)) (node (lf 9372076526007534436538) (lf 115458251046926) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 50029725442059) (lf 981879287706239020) (lf 945863679390810150) (lf 50029725442059)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 7305541231908302716936) (lf 5973401625) (lf 5973401625)) (node (lf 3408153) (lf 9002902898769591320590) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 13288456262) (lf 13221568645)) (node (lf 95119098552453) (lf 954876383787122766) (lf 9076707920249398837318) (lf 95119098552453)) (node (lf 5302198343) (lf 725157614459142152) (lf 5302198343) (lf 5302198343)) (node (lf 909351) (lf 9076689871766028861448) (lf 909351) (lf 909351))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 9224263832052555104278) (lf 81000834017446539126980612)) (node (lf 4228243471) (lf 7527109330774125920272) (lf 4228243471) (lf 4228243471)) (node (lf 114912724082829) (lf 13153894433) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980549845) (lf 76969169698828) (lf 16980549845) (lf 16980549845))) (node (node (lf 7674638256168252850316) (lf 1144003926019784732) (lf 945846087204519972) (lf 7674638256168252850316)) (node (lf 135252682408119) (lf 9371657643955939688476) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929188018558074372242) (lf 107762944606258) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104597409980) (lf 693632410490978318) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 120407060603019) (lf 1135002774548742190) (lf 1062964968028782630) (lf 120407060603019)) (node (lf 4228341807) (lf 7600869293167915466782) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978131) (lf 639585921259388936) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408159) (lf 84672461881366) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271621) (lf 3539291) (lf 135255768875116) (lf 13745036271621)) (node (lf 26940786663461) (lf 1135024764781297750) (lf 9076861044835752968266) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 1125988426656464904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 639588115450806284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980775231620) (lf 963859940119330832) (lf 9224480004834669281302) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 7895909108658213191704) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 88520752676886) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204310421719) (lf 1125976880844259340) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256632915856673923078) (lf 963877533244899358) (lf 8707745998485074772004) (lf 10256632915856673923078)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 12416622761) (lf 12416622761)) (node (lf 134154714497220) (lf 107762944950340) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162371) (lf 738668411596603406) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875817996) (lf 927841589735833654) (lf 1062957271447273522) (lf 10478164982626875817996)) (node (lf 12819226783) (lf 7600977379558972555294) (lf 12819226783) (lf 12819226783)) (node (lf 137453652033690) (lf 135249057988616) (lf 137453652033690) (lf 137453652033690)) (node (lf 3522857) (lf 107762474844186) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609028) (lf 3482023) (lf 9224065673668950442006) (lf 900803498022609028)) (node (lf 163830319906826) (lf 7600743184681767469072) (lf 1126034055449444462) (lf 163830319906826)) (node (lf 14027399305) (lf 1062926485121409036) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399170220) (lf 111060070252556) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 1125984577425555482) (lf 87420906365067)) (node (lf 32439284441139) (lf 7895981166252251250712) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 88521021210650) (lf 5436465229) (lf 5436465229)) (node (lf 68727731871803) (lf 8707809035685718540300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1253401) (lf 954855490918711336) (lf 9224317882944665042980) (lf 1253401)) (node (lf 138001394393243) (lf 9298113862040845713436) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415315) (lf 1062964971585765458) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326221) (lf 945833992576712718) (lf 3326221) (lf 3326221))) (node (node (lf 86441664234464075638292494) (lf 954865386523361338) (lf 1107996566926999602) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 8043618180232095678508) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 7231862342004387381256) (lf 6376087583) (lf 6376087583)) (node (lf 3506487) (lf 134151425392676) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 16778215474) (lf 1335443)) (node (lf 1319065) (lf 1135017070347386952) (lf 9002956971651933814852) (lf 1319065)) (node (lf 11953868503918762827780) (lf 8043735281518988918842) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1777873) (lf 1125974681821003784) (lf 1777873) (lf 1777873))) (node (node (lf 13624369291) (lf 3359103) (lf 1062931982679687190) (lf 13624369291)) (node (lf 846773498580074636) (lf 8043492064049366286352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710789) (lf 78072707817486) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 693631315811188748) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 837759151358033948) (lf 9076743924857162055706) (lf 79724190736521)) (node (lf 31339772796967) (lf 6420178592157042720796) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 1125990077601628196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329366077) (lf 135249460641806) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50031738740763) (lf 810743601377476654) (lf 909835981346619430) (lf 50031738740763)) (node (lf 12685107373) (lf 6641611579735509680158) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 9076428662987640897544) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 909805197436993550) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 129755928952906) (lf 1006706695)) (node (lf 810740302977712260) (lf 1080977171206242382) (lf 9076743949046417866822) (lf 810740302977712260)) (node (lf 47834057990151) (lf 725164211529007112) (lf 47834057990151) (lf 47834057990151)) (node (lf 1612353545167224870) (lf 8707809033486695284744) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 112711552835723) (lf 783715955024183312) (lf 9224281846451064619030) (lf 112711552835723)) (node (lf 104465417232526) (lf 7600959357463881646096) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323589) (lf 13557309514) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135041812513849524) (lf 945832893064986636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 1107975676205776932) (lf 14161207443)) (node (lf 135252682399894) (lf 6862963500321660567580) (lf 135252682399894) (lf 135252682399894)) (node (lf 48933972369477) (lf 115459526115378) (lf 48933972369477) (lf 48933972369477)) (node (lf 115457138711704186634747966) (lf 7453178238191565750286) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194820747) (lf 900818892459933748) (lf 129749754937382) (lf 120407194820747)) (node (lf 4228309023) (lf 7600878300367170224158) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 82472499068936) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522847) (lf 107762206408726) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 16778215534) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 1080983768276009050) (lf 9076897073632771997770) (lf 10920724719606218129416)) (node (lf 119310502125765) (lf 9396297740) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441399271468) (lf 7453124193896525578252) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43431850270731) (lf 1134996725959720976) (lf 7748371185964799000602) (lf 43431850270731)) (node (lf 7583703057) (lf 6420178589958019465240) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 891795194289332246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 8707745985290935238668) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 1134996726899245086) (lf 8707755005684329529380) (lf 100615582834835)) (node (lf 1515689) (lf 7896044218846057807900) (lf 1515689) (lf 1515689)) (node (lf 48934106488855) (lf 909835981346619425) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 882783596853903374) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 1126007667169984562) (lf 103914386186381)) (node (lf 516153) (lf 8043735266125826129950) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 675614714251886600) (lf 6241869901) (lf 6241869901)) (node (lf 3309867) (lf 129752707727386) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3277173) (lf 7748371183765775745046) (lf 1138699)) (node (lf 3288703013) (lf 6862891436130552741904) (lf 3288703013) (lf 3288703013)) (node (lf 1486230763086635018) (lf 725162012908371982) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826572574767) (lf 134149814779916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198713999) (lf 900809545872900120) (lf 945840589646479386) (lf 113811198713999)) (node (lf 1482805) (lf 6862999526919656341528) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 909815645750247450) (lf 5436448841) (lf 5436448841)) (node (lf 140204713140467) (lf 1062926485256241164) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10330573028833030774792) (lf 1135014319756378152) (lf 1107975676206366756) (lf 10330573028833030774792)) (node (lf 1126004373065261210) (lf 6420223629252828135454) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164807) (lf 1126015363751493665) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293455) (lf 1107963581577969678) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 981886984287633466) (lf 1108000964973576242) (lf 87421577519247)) (node (lf 1548465) (lf 7600878309163263246382) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 74770146443272) (lf 8523604047) (lf 8523604047)) (node (lf 3375425) (lf 13153894438) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 872488965) (lf 3293515) (lf 129755526299716) (lf 872488965)) (node (lf 29140078370853) (lf 954875282128011340) (lf 1098986069003452484) (lf 29140078370853)) (node (lf 117111747322053) (lf 9298113888429124780108) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 882780301137838088) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3473791) (lf 7305793441184017317910) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 6420241635954756255760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59929625468997) (lf 1107974028549603342) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 738667308058443788) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059465) (lf 927831143905607708) (lf 1098962979259269146) (lf 114908697059465)) (node (lf 30239992635415) (lf 7379409283991684235292) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 108862456250406) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672121417788) (lf 675618011981463566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404369013426501148682) (lf 918829992434565166) (lf 1098987168514752550) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 7527055295275178770462) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 6051171642093026263048) (lf 14564368585) (lf 14564368585)) (node (lf 3326235) (lf 8707809036785230168078) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 137452510462026) (lf 2617368583)) (node (lf 3691323431) (lf 963886879429279828) (lf 9076861042636729712710) (lf 3691323431)) (node (lf 118211393167559) (lf 882794046778015752) (lf 118211393167559) (lf 118211393167559)) (node (lf 1646761) (lf 9076861008551869251592) (lf 1646761) (lf 1646761))) (node (node (lf 112711552868493) (lf 837759150552727568) (lf 1062931982814380054) (lf 112711552868493)) (node (lf 104465417232526) (lf 6198808653873847435288) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027697860) (lf 1319022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826975031351) (lf 1125976880844161036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044108140551) (lf 837759151492251678) (lf 909817289648783396) (lf 17044108140551)) (node (lf 3825655833) (lf 6862972507520915324956) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 135247849472033) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204578889919) (lf 9224065669270903930894) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8043618172539944263826) (lf 963869287243235380) (lf 135247849963558) (lf 8043618172539944263826)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 9127215112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309861) (lf 129752439291926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 693636808537489430) (lf 92918464454789)) (node (lf 11342749833) (lf 1144052854756982908) (lf 1108000964973805650) (lf 11342749833)) (node (lf 114912455614601) (lf 738678858970333196) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 9002650696090946486284) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863553039) (lf 878287699444989976) (lf 9224110711864247484442) (lf 43433863553039)) (node (lf 16174686383) (lf 7600770210677578252312) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 1062938032812687382) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007257) (lf 7453376395475658784780) (lf 2007257) (lf 2007257))) (node (node (lf 118209782161559) (lf 810740302842593320) (lf 7748542328248197529636) (lf 118209782161559)) (node (lf 67624059232283) (lf 9371783744745506291740) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 108862456578118) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 1062927584633077774) (lf 3326211) (lf 3326211))) (node (node (lf 103364831715468) (lf 1135014320695902262) (lf 108859033698354) (lf 103364831715468)) (node (lf 499745) (lf 9371927861033094037534) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 675614718278418440) (lf 8389369941) (lf 8389369941)) (node (lf 3162419) (lf 11006165028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033271307) (lf 3187075) (lf 882787994900414486) (lf 5033271307)) (node (lf 7315234853) (lf 7895909104260166680592) (lf 7315234853) (lf 7315234853)) (node (lf 129206509478091) (lf 738678859104550926) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 7231799293808627335180) (lf 7449731119) (lf 7449731119))) (node (node (lf 927828394321764490) (lf 963877532842246168) (lf 7748515301152875118618) (lf 927828394321764490)) (node (lf 64324987412517) (lf 7527109335172172431384) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1125988427864424474) (lf 5436416017) (lf 5436416017)) (node (lf 139105067032763) (lf 9076897039547911536652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878685320454294) (lf 819749701120606252) (lf 108856349179942) (lf 972878685320454294)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068102) (lf 137449758998638) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457297) (lf 8707745986390446866446) (lf 3457297) (lf 3457297))) (node (node (lf 7010483411371519295630) (lf 1135014320964337722) (lf 134148204118066) (lf 7010483411371519295630)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 945830694041731080) (lf 778329) (lf 778329)) (node (lf 3506497) (lf 15838576678) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p38940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b943f253cd83ee03fa5f8c08d022e032a160c09317e10aee15d83f105814a560409294a5ab04dc198481f8dea4b5440f47578eae001a9e5c02b26f54f2617f82248eef21443bb53c78b8a123a442c86711094f1604485bd08f54aee04592baa5c71bd444185208fb31f6437a87f511112fc60fb8104974f022c9714aab8cea2aac06e8ba695432fb459b80a515412aee5f786ed17e12aa65548abb01ca2a4255bcbcb156d4a560f1803d0ee703b400392950ee54f0e106834502ed20560bb84510f2f20543cb537780a60b3c0519376a68f1d349a353c185c604ba9dfc51505d604c29dec3a70e594eee01581d8a773142c30e46898e9a1a229dbc513025d4ed635a872aa7670d4c35886e683bf08540ef53b185c60a729d7c3930e3d4e9e30485fd02864e9c0f8878d8f5a1e329b3c02f26cd4eb60af834b273d4eae2cc85050c394ea631c863b00e112a620684f709511dfe30a877f03e9113e2c8840d089d4e9e2c7814302e54e9610880a50bca07529d1c20d071e028c0ea53a185fe402a9cfc59d02fd4e7603280fca6c34d8420d539b89664e6604880c8902b200c40a53978bc24da29cac8710f0321743c0539385ae14040885391811e4d6a9c7c6950c514e262f3936f16ea1c8260ec57902cd2dd644987a990ba1ea25afcc1d16ea2d7c0cb8b2e983b4e245e4818b18394e362028628a4ef107c26347b7880a04dc34c92768ecf1d9c3db538ba5921a2a9c4c19103122f7a9c3c369254d4e161b58270a707116c0375381841a05dc3d181d0a6ff148c2a5535581264d529bec20f0bce4dba3c9c7930f9721bc3e55369841e4da29bdc13503811e4643e8790a6f31fec1f55377841e05dc08a879110fa1df23f6c8990fd94bbe97781d28f2b21743ca537585961a2a9b9c09500354dc60af8180a6df0e4c0ea536d8c2a04443b188588eff1eb442947638ec61dfa9b5c8690f5b22643d6536982ee1e8c0ea53438b6e4d0a11bc21b046d4d9e2368424a6cb10749a5d34b04511e0e3b38782a6c710649b0d34b044d1e8e3d1888f0f1d21b63b1886ca6bf02d400d535d80560a829adc13900354d66408887d10d54d5e229840b0aa11f3e3b387cea6ab04d400d53538122006a9a8c09700354d3e16b85010d152236447888ca69b00a420e880d0f8208aa9a5c7bf1017214440553498ece1e5a9a3c2d50d154d160428476a6870d9c95353418126071299fc521106b001c41a88670ead4cf60fb81bca67749e4419533986ce305a99bc5790eb94cd609c809300352cf61e281b50409076e0ed838707062cf20edcb3707222d720d6c21503b506a60d681a900354cce04780caa65f18549978738a6631854967932f912e214a996c39f265708540d581daa65308541cc9327878210025ffcbff0b994c961fd932387de0ada990c0df01ba2b5a0e0c08f003506fe0e08011037d4c7e20185052622187423e859f08514c7619183251d5d4c6e6548400a6332b7c06d8af48ff31fe41f553178c6a3f42988c505262218725ffc52d0a5e1a7c2e84bcb9796037c06e8b9c97972f2c06d8bfe884f100c2135301a6020faa98ac21b04c94c4e73386331cf14c4622b84e4a61f18cc812530d863e4012985c08f018d4c261b382f4a60f1d9c42f52ef8c2a1e8c447885490b74bbc0e6483b842a03140ee47db911e20ea3b2c76510b61852143c3910bc6194414384a90fb620a642e8828a60b0cec35f930387d64b3c980c7f7112f226444b516f88fa17323c2c8810f09459e8b785b922cd1fae44787eaa5ff147c97ec19f10661e6643d8798a5f7190c336481990321e1297cc2e1073a08b414b52f78d3618a297ac22d073a0c2a979c39d05c210020bec21702f907fe10981fea5e3190c31452ef8f520fac3b287fea5db32ac20052eb8562461a974c3c106e511fe23f8628a56f148495b8784a5cf1e6c972c8670fa94b8e23b92e1a51a09c20c0c21703014b7e201801a9033220440c52dd803a006a96dc51f25b311e496bc81b10654b564288886a5a718bc73a52d190f61dca39ec7490be61cf23f8c8990fe111062028440a59f1d2439e52cd911e1e8a965c74d0d124b261f5886d10de1ff23acc003033e1e6c3ac881d08f5220e419887990f6220a223c015088d210644c8840906f21a4415c89910551d7620284468d57147c41b86ab0eba21e2431c87f10c51e1e4338786a58f00ac26352c5a52e11ea961c087257a49f23a9c753000d4b06045847b251a09ca95fc083055609ca951c08d25451d863b087d8a57b1f5c3adc0070eba1d6a95dc47b251a49f23b8c8810ee14ae62bc816ca56f2204418481b90f6206a3e9c02904551eee01487558fa6089c3aa87ba8f831d843e052b5880e00cc2598428a5671ee43e852b1900a20ba940c007250208aa957c3210aba4a9a956c2f3254a147a955c851106d4aa64338834a54f148417a92a5906e21443f352a38066006a950c32105e94a7e3ef87b990fe1ee294ec2ff05e54a6e43387e4a53311e494bc00710364a5643d8752a527022c23c52918052089a947c81708314a363eb928b90a2207a944c49708f1205e40b880590fe2012943c08d022e0402942c2292507001c940c7b910fe1d3a93fc08d003549f60438272a4f7021c3eb8272a4f321ec3e952778af214ca3e1c8810f8549d604382ad04e549ce27e82d50d11) (ReplayFast.packedGroup 6 0x1dac3a954bb84be1194a48823508860b94a2054b9826e4262a5bc3c506e552d62e38139289152ce1ca8372a963132499b539188124e4299ac409266952be1ce82d9080131b6636840099f333e420054ad89b220dc34454aba57a09baa54c32105e1529e29d9002a88f126c24b8eb0882b1054403881b08ee1324a23875ca94b001c4029480a94708dc11a82f704ea0bc43f2826ea943168c0bf549f85ca1a4a38bc7170bb21fdaa4ec275046950c62b09430a93700c412f846527ed4c06980873aa933206c23c54978c624672a4ac305046d524e018927e882b10542248445288f154ca23549184be1194320548f8a3a5236224948b8aa61112a44c50309cd509ea138820a90f0d949725485804637aaa0fc46d283d516e2bc9337088a1414a2d5483804600e43a95481892e1072a3fc2a304e5516ea2d8444a8fb00e4a3dc753288a206c9eb547985ea51de94d875681a336ec0118fe2819b034400480cca8eb1a7c297856d0c3951ce1e482bca8e31c1c1e68746a8df1c3c382839b0e5d51b62ea841ca8d700ac039546986ca0bd2a33c3a10e5d51961a686e6a8c35184064546388ba110a19bc32305e90cce19b83ef06654a861b292a0a8c30e8c14c545f8a8e109aa2ec45d28b7118430e545988b210929fed3fd0839515e3eb880b2516515620c93d7a7ae11daa29c3211bad50663199418a8a319041ab86e6a89f00cc212544d8e1a1cbc1f68746a897151c297800b0851512634f85328233046406354478a3a20cc417881b100a11dc9eb8414a7bb4f742904e9f85063a7aa22d3fd0831510e2868692a883141c349543f88f650f696b851ea87706f410a861ca8734b5c23d54378eee1f5a9ffc32327fd50d62368426a86714d428f5431864a010c0aa542f8c6650b631590008edf1064057876f101950ae3ae8445099211249478476a8530b7415c54278ec209baa12c45508851c2e22c84428e131c2c30f8708a7cf09449f35423856209baa10c62b2111507e0178426a83b130c21054198c625062a0dc02127b55066315919ca82f154ca0754158f0a0552a09c32125c950463da83eaa81f1164222540d8066502e21394098b2e1872a03c59b0dcd5016959826ea807100c3145401805200846fc53ff85fe0bc29fec805000d4fee197834b02cd4fe6155826ea7ef045c03853f582a64fce3c38756a7e31d6c3f382f0a7df07dc07e53ed86de0dc420046f78dee18a29f5c3a703bd4fa608480aea7cf008411353e588f64f8e2a993e189921d729efc5b908861114264855308f64b5c55553dda5ae4a4a9edc0390eb54f661d2872ea7af11242648442a7ab00dc084801f0ea61dac05753d385fe4f1e178929fa53e08aa98cc08b26314f0e1b28800a783009411352df811e00cc96f53af88064dba9cbc36505e609c417b938984ea08e23eec76511410ad615a87dd0e9d4bce202821b25e54dde28e92b108394dd610d936f8d2e18a2990c40526f54c662dc836508f60bd4982c7e910414bce018937a955716e42904899a51611ea447c687110321b442a487f87724c1240ac5951029216e106885a90fb13fc9bb487b8d022aaa43bc20d271121d62c9939690df4c8498c4867812e4f1a430c5932785113e27b844e89531774254485f8e964eba42ec74d26e92146106936e909b0d3c979480386920cb20e9c20d03a5074610681d0839b08340e641cf841a073a0eac20d03a91ce63a487388e771d2439d47358e921cd239bc7490e6d043e108810e8e371d2c38d411584220452088c21102211a163a686848d171d343454177841e05da0b9c20f02e505c6107817082eb083c0ba471d8e961c72390c74b0e411c663a587188e3f1d2c38f46878e9a1a1a3d5c8030f55204e42e884c8feb217440947b590ba1ed23afc7f50ebd1fa63fa87e88f3f1fd43cf478b8fea1e2a3b7c7f50edd1e76428879c8f1321443c4476d90a21db2416c86f1059209e43788268fbb21bc3ee484390fa210a41ec87d1079204643e88109093223c4244823911e208a3f9c88f0fe518de44c8636908f2264423485990ce21da3cdc8670f351dae43d876a8ed322043b4485790fe21d231bc8610c6d185642f861490ab216430a485390ae18523ffc8550c291ff6429861487d71ffc1f5474f8ffa0faa003c74f000d1d7e3af80068ea31d4400352a388064a8a0f7c20b03dd07c610581f083e7082c0f941ed841607b2089c211022507d610581f4a68f13f49a353bb842a4eea9dfc21927814ede10c93b6a73700cc9cd539f842e4e7a9c9c21127254d3e3a6934e967b084c59e52f5869e4bd2099c219026504b610c812c825708640954131843204c2212c403084904be10c812e83b308540ec41dd842a0772245c4070915081e10982068407084c10144238806108a214c403085114be204852e8a5b1024296452b881214aa939c74d24e510862018420888b10142224443880a110a298c4090a6114ce2048532891f101c2474183842e060a0bfc21702fd12262038488891b101c2464235843608d2118c21b046108ce10d82328473086c11c420184260802102c21304094eb610c93bea6cf100c9b35307842e4eb241dc3a310751fee12a83eb0ff61f2643e87c890030bd43f282708fef0fac30a930710011fc61f5836d0fe21fda9e8c7f707d54f3e1f5880310014b9617a82730fcb)) (q (ReplayFast.packedGroup 6 0xfcc98d8219042608541bc80d5030e31d40e780ff0f4e209c1ec936304ea033423e860b811632da1ecc219042a0fe41ff849109f6033414c808b0c92129a1bcc219042a001ca2287b909225724113410b98aa027c0158c31001600741098215042e2b2456e810b030e062c58583d90bc20de21ecccb10426085c583841b14f220340b3875f0072328a1bccc55013e32c40858185042e084c56e82151592062c0c48afd07b22c2c018860b06f21bfcae68b0d11261ea44284379842e0854564821315ba042c0c2818915fa0fe41f983788c170ff41fc82170d4614ec1898cbb15f2170c352872b16190f6610b8b0b04262b7410a8ac90ba21ba438086ff161e2c342fd83bf10a21e8444b873b0c561ce2085c217042a2b2404f800b001200741098ca5037a042c2e28cb70c1617841ec460b842e084c56e8cb1160e106c53c880502ce2c2465181490116001a1ecc213042a002c0048c55194a06f408585c700620ff41fc821707b21a8c189872b15f21a9458643d9842e085456481cf0f4e1d8c3d2883d0f421eb40858519194a084c56e800b0012007429f85ff0c16573c0f983d90221573e1098215037a171465b85ab042e2b7406c80d501ba4b12085c009001608541098ca5037606f410b8ac9013e32c430c8cbb0a962c1c2f0853b039e1ea444995cd0216172aae6c6e90dfe2c349bfc3930e39042e10b82151592027c62a86190a962c1c2f081cf259a32ec65885370012002c1098ca503760d6c0de85ab15ba30940158c3104121724665937f01b6035408587d90bf61ffa9bfc213042a002c0048ca5037a17240dd821715ba0fccae6874526fd573610b821315ba0fcc3d087ad03e617ec58795cb8e021d12ae4c27501994dfe1df8b0e94f318649bf409f8066315204ec219042a027404f8a78ab4b1424ad255c780620a4c11c55c58b761482ae1c09303ee04d4a844cdb88ca110a14fcd21064a336a14dc29b07ee0a7aac0c041099e56043a9476f89321dbaae0c347046d56fe039806d0b32144c30e55bd85ae140434455bb880a101c28384e294ab17e42fb894f07a62952adcc4fb0bba214aadbc5bb0a3d0a3e2cf859708890a2e148828b08010a26144828f080156d628e92b1a562106a9dac3a1276956ce1cf80c6ab630254270848aab5f191c97b55ad8a261902ad3d5a72b5756ac26884d323b156ae8f584cf23bd56a61e98204ab4f3dcc7b584cd1ed9569616e80f7025d568e29d9578ab430f443a3559f8e121c3c34b872eab3b0f343a1559b888656243ae5599a9d61c72acbc239069e08d2acac02d04b608da3cfc79f1041564e11a839d046d56461ca8238ab1f01940c1558d8b6e5612ac5c5c3289156262cc93b8ab0f134423d558588f64b5e96b8520ab07201cac0c81b268955fe22b861caafb0f2c0b18206aaf70b841cb8400aaf355cc20e557790721472abac0830ebd55ce958851e96230dd40dd4ae18432084c07e4a718432084c10b8b1114e2037457055718b861232ab7c49729c94d860149360aadb023408b802b17e20324ab5c3a3035955a604a86470919559ea3286c725e155963669464aac7165c2918582a98f1814306860f0dda0ecca635561826e15ec34e852eaabf0eb419d87f8aabb179c44692cd0e3e0dac0e94b758bce02ac32881d316ea1c7aaadc3cd0da61d0aa6bc4b129ad55661d286650e59555e2d48359030555562cc85a702d1554e2d4817eaaa34dbc397554f8056077aaa6c18326ce1542a27c57d0eb91e8e3d181729f9b12f4a27437d819e0324171813086f70d9c1b58fcc86230dec1f6837c861f0c441fa830eaa9754ac5ee4b5d83162d72aa4d4e10d114d2e9a5841aaa8f0a0ca6d532f8bf60efc9975545877e1ceaaa1c8970e752d9e5b38bd10312304aaa0c1390b8e06f259ccbed167206245c4553f962a2e440c88b84aa7b148c2e6553b8c42189438281b90e0d54e608b806eaa6f224c3d481d0aa6b074c9c995338ec61e9aa98c36b04e554be18f82f0a79b024c9e6552d8afa0cbaa95cc1b03122dcaa94c5790a65549e2de836b25755496141942697e300ac5f85523a5161efaa90c5b90a3d547e40d951d811211eaa8dc0290831546694d82f0a5c3022c9709292aa2f020c07553878b764e1a3bbc7770f7d545604b85c50919544ea1b80ecaa232f045da814515b52f263758bc8aa1f0244259848aaa1b0a6406353df81124f7aa85c6b90e714bbe1c980a525dd54260ef81baaa0f07c43b38614aa070b24a81550580521072a81c1f302261d8c3d9536380524d8aa80d2b10a3953fe29185caa9fb139c22154278116509aa7dc029251d53e63f4929ca84f509c23b54f78832205ca7254f5a57a09caa79c1e301d94d9617f802926c91f663ec8272a9e3221437a54ef936219d44d654ed843618a23ddc7bb04e153ae44687fea9d34d3c9ca9392913322643eb54e78b6e1482a72c08b08ed4fa603c93e8a7ab01e49ea40d1881600a406854e38902006a9e0c27d0f724f02a70c86d113d537e3219374a9bb191404884b50915536e03e826ea9b301f41b38800a9af191424554d590e21a2aa69c3cf0409534603583550305533e34f85c7027214c2a66c4490c81532e1e494c986960cbaa09c3652825531e38e94c5911a1fe2a61d2792905530624b841d08f214d42d58530a97f4af413854bd8162) (q (ReplayFast.packedGroup 6 0x130c63a840b012a575c29e8cb50abe1482193d6110432084c104821507f22ca454083b1064e2dcc39786b10d5e2d245b683810686164c6129623166a18ec5b882d726f21e440bb80530c7e2d8ab11c05105a6042c0bb562187e61be49c78746ac3b186c1ff8692864f1c44b0883270e125872b0fc6b316d9587655d8d7b042a086454082132c3a2dc4325864d16ce2cec9638c4f26bb014c0288b630c7e2cd2963c2190c36085c9ae863f08da4b1c036535d84320fe41ff821700ea01bc12f935cac3b085410c8a81042e18ec31c8b3500ea0144627432787e61d1c1c3874b0426085459483b104322a04b0882090c360ffc35c86cb169a050419f869316e20b5c1b293d10fda0c9a55dc3f30dd21d1455d485390a6586e4218566ac3308641098a8d05ae2f125aec213042a2d72b0bc213042a085c563818b15b558560c485e717b958461098215042e2b8c0c48ad095770fe4374872d0432084c10a861b16be58343758ab32c22585416782d71576527c60c5615842a2d641fc86e90e5a306c2f3839304262f0c2fd83bf042e2c1410c8ab30e920824b0a9617183218e460884ff0b2a1fdab0bc209279e21cc10c95bd156558561098bc30bf6085c582821915661d24104834517c618ec60c85010c7e1a2460888710b2a1d92b08c213042a58445af56138ec61d3ab08c3f90dd21cb4b0686eb0c360ffc34986711831583e0a0833f282207d2b06c213042a1bc4376954a8dd7084c10a86eb16bb2d745e35413855a504ab05c28f0c395826221875d0892154cada5607ac0e3fbaa8fd51f1065581e29d8fe2ac0b09f411353f981064fe2b01c20d0422082c5398067163d02b6106821100fa02b2b00c163040551ae097946b026157fe06281deabfb02043af55fb89621232587c27f161e09c2afcc0870ebd57de22285050eb957d6959822aabe70e7418455f1874a0b6414b55ef8d36190c3875513aa2609ca97ed5c50b764bf2af6c48d0a06123aaf5c08b294957a632186970e461c32af3c4090d3253b2af2c03709a24b12af0c29b13094cf600580092679219e203813910ce171430f8532abbf140c34f9449281214c2aedc543084d54b62bb875c910700ac93f460b8a3e220c379409b8136182aa86c4590c814a7e10c821507f2186c1ff84bf019a336414c4b078016032206ac2b901f9026e03e8219042a026c9cd952d160d026e06a847d160e01f4aed929f0856186430d952d005611c4a86809aabb7086410a8077019254b63168c70aa1b112c3168c4699b3086410a803101912cce21584e8960f01dc58395d919692c1e0418c74955b0ffc1f982bc95170ff410983f3042e0594a96816681c301f463440d581aa086410a83f907fe01dc3228483013a2d8406680c900620a6204dc09b013d035603b80d52bb6003410d8219042a0fe41ff94dd2a19035620395e12bbe2a2c55695db26de2c1c28c86190b06038406a875d16660c8c3188d32966718c466c40d5960e14642e78215042601dc06a8c9f03762ccc63a4c9f87f20fcc1ba4adf8ac24a9a556c3fd07e60cc2545d5df080e2c1c28c8213042e2a2c18a8aac95172a2c0b24aadabbe2c1c28c84071516084c10a821700ee16ac9b781670b9e154c0dd835b254e32b2545c13526de173a070c077013a020c64f40d78426085c56f814517a5035610c821301ae2ab406a8bb681af086410980d701c22a2aaf1c6350c6234b2af0c407271e577e2d58b0700ee122c24895db043208549cd8cb1198a577600195a2abb701dc10c821301fe2d865b0807918e92d86629807918a92ad62af831f254d027610c821301fd026e10c8215013a2ad404d8b60abb3086410995d789c203faaeacc930b8a31e2ae9c44900dd57463198d22ab9f33dcae6c6350c5a34a2ae4cd47253f18b46a74cf79abe18bc68f4c1d84a24d8a599c219042608540058cf6960f2c1c10c8213042a01dc0418b33010e01f49a5929f18394d8631a8ceca6970ff41fc83ff07e631b42e28c5a983b186410c821507f2186c1ff939b183a0a6425a8645019256c40158471013e4d2c67885c51a994d2e98d85c51ab6112c622531b99ea112c61b4c1d8432084c10a8c1d01994a7e0188cf78192307623e80fe96672c1c64985c5010e31e2586cb0d01063242587c003253e0bca586c08518e92c2e3178c989613112c04f4b0795ba01dc0458213042a0fe41f98d6515fb04e4aa08b1095f3084c10b813718392b76045808719ed2a7618f8d1e94f3022c03e8c6a907b356c3168d7087b307440f887ad0f410de60b9810b8f224de204fc3fd18aa0fe41f983ff00624c6c0158c31013e042c12892ec839f17ec1df81f2821708641fe83ff04ca2a7204fcc55005600c404f801d07fa0fe41ff83f3186232c498d810b0096014441e81cf0c0e17849a5936107160b3c1ec837901aa061c088953303990f66618805107fa0ffc10983d8839f00240058c55006200ac085883d1862014402583f907fa0ffc1f9931b013e32c400e8213042a29e40e781bd179a32940c7837894f300240058c55006200ac085883d18620144025809f19620fe41fe83ff07e64c6c00e8213042a073c0de8379030e329241ecc3100a20ff410a83ff04ca2cca0e7cc55005630c4085805100960ff401883ff013e002400e8213039e0f661328b7a839f32c41fc83fd07fe) (ReplayFast.packedGroup 6 0x51922dac215031a063c0cb8213032216d458c83f90e5e2cb41c385d90a820864539961d1656140416b874d042e2af455d82090c360ffc1f987470e8a1b3c34d870d0ffe2154323888d0ec61c7c325864d164254fc2618299013208b408a8051162516d60c78213031a065c0c8821507f21cbc59683870bb2150410c8a732c3a2cac28082d70e9a085c55e8209068616d436787f7075a2e9458d46cf842a084c10b8abd0b1e58a459345b5831a063c0cb8213042a06441fc872f2c3a2cac55d8b5f0e1219c46bf45b38a8208540c6818f032e0864109819114e65874595850105ae1d3410b8abd1576082435185b3165a17641c3871d11261d942c9858f164a2c9c359962916322d7c1a194c68b671ac41fc872d0a8208540c6818f032e0864109819114e6587459582d70e9a085c55e8abb0412186c1ff83f316320e041a185b316be567c1d9864707d64f3c3c088a30e7619dc58b82bd01a64e4c04c84c3053a2c84053953e8b67085410983f90e5a1a5c48589090df218a22a0c18d031e065c10a821303220c4e485890907e617a42f685b50b6617ac5938b5f06262c8a20bd34902ed0c4e3a387450d9e0c4c32386288627186c27185771ac9063e20b82130e2e063410a83130a82063c2f485ed178258a45af441784261c5c49f8941157608541fc87490e9630a45af8417178d15061098717042a0634b0b85930b1e16545df8bc1177658a45af85410c7258641098bc50626086454683ff07e618fc5bc8051022a1e0443886890cee0ae45cd4541842608645468215163a186c04c80a524ee2ef2189c21304322a34150c50109fe2f1431c8bba831f063410982150e2e2c742ed8219151a585c10487650ffe185444987cd259a1f6c3c19349031e2f1431d863916f22eec1a28c24831f063410982150e2e2c740c785db04322a34b0b8abb07f2186c34182d70a821a8c3978b5d10be192c3268bbd2a7e2cdc5df82a117560d0c9be8c25013249dc5dd42a18426086454683fd07f20a8404c811500a20c4c1168b7885430fe430d83ff0542131c116841f0c812cde1098219151a085458e83f907fe1a944288bab01320a8410e822d16f201441a282568a83084c10c8a8d042a2c741fc937f178e1cbc35786b1177e2eac1a1838b184a150238bc18d2c2e08641098209042a0fe40c585ef14ee1c5c5af87492c3a2d6c2808b370e5a1cbcacf86a30c8e1abc5aa85d50b261ffc65b87db0b7214fa59bc215031a062cb0e8b5b0e2e585c55d8b5d0e1235ec326864b166e2d4410c821514ee4b1c627805300a22d3c31f8b308e2f08540c6818b0c360ffc38b869316b51c5e59f818d07e61d1c10c8215031629dc28082d70e9a17bcb0b821304120fe410b8ba52c522d2c0b58b5702820cfc66f858f0dae1cbc670871716b92cfe10a818d03160eecb108b3e86f317ecaa241eb83d6140416b87f707d6072c3c087952726078c0b941eb85ae07ac0f38378831b55440c68217160a08545ac82191566084c5e18abb0c320ff410483f91b024de41a2833f06862f8c6058c070c762e9460c8b5f0a0217ecacc872f0dce18fca9586b91822179c2ca932eab33085c582821516b2084c5e182090d461acc3588c172a5617842c99598aaa306344fb89f904262f0c55d821507f21d243a58c2916be54ac37c9550a6f30634b198d812c46085c582821516b20864559821317862aec10483f907fe0fac3fc93790f021e54b17888d0f923044b188be300a2218460b962d0e5e54ac31c85e710be095c60c821d0a02193408a8bef01320a82b18c18d2c663604b119630ac67084c5e18215077e0edc5af8ba51815360610a818d16b2084c5e183f907160e4c6038d812a5558c610b8b0504322acc10483eb2c5e18fc608562f8f2a1654612562d8d461abca9585e70e39588e10c8ab3064f0b4c16b8be30c7630620c6cabb0432084c10482152c220c9c0c48385152e06342ff860d0c0a164c2c7859517ae2f645e696232c522d7cb12962b279e0b4c16b8b810c7a2f6ab15c213068a18fc5c056258c320ff410988a3112a1ce435c86e70d461abcb12562987e6589e3648746ac47084c10a83ad07662ee41ebcba516bd063610983270312086454b83852c22082410a818d17020f5c5af961d17b61d345b983ad174a2ee25b9c3452c450f5eb0883450432084c0c48a97070a08243a483b32c45063610983270312086454b96111576082410a83f916e606341eb833f06862ee45d9863b17b614045d28b5f0e661ae43668bd90be61ce445087652c2a3606358872e8e67084c10a8189174a2d7c10c8a970a020e1430c820927665194b0a8bdd0e121a8c6c0871d1122224c43687650e6656f25d2c3f30d961d1a0c6c3270312084c0c683af174a58861ff83f30571105eb10872e831b0c9c0c4821904262a5c30d83ff031a0b5c20b56258e3a2f720c6c209064e06245b9838526f21e44b08818d02ed15060bb93a50a82012c0279444984b014c0bb4b7384261d3431d8bda831b084c19381890c360ffc0c6874d082f1a4c5ed418d864e084c0c4961104322a5c025818d009e1d7c406883900a62f344a88953070a2aec30c8209042a186c9e7937907d620fc3c887a902e64e945b38b7317ae105c20f8d55097e191c314936f0d3e15225b9d3a50432084c30d85e12746075404c93d5098e)))) (q (q (ReplayFast.packedGroup 6 0x8541f982cf05ae54fc5b886590cc20c9c3a287470d361c32193c219042616cc0c38189152e0b5c5b8818d042a0b3ca9f866317a202943309615258e5844324847f10be224c3d4937c8397084c2d9818703120e14b088209042a0fe40e585ff0c0a163c2c9859517b22f5c5e696292c562d7c9e796250dd25834357872a8397084c2d98187031258440c68649042a072c19f834317722ecc5d28b5f044a4b1cb0a87092c1a217c449888b112e0c9c2f98bd90d9a2ae43998b70864f086410985b3030e062454b82090eca140439c8b710d722ae2112c18d0c320fe49d986b12bde1caa0e5c219042616cc0c38189152e0e14b08818d0c92082410a874f0ff20fac436962f044a2dcc0e583270fee58542f28b670cbe1f6c5b843278b66061c0c4821317022f340c68649064e1a1c31e8b70864f034c10985b3030e06244a88953031a085430d83f309aa2f5427384e90c8a10fc5ec85f316be1d143a3869b0dee1c320e5c209030e0e143fc8225279e22543a787630432084c2d98189152e0634324821507e6072c08885fd01460294a9f8b670cca4b1c38f86e90a81089610c82130b66061c0c48a97070a0634324821509f614045b38b710cbe198c963953f014655720e5c74f0fee1d8c0e5811083d71bdc5af41c98d364bc20c3c2250392061c10c8ab3042e2c142d9818d0c920824b1981eb184e1f6c60c863b0c722f8c03a8051189507ae2d99633044a07240c382191566085c5828213178606343248209042a57a438b8b5f0e920c9c60c82d703d64f3c3028593112a305c39086af18350c9e10982150b660634af4871726f22d7a112c1c9030e08645598217160a084c5e185b3031a1924104821507ca0cfc1a18b4b180e2e945af85fb044a1ac435992c7182e179c2c9872110ee224c05180a50eca2fbc5b385010cc63062112c217160a0cfc5a5834517c60f844fb89f9031a18641fc863b2ace306439583dd258d072610b8b0513ee27e40c6861907f21a8c1128c1b0e56072419f95671695072610c8ab303922fbc16781870b660824193860d0c0a4e8c3d4963307d50c9e0c683f90d46089460d872b0c86086455981c917de085c58289f713f216cc30c8213042a21f460883270bca17845b38c17083e15243f5c69f0c510c9e10c8ab3042e2c140e48bef10fa3044051818726d2014431f8be2844b086455981c917de0b3c1ee8c190e96061c10b8b050b660824b19863b0c722f8c60883452c5e0faa0e4c21915660c9c11292c70bce0864559821317860634324861b07ba30643318c1309f602943f58763104e044425380d301ba07223f5c2191566063411292c707ba30643318c13030e1e9c9d243dd8bce1d2c0c382191566085c5828213178616cc0c68649041208542809633269e21c4439886d0f024f3c9bf833f17c62d2c31f8ba518222d7c2ca85fb10a908960c382191566063433086651832304c05285e5044a1e9c0ea422584322acc28082d7031a192430d8763104e21b49c984a70d0e034c26881c988e6139c60a41878b66084c5e1818704322acc10b8b05031a0f741c781c907160e4c5f78c071836198460c87eb00a208945f186a325e91fae10c8ab30a02063432486ad822a1e04a6a422597de063432d8c0704322acc10b8b0513ee27e4028804f00962f8c3ad822d0f7e089431486ad1a251f6e16b850127150d7e2808881269d043610982150b660634af4835f0a7e062c38b8b5f0bda1d2410c8a8d0bb6585c35182090d5e1ac45df810d175514fe2d9835f2c2e0634af486a30c9208641098209042a29dc58e87170bde2d7c3a487eb0d5e1ac45aa8b470baa04362c98343199616f42dd8cb70a7e1914612883f0fb631549a487ff021a05da3f5c213042a2c741df85ef043229dcb0b821716ba1bac2ec87191116224444b886d0e721ae49a78b5b0c7618e498d8b3086bf0634af485b30426085438b8b5f0de2332a181c213042a16cc0c695e90e2e2d7c59483b12c221a8c104835f2c1a0da43588b4906861fe43f5830296e3084c10a8b7103122f6a55cc213042a16cc1f9874316be584410c82170c7618e403a946525ae014402b8ab8a8cb084c10a8b3503122e029bcc6d726f14dfe0288345022a07249e7537984322acc10b8b050c7618e45f1931b80ea014496bcc4f189a1cc462347cb85a601441a2874f0f96095a963c5b304260854aa5527787661ce25a5c5b3042608546058bb503162d2a6c0c09109191bde32186f69aff00f49624d7b8d3a15dc2994ce185ae1a1a447c2d70a02223a66fc645184b024425a848c96a3028c5a84bdf880e53b25e4c61b080e100c25f4b57908e1e820c7c18f04dd2cfe10c821704be01b259bd53302292cb610c821708da01ba592d2bd29b5027e67886190c364c6c238809e9637176437785c09633097c11a4abba59a074238bc3f30e891be696b84788b6b13441589426831b06342d9c213042a06fc65245418e8a11fe23f86ef0dda2f7a23fcbc91785063e15180fc831b150410a818d031e065c10c8213032229ccb0e8b2b0a020b5c3a6890b042e2af44848abb0c320ff41fc861b0b661cbc59685d9070e16d45af8709076635ec6bf864b0cea2c8459186f90b26163c2ca8b25164e2c7c20f86e70d8a11fc25f46f98426085c10a8abd0c3208243fe87f7112e0cfc39c8b1b0d72) (q (ReplayFast.packedGroup 6 0x336a5a9c5c30cb6577c2474b4f889208925a6d457048e09ba5a5c46508892d262dc808925312d1e17f952e968b21643de4b3f810e0d94a3b929c967709fcafa8b0e966b0d9494e4b318fce16ac405848d09225412594c5cf00952c7e17f8b1d86d216ec9564b058a763c52556c5ab15592ae6acd848a956701142af95f92aed2ab6248848c906b20d428f4a81810e4e5a43fc74910fd0d7e3a6835e8fb708443ed47cb84221f2a447c211111d29de1088b728edf01fc3b74a55810a56024fcc0832a25254e2d1954c9253082c9974927811e50ea40ac20f102906361d6818c910300b459f487d810e504a43bc2112b7121861c0955e90bf1154abf48518b2a21f2401c39310ed0f5e28183d686270b5c18941878596061a3fcc0252c091d3e1a495c08e67086caf0472181222b8238dc01f27d11c5e1c88b748e1300aca9c46f78a023382375c6452bf51b3e2f88a548d8f11acaed46c3812a575a359c1372a51196e32395708c23179c42f46058bce21422ffc3c9100516ce1e395ca8a830f2cb00453f874657fa26ac0952bb1129e1e9874288ff0f4c103443f8b36559220fc3592aa5105e2d394d087c30d540bf43dd8a1204ba1ebc50508490d8e1f883fb06590c9e2ee84a686271404088939519c10c0e16c82b6854300c4149823483970b2c344418d87020cec3a741878cf21a22086c2db28e503661fd83f70611013e02984ff082e1852025c04b0b66063432482190426082410a8217009e062c2ed8191151a2b6c06c863f0c762eec1508bc50b2a1d349a788712c5e1d9419f85ed07ae2d2a06cc04b0b66013c0c582130322063410a8b7901b257a438b810d16be1bac66540d98b66012c0278191042e084c0c58adb04322a3402882d3128224fc0c686490c320ff410a86e70542036408a80a3014a54fc5de86650cba18a45ae86c30d8e1b1434d847f2a2205ac67340d98426086454686190542085c56d805105a61df43c08791102221c4430868b177e2f1431c8bbb0b2a4d5a027c04b0b6606343248219042a14fc02780d9030e585c53b83030396140427f8b5b0c722d3a0e5c219042a29dc598805105a6072c08943038432085453b8b3100a20d141098b1d0c92034c0f180dd16a60c0c5ad934f10e21e540b843038432186c10b863900ea13a461a82258afa11120e5c219042a29dc598805105a6084c58e85ef0c32082410b877d0f021e0c40888710d162d6c31c8075169e30842ca84530c2a102c2ea855116a9061e025804f0d7216cc10c8213042a085c0cb8a73157a061c589834505a601440e58b2b0c7201d458f8c470b2a13fc11287cd04aa0c0c089877d0f2205da181c213042a0ffc1f980d305660afc58b4225842a08641098a7309fe085c55e85950c361e043fa811308a2034c21584d309d22c8a0e5c213042e08542d9804b032e2af410c8a7300a20634324934f10d221c444b81cb0d9e2d7c378927683971e541a2817681b316cc025818d0c9218ec31f81cb0432084c10482152c2e29dc58e8b5b169e06542f7874d05ae14049a7859500a621c43c087f50eca044c08a84530bae175406c81eb804e4ff20e5c04b0b66063432482190426082410a82170332065c5398abd16562c7c3a682d70a024d3c2ca805310e221b43c087f50226045422884530082009c3af880d030e21542eb946c830f012c2d98213042a0c4a027c04b0c320ff429f86e6809716cc10c8215030e2d64540804b05a60b5c59a863b16e1012e1098215030e012c0698b2904322a0406d8aad1689012e0258215030e2d642d9821307f2013c374872b0e2e2d7c3a48302809f085c10a818715a20864540935d00960c9c10a818716b2084c59483b104322a040c6861907fa0824089878103961b9c02793b32bd22d24614838107d5072e10a8219030e2a0419381130f02012c10a818716b2084c59483b1124e24a40c68209009e072c1f5838307022cec5a4865b044a1b0c31441cb842a061c49389290b660634109874903d630a2027c217042a061c568833f06862d345a48ba50449012e1938215030e2d642d982131652064c1d8821915024b1c1b185fd0bc6177c5b38b6d03960f745af870907c2012c0898779087e225ca85404b842e085456882191502014c027804b16c6511420f8d54887f072c10a818716b24b1c1c3818d0c9218641fe877b111a1c6c35186e687c30f743848213042a16cc1b181cb030e4b1c2ef8b6d0bc62d9c59482191502063430c861b01a6078c06e8ce716d613a42738af90962152a1eec2150426061c594821915020f7406d962116890f760c38215258e0d8c10985fd16b20e1c3a58b290762085c56882092c1e2e945a64363a58e0d8c0e5c6e907e6084c10a85b3258e061c0e58b5886c708540c38b59070e1d2c193821316520ec410b8ad10b660634324861907fa082438f888b1126225444b93cf067e0d0c5a68b49174a2d7c2fd87390eca1ae42c9961f0dcd0c9e10a818716b2084c59483b1042e2b4410c8a810b66063432482090c22181c27d850116ce2dc4331865f258e076c193871f112a4f3c1a2863b16690c9e2d98213042a0fcc37481cb8dda1d145af41878b66061c19383dd06c6072a1eec219042616cc0c38189152e063410a874d0e962dc45ee865f0cc22f4406680a518450c9e10c82130b66061c0c48a97031a) (ReplayFast.packedGroup 6 0x1fae32387eaadcb0bdc35b56e3888a1d7422484e1090e3dcc29596590a6a3012b70c4d12d595b7e2be857702755b767dc81372055429e8538135026e4422853d0630272429ab6dc5bb0e260dac30556d98c5e48d2b6bc62f21515b4e85a862f2105505601f9414a17342e409a8137222942e68358139217149d61b280870ec249d4b6956d58c563fc2b69c76104e60ac47a056d1a57a4afab67c2490eb55b3609b8fc0ad971d1436a55fd807e57f2b64c31f27e15b1e0138ea6ad8b18bc8b556c3818e131ab60c08706ca5afe18f9478ad7b0aac94a527b8eb60ac493d479f81161e7ab5dc1e306ca27e2b5cc4991ddd58d6b1a90d6ad6f12ec30e56b584fe09bab59c62f208555beab7881729015ac60148b3ead5f410c09c8fd8ad5b0ac494a56ab892e4f5a41fc2b104e51eae3d5883ead5318bc8fa56a789be1872b52c59d2abd5a8e2e48cdead4311249ef479fa5261e7c0cf55f5abea0bd2b4fc3f105315266a4c841caa3f547ca90535d8b7220e44108aab0aa64d7288dc62f22355a763af966aad371724246569980f6395ab4bd1630c5e44b2b4ad18b0c5e480aa0ac75b28295a4e3178ee4ad2309fca55c03d056252aab47c62f1fb15a363179010ad1718bc7fa56898c5e449ab43d1812d0b18bc8f556838c5e3f7ab40c62f23bd59fe0cf814b05e959f63cd819eacf74f7c01c84651c0959e63179052acef11949ef567586ca49d2b39d31b091959c60f192feacdf4b4c7334aad955a1072b36c13d2cc1566e26a959aacd720e440694d0a2b318bc8ac56698c5e436ab33cfdf2ccb18bc7f65663aa0a2ab6556851eacc3061409d565f807a57f2b2ec1950a41596e13f95b8acb300f4aba565788c259562b9844488c715cc231559bab621384acd5289811216e49444bdd81122f72b29c5cd0e1d594624b92d8ac9f0f14101564d804a39aab25d1e7027243d2b24cfb7026e4072b06cfb3026e3ff2412d60d1f65114e22988111049591e3f082f4ac8b157c55556439ffa04e47e5564184fe1f961b295b90fca4a72b1fc47f0e1d58f61b38272ab73021cadc563ba06a04dc7dd443b810e10eab1ccfd3027240d2b1bc26b05e53ec67d881371fd13efe82081371f7d58d609c8fe89faf410409c8fd69fab58d47ea81371f5d58d60c281391fa958ce7e981351f754b6604485b925b2548629d9520ac631db43df562f80fe4ff2b16c53b086558ae7f18ea0ac53009c7325625850609c2b11c02500fa09f49404fd59f7a04d47ea56219ce204dc731561f82723b12058c48d092202c27f1c0251fc5587625193fcac3301ec3af443ba6fe0d94ae54433887610ccada561785ce0f72b0ac06d276e01cab08c53b2099204e4098892ac1f14ec73b560d826a3f2ab02c2ff2005580612a87cf10e557fe03d875aabf701e43ad55f5833e1e743f35357810e0d949ab55ef85664a52af0c0291fc1576e0148fdeabb3011426982b103c627e2aebc5c9091d572e3eb8270a82b1f5c9fc5105a20a0d948eb47e1a82a1f823c7c8490f1d570608b80c6ab730d941384fc99f6204d47e44fdb9f8604d47ed5501aa025412acfc38510e956667eb81351f7d55ce09a8fd8a97352e48fa53638c5a18d48004be38a762f8a995c06f00da11241269362906320c49538785032605521bec00b0022360424595730a1204c41be83f7265555ce00580112ae64bd2ac0d1590c5e44aaabfd29b168d55de3169052aae7002c0088d8103560322ab8c7e91111557e08b800b2abd559e2dc80891069559614c9510aabf1c241f0c3e100e1557628184beaaa7546403655518c5a410aaa6c2dd0801552e817862b206554fe021953eaa8b00846e0553f855a52aaa9cc53b206154ce3169020956714ec559552f879e080aa95c62d1fd95266a4c8806aa3305f40bf85a700e1544e2cb854aaa2306b4063550b8f7e4f5e405928b27ae546aa6ac80b25565346a47841aa98f15e422254a981224c6c30e84db091551b62a98b4aa8cb18cca2bc62f1f5550ee09284e6a82718bc7d353e985ca0bac06553e18b9e123a9d9cf630a763d729d2c62b1ec14e5e005846500e54e2e10a8219018d4cbe1cf839d265e0fdc1cf839d0262031a9bfc0450eb54df61ca830aa54b4a9428e53798c6a3e22996d32d019d4da625d8125019505361b287e92bf2053417a535da7c254729abd47705e52cee1b28b3aa69f11bc038532f819e143c063531b895e187297ac0c92ad6032a582cb051e1d118e2318444a58f0e640d65277abda1872783c6170aa13016406841a95ef30145d5814315ed344e2f1876499cf3cdc79d84cd1e69338679083651e3530a606483a30195309e2a8852e984b13347ca4c23879e081a610cf7305fe3ea25f7cbef1e29306e2b68c1988c2111260ac2dd05791ef611495190f79304e1e8874498231cbc9748706852b06ec2e8428d852a0a342004c078b724f7c28f844925612fbe17f8f0697c755cc20d4bdd8b7211e25edc839101a1474218841a97b318cc7d54bd597aa3d825ebc62f1f512f563168f5897a32f147b04bcd85fe3dca5e2c6351f192ee62308bb38aea11125d2cb751e092e063178fa096eb18bc7894b738c6a2dc63178f8c96db3c145b5c62f1e9d2d9e3158f6496c72d8c41c8aaa96c702243af4b5f8b7254725aec6331f212d6e17f94a896b316ac6c04b558992))) (q (ReplayFast.packedGroup 6 0x1914270925d2e8e3e7a828d73f2e92513c2648a811fb642e488d905084874f1441087610485446eb1d96cd055a549a828c62f24c13f6e540973f169a190c5f1c62f24b52a06ba482250892513c264973f0032005c88d86290d361a54540959b2e8a30145f197471e29301682d8f190a7657f46024c17ac22414495895b69503102c2a781350ba63f6c95d85bb06d22a0481d853b0622305a540c00b2e864f147f7881d10424a6c3b08a80a57740fcba1905a9fb704d47ee81351fa63f6c2db853b06224ce288dd749289e5cfc5a6911b2576191427090512e8e3c4295dd73f2e92446ca2784c9026a4aecb8b800b0b7254744108761048620843b0881d25362a047f952bb89923f747e992bb0b6e2084ba7c08b08f54aee3b08fdd04863f4a88dd44f099204d45a68019002e56bc321911b169a0d9481b904b0b720ab495d574d848a0bd20e4c019002e0722ba4d6612e915d2eb509742ae935d14b9f5747807e0d9c04196d0ae8b18bcab942438fd2022c1b3875f05ea090c13950bf8c5e42fab9fd73f2e8a2094b0682250892513c09a8b4d0032005ca8f8bfd0c521a548ddd00720062f8e2dd8be297fb13843228487237646dc7af831105760d9415885bb17f9547e26486d72a3d5d16b308824ae8714ec9589520965309cc37a868108f50dde1f983f906ee2ca2af2c0852bc95d062dc91acaa3f401c7fd90030b76547aa1fc5b7099250fab9fcb4d0032005c34d86290c863ffab9ec5a10a955cee156827f010e09baa98c0872a615cde3159186ae6b18ccb97c62f24bd5c36b8691b0a8ab20344109454a4ab18bc92a57018c5e4922b7bd6f72e024482b73c3232dcd42e631790b8969b2d34b95d68d1fe940563159014adb75b6c81e56e38c5e469293dd6e32d5d2d36b978b4d24f65cdcb9a83232e5618acb575739a09204e47ee5737969a49ec01496cf0c5e5abab9ad72f169a49ec0149643030a596c04387d70eb65aac01e8ffb1e0a138480296df0eb95cce270875cad9b5b3482157318c563f02b97cb4d1faa49ec01496cf2c195976b2e9430a8fb020401e81e328fa1d5ab95c27f010e4f0a5a6cb4d0c665caab96c62b20a55caea168b4cadb718ac81c4b4d969a5c8cb6d57258c5e494ab91c62f20a95b6e8028b4d969a5b6ab67c27f2cb6021c1b287d72d9e20025a6d27b005209fc5a6862f2e4a5824a0a9723207150560419414ae4b18bc29d86d720a52d3693d827f0052125c0458b4d28f55b6eb9296daae530da4b3ec081007a078cb3e8756ae4b49ecb2096d4adb749ec014971b2c121324ab78ffb09c25b6cb35572389c23c4ab8dc53b2dab1b5c80155ff804e57fa3fbc5390a6e1fdaa51c62b226d49eea51927b1fbd51f63c3815486fb4c6c1be532f86d616ecae292e3106649e433e927ca4f75b54a51947d0c92002ca5d971b265e40040438ff506ca3c146de802324f55bce01196f2ae374cbc27090012e36513cb9256f38072002cb79527b806e49eab85c7d72e154cbeb9190011fea20943248019002e002c0088f0501060ac4a5d8dbd0046520ca55927904ea0a0c31582730472565c733900506ce4cbc18690070c8e4e3ab93d7111b795c963159004ae471384221845d0eba166426a861cadb72094b2c8f049b6f36dc09a8db8a8fb5b54a5196db1ff651f4412800b25122074410929b0ec22a047fa547d9ff6125c09e971128fa36f2b8dc5192cc15c162b092a5066d5b6ea518fdea8fb022c011947ca9475b54b8294a30c5e55cc31781852e465b6c32382bb1f820c4480890571e260d9431985bb055641545fe8487289d5b6e3178019002e18a4b9290572db6414c34a971aadb714ecb6d57258d365c6ab91c4e11f82513cb8d5721a59e5c7e0fa97098ece228ab32c4190b5612442445573aae63f02a51d6652e0a18bc31980430c92002c808970920aa0c7c011971f1e26020c155875b29461f14126824aae3f595c65f84e12e3b110c22e861cae3718cc82a56e990665ba441c57198c664052b82d717092e1924317808b2e0a5c22b8bc62f20715c562a98b4b1be55c4e3179162adab5c4cb6a8ffcade7021cb795713adaa5acab88c25f083e4e5ab87cb4b2dbe411ab86c62b23655a965a584652d495b5609b96d51f8218bcb0656d582725b547ec96e38c5e590ab6ad6d50c925c348009709004618ccb719054ae1b002c3249667297618bc6de80231b7a021c7fa803900165bcab85c7e715015b56b6a964302725a3ab6ac1370c92002cb6a8fb11f76125c044960d2e0a52ec6db5705804600eca3d56d58c925b54b8280232e13002c7f694bb1b955c16b6a9704ae0f18cc81e57058c92002c7f690392976125c044947d1b955b56b6a80230c92002cb4194bb0c5e36f2b6ac64900165c0c24b8089285651ec2bb803900865b54a5d8dbcae0718bc7fd56e3802e0064005869d0aee18a4222875d2dc6112427084870a5614d420d8807101a49e43f4965f15023d3ab80c63321d5515624b808928a94c169828336adff0d9c87756fd89c2336ab7dc08b28f55be6317905eadef18bc31590ec828f067c0a382f4adeb008c01c96f3a9061d5c93c929b15015bc61e38746860f0c1c11c56ef89a24d12b52d6a50e115bb632394a8adc7187cb7156eb90424a4ab74d2790fd22a02a15c497011250aab73d06d063e43b2b72c7112dc9) (q (ReplayFast.packedGroup 6 0x1b5c81d5373880e4dca997c3690c5e16ec99785530dae14ec28c919f16965ccc70293b300460204121570f9ece13848d156f3ae1e5bcab88c62f22715c3e2a9862f2e1e468c5a58e0900460534b35570f8b760da4adb883324f221e437a867d2a615c0e2708442ade718bc9979006adcb467cad88f62a5f71c8c97d532d8016004499653db8d2e4f6aadac0292b695a6e323969aabaf191caeb56c18f0e065c0aa47e1808a157c1919397106206640ca87e1066d20c6022855f10621482b5fc20b041e053ab52c62d24015a2e1268640ac6b18c4b1a56798c5e40baab9d6792ae659fe3169000acf318d4ab956198c8a4e3a360c0272c311aee36086bb29e20bd2a4ec80104be5272b30c023048555ceab99660acdb0df48cf46958d2a590e94d88852c860bcab30d02f0c5e3fe2b2ed2410c5e467ab21d6e50de52b7e1918adea9070c8c2b0947ca70b021c9c252fda9060bd20f3d241271e490a0f2c0870b760dacae292fd25c620cc41c81e503ce1e6493c95f9259e0674138802711360e3c96681d4ac77097c1505639a45618bc8cb52318b7648c2b1ac62d20a958ce3198635206558863189080aae71464ab9560d8e46199a3c4c0430f121d6ab04c62f231157f67f8862b228956ce3178f54957314ec55c532d99be12d4149932d2b8d56668c395978c5646223ecc7310fb155ce034901100d25a2aab8c069169a403aa8fc62f23f553c6ab886f4a9a302143ad54838d7a1bd29edc72327b545b68b6862b22d51e262b08788a8f30d24197543f87a61d1a3c4c78925565972a1ec08106d2181299cc3650c0901a699c8633267201a4b9153e58c5e45da952c5610a764a949ff53e3a7be119470353dbae7a1ada9cbc56106461d5c99f8787253605540cb8336a67301a47eb531986ce00f495dc2b1010653d2958c367007a020c953d477066d49ee00c801724c31a5c978525d8e461ada8ddc1e305662e6288dc03f2ae942e63179268a0a318ccb91503f89323ae27edc5b906ca4c649f192a682b35c445a5825f02b24e5a7ebd42d20093f562e6804a9bff02240408f9280f318bc727406980d204f4b3080788da3008c9ed40799bfe1b447ea86452b36005c00c95af00f201a4b9c8f0f2c6a0d9c01e808300521d6cb5787d7107d37fe03c80690d7249ec0c296f31bfd3f5603c8b4d208137feb878dff1f9318bc71c4fbf83c6067a78cc7e9028d1b46368807900d204f478c8029004658d4b888dc69e3301e45a68fd703925ce4b1c806906ce022c3029642980716e4a1e8bdc97fb010c01e8f5e8da359b4034460580865afa1bec0432d81090e01c94830eae4cfc3cc929b2cfd04ee2dc867a80f301a43029657002e006412186290d2a102c2a78069027a04ec34d80790da22ff47e4837d07e60fe410a821301360dd40df4bfdab36595c01e8c7506f91b4678c8017003218a434a813d17fa022c6e28ffb20762d2cb88831f0a761b441878fe705fe300a5fecbfd00863feca538ab9a87e582203cd65700d2005c00c82430c521a5402480391f7e566c7e4807906fa2d8404d8cde86fb004455c4079ab362d3465e8f1100f20df47394fc980221d7cb35853b198a2ae66ee8ab89f7f3efcb8190389f7f005c00c82430c521a540348f190072022c5fecbfd0ebe40ec7d8c53b2cd53c66b2b8017003218a434a869b027a332c82d853b2c12377481f966b011610543af8499007a00e473d8f192d4a37426eec4db0c39301624c841497fb16dc33dc75f0cf52ca60418f12848701a412186058052008c302467ba67e20849f24243848601a43f781c90c8a2ca417d83670c5e19ec7fd4b299b96415c81c8b4b0b6e022c800855300864cfa33dc5b7011619ec2a9875d099211ec960881d0cfa53c2302c13d0c0a18bcb938fde904b14eca684243969a090c03480390fde1914412831f0c5e40e458ec08b06ce51e2412cffb20020d9c2db808b290649e440d887916511fbe5a68fda8487090c82b82fb8c5e401a121c64320a23ffa034cb4d0032005c00580110486009c014802305f63ec4b108fbf05260a84ae39597104a4e3c3f782251b8e0c3403495b2904b090c5a682fb1f7e07247ea80291f62008c32287ef289e4124264911b2c191fbeb888ddc85f71fbc1218bfd002e0064314869b0d2a000c01382fb044a008c6db47ef8486000c013801700322ff4314869b0d2a0bec01180290c5e18167f697111b950bee35c8825200614ec80383690b762c74adb92ff05f620cc41c87990fd2067417a83b706521fbc3d486050c152ff61218023005230145fe9661044a36de31784651b9530165a68fc92b3236dc0e486452c6655cc41282ad2e2204d4a278fdd099216dc540c3672581090e121960d0c5e5b32121ca810032005c12186290d361a5492e9261044a11246028b1f2cf246ea602c44921724aecacd8c04a17311248dd4c17908215a258fc53b163d090e5a690b924ba4984a27822508922ff412186450dae305a121c4c924ba42e495882432e2d4ac6317905697fb4984a27925d030a42e45a68bfd2a3d4986b30925dae8a209233dc5b70a424b8c419881b0cf611ea85ccb4d0c863f6e7ed90518c5e412a7edcb4d1ffd2a06b9f8019002e5d24a2784c915023f6c314869b1faa4124828959b2e8e3c3a828c2432c753f6e5409749289e5cfc5a68fdb20a2) (ReplayFast.packedGroup 6 0x52a2559d573029a2054418c08316e9205618f80430c0a1d44317933f06b61e142d5815503c207147ec47f78c5e39722adcb4b093b1b5c36f858282a70c7c02181530aa6156c222844900fa588c302875f0ea2001c317944505f20bf41b0966b0f0a1ee424e96bf0ff2093c3fb8b4b1891054e20395730036188418f8043029a054c29c853700fa09f4b118753267e4fd417c82fd01631dac2d5938101611f867fc8621181a20542b087e0902b0534ab9881501063c2a40ac31f008618143a8933f06b61e142d5815503c207147e847e1a0621e2e36b903282a7598cada95010f161fa427b815305e20d0c40a4789880e55cc00d86212b3659e4acd8ff88d430d9c8d1460b880a49fa121c2ab25c906661cb837283271c8c382414d829a18d40c981990486008c31a860b04be18c4703460b803a08dc11a82f704ea182a121c0290c6244da0ccc193029a18d43f09004832705340c9801d0c6a090c0cc8ffb2dd25912305c36505e61f8c93c95b8848705340c98635003a157c2038199043656bc31691c12dd257120ccc635005206620f2d47f01f90666316913283271b5c0c94195808a157c18f81e5106206640ca964683cb0c7c022855f0eae4cfcb608604832705345599576829b079409e8333029a064c00e80290046552c20282430ac20c8c9c386330c16301c35094df297618ac70146a19fb644b2305c405030a04f480386970c8e4dd4314959b04022d647a04243827a0ccc8028405004600a400e831f04862d8c1b2862f0c16537ca5d8e428c17061428c83110ba6302c2dd84118b724962121c31f004600a400e95730c164f94209841104361a843178e42832705340f28b3504861e241b2819315be16e431591a6980f061428c83110ba646b41b285b918151e260c98561064651f43c486472b364e923c4c1930ac20c8ca3e93872e1e021c66d9397007238220c9c56100861e249cb87e7066e064c0cc92b684870df40438365180e46ac2dc824327c5301e1b28087080a301c2d585bb238e191c9b780132b36123c7b284c92d5a46fa603d67d04863d94b7e8e0696b3078c49e4b558c5e49c258fd28327cd05360f28b1f0a762d540a6802322ea14ec5ac4b639fb645925acd0050c170c7c1b2862f05ea1f9c955851d28da390a0a6cb55163e14ec30581e5180e05348ba837d2355053629d91750a76191c1be808706ca053424895b11eca00f40f18b6325fe2d6475e4c0d85fe14ec5a38b310fd201dcb314b638d8259aa5aacb1f0a7607945aa8003003a00a4011917523424574717831f16c52d5658f853b03ca45d41be91a08327010ca188193272d2c7e0f2972d20b11a862028cdb08ca538c606460b83ca2cd4305801d004e00a40118b1f0a762d543508dfd22ea4964b7495208d43009c014802316aa007420285190d4237f410d86290c8a52ec82b862b1c8d37f61b2970522f52d562dd83692ce256dc56f88390fd20bd418f8f65226e3af4a4d8e06963f079482c856106464e1c5aa460b966a101428c81e50d422c7c6fe853b2e96381410d86292db614ec0f286450c16456c8bac3652e09456e938862f238d182e29d81e50b760da4b30860b2e0a18bc38991b89c0b0d94b82837d226d2c7e0f28dfd163e4a941be91c69bfb07946fe856106464e1c1be91c49bfb0df48e14b55ade649ba59ac1e52a9520be044948683cb1b5c4178023005200740f28dfd1c0a16e40448b352a4220cc955881b2e1611ec5aa8dea9c0b0c7c7ed4dfd905e008c014802703ca37f48cf8eb3225637ecb28825f0542466a6fec31f004600a400e81e51bfa54848ba88389bfb02248ad8e2d16c7097c11a8275278520be36b81e5105e5d2c2dc80891bfa2d8c2a98b4b1c0a0d94121533984364bc2702c37d1c0937f6021967a905f07946fe966d0a765944a909567105e010c01c88052256466c6fd841d04be12641508eb29bfb37f429d952105fe20bc42b86a89bfb467c02195392acd2cd6b3b8e049663010cb6441e583ca2cc49bb8b35267200740118dfd28d214ecb934dfd880a1a6c8968dfd04364bc4a5d546986ca0c7c31782f50fce4aac28e8553169638ca99cc37d1ff546a612f802d046d2cd60148b352cd614ec36b91a8966b00a43f486d7166a46a6043933923514dde0f28b3126ee45548cb831f010e0d941be801d00465274712537783ca2cc4014837d232d49d6317922aa2eb1fa4a344aad9072203455651358c5e3aaa598d3770c8e101c97b96570dae086c59891350a76191cacd821b22ea009c93a862f1a0652a474e52758c8e3444a548eaaa2eb59ac1be9275226544d689a862f22e92cc60c2813d0c8e566c10080130a3200a4598853b05760df48de93b303c60ac449b4b318052191cb358b312cbe191c1be814d09225b929bbc6d72cb91aae38886aa829b10749bb814d10192cc61b282ff255a2cc494e566390722034b31565d8c8e101c97b821b2cba14ecb58912b05fe0d94b2092ad0fca466c2d5827d19be3acab58c0432d62560281dc53b20754cbe3f182f483cb4cbc82b932f20721ae4b30853b0a725ce436b8369237a010c18f808725ca079415585532e663ea2b9cc6d7248159861b485bb2b6e20e43f482f5063e4674b388f6109c2336c70180872cc159c61b485bb010259c2997d32f05f55bce31791c4a65f5bcc29d932f2e4f))))) (q (q (q (ReplayFast.packedGroup 6 0x99c5ce4ba3977e099c5d14b9f973e099c5de4c5d84fe0a0c62e4b8384d202340ec4269a6ee33a4033806500ba55ac0ec80990166048c05e8b8304d22f1e1f681ac975324cc49a801a850f24fc4a0801a84d30d2c994861307ce0824105831508020e9c1cf8231175209a4133893f12822ef45dd8b79178e0a1c5d54ba98696082c49989350036055c1964b8399d20764091956b041606b41f6839f17520af45c14ba999d207649bb8123035a0fb41a5932904162ea415e826b17352ea6ab5937719d2019402e823103b202f409180b30132019c30983e704160c541f683a7057a24e45cf8b9d16ee24dc5cb8ba9050f006c10f828702ae31f4666840f26e114ae296852b0d3a4b52674d56b0422082c5428ce903ba0fb41fb8399151a099c15b8a8699d308441058ce9256e2a329cbc39906e533a6ab5802b041608445428267150e043454181ad073e2a241188ce8a6ef083c108820b14c64ddc1d180bb03b94dde108820b041e298c56a92b715b6099c9bb8ad699d3087c67483651a0d4e1e05d93bea703083c10593812707099c56b53818422082c1078a6326ef0b74a395373822e4dca9bac06d06924a92659cacf00c22b24220842d19654dce1e58204a6e300f49414fd18a2a3f429adc40d0a36352a661c40926b532e665c8caf0a76330a9b4c39f06114c9e01f95faa54b0e8c20082e125494bfe0d292b787324ba2952c2e300d94a0e9f996bea4ff0e7c0ef525986964dc292ac3bb03e547161a39326a35b4a840439476a357007ca0a51a5a4aa46b28b3c4670c8101d6094826108de01d27dfc0811f7d435e8b390df21ae16dc86a5167a2ce16f42dd915ea33f582c27450e7a38243ac2de91a6a1cb43948da90e70b7a4692872d19f0b7616dc872519fae8243ba8cdc47d0ba145ee87581e3211145d67fb915da94e3ff28adc5870b061664221511f840603f286dc3811fc70d049e84fdb81ea08027e8c2eb025d3a2e1e482df0801391e3358667074a1caa702c59724ed37f697c8640980f301c2134db794521ccc3268a269a5701fc24c84788dc71b8c2d4816902ce31261e5832e981b0c441ba83c50379302e1ca8308980f56242144b63936e26ec21689be968b2d143534b5984360c3a418c4b308491e2615582b123611dc64d6897b0c9a26ba2adc27d282914e6ab980ad0a721884317801d004e101c2ad45398a7202b4013801d2ae6086c203862f0ab74d4c73a45398c6a02b40149159015a009c01480230c6618bc8bb8df31a223aac5a585732951079e29d8aac815b18d4056862f03ce40bc29d80430a725a720f3c1e70c8e02b42ad862f0c6618141b3926f0dae49c22adc62f0a73086cab9840700ee01f400d80311ce908ce1559415049609d411941e7acf2010c0f3853b2d3a566c41841e7815a086c18f804303ce020c155941516621d6c13a82f70f8a092c119c24d046502b631a80ad0a72456432386330c5e1e248bb8d1109c2595cb8e4539815a1dc48ac40ad815a18bc817862f02ee002418f8b590ab614e441c880d1e265ccc270855308861484224966496b318bc78984e11b6e110a0f3c4070c6618bc0f3959b16b105de18f804302ed2d667d4938f1f552d4e3c681f2815b18d4056487f8be621fa1afc21106bd223e3a6888e8fb71d343ed476f804e1dba494c74912511fae20387ea966b101cad74b298c8e2d4a559c02b26d1200e3a58802902b009c7f1418789e6061a3fdc02f27051f8634c944a8f87025cb4d478f812e575a3b5c02b27ed013e108804e815b55cc056876b0ee2188432393730f1318bc5b6974722f11dc6ab9959b029a0c7c09e86330c5e2db48bb90db0556020cba392e522f20d6c2e480970d3658fc0e2476b815a5602368c35b038902b60569679080e55cc3688621003601dc2ad46d1ab3618bc594855b84a20c7c01c86d10c0a1efc3e293e704ce092a29cc7c10fd24f9c13582f4893b18bc6d7417781061d4459887c30556092c10f941481db18bc71540b186a20c2a056c14d015a01dc04b8091012a02c48688f2f1d1609f4a5590ea81630534b348b310c0a11cc0a682f905fe18bc1b380b10ac2448436b911e8163010c3ab87870ebe20e418f814d267e4fd428e81550a7214dc2f785c10f1e05da056d573029a1e2405680b122563d048688deb007a020cb2c8cdb169644cc3a88753107213242a982b10ee249e4290827301da16ac18ec35b03c20712058c0ad0f12101cab9801b027a0c7cac0831d0c5e5c54058431d8c4201f40418e4d18fe0aec7a794a9055a595c0a9c333133102c60a69573102902b63c484072ae6006c31087e102a602b42a98445016201f413e8b4b1b4252ac70140b19696118461d94a91b1102b60a9942d080e55cc00d80ad080e55cc00d8621166a00f4041933f0b5612342489445089211140588217043201bc61d40b1891e020c0588cdf2ce6595c8dc9691237d02c65598ebc815b02b413e93c705fa0be49e9807d0c42053409e8519063a14e429b849d007a1d4c99f80b127e912769d9855b1b410c7609e85192cd656d4b2c84491ec6127422240ad86462cd418e831904fa01f401e96230ea6001c17e82ef0ed649e43dc826d015a1fe415882a71a561fea59acc831b423d9466d8b4b156715cc6ee4153880e55cc00d862102a62acc2a984450c5e2d2c2308d95188e) (ReplayFast.packedGroup 6 0x39e108805d0416083405a80831212242c18a80e70eea1e1c3cd80f9279633cc6988365033503e6107820b029e335a05ac2ab1a3902ce02f80618796056c103405f80ba083c106820b157a0f2c059820700ba02cc106820f04162af4abe8acf00be0f2c46e821114c2237c0b0801b00c22b0417180b5025e0f749db850f159a11045648205159610b404b81b71aae11d45684061841e083402e88dd11be082c55e81610166017c00d821114c2018428980f9025e0fdc16e8ac304ce2b1c0da92e881f30834107805d11ba237c1058abd01660f2c9e5820480c3083c106805d11ba237c1058abd02c202cc02f801b00e604345618267167a2b1a02fc20d041e0844530802b00be0184077cfd10c8102ce106820f00ba23741088a6104162af446f80f501de2b34059816102c632cc00d40b3841a083c02e820b157a0f2c196820d041e01741088a6104162af40798ac301662b041338ac701de237446f83f5068e0d245628abf043e4ba40d9801b005a329a059c20d041e084402e8a61022e02cc1fa874e81670834107805d04162af41e5832c80bb017405980f90342076207cc05d079602cc07c839f04120d1c200826903ba068c03182e325fe17fc10781a907bd09a613485ff00ba0e7c107821125fe0f2c1048347080224d495288e884d30e7c1a381a9805a0c2207cc0b300ba0f2c13581a901f207740fb832c81f306a413588e30bfe01741e5820f04220e6419681f704d2229c45288e901f24eec00d426991c617fc02e820f01e603bc9dd83de8353238c2ff80b300ba0f2c10782112afa09a41fb8399074e51cc47482050346069c0d4802d07bd06a67e8812f276e0f742878489088219bc30481a884d3017413588e30bfe02cc1e5820f041223b40ee84010346553c118826905ba24d616d806c84d7238c2ff80b300ba0c541fd83f5069209acaa7961484d7077447681f704d523b60d281dc84d709ac07980ef041e553c1efc23104d309a41ef801a84d7083c1088a6b14ca299c536806d043e09ac00e802d1a023334021928291d329a4533826714d9238e2ff80b300ba0f2c10483a30e9e4a941d1954e8e9f0fec14b802d0e9d17fe02e83cb0bfd182662e8d0f04fa31ba059c05d079602cc2ffc34b0a57056c19640b3805601741e5820f042202cc08b808d114e229400d81610342080a0d5c2db057102ce02e83cb041206ac09180b30802075c10240b380ba06ac09192ff016602ec01583cb041e4dcc0d082310a56006c15b82688a574c941efc8e704ce23aa134c8e904ce23b2118c8f311ea006a0d5c02b00ba0f2c107820904224dd40368a67021a29a413392ff14d906a61078af115da2bbc5758ae908ea10b46ab405d841e0174105821114c606ac05d8ad5022e09a401588e311c206a49c08ada83570844105820f00ba298c47188e104d208241ef802d0e9e08c456a83a327620b8c2009329079a2b6c572852b046e06ac57186f1061a57a4664452b84be0f7a118c3df005a082c107805d11c62384134823103522b6c2ff9382846309d41ef802d0e9e0844105820f00ba298c47188e104d20824118839f00c62b5c13381a915b50f7e105820f00ba238c470826907be182456a852b03be0e641cf8adb15b2099c56b85ff173e2b4a2ffc10d26aa17fa304c3a3052d14ae105820f0422298c02f8ad32a9e0e7c5cf8ad887bf0844105820f00ba298c1fb82e305ba2b5456b826715b6553c134820b041e017447188e1035106be170829680c70f24aa6405d92724fac031806700ba24e413481af07be4c1c1a5820b0b4605fc0ef815707ee0e8c5d48b8f172a2e1c049812f1fa20f742878b930cde2e2c2208b890c9610b46ae43df87be06bc031806700ba24e41349435260e0d2c10581df07da0e8c1cc8933126a2e3c5ca8b8d170a06ac2958b910c1232e428d86ef0a1e131c9ed8d7690270b8c14b460984162e3c5c38b8917224d6c5c643df927249fa0d7c93924fe09d4031806700ca017449c9307041608c4304839907be2eb45d88bab04ce2e5cad28baf088206ba304c93903bd0f7e1cc82750462082c1ef8b9f16f10f7e13a823104ce2e7c1058b7b16ee2dfcad2844116fa06be2168c6704fa342a031c939260e0d2c134821104162a544a08a8703be0fdc1d18399074e0e7c5428a8d151206bc2d1817f07be00bc01680630a962a0ca5a821f1a2a0d9c68343df841608441e488af115a4d5415b41af841608445448a99115e22b40c2860907be2a4c3528ba303562a5c3778b9d10261c720d5c1af0356006a5d1c20b04222a24016806315062e7e10f8ca6973b182430186ef1707146c2df49419272084410581df07460e645428267151924e6134834b260e2e0c5df802b0422082c49c88ad115e4dec0d49519151a17fc1338a86927309a41a5930717062efc0eb82090416019c09180bd265210041e48b9d1282099c49c4b9d84162e745cf808f00560d2c63e8ba30b4605fc0ab93cb050e32be133893698fb14d42068423195d2efe047802b0422082c5428933126a2e3c03380bd27964e4400d8b87171206aca508b91171a108c9ad4b8384d2023c01593070696084410580c501762a4445688af152a4f2c0bf85a70b462a3c2118cc3152610346698d4b0abe11146a24269970609a40ec811701fa0f245dec1ad17770fdc15c4b9d9776)) (q (ReplayFast.packedGroup 6 0x2e6214fc3f907e60dd42e5804a852b0fe41f98608816f02dc14a833501260a7a1f3c213042a0fe41f98afc816f0a541ff83f30572101405b821904260fe41b9804b0ba2173434f9339053a0a7c04680fc866b0ffc1f982b90432084c07e829f8c5e320a14ac61b01a6139c14a944f07fa0fe41f9832d053e1d141ba83e70daa012c2bb85ca853f186c06984e7052a101405b83f907fe1a6c3ae8577053e0cd499c829c866b00440478528853f186c06984e7052a101434d8443016e086c1fc83ff25e2116494f829c852b186c06984e7080a02dc30c829f052a527c32c94ed07ce1a7c19a43e7842608541fc83f306ea012c2e585d107ce149422381ba866b160c3ae429f95f22a2c1fc83f3026a182214ac3f30e8e0ac430d80d309ce0ffc15c83fd0426085c19a829f15ea2e845fb814119c6333c1908cd0816f0fe41ff8297016e1c0c14a429f87fa0fcc19a82190426134443d8d6b053e2fe23a7c1e301af084c06b8bb68e07086410a8011160d0a5605b83ff07f20a5c14c8219042a0a540648013002a023c06186430d1218a2362c4cd09a2323a344c0c30d3e14a62e685288cbb22641374295801a003c1ff83f9052e002414a8299042608541f992f11622030a307c2650c81063e006800f0c51030e2e8860e816f08bc1ff83f905320a5c25e80c3016e30fc68d8219042e01bc23286351a8d02de11783ff07f20a5c14c84bd1a92022c68480b704ea086410980211a3600eca0a875b19161f5c0c7460986e63f52242c03b163d12066418ccf19da346469194831a5908be20582750922084c10a83f90c360fcc06a84c10c1208bc23e848100961a24025835b07fa086410983f907fe0fccab98485026a04e466e85ff188a31b401c93d500fa1d6c64987d701fa0a8c136448580960fe41f98372845f18241fc83ff01aa0a7432e861b0816130413a849107fa086410983f3045e0044ab9848f01fe121436285c3188a324c9ea8c6c8d8b026c2d585cf026e17fc3628c2f18f2328463b86d3a9864e12362c61327aa313c61b8c352e5230f2309cc6318b2316c1b2967c890b061409c95d526964f54622422f87f20ffc06a829d0cba186c20584c1052e084c10a83f3045e1214004848f17be1a6434b83750c251216203821b07f21212117c6d307fe0fe406a8297045e182430d840b0982101c14e86630cba18641fe94ed0c8211c437386c50eb91b4e30d840b01aa130420383ff07f20a5c10d848587e6006c059848507c51a260de837287bb347c61d83dd1905184e0dd85ce8c1303541ff83f911020a5a241d5d328890f6e0138c5481ab0f6c44083db016e102c149929f09062f2406182750c120352307cc9f0095182610d860881ab086c06a85ff003655cc69194151925035610c821307fe0fcc06a460980360f9c31445ff804630c2241c3f907e6120c323837500950f76269844b07b916d630d84e90816186423882190426357c6238c9908962f2c1ee8aa701ca2a3a1eec21904262ada1edc0c307ba12441fc83ff053212d433183da8a570864109861b09c603fa14ac213042a0fe41f985290a561a7c1ba82948a57084c10a85cd0b961c0c0dd45298c32084c1fc861b07e6012c493837287cf0fe41f983e687bb186c2058473098202dc06184bf052612441ee445181164a5ca7243dd8432084c1ff83f3057203f413a852907ba1142294cd110b6a31fa228c473161a11442da8c471a524f9c95993f888a332646178c83055a50149f343dd84ea0f72220c2ad099a509a1edc2751a1a0f741ed43e7827214a41f1c37300950f7610c821726550f6e6218d0d07fa0ffc1328d21299a30721a3c355273d09ae24c949884d3168429742558b3a168c29741b79eb63d842668f58836b08b435b41b386d60d9c86941a9811e02442e841a387de0fb418441a1879605a4100419b8bee1d2416b8675260505860b4820282bf0d440bf411d884a152a05ac0b5220e48c491340b5816a48e42de9108816b16e42db910e8167101c9a8405f88ea175c3ff88490b81017602f834b00ba0f2c295405d816601741068211041629cc08e814f0169055e2168450829f0f2415c4123885a136205ac20b041a0174024805f2c0608445398065162608341058b170c26183c1f383e3016a08f412a40b58f9a1fd49b184508167017c02e861307ce0834108820b009202d40598a732c0601947e88b131656048c59183dd2b4a0b8c58b8b15029e1f2443592730d160ac41418c50829f0f9c1f1825504ae0aac13e8c5082470844105820d14e6184c3078123165e0f340a78187182a2c5a0a7c3cd069621c43fa8451085a2c9c0af86d30669048e30983e707c60f6c30186750d1221a443988970f9e4b3c319825481cf184c1f383db0c0619d434494e10e7502d602f8061041a0174105805f042229cc0328b130246580c05a8049029e08341058b130c26183c1f383e304aa1f343fa843108a102d605a805f00ba184c30783e707c60834108820b0092039c032812502460184b018b1302ae09543e687f5166611420abc20d0416053ea39823d162d02d605a820d0416017402f8061260e2c9a07cc2ab1a4d039e539957d14fd02d62a9875d00be0174106820b0166580c591842d191a017c02e820b041a02d4484890b00560c54073803d19ae055c9e5801b19e634c4048882f1aad) (q (ReplayFast.packedGroup 6 0xac4a7a42bfacb22a6a15aca9b0086011468f4281855a33ea09fc13f0eb506a626492c481a32a6c10c821518c62aa455880c901a22a3494a8d33028f135464340a987f20fcc1ba81470876237c65681a9050232c46628ac3194a02a466542818352030c6568147043208541408d5118ca33c404880cd19b209d43f28d08850306a41fc8cad0876237c1f98375043208546528c55199603341b38275082509e643d861318a506a61fc8cad0876237c1f983750096084c10a81bb14ce0afc0d48c550da60a02104c27d0fc902a60138a9b0096026c30285ab042e2b1420980a92cfa1d2c38a82790dea08243ce95ff033a067c09f80ab15fd082654d82090fae1f9c93e93090cfa0ef418c82b4890f14d4a4c443b828e0fe41f9837500960ff4005843b0272149c1868cb1195a2a6c109821715862bdc6628ca519960bfc2099389195110ee65895731975051e1fc83f306ea0ff41ff814711be0a7c381843b090e31b4ab98c64890f18642a586d3090e1354ae495731079121e025809b1536121c13a86092ae601a46bc8d5b06ce4dfcae54609953635546458367007a52fa243c04b013616ac54d84871aaa322c6a68367007a2b7c3ab86951aa5121e025809b0b562a6cab98c931af200f4b2c83670eae222437984872c861c446b7861f0cd910ee5498d2e828f0fe41f983750096026c2d58a9b0426085421d81470376299c15f81a90c121b4c1408d2f1a6a321c24c803d25310a0605b8a9b009616ac1408d551ada328424c96592dd50a0610c821506ce0a046458c9109322fb45a88aae85030d9c54d804b013616ac104861b007a1d6c3a987d70fce221c40d827104e64c2419b82f30dea09e414082a3056221fc538852914fe35ac2bb84e48da7009c658460987f20fcc1ba804b0136318c6328c7307b60d9c54d860518c1051e21d83f907e60dd406186090da62a6c025809b04320854561814718b633c404880cd15522ac413a8ceb186e506cae541479962012c2d58a9b043208540a38c7301222ac40648c4f14ca00746b1967d09aa32820a3ca9b0812012c10c8215082609d4066814724fa0a8c55087e726120c7c6304aa18b562a6c10c82130f3a3efc6298801812a03f20a3ca9b0096026c2d582170fae1f543ce929b1f7e067c984814718a605043ad809511e64b72209ca9b0096026c2d58217270a20043eb87d50f3a4a6c0cf81470282052c3ad8aff1606104c2918b008da7030c1fc83f306ea012c04d8a9b043208546978d4318c633bc04880cd156209d43698c3c8c130fe41f98375195a2a6c025809b1586182467880270c0a33b2304c609196102a644388890f3a1d843f4819d04e2051c054875a8c13030c561809907f20ffc30486451542579c14b4aa19586012c04d85ab1536086410a866d0e222b14563827d15412b1eaf38d16958b1bcc44388890f3a3c64aff460981320fe41ff829d197a121e251828317d910ee008860907f20fcc1ba804b0a4e04e438180170d32102454d83ff0c521914243829d013a1d7415e8ac50a52322c6438c8f18f23254013828308752b1654d8c6318b631c46298c6906ca5762561c36506ce33fa560c2ab12f51e3609c878c957f09f41374ab180562ac45474abd802600349c5400f802a003c9c54ab78c86500a533c213042a025c53381bc8f1b084c10a878c956308bc9c54aa980620352551c213042a2a8a553c0b726152a8e04981ba8f1b171404b81bc83db1e340f64a9f843208549cd8294953721ec6514a97952e2a666438c79192605346454a97a52a329254ac40708121732549d5731a6d2a3e10c821500560322546cc63005600cc61e8a651a5d2a2e2688b5e951300bc5964a8784fa2e9a541cbe11536014c5734a7f8432084c5fd8bc101b62ac253dc3ff07f20ff41f992ec866b086410983348a53086410982150a522aa453d8be501462d0253dc0db01be2f3a538c09b0b5629c253ac62f0c6635f2538d29308f613242944a6d8a6a5412535c0290451299e2e285c911bd299630c861b0856299206ac219042a4e2c06a80c890f721ec6564a6588e22c224a0c49128890f9e1fc83f30b86012c1b9894107cd0afe04983e68567323c68f82190426186c1ff83f31abe0afc27482b30669298605b80cc92830fe41f9809706e524e649c8c3090f721ec09b8213042e059443d813707fa084c1f98217065e15ec0b34939803e315249ac02104a24a12476d29d004251da1bbc377166a0a5244cc5ab07c521ee9b1887b126a04d44768017113255cc68d862f1a9d24d65458cf69217139c385489991320dda476c87b0c32153465a8a8b001655cc65888e388b2109a43dc87b1ab5237e1bb8213042a0fe41f9829f06ea025c0dd4899a75e191c14a487b90f657446ba487b951601a46a6887388b20892435c49b05565492294c219042614a4435887301562a140728a9e90e70864109821514ea0394539486b8426085405380dd014a2c52294c86b014a14a2435c219042a2a8c0558a7a905f1a6c99c47f5a58232da3e7c63118991f3630d84e504261b145388c0f02822f4a3e4cc41191e57946af4787863e0c946a0477589224b82362c7751ab21b146af4775899e134c6b346599616320a05bc0b72b9d182606183e7053d14a610982151686036c59144478d3e4ce205bc0b7197d0cd65fb8aa501ba) (ReplayFast.packedGroup 6 0x12c2d58add001e0ad43af882101aa18d423c8d2081ab4a4c6ac401187f20fcc1b9804b0432084c30d83ff2a7a0ae406a84e30206004206ad40f000902b61fc83f306e6012c00284030c360ffc004800b005e0ae457084e7015a2ffc3ae8010815b0fe41f98373009616ac2bb8cb7001e57343e4401190f60ff41f9832d2a7a004463a40a990320552008c6c50c36139c54d821701ae1f340a5814315f5003e0078005003a085410c939b016e4e2c0468c75001e0074002821504324e6c05b938b011a4c2c30d83ff07e6004415b84e71536084c6908ced1a5213440f182b1174100460028011001e086410a801d273602dc9c5930b011a2a6c109861b07fe0fcc15b8a7509ce0aac04e86c51742078c652409d800a01162bb940e8023001410a8219001e4e6c00e80b726162a7a007c005001e0044012801f151230e2008c00f000a317c0108a891855003e4408938800b003c002878d195a32ec54d800f196214e46554005808a0044007800507f20fcc1b9844308fa012a022c00f000a011425a813f002213540548cb1092211242328147288901166528cb1001e186c00284c701222ac42ff801109aa051c0548491288a11243a887850ea64b4454d804518ea078c221809d0992014c074409d88922a6ca458150808b00140078cb10c36131c0488ab1186100460078005196208bc30d8045098e02640488ab100224e2a022ccb5013a578c0078005096a04fc54d8045015232c42488219042e07940068482813b003c00284b5015204fc04e86d70291027615f8a9b008a32c4054800f000a12d409f875b0fce0274056844b189a312c61c93ff18790276002800f096a035409f8a9b1962186c30c847107f20ffc1f981e500260dcc025847d013a0af463a85b509a657bc1ee41e5801e191420381e4857f02a40078005096a04fc3228407043605240f2c6290d3a0dda0a4ccb1015a112c3e7413f800a32c4117801d0052009c0118c5f163230aa06ad36119e902b654d80451962250400240a9994a020403d8077001e0014658822f18aa31d4558938b09aa00466188a651969003e007809b015a2b72007c0a90c36001426080c319620044117800f157a12fc2488ca5196e4b6465d80d18d3e4bc2054c011042a186c00284c1015232c40688219045e4c2c0188213042a023c0dd835b153632b46188ca9007223b2008c0110c360014260808f015a02a4109821503760d6c10c8cb1045e4c2c04d80d10bfe02642488a9b01aa310c01c8a65288a53d46ac8449054604fa06ac011015a026c2d58005092211e4008861b000a130404780ad0152084c10a81bb06b632c404d80d10bfe035209fc0fd29f90356410876110360864109875303ca051a008c0c300221a7c14a40118c36001425f84c10186190c56e8cb1045e003c55e801126de186c00284c101a232c42ff809909222a6c6b48c4b00722994a3d8d6080232b7430d80050982030c0688cb10bfe124406a8011011a051c3a9881b029214d415f8d6919fa04fc5a485ab0a6235ca15fc61b000a12fc3218cb1045e13040078abd26dd05260688cb10bfe2b7430d800509820354046814709224ff20a3c7e5153504fe9498d6881a3186c00284c119622ac404780110d1208bc0078abd097e4bc406140ad800a186410c8213042a186c26080b7124e002c98540a9843208540058aa6813f102422340059962001404f83db04320854530409f800a009c00e8219042a4e6462a400595360fe41ff8005013e026405680d103c6052414b80a915360afc65640a984361fac05440d1815200143e18ca4815b027c05480050f862a6c1fe83f907fe0fcc0688c79012a1354ab4807d0cb633d42d58cf90abe02b2068c00501a2025463a40d18152001432d80d11926135441e40d1800a2a6c0a6814715360534068855f1a65034600280a90c8e12342d5809f00f60ad499f40ad808a4cfa04fcc55000a02a4323809101aa196c245800d013e034c26480a9000a1f0c54d887b166a32b454b8481015a1e2204fc0910152191c24584c901aa196c54787c3153604fc39084d50546027c06882bf829a32ea09fca99153500160028219042a02dc0668c54800b04fc3698004827f026453c4005800a02a409f82be82931b04304413f816e2a6c1098215194a32dc0499541197655cc0de81bb0b560d6c9ee813f0c26052436042bf98ea32dc54d803d016e0afc41094e5252613242d5852900960a8c1ad94f48d83086410982150d822c840518a908d83086410982150156029c5394005800a222405b8cb70d82208403d82190426126469594e50b561324025835b29ea0a8c294810318e922260028a9b0432085444480b7019a31ac44c88df18a522660c28add18d60fe41f988990c25237eb708c709113086410a8365016e03346314005830a02a410c8215016e0334444800506b6012c2e688df06ca318a46fc35b0426085424c8b39030a012c54a827d05061a7c54d80431a064ce469248899536010c69040058432085405b80cd153600e4021800518c230ec24c813f04fa340c443c02d16311f9601c803d185d1b4e24c8cb6809f165402746958b7a59f2309c21904261d7ca7a8821054611ec26481028c130864109821517122c540528a848a4f0394a7a413f9536084c10b827115d62e2409f87d68877356c3c68cf48827)))) (q (q (ReplayFast.packedGroup 6 0x2b144ea814112992b160a1814512792b0e48d8923085a247a55ec3fb15630fbc15c4aafa10242342ae90849553239411d88ea954f23bcacf89b4817725fc05d8914954b0d842fd836506ce2a8e0f897090e712a863a682d527a12a7e2fa85fb14a52a7610d8308953705b454cc16707825322542ca8521592a5e31a91e28c27005c00983110786184a54ac31f13312a36312801715192a4e22e813e8347036410d81a305712a464ea842d13952a3e16d82b6951b167c2cc852e9513005c0b394cb02d92a1631a908c94ff423431790c694f709f40128b2494f3014c02889b70c7e257a27dc4fb0bc6044438f888d0ef50c4e15582ad062529d628180ca94e714240644a71802e003400989f703160a1a533c2e1262906860d0820494cb2804340899a8367086c0d94a059fd60a0c73241b383662812530d6071fd1281610d914906ca437a44cc00d0026086c14d839711312506324828509361cca49cc5bd124f0dac4fb48df8052520244cc0c905c60a62444c62f23a122063eb879d0339217e10d82e110bd21ee10d885f872e0a5a426c2ff2e5519861d2821b0cc20b9414c483d89f21a2a40cd01f2c224102400d00f05fe41323fdd01705fe416a3fac36506ce3f723f2c2d905711f3e23282248f9b09f475c47c985fe26d23c9c2ab04a225723c6c01700260e546064787a39e12648f447858f0a3b3c1b28e9a8f0b0dac1b38e8c8eab086c13f8ea1092e3a923a7c3651d8d1c0e4f38a2b0dda1c8414187028e43086c37c827d22e51c6e10d93688e07086c13f8eac8df33bec1b38ec68dd7036c48846d384fa09fc74a46c5814602944c246c18c42086c14d866705ca0a5a02fc5eb09de017a344c62f1db1196e10d827d229e12648b040d98436036232cc3c52965187616b81128c370fdc1fd830c8c3307dc0b34613837a0e641ba4609abee04fa2ffc08b00fa3ad22dac3a7035914ae2938dba8a53379c7188df11c6a590470745279b7e0bfc6e6452588ce109226ac4250a060f9a25ac5d10a65120e3aa827081a310240684481880a00ac10d888704be05649af847c83cb109425c81e488fb119403844478b2e15fa21dc6332205100688c836721ed0ffe01f82ab13f10ff64e789d100350fe6323959a800b001429743f3940628143144005800a301a031c00500c50f9e002940a87c7001474543dd800a38121edc00524ed0dde0029408866b00148e24331800a467a15fc0052d6d0af60028ddc856b0014b5342b3800a5bb214fc00516510a56002931a851b00141464289800a0a22145c00505150a0600295be84f30014ac44257800a577a117c0052af50866002885e842f0014a574215800a5172109c00528b50796002940c83830014a3a41bf800a4fb20cac0052771055600293aa82a3001498f4149800a21320a3c005262104fe002861c8207001420040e9abba14eca4c40e1abba14ec96d40b7896202da061c5b70df102b619e814500a205cc3c98256813b198c320409b80560702025c0050a9615dcafb861c8023059c1a58182801f58c438d4005ab9a012c00780050022084c10a85ab037e0d6c54d8cad0c0a32aa002c011042608541fc83f300ee026c0df81bd000a1c0c5b08a792ad20dd2002c215000a086404e80ad27362c32056cb61013b001404e84b300fa315204ec09d00ee14aa04ec0110426085403b809b037a002c10c80ad01fe138404e40ad8426085403b8011013606f4056870316c102b6002861b121602b404d8077000a0fe41ff86eb09660a72056c09b0022084c10a8077037a002c10c80c716c102760088219042a2a9c53c404b809632d4a0b80048097027415a8011030a012c04e843b000a085410c939b01c2030a04ec04b000a085410c939b09aa2d8410b87fb028e00443c68102809702b4008800f0432084c10a804b013a024c53c954101d21d7c41080ff09924cfc23d8d6481d300440498005153608641098217007203fc26480e90ff614aa074cc452b0a310a025c0ad161a012c65a8b0d001e001410c82170ff6051c0744103801e03a699f8cba809700440078a9b296a171c65a8c750aee012c656803d198e0d6c95340d78aee52d206ac75f1042149c23d40c3801e4cfa056c00f153602b40618d59191e00f4042875f10421b1423d40c3800a186c48540b788b21082056c29f0022024c10c821301fa0a8c07f84c902722a8c1ad87f4813b0014019808d016e4e2a008c09d0022578a04eccb50022001443d861907f20fcc04e800d00660dcc02580ad08b2503c2c195630a4a170ca0180050c36190ca0e40ad87f20fcc1b9804b0b5602b4061409d87f20fcc1f18011013902b600283f300221d0c26a821504324e6c43d83fd0662085c3fd800f15360ffc15e865914f60aac3c38aa517f209e408492d6813b001443d940f2ac6238a008c09d002221ec1fe83f3065a573c34e83f30aee1b541f38744813b004443d83fd07e60cb40078a9b0c32186c1ff82b9013a10ac2c080d50cb213a4056874f09a635c469481951a75035610c821310010276008809d09aa33da04ec005013a03541bb800d28b1035643d83fd07e60cb454d8d33153a0aca056c3ff07e60ae443d83fd065a2a6c63c8ced19de0a0418f8334813b0fe4002801107e60dcc025847d0e1632d2008c295000a02b40088429092202741fc83f306e6) (q (ReplayFast.packedGroup 6 0x1afc7e248578e924c02413c5dd0b22215441384a88d4f215c35348e99506015c02a88e898cf4034809853b201131967f4904505fe403239ec3b90e792ebe5d7856698c7087c5304c619dd609fc7524c5f8e920eccaa190da98bb1bfc39646b186a61ac41854c5b877e1ce262ccb070915315630b858098a7143409f4c51895604fa627c69724b9064e34b86430325313626d94248663136c1984c4b878e1d1223cc49729f611e259bc2cf166d311e282851301fd311626e848a9887111426a844298832ee409f4c3f888a57dcaaa813e987b1d7c7d84c3b8ada04fa61cc0cd0cda4ccc2da4c37a75a04c461ac50f0cd5046604681189863008c6de8c2f8c5e372a615c40726a5309e613802700463612613cdc1003e39aa610d01d0046371a60ec0852b0d10f621e851b08f5303e0058c0d8aee218629795f7051e04fa3f9c69d0aee309a1b6c38105de21843f9836c980f45d41288a6087d70b341c483ea97f30f0c1174335872a0cd25fbc74b09de4bba42cc503027d20260178b4b283e336c2cb83d7027d1aa629d802905fe106c40488590d512fb625e93668d57007411c866d05ee1aaa5f2c3ed07ee0ada41fc083107d2f865a6860a97bf1a74297856f027d2f4e0e281bd0732077a5e7c28f084d2f2e7338fdf050a3ffa5e4c2ff004a09f49e34bc185b64c8c1324bbf855a536a5dbc4d109324d125d8c2e702552ebe421889c94d71efc5354bad88de01ba5d5c1bd167a070a243c52f0b56121a5d4c3f707f60c2a1eec3dd0a612e8e1e9820297433ed41b287a2965f17cc5974b9f85d20d2408147a38bc21e8c0e84b37a746028c59b4b9d853a4ce414b460781b60eec2fe86072a050ca619e823b06512e5e27f8b40824713c40914b95a68e0154b004b938bf603943409720906f0d54132434d830e03941dd834c89e713cca5644d989e619e40c3883709b12e462f3839303a52e3e22284e8971b1c2c5c5cbb905792e2626880851afd2c565668b151f652e1e33395f10cd52e160e7936b2b790d5ea86835716ff501ca074791878208ba3bed5bd272a18721f2c0272c5d05d63be87630f2221541f2817496fb0d5c08144f98e9219dc27c933096f708342f394eb0c2111ae235842696f31b6c09f4b778df61d0c36b872896c31b7c09f4b5f876207ca55dcabb0ffd2d4632f869296871abc37346d38da63a2414190d89683036c164811290ef050419f817486b3146c2f4885282fb0d640be444f90ee20442274b3d878a081a59cd33d26a92cce2d483590dcd2cbe35f8738965b13e434341238be2048a595c6c9280d1876280861c96532ca48ab82831d452ca613f827d1dc52c9e2ce813e8cdf050c0ba442389221944206866f08463b5a592c7891eb92c8e94d92a9110a0bcc28f86a50de52c8601180271b0d2c6635f89a8962f0bfc4df4b078b4a141409f46e5960604fa026c04d06ae1b945834ae395ae2b8c4524b1586464c32589d1bd05fe461a588c52b13652b7656e94531bc52c2e16a82cd13212c264d08a370cee28ea57cd5a705de29924e0c6210026123c51a89c12b4d0f7e00b800d00260f7a56ecae7064a3852564c9cf04762682554caa911e101360268af894f30e041c689fc869b4dac0fa404d95920d4c1ac834d009a23bc53c80571172144c4db434d86ae2c2c1a685150c810d361ac835306ae1b8456e834d13662b241fd83ef16112c2e1ac835306ae1b8456e834d13662b241fd83ef0a262c2615c88b91376004c4cb81010476037c6d046e1801a01b428980728dbb23ac02888b6809b0d641ab8ac907f60fbc15c834d16162c2437080130c42086c36e874716221124289850b08ba04042458b13114a2b9446d88b7009a569c0db868105de020c8de88ed22652c4e02888fb161a23aa588c0130c42190422185150a1a2b5c080848b11f623ac4528b0d81be06da585c8f11596014428988ba96132aa411d805700a2267428988b696030ab44cc4afb93b653a445d4add8dc2086c2954ac98dc2003410d835706a60d341ac83fb07de257c56e86dd159225ac57d828105721d1c4ae89790d0237cc5808e1295932b241ab8b07960e04fa564cadd06a60d5c4af86e1001a0d341ac859b0b4a01cc5644b078a0a2c0e283864096030bfc7204aff91620034036896b11ca258400b801302ca24c407f814101ba366a564c8e5002e086c0b48ac91ba6375c17f8de095bb1b7456e4afd92ea22c44b58013043625e433a82b912ba040406f8c211e9d2b761ab835911ca2be4577896b069a25841fd83ef05721d1c4ae89790d022bf432089650a2a2b7257ec95d12d6004c31085130a16117445881010916037cad38f6106423eaa57dc8e512c2005c10d83ef02d225c45648af10d7e1d1c4bc4af98dca04fa57bc32115eb42442ae909495e3427483d82ff21952bbe284850515db22c4575c05312c92ba64b489751162003400986210196256c33580a70c9e364a573c323063e381a572ca070a26231a571c05511ed1c0e4c28703145127064ec89c105de27da570c47516352b7e56d8dbc95bb014c4584adb8642373a56cc96b12ca10b44b84ad780a2015c4604ad58b2616545054aa792be26dc48989bd00ae2a9a569c3671c112b46006945e959f257410f897a959b0c7c1908fc49597258402b89ca959325840a28970958f261c216898c958b) (ReplayFast.packedGroup 6 0x15264a68947072e250a24fc6210c4a1c1400b86d5009a1c1c1e0832d02ce16a41168859027a1ae4529895914be28ec2fa820b0e9615241b98399093d0e5e2c6842d09e20e5a2a4c74b10b228ec0d8849f832a04fc4978a1909da179c2c6842d072f305c3fe422d8c4a1b5402686210e0e0f04196813d0e0a1ae43748397045a0fdc1b981850362108c47a8335132a24bc38b8a5e884725145158335953e0efc551422d893e188402686250e0e1c1436a83c1072e19b400b832d02ce16a435c800d00261ba499483350572033c47c88c3123204fc58384ed084a1b5c2a48b65124a108c11683f2884700344bb8801137a271448989b7084625f24bbc77112ce19dc4c849678c9e194452d4801843620047f549258c4219b45248a2b132a297c328881891f3189436a86210e0e0f0402688f90659246658494ef0d0219e452e49079462251c4838a3a91f3558400b8167009a23e2483c58d1251127e310804d0c4a1c1c36a83c1002e0cb40b3849f2ac223e636b895291b33e9c72e84a31f01234608385090a262b944a18a1917262672447c21b26f9127e310804d0c4a1c1c36a83c1002e0cb40b385a9001a127c21486d70a99127e36b86210c4a1c1c36a83c1009a0cb43828397093e19b400b81670b52004c2a488d111b20e641b7888f0c8231642e6488f8b52013431f958f111d23662d4804d0206236409f864108de555a24fc6d7093d23d649989570e2e242224fc449001a1094310804d0c4a1c1c36a83c1002e0cb40b385a90aa2005c31286d5009a188438383c1065a059c2d4800d0892109438283970cda0c5435c80130dd214bc4688641029e23649949315019e2d9403288f5093e289c27e822c91eb086c8e89151243e2f2476c449f881a127c52483bd13492366130955691a3230c348813e9187004c31081bf2882122c2e648bd843625e4524899518c6271a459c5910b1a28fa1cbc199072e06c4360828d113122be2f185e5125908b650f8945045a28aa455ca71032206244a8449f89ee103451f88cb12962914524858d042217d462d8b69113e127c43686f6884702ac211488f9406260c50588c11286246c5068a130bc217d42c5864f111d229e39d83790be625323ffc3d107861c1a3f6ca631eb90d362fc834c8f970f140dc82048e6f0ed41dc8c008d9f19e406f8f12809f013c62786cf14dd1c6611d86791ec11b3e1ce8353193d198e21684d88c1b0f04197447187a604121f4cda11c06134c6fd422d8b2224a210bc1e10aa62b140a588f0836b24bc4888b93123d052630b84c0815b17ecb8f8736809f313c53783532be6313c537839d0d2e1c8c1a981b505ca040c1d586390c76198c36f86d7002a05242048019080a190c32486a30dd2087415081dd045a1c1ca3895bb042e15fca1f810502da3f4420f84710d9e013c47a89ff13da279448c89e90b2a1d2c2778b7a809f013c46c88cd117a229c45788b3118622ac1c38591067a052c5d0404f96ca013c3a583e90c1a25dc4ef80ad120d013e3e5888d0e32285c4bb89df120e0cf402747cb8f961fb41c38a168d9f1b3c2fa89488f971fb44b387cb11f11fb6108858d0ffd11c65b2894f144629445208a3311a2283c4fa8925041617e40c4859117ed08b653781b50292313c1ce835305ca040c2048407078e17340c941b58d2e1c8c5378403080e190c333822d036a0a84320850b098108b639186430cce1b7c201840714de313c1a9822d08e219042378ca50e46190c3338c4f14de1b7c1ce83f1057e0a5a238ca6f0e46190c33386df189e0afc97c422d8c86199c116864105c20992116c403080a142c23841498806101c6278a6f073a1c8c1a986431942199c6518ca7029232a43f68ca482930e740a4822d0fd9085e1e882169953006400a828b0542077c1e383d303751fb600c801507e20f1c1e98297018a06ea194c7ed076a0ca2653c403080e190c39186970e0e0dc4652c28d0981328e3918643189e29bc65086670a1612ec6fe4ca18d1a2d825d7c59b027d29be97d86430e4619a42868b6094d3158419289d494c73cbc7aa8f1f029a3d5a437c86f14de298c0728a688e7b1afc5d7873c993f537c184480f85a213f4345443d8ebe203c410843d17b53266015860a866f53c419b4c959c9a0a0c7a64c939cee0bfc7324c918d965672647c00b07ce1112646c57719172c1c2224c8790164aac4124c838d3a14ca1a8c351294131f663e908898ff0244018821b265a006a63ec62d09024202074c49901d131e6aed8ff698ef023408b911e829f0b6c0a7461f8b8a025ca8a84890c3e136c29883770a6531be04196b4988711646214c1f81fe54bc0804b6f9f722dbc7e24beb9f862fac7de4c09913a210c2b44beb8a763eda0b5c16b02d204d410244a58bba129239ec6bf0e792f9e5f38beb070630225f3c391071a0e1c5f347ff89fe1ffa5b7c55d1f7929f6108820d14f9129627b84a496d317cc6374b6596de2d942ef85e116d12d965b78b650bce307a5b7c5dd0bc617945b744a5881a129263ac405080e03d42724c7381e6534a3b2c2110ec931c6357854898df1d2499846b187421ac2636c65f097d31ae4e389bb12762e4c4cb4c69959e087c4998995130e2e4e1dd8b9295ff0034213821b00ae301c5054aed82de2bb457f4acd959a3ed2541c3331432272c47b8a0d028a))) (q (ReplayFast.packedGroup 6 0x3c1a07cc0e7045a013431286d50d72189c00b86e9036a0f24196813d02ce16a41ac832701f2216409f81cb070a29245ff818506690e1600b8167009a1abc4a940f98d72189436a804d045a06d400b83c9065a059c2d48359064e04f431086e90e1e320c1cd8373030a0cd407c435989da04fa193c6250daa01340da83c9065a04f4105822d0d72188437483270e1e0e6c1b983e3030a0cd45298a5914ba162c2ea874d06b10c9e00b86250a6a14bc36a804d036a0f2419681670b5204f454f820b01ce08b435c86e90dfe216409f8507039617340c283350846294c5008a5d0bba162c1d8874d2a0d072e26e82ba836b2a7c073822d009a189436a86b9002e003400986e9036a0fb41bf83a707360cb409e81670b522c1c09f8859088a13b428480fd09d6562c08e8385140224bc52483b1031217841ec41b5953e08b402686250daa1ae400b80130dd206d40e586ff07820dcc1968103030a06f409e82c3066a26c44bc83bb173e0b9c0f88a5d11b61ecc06d85010ec6044404c93ea839706d411680e7153e082c02686b9002e0034009862104361ba458384450db604fc42c84ed0a0e142421280fd09d611ccac58c7103961b5c39786490cd60b8414b8a670132012420b8c5b1136227c411876310da127c19389a51682232a24fca2710ba267a20bca5d143228ac524874d104d0e1619a838513de06244904385870a24a41f5c58b116628321c2c5e10bba24720e5ca9f0416258c4bc897112ba25944b7897512d20ec42c685dd09f106d607381b50a0e2de20dac0e7160e5a2a07cca490d5e1532062c665018a0a6a073c21b045a1ac402686250daa1ae400b80130c421ba43ae80e70e1e123c1cd83c106e60cb40c2813d02ce16a409f81b5020a03e4635820b153e0cd451d89b12b4e0eec07281f10f5a1ed40e5897906820e14330899518d232041f54385868228ec4d880e50776086c48c849f05fa3d3a0e5c3c102060b0c10d8791173e265448c838919360e147a740f98026041431083c1065a04f4081848f0eba086c4a8894d12b2251c49d85e9126e03e4ad383bd0d0224c43c88b9f05ce24cc4aa88ad0712084406f819b05f23d3a0dac01300c603fc15d40f9928e256427682c30026086c0828937077a1a0439c889f0ec621b407c88ad01be044c7a7810d84a23d8207cc2eb11a249cc4aa40e7843608b435886250daa1ae400b800d00261ba437f80e707560fc41e48105021a0a1c4a68959128e24ec49b85f30e721a0444f886d036a24c41638c5f01f2325a0dac63b030e2552086c04d153e043498a80490c7e18ec48c841718b6227444f88a1102221b43da81b51342281c51b84fd039506d60da89a9133a16342788156836b06d40c389fa882f2a7c5298a3b1362286452e80e50cc5043654f820b04361ac40868a011476271c4bc89b1058e039420b90db0f5a2d7c0c281890b6a24ba20bcc850c5e326a086c20b04361d2462d88a1112e1ed408682d501ca1a040da8f4f1ec23dcc4da896305fa093c1c2c2f927a10b564cb895d0ad20b5416689ad0cc225ea0dac0e50d022d7c1b28f72821b27ac4dd896b13420b1c86d40e7845a1bfc10d86b1009a189436a86b90dd20cb409e838501ce082c54f810d082e1d241df8c5b1142225c3da81f501a60aec0da8c6b074e040c1618569172627ac86d896a8ad3266c86d895c882f28044e3892f12f20ec41c083a70682127c33083e3082d127e51d820b14ba2a843d681f501a6039415d89b0821b039c116804d0dd20434500892f074e040c17082db082f265413389b0821b2a7c31286d5009a0cb409e86b9077e316c44f88a110da1ed40fa80d3021a06d41d38103173e0b0c17389190dae1cbc324868511aa037451b40e7843608b4358804d0d72005c00680130dd20a1c4a689591212251c49d83b30be60e9c39c8103112e039c49882e105b632bc49940e785861d241d990db0422039c45682eb12a90e1600b86250daa01341968167027a08b437f86b9001a004c374849f070a1ff42f98569082e1ae437483bf18b6062445089eb0f6a2e4c0fa899b01a60aea2b4c6e90d7204f43fe85f3093e005c0b3800d00260cd420bc28707661ce444f8763128e004caab84170092019c49888ad01fe13d416982bb0226037c49b43858d7208b437f86250daa0134196813d0dd2127c00b81670b52256437f8a0103120ec41c286250daa0134196813d14a617d40ca8a2b0bca0f6224fc49f14a625645008a3b143217d41d88189085a16340f885498ad2210c3d8449f8bfa1ff424f89e30a92250a3fec94d13e615260c48334893f005c00680130b1a127c1438947076610b46048738893f163419a8c5b031222744f58843085a15a2116c04d0c4a1b5435c80170c421ba4383870507820cb409e81670b5208b442c849f0c0206542fe87fd0a9228545278957147216342168c0918b51ff648489230bfa2b0c48d8c5b0b1a3022300c1b1272d17f62fe86008a93127c3108625002e1b54026870707820cb40b385a9045a216435c86e90bce06542a486018c0217cc2fb89071419152631086250e0e1b541e08017009a0cb40b385a9045a21640ca85e70726083424f8749027a1ae43748549066a0efc62d889b114222343da871f03ea06141b9819907ee034c324821b28e6510c3b886411726036c1328065118d) (q (ReplayFast.packedGroup 6 0x1c04525818b0bde1bf452785d90dd2013419689d5076e07bc4df838d067606d20f7c395153906d63a5820b0e3a222c44a87ad279e07cc16180d3054e06d20eacac503dd062e0c2818b06e60e6449140e7815a253407c89d501ce3ed207cc6cb0665039e1db870114961bf452785d9078e082c10d86e901ce03e418b81d516b226fc1c6822105fe18bc83c42218e961c748628895055a4f3c4d482c3057107562f78a4f0bb20d6c35181d5137e0e541b9818503e20bcc3d787e3111a212493c871d0b820e44045827083ab1a8c527874b04160e3438e804d111622543d693cf03ea0b0c15280d3036b040c5f289a881f3423402686d7043641c4845888f162d039e10d832120e2039c84582ff137e013444740e7802e18943808533210a086c83886fd06b6039c17b86b70b421824b1040e785e61f9c3f192ab24f214745878535009e421a05dcfe505fe40c2056d42f01f2039c00b80ad231202ec0b6909d158a06d40a588fd0b52182454b41b5815a039c00b80bb02da427407c89d5042e06d487e94b523ee157c19a91e2836b039c07c80ad0176005c0b6909d036a1ba44f089d5042e18940c292c7122a062c4ec86ff066a27748f185e70abe155c49491f709da073e12a813e836b275410b86250c421c1c4e4833523c6157c8fb94b521fa06242da89148177039c0568333002e059c19a96a523c502b607c80e7002e02ec056822d15360d6c00b86250a5e2a7c3748333036a27844ea821718b622843da81d5039e08842af833504464682110c2232365075654f86e90666278462d889b259a22344ea89d3002e189429781d52e5e46ca0eac08706b61ba428d82f513b21f9c3f186ff0f3a49e44ee819d0bbe0e4c308962503a902b6073801701f202b418a816d14fe05040a581ef883e23f2056c0ad01ce40f407380bb049e03e410d86e905aa088419381ef1fe10cd622285a70c1107be54f86210c4a1c3c2d5808b03de1f9c17a83b105e20e0443287d70e0e1c4410582f905fe0cd482c804f209d0cd6045827f2d6a195c329862f054a125496541efa5561d6c290851f008600fc023858b0a9207ba193c0e720090b5610d8ff1001a00a40108dcf286a4092127c0170c4a14bc8d98635246e090e22284610c1102b631086250e1e02ec07c80e70dd21724121824f06ca27245008333077e04f454480ad2009093e10d90dd004a00a474c92b52205090e31086250e1e172407c80e704361ba411090dd21da090c0bb82ab066a41b454489b084871884312870f0b92039c00b80bb0a5e445c87685ab01f22a7c3748f3d07f244341218b5f0f6a228462d89e106662a244d882ad2241090e5008ab50669088654f8365010e272450082f506660efc62d87e7027a2a24450875b13361ed407181f4817703e454f8625002e1884374822d01761c1c110816d13c2275462d88a11146225c3da89c9154a085c1a889b307020efc3a4820b06ca073c06994a106720d5499293cf054e0b52110c6210c4a02ec38380e7002e0ccc0b3834b0b462d0a056c3651402266c15682ab015902ee073801715360d6c11680f9153e082c07386e9066627844ea8749077e316c45088a30f6a06d410b8351136602ec0e782210447020c121422181a6086c89b90ed05f20bf41b893cf05860a9c15b8998817708b4073833301f2275410b83511366168c80280f903c6039c19989d5042e27841df8a9f04161ba4043862f25ca0a8c15283330026086c17a86050fc649e405d896106aa06041388065044603f47a840bb8026086c1a0822110ae3d441bf838b071203f44bf80bb102506d654f833313c2316c45087b5077e423419a81f5030a034c15581b5133108b60738017062a05b458a41b587862f941b940f981ce256407c894b036a093c1168333162a24f2116c35b129a1ba4199893d07722cbc45086bf0e9217cc00b8d3f213a2b1447085a30c12478c2af8557045a52d4ac59449027e43f48f785ab0dfe13b43cf8d1312ad093e4a686e912b2039c0da8333127a0ee459788a30d7e03e44a587490c4a005c00680130c42086c3838287064e2b14470835112760e0419d82ef1a7e46248a393cf058609dc12789331262198441b806512aa0b5c4564327802e004c0068287066624f410d909d05de24ec35a830e836b03e44a580e70c4a005c310816d02ce0d2c2d1860d16861c1a07cc959129a039c31280170c4214d429781b501f21c3c4a8851b045a2a64199422d929a005c0b6893d0d7e47dc8d9831f217506d64ac894d01ce189400b86210e0e255c026860d02da24f435f81b50d461a94447893a836b14d4312821b036a302c35b41b5a40a470c19990cb063e24f207cc959002e004c00686ff050e2534073821b009a06d435f80f9127906d610d86b11276005c009800d0dfe0a1c31285350a5e253407381b502da24f4177909d23ee2b142af88e123c62d2c0be41b5802e004c00686ff050e086c02680e701f30ccc1978a8902ce0fb41f8893716661c8c14c82671265039e3128017001a004c37486b90daa013411680e701f225344ac85f30e9206d44a5858b064e1bfc14383b30e72228436d8859027e251427685090bba1d9445643278b1625642f986250c421ba4387895107360f041b985d50a360cb40c285bf027a586c42541b581ce08b42d086af001a2164583813f084a) (ReplayFast.packedGroup 6 0x14ac3b885bf84ce13c645a805311cd0ea6ad485c909d502b62a4804d03161ae403583d30c4202b4287866702ae11fc0b5813d039a25d44b8896912d62594486874d0be222bc1068396839b086c173806504c9055eafb821b0242047c08d931505361592056d5f700d60f4c0c585c100260404ad4818500d657dc1e985490316170402684ed04361ba42df80490bc6040c1bf86d7061e0ea427880ad0c920a6c04c81cd0f4a1e9c40887630bfa233c46388c10b1a055a2fec11505ae0b244d644f19152247c495891101be13c2056c013020202b452d88d714721b3c4d740ad815a18422f1c00d04c201c22eec21b121e2b0c59445c1801a188415c82bb0fca0b6c08c86690ac916fe026806b07a6185c009810108fe060c0b545a38436293c4c98461142915a602683f7262a19020c5c54900d60f4c30b80130a0e14542b0810108fe0134365816b0316060a1f9c6250c42260c1f9891b0e2e28522b2c21b12e2256c4b5846112c9158616f82b88aaf040423f4549a87e01aa28dc1a50e1914064c8864b1325135e3aa8e5a893f086c46788b5118e2304230c42d16510d660a28358849f273451389e7049e26e21dcc9fd13ce245c38b8980870f27144dc897d0e2e244a16ac9cf146e27ac4dd824f8e9a07561d6836c82971d8c416886d0222135c24d86f682170c6cb0940e784a21df2056c5e72a6d01ae05680e705aa57dca17824f00d60ccc542821702fa01240c5846f0c820194ad08423029501ae026824f05aa57dc07380ad0e7e1b2c03581d508c2042c0d585090a0a140c2768017001a004c31086e9084613acaf687c30df61c04333838712aa25144ab82870c96425c1b29068870f146c1dc83870a02266a1c3c5f50416338406d899d133e26bc2c68387093d0ee64fd83b91359146e2fa820b118a230446b88bf0b1a0e1c46a849f8bc61d3432594eb0e3d042e19a8423093e251c4d08a370e9a0b2c08588c70a03036c19ec33d1e3d042e4e789a1076a082c10d810705ce2b9413281030b1a0124032837f11f621dc19f810a893f0cd421184ed0436127c27c851305ce0994081804900ca0dfc28080e513322674475858d02ae1e5c43b4501927a24dc4aa88e1076a0b2c33c820f067e4b2a27cc4f9126e037c456449f802618847928f1f1e5610b426682ad1e4e2674285848a88c30b54afb824f015a1cfc365806b03aa0034230849f269d13e607280dd116d127e12782d52bee02b4365806b0e7e0754ad6446182fa56b400986210c82311c282850b0576122c24f84f90a02118402886dd118e19e446a44619baa37642308dda8a032aa44378f1e89f3086c844907904a2377a24fc2bb126222c44ba896b12ba19e406e8f2a83ab004c31085070a1a145428883350916062c0be863b03aa2b8c6ea8dd91bb6377c230c4cd1591075657688e48317145400693a880d702b4365873f049e0b54afb80e7042e05f4024818b03aa118403580650c76052e0a58937128622b44aa849f128e19e421680df1f19127e16484ed002e003400986210dd2140c27589452bda1bec3808957050e178c32583870e3e22443b1886d02260ac4596414b89da004c310820b0bea052c4cc89db139622ec3a6858d01b62e5c3bc87631056215424f89cf0a0613ac4e695ed0bc61bec4ee449f8cf2048a230c1d5009213b40068461092a127c0a5899913b613e403889cb0a1216344e7815726b2061a27cc5130a0a22ec4e780db09e319e43be449f8026188449e89370476190428985050a1622b44a3848b1619125600685150a2201c2230c961029624c2211c01301fa1424082424f815a005c12744178bb6175c48e43e38cf2037c7cb43d981b61dfa1ddc6210a06141c33343b981b6338216ac2d5076716a409f438d955e0e348d0855f23650e362b0856523310e16190832515e90d665578af714fd0d4685d832121290cf61568f2a866b004c19a42d585aa2de40738217002e05b4193813e866b0ae415d82dd01fd0c9e31280170b4a1684222852f16dd085e10b8ac511c10b5602682d485eb24dc0a188ea85ab02b41e6822c81cf02b400b80e7049f05b41e68167069608b6365832e844318d46d341ef83de08847aa41ef85564baa0eac01305a9062e0f782b881cf253405680e713e601340c5873f065a27540ea814111fa16a40be813f045a0bbc0af89be845b004c1169187049e0ae44d482b11eaa0b5608f80fc849f461c009812903de03f44d482b11ea908b64a6814111fa004c11682b9135208ec15582ad12e24e747b9422d802604a40f789a901fa0aac110c2ad1ee507be094800d00260aec16d8c4700e1075602680ad03161cfc19689d5129a039c4f983b104360754839907d21320ab44d482b90fca0b6c16e82df131a25c44678a4d04fe09ec19e87da83ab062c02680ad0e7e0cb44ea80e713e6253417789bf03aa062438d892283ab039c4f9821b0c4a062c02680ad0e7e0cb44ea82ef137e1ac4310870d0486005c00981d50e3606ec83582ad034626a20eac5ab20be420484494b50b924214841852101161334a1c418b809a039c4f980170026086c19989d50316075417789bf06ca03e49b481ba83ab062c0dad09d0c6641f20c5c33303a903e682f832120d9039e02680e7015a1bf4527818b01f22b1447e86a3111e26fc35294a1147d062e4a680ad078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a176c04d00d60f2c196805f0c4e189400b80130c4219ac280848b05da04040fb82b907ee4ba4383870f0e5e1abc5ff42ed8a02145c237806b07960814a5a805f05762464026832d02b60cbc35c861709da1894310821b0dd218fc1768103037e0dfc38386b1074e1c942a69167117a146c58585490a560d0436e8c07077a29f44658a45033628b22a4c9bf138617cc1cb451b95fa257a280c06b079657dc28084eb0f860812280c00d00d601341e5832d02b6141403786210cd60cbc02f8625043607dc36b864104ca0fdc608436d8a0a0034284807106da2392230c0fb05750fce4ca89910cee25ea1f5c3cf285106ae1e781aa872f552439a405f8a921b2c02f436d8a062bbc57442d5843623f447b846111cd083675c86351dc5062e563898282c3093c2d1890e815b3e547bf84991cb5017e03583d30c2e005c009804d015a1bec37e805f038656a40b0818b023e060a0c5c06b07a6005c00980ad0df61bf402f81c302c256a4312853304361ac4026818b0c2e003437482d5041a1f941d281010206141417080710305083631080132bda0db41cb8503123e231c51b89eb139e28d44dd820d059e1d340c881d486db26444bf890f130222d44be898f0e9a0b5c1d6820d03220db21cbc6210cd6004c00680c7002e070c10d86d3049e31841cb85b91dde0f8e13f8ea6872f28944fb8a570c9e1d3a16ac06b07a6005c00980ad0df61bf402f81c302c256a40268617001a132408082b905b64d3c0c1424f849e028c280424f9152029c48e418d940a09f413f8e7280bf188400980ad0df657b400b86250a66086c35886fd009a062c03583d32bee1ba41d3810305860fcc15d95a909d606144e083eb0e9a063417183d705aa569c0628397096e0844127805f08ea0f8c4d4858b134912de45d82ef117d0e5e4df88b9137226f42c5821100bd031610d80c4831b152405683a7031a19241cb418d8dd2062c05686fd04361894358804d00d60f4c1d381030586188400986fb2bda57dc1f984eb2b52061400b85330576270425b82e707ae18fc1f584ed03190b56463821105a90fae2758a3713b627ec4e182ef2b4d06363a6868b10d221b442383eb031a26f21f5c5d507d6146c10886031706233a28dc2d50bd621520c6c8cb13de274c108818c896f01341e983a7020656b417643f38a92013403583d3015a0e9c081812103be0e5c006862109760a3461c43d78c2e00343578c710e5e0f5c23384b70a2d0e5e36b872e815b01ac1e980ad03b656a41cb83f3023607621f9c00d00260fcc06581d887e7004c2818bbd02010e5e035956b03b7189431081a70a3502b60c5800d0026086c056824d072e0fcc0ed829b2b5a03220edc18b015a09340ed85050c8114062d188c48723259c280438784363ae475482511b25076e00686e900d6062c05683f30026033c1cb95f70c42086c24585550a260e1c0ed88a9121e247c4968b29014e0e4463084cf0ca5076e310801309160e1c00680cf0436168c2f186210026122c1c385a3001a033c10d81db165219443168ef683b71884009848b070e003406786e9116a26444c381db0c961c047758475131d168e36280ab116915560c5968b01590fce126816a872f0934310866702d7142c32040ad809a062c03583d30c4202b40b586670cd2142c117864082d7188400980ad0e0257b42a4804d03161ae403583d32bee0034374816b0a06142c28785c1020256a423f8185037e04f41618397018e0ea61708640872f57dc276821b0536177424f820d07e61d2c2f383a9131a261c4c185f1072d0ea610d8b2901460ea463043f384360a6c2d18a388753028c5c887a70f521d8c44981110c22133c3268a3682d7005c3128533009a57dc276800d0026086c44c80cf02d60ea44628a27144228a448e8a250e661d3432686c50bd22ca4777855516f50ea6026800d0026033c0b586212bda005c31285332bee0ea41f984eb01a603ec32b890f125a0b3c4b380a7072213ea32bc6c50cae26444c982d70c960e4c27d4657859e259c1c78ef71d7213ec15689ae87e701340068013019e05ac31095ed0436145c31f896b121a256c4b984750d8a31820b5c3d32bee144c28481570aca11fc0b5806517610ea610d88d511ae22a446988b50c9602ac63087170b723bba056c18b00d60f4cafb800d0026188437480ad0a2614142858c590cce03241c381db116206ac1f941db8c42199c10d829b0752243c48f8b2912ce029c0ed43a98c42199c10d829b0d8a0ea42f1c99314722ca44b381da87531884333821b0536178c06982bb2b52061438b898701be25ea1c3c6210cce086c006801301920a6c4628a27143628a448e87330c9a1b1459481db98c2133477b40ad8c4a1884386818b2bee01ac00680130dd202b42818509077603241d480d301f60e1c0ed89e7133e099c39941db8436003400980c905360fcc32b890f03b624b405386528caf086c14d86c50bc6264c4fe89670e9e1b4a2f1c21b05361b1445783930ca626444c085e30c961d3a329c2cf12ce13ea1f9c21b053622dc45f826711690e1e03580ad2bee152431286210e1a0ea407d83bb0436003400985090a06032414d818b0dd206140fb83f30c820e1c20f806e8bc7264448783b98d8a54d21c3c6e90436003400980c905360ee4026817d04ca1b5c5d483871002) (ReplayFast.packedGroup 6 0x80402f813f0c4e005c14783f917fd031602f813f00d60464099814503b603143e18c1909c5051602f813f0b4a111408c805f00d605140fb84e8828b017c5bc8133009a0c9c006811900d611141f580f500de299c0fd86410e8e1772099c06b026607dc02f811909d204cc02f8c408267017c09f8c1900be04fc2d2805f16f20c9c009800d0266046403583eb01ea031c0fd94b500be04fc2c4804d002e086c62485a1084e15940e1836f037e0c2416182d502c20e5c26385e10c92013c3a38a830d1e051427e868b10e21e540b983591246263405188ce82e70cfc10d807518ca2c540b98a691fe90b560068013018e0b522b2c00d00be04fc08c806b02660fac07a85a1084e013462483270026031ca5a85c90982058416ac2d51cf2159498e85e1922a25fc4e589d3117613fc2f08053166d15963188e8087d7046402f8017002613942e48baa872f237447380a311490c9e02f83b285ab23f447883eb071908b6108822c826701ac280806b07a6017c099422d841e22920a2ca4d12060514193411980be01ac11681fb023204ce5bc87468233003402f813f0b4a168421385a900d608b40fd878f296a004c10d85012a761ac408c83f7074a1c941cd8727097e033c099863b057224641cb41338eba003400980cf05aa086c039856502660d1457f81610a562a9a08cc00d00be04fc2d285a1084e0134310810305c604640a486510d1e19aa328c6df0e5d0b8e00982e305b204022eec6250c42198417281bf0e0d0fae1c28e87063e3b32116c05f027e01ac1f5847f045a056c2ee422d80d60fac23f83d3009a005c116816889e7414c17f8fec87d7017c09f86db09e601ac280878f296a017c09f804d0c4a188462485dd040e2cf41f883cf0e0e16a41f5805f0c9b168409f43eb827e17742d2800d0026109c82a8a831232198431d8b6118da51ac03983eb019e05846cb82ad11d1177600b84ba89e701ac280878f296a017c09f804d0c4a188435c84f303721c1c624813f0b521ae43ae8017043605a410386b107e20f3c03a85dd123240047e08a692085177609f85a1001a1694213821b002e05a400986610c762d84636946b18ca0fac067816114d2398a279c6b9002e004c0e18bab0c1a12ee2d4816888832b8c4588aeb11c90fae8ba89ef1312099c4d243d78b3e04fa1acc145159a42320c5c75d06b101d64df89b3070a0e3202fc04d00ea1454006851107ae01bc348818b0a1a109431080130a0e122c02f95f700d6086c98a84bb07d6198406582d50b16159456b8161070e36446c68d8f1b12361c6ca827f092e110225dc0750d221454006851107ae01bc98a818b0a1a109431080130a0e122c02f86170c4e189400b84bb0e0e1c140df855117fd12ee28a800d0a2201bc28684250a0e57dc009821b0cc21cbca3380cb06fe0e9c16a856502c217741a28ad710ea3c1c29589bc87d701d428a850700be055c03543d7809a01d431d8617092a060a0c5c68d00e902c610d80b082af18943108707078a062a03ac05f00d6189c31286210436013403a85130a1e14241f5891902ae19041738265024a0e5c335872717390e5e31080130916093c8259039128239d216ac2d511f5093e10d8fec82af017c03580750a12143c289804d0c4a188438387050cce1f2cb4581568317189400986210e0e1c140dc87cb296e2eec080407580d6017c02695f70c2e13b431280130c42086c374824f0a06142c0c584bb09e6193433486b10e461c9c37386b90daa19041e5832d02b606ac08180751232040416183d70ca2236c46a8397118d19463298ac30ca2028c76446539c563b940848f8c8ca3086c5b18ac30146324a1ebc3d71169193631286210cca1c1c38283c5037206620c5c24f0a16017c026800d0026062c27980c70c06192e32086250c4208bc1708707074a040a301c21b07da5a7a279c50b0a06017c03580130a0213cc08085e9978e0812279c4f300d5062e127850b00d6062c279c1ab0c81062e03595f700be093c281850b0316086c14d849f002604041eb80a30bba14040ee83ed04090f5e48c8995131a26444c3898312f617cc16b8ac701be13ca0c5c21b053619040d589191dca062c176c21b0c05093e035805f009a185c312821b0dd20bb436a86e70a920f5c14d858b02c2093c2f486039d5609fc77b45e9843657dc14d8161049e2ca431286d509da170448c85050bc6179c52e8a4d11aa284c51389db0e6e24ac3a485f30422163459785e50fb9179e3278a2b0cee267a2f1cef91d723b1c1908b008b83004c310821b05761184069848b18c213344638a371436193ca74424f8c4a1b544ca898d132225fc35f8efd07e619d4230898682c3093c0b089848b47086c0c6458b8c4a188428081dd0e4a0e6438343d7801a004c10d80cb01920e8c280829907e20b8416c82050c82141408042ed809a01ac00683cb065a056c17683d70a0a01bc2aaca670c811526310960c87af01ac02f83cb05da1f9413a804d065e1ae4afb84ed001a004c310821b0dd2145c24589190202112410294b50a02032414d86670e4e0f5c081842908de0b0c28dcc270a363e5c8d38eed235638ca28dc00d0026032428d85490aaa28ac51383978bee0e5a2aac4992041152648f88c7014a286a28dce5d1de23b6475d8ee5010600fc267843c8a03189431081a7034a)) (q (ReplayFast.packedGroup 6 0x13f4301412780d6155402f82df027e144c22181270502171c2c081f9064e0e940268102864f0c9c02f4555824201ac02f8509027e155410085838aea13a22aac06b0242142414085c909cd14062848bae825b04fc2ce812c864f1594a9d4281864e188428086250e1e0b7c09f806b0502154602681be8a37506482a42818a2a144c1738640825b04bc09682e70501140609086250c420814ad483c50e1d13c610d83a51025048602f859b02410eb62c58c6713110486035813f0a261454090811f02c501ae02f806b02ba107a087c10f29d21dec5098a45144e208c25441db917253a44e141578d921612035c06b00be055c2b2850082af01ac2da806b00be189431081db258e0eb2035c157001a017c009806b0192031c0cd850d175d066e1d4819a80f701342aa406b80f6086c358805f00d601ec32c86250c420eb62b2870685a7141c286848a833700340cd407b80f60b4c0068157033701bc0b1c21b009a183a03dc00d00d6055c02f807b0b2e04fc28684250aa2017c31080130b2e04fc2868507091654f431286af0e1a1c141e2962680f701ec0b1804f0b45058e0cd807b04ea058c0ab85e1067e00342c582d300de1894310821b075a0fb41f783c507a60994383872f0cbe05846498aa6875b01ac009820505be04fc283856102010b7e2cd805e85a701ac02f801307e2081416982df0202141c5d742d380d60fdca5b805f07e2081410183fb00f609d40ab821b05a6166c09f8145165218d45e542d38c420f7c335805f0c4a18842cd8b2b280e04fc387857b095a173203dc15700f60b4c17082e50c81028609f8503077615242c1407b833601ac0ab800d00de058c4bf8983116a243c2788595075a01ec17b821b1b7236146df8dbb1b92028459d407b921e086c4be8db91b0a36f46df8dbb18660e2c03d80a106360bbc53b8482875b0f7c10d830f07590f7e02f86210e46013c97d86690b2e314a1d6c98309e20034037851b1b7a36fc36b8ada85a7189c312862104360a6c5ce887b07da1c9c2c48706833701ac0ab800d00de08b40b186270c4a086c37488f111ee229446e819b11ce0a6c32483df11de0cec1c585c1173a21ec1fa872711e6099448283ad11ca1d2c30882d32989170616182e105b20b944728aa9172a240a1efc21b073a036414b419b914a23740518275001a01bc6c28ae311ca066c1c7c04d2629066e1fb82db296e0f7a035c157001a01bc0b1821b030a01340cd806b11e2229446e88ef06760e2c1c782cf0146361457188e50c76099416d890311d61d341da885a871f01ac0ab819b0436239c193829b2a761c8c2c1406b82ae066c02f816300d60c9ca9d838f0dae160e026800d00de146c33085548a370034037821b130625f4278852a871f017c2cd804d030a058c10d86e716861c8ca678ad50536160c4bf897d121e262409e833f07161e8a193c56500bd066e02f804d04361ac4184953b02170fb4b13406b8b3604fc276804d001a01bc116819b136e26cc48988b900d60cfc0518c2d0215066e0268185001a01bc2e0819b1236028c460419b8b3604fc13a81610a0614341c4834309da08b428d85950bb6014c0518327071e2b7c48f892b06360c84364819b125d176e1c4818511522354463874d0b1612dc0dc88d30bb617ac55d45c187120d0c006806f0436177428d8d8500ae014c45888a904ca0b0c2e045dd87120d0c4e5891b11820b3c2e0cc570b16399c18d885a8b17086c734827d1fc1146e47888bb10a224521c7c21b1bd609f46c44327843637b413e8d8a82170e3c16780a3022a36240858d8a85c70b2c16b88b682af0c9c310801300be05542cc813f0a16122c288800d0436055c06480cb074613f4301829905c60814b13850089fb013402f86250c421524146940716560f140fc857b2ca5055e026805f064e188400981550b3204fc285848b0a2213b422486270c4a086c37481570cce15243358b870e4e501c5958275173a040448c86b90af615f4237846707e20b0c10285010a35055e02f83270c42004c0aa8599027e142c24585110c4a086c14d84fd07ee17740ab872f0b16058473a8919057607dca5b870f0b9a4cdc32885c1165119464c389910cea26522eec4fd07e21626b13805e89fb017c27e856587a6589a27ec21b0536017c2cc813f0a1614440aa801305aa055c08089190976058428083a703b912ee10d829b1cba0bb45608eba87d73bdc1cbc62f1d710c9e02f8599027e142c193815507e2081c17185110c4219ac10183f72c4e54ec39786af299e1b5c8ad4359814e1d541c3432780be166409f81550c4a004c31082d50202080423f8b3d0e1e171c22e8c5485ab0f3c15c416380be058c0b9c6cd0665051626f8442818b02ec8f093a1227901ae024805700a6257c45c82e72629017e035804d00be04fc06281198db6005c62484ba818b01ac02f813f018a593c310862517461c1c10183ed07e20f2c3878119002e0514ac581731fb645bc5d186250daa0034009821b0b5216942d081ad25ea0a5c0b082d482e72e8c10183cb079e0fc409f80130c42122c5a889190c4a1b540b9800d0b4a168421390432002408429c8fc082e7480484c91f514d2461a0a2c06b018a2e8c31286212c9e1c3c02f813f0c4e005c2d08bfe8267273c4cc868113c10466310862500d603145d1964f0e1e) (q (ReplayFast.packedGroup 6 0x27220b1c30f132d0486009806b020a017c312862104360134595870712321c4479d8f731e9e3ea41b2837281df01e4035805f014a0be4077804d16560f5432082e7020503be02f80790c4a18841f680ef07420482077c3f507ee017c03580a505f2110c15f8013020a005c310812b0b362cac0b1813f1232190428780650916059417e82ef06f101e6035809d00be03bc227838b0026041400692c7019e3f44052816100f1119e00981051342251c47d81410679113e077805f175e14341c5c919025b0f1cb1340ef81de04b4221835b002601ac082805f002e2f44052850f027e1674227412b932e26ec072893a81df04b4009806b020a02740068621025603bc397866b258e033c7e8838a86e74a7417f86a70fbd03be009806b020a04b4310812b06e60fbc1ad809d0cda4b1c00680170026033c1bc84bb02ca05840e680ee82570d6c04e806b002e0034009862107ee0e6c1cc866d019e12ec0b08fd102560de40b283b180ca1902096c09d00d6119c1fb8399025a0ec2233c05f00d602741b983f10b3206b40ca83b0889f05941bc43b18026041400680cf276e0e2e05281611cb90de680890011f823c4c073c31f0445027602f80e7013a0be62cc8513027d0afe49e89cf01ca266204ec09d01ce0afc09282f885fb569c0f789a0857f027407382bf0576046c17ccbaf00bd0afe07382bf00d6017c16fc423175d0afe9d6807a84f3013453341e58886076c0f2824f08960ab47ab424f855a3d620f2ca130cf2281a073c05f0b36039a0edc2ad1b41039e035801304360afc0f280e705460ac407e8189855a3d02073c1e500be062433080e702aa086c1d2864105c20a64391843f009a2cac53380490c9204fc28184ed0d62132404e80990c4a18841c58bf90576072c38780d3056a16ac0ed8afb049e18d489682df224d093e10d915505be44f20f2c2bf00be062433080e702aa086c1d2864105c20a64391843f009a2cac04e828d0756003453380490c92004c09f8503019213b4358824d03ca1c4404c827500d609e4127837907162fe415d80d303b62bec17c82ef05fa12dc3ed89fa871726b445b899f05c620f49ca85fc86f3004c15182b101fa0b961568f6284f3189431082e504f21c3a1b8c591089d0b9609f84c900d616ac37f83d505460aec0e582b505ca18d48ec832781161972172d17d23024a44045952308f50afe02f81890cc2039c0aa821b074a190417082990e4610fc0268b2b001a192404e8013027e140c064828d0d62132404c806b0c4a188415f80d308460ad426e81db15f60a8c5fc870f0b560b9458983270c6a477a193c2ff05de4b0492842e58436458c8a282df85de4b0215fc06b05760f5413cc371258d093e17f8b452791039e0c483a50cc201ac009821b01fe0aec052824f12323d3c7b08f7304f2180c14c93d907f60b8436b832f1f560c8445d89db01ce258213cc06b002603fc15d80a50312198412789191ee6086c7a7809d013219243918fa905fe0c3c0ed424f8312198402f813f049e145c33286032c4d093e0c4813f0cc2142c026805f1656589c2a4860283ab2f647b04189813a0034009821b027e062428693e901920e8c34682988313027402f81890c060754096804d2c4e192a0eac09d0312180c02f800d00260324b1381998c4a188438286010e0d062631082bf0ccd04b613c805e824f140c274810b8ae604fa050c3e70981027616f80a104360a6c0ca809d04360a6c050866500be1894310885f05c21c1c08582968143017c31286210142198417286c110f60fb4090d6270e0d029627c8947118e036c4d040a180be2ebc10d829b0a92189431386210cce0e945ce8ba905c20b0c1f8806b170e004c27880fd0c9209d402f84ed0c2e04840cc81dd024e04b4052814b0312028445688b711aa22e410583b105621d3419340a180d613e4324821101420ec406d8911132e26b41c583410fb50286035805f0dd2255449d89470e9a055405081d524b224f20c4c1890422093c4aa893712761d3415883af064f0d041c092c90d0d062645681891151093e0c486ea829724fc45f80db1335029610d829b0c42199c1d281dd07e206642788b870296093c7268f4306ca245c45f80a513cd093e10d8ba905c20fec12782510c823d8459581551231093e6d18db106ca1f220a5c21b1e5e36741288f2c825b24c4458895d12d225d44af8963121a036c1c081890bca0294a9a4127801a4d3a090c4ed04360a6c2a486250c4e188433383a5173a2ea417082c300d62e1c278827500be1ba43e181210c82055448c812d08de0554224801301fa086c2338127087e043427c89bb15922c4a086c10d1b5d04b648c8931116225ac4ae897912d225d42fd837901ca052c44f41279be6458c8a88eab1e9e04243b7412180d6005c00986fd0df60712035c05f001a188410d806b0242049c7e8812d0a1e093c140c29b09e2199a127c62100d6003402f8121024e04b42878fd10cd61594035812100be0a042aa8127064e003409686170a26110c2e3858103f230547e886210026143c24589190976093c81c894120950c9e3108013001a04b4287848b0a26110c7e8820118e656a42e689190af6146a093c121050201ac006801305be04fc2878127019e069c2f441278c42004c2aa806b05be04fc287848b0a2a04840938201040a) (ReplayFast.packedGroup 6 0xbb413e828322e10b2e1518189059604b413e8985015a126c2518f7a8223098c03582d3054604fc211806d013a0f7c02f800d0026044422482f90a1602940658189059604b433c898715ca029c50d42cb9f4e3e5c4a084ba8223098c03582d3054604fc211806d013a0f7c22183eb02221304327844f05460294072850f12890446035809d00da0b4c09f83df04c60fac1518111014a0ac42878a1b0c9e0aac8db411180d6027403682d3027e0f7c13183eb0546108c088850f1436193c7af82ad1f4d044603582d3054604fc211818900be01b404e83df04c60fac22382cb0d0613b428b88c7098a0264088878110e2281c13f880e888f110c006842715a21b5c22343eb88860a8c2118933130e039433c8bc5036d0e5e225877c84c701ac16982a3027e108c036809d07be017c006801307d6119c1cb863d0a0e14542128443014a032c0c48263130a261c46c82ad036d098e25b8a1b04c6231a1cbc2a30846003400989551322289c26b81550a12109406588d5072e029c17644d7946e03940c49463096d119e151842329121434285850f146e264422180a5089f12dc0c443eb80da02741ef813f05a601ac02f801700260a7c1f5885909ad0fae1518423001a004c310848b02aa14242838425019625544c888d5144e036c053812d11b10b4e036809d00be005c0098621089e119c14f813f07be0fac16989ac87d704fc009897b001a13c44d088590a12267c45b80cb0c9e029c1f544f1827e004c31084c90916135e28584430dae15fa233c09d089e25ec036806b027e0f7c21184670a26143c28a8509133e26b44d084430c9e130626084d72476134491444d789a6133c92644c1843612dc7a64467884625ec10d84672912142c4d080a5088612dc7a78f49099a3d1a25bc4b704fe3e2a25bc27f184a3e9a233c8b712f6003400980cb133e029c1768525072f029c3aa8396889f01b404e806b001a004c15d82db03b20ae41f6813f188e051408f80ff0dae216406581df02c239b431a942f1d790e861b294f48717082c10788e087070134a03437987862a3a1b7c39110010ce64bd8389132d0bae4dd8681132d0b966d7862f1b4101b602f843f00d903be1728996814717ec0fa406d80be01b4006809d0026028c07785010195066600b8165127626cc4de88ef02822faa0b1c0f7057503be04e806d014603bc0b195a502c259ba0b1c0ef00be01b4051809d00d62ebc310821b0a12141c21181610cd612ec096897b135a267c327880102c504b615882ad1c9d03be051805f013a188409680ef009a4c54595863b07e20fdc0cc866b0e5d076610d82db15620992077c12d014601b404e805f0c4a18845d785070cd609840ec80ef0571076602f812d001a01b40aa80a3175e142403783550a0e185ca28806b002603f49cf805f0afa13ac3e181d885a30aac89942c59266036c45a4263814e135a0dfc97b116e029c4cf412d80be01b4090c1550b361b92077c3ed0e5e1ffa051c05f00da140c5d7406d813a01ac02f86250026188403682bb066a03fc1f687ff0e5e2ebc03cc515186901b604e806b0026086c0828079030a03bc090806d12f624dc4d08999116e082c1db85f909ea0b3c0f987b30f5a1d8c08880a3122204b4168899707120cec9e88c9d19120bfc640412d802e0594086c27d025901b609080ef00f20614009806b020a02740c4812b04c60dbc03680b1137624ec4be88b90bf20b1427a92550f661d8c13e811080db004c08281890256005c0068165037e273c4d9888f069e19fc036810d12c1098e0098105031204ac00b81bb04c60b941688165037d0b964da826712f90b461cf80b0824303bc03c878f002601ac082809d00be005c09081bb05f2110c17e82d1043626644cd82ef132e0e7c1a9830a85a30be42218263048a2f52166c2ad1f01098e4bf8267139104860268120837f004c08281ef067a119c18f867f1ec104b610d8f411e86062454a8f1c825707bc17f812c824303bc03c8185002601ac082809d111e06fc17382eb024204ac096818905fe270c4dd89b30e32257a0c4c21b03123d3a096c2e51f5104ae4bd8937134226644cb895d135a082c1db85f906760e2455087ad03e5048610d8f4303de2b3c4cb40ef80f21e3c009806b020a017c05280ef07060bf2077c06b057e086c07782ef025903be03582bf014a01e40098105013a03bc49b89a113360edc1c5826306f2048419c833b111e04aa131c09d12f60b0c16682d1037e25744d6826327590e2e03589a1014a1e3c02f84d309a20be4221963886f325ec10d8389025b0c3c095412180d624dc2fc820b00be1ba442b812d136103be03582bf014a01e43c7805f056203bc090894706f224c411d91a7099e46741c1c2f908850de603580a505ce1542090c06b057e01e404e80e5130e154415880a504360b9c5d4896b025608ec10f913281df048449f407980d6017c0778079014a14545d7412181ca27aa03cc0ef00f2004c0358105013a017c00b821b02423d0c0f78f3112f624dc4cd819704fe09f44d58f711ca2537417e953d0b9a110c28881c0824301e4009806b020a02741bc8121071625ec49b89a1133217e41db820b0706086c1b28f2f1e5a31ec0f9831704ee50421c5c365055a3cba090c99b0cfe27aa077c07901de04821bccf3b1ec20d944cd8373848a)))) (q (q (ReplayFast.packedGroup 6 0x27dc1ce87bb0f2a00341f3810b027e1c042cb85750052290c199840d13b218cc12491f7169243f23e4c7af00be0c443d589f704860e723d9c1ef057626aa3d8c7af00be1ec42e887b2888f017c22385d30f621eec31a87c88f63017c2e9831121ea1ec431389f68f931e2402f83110f4a27dc1ce84430eba166454944478f12017c1888625002e1eac29887af0f661f244f589f70b7a11d487989e7088e110a3e4c0170c4a14cc298859700be0e7454984428f771e2402f8311127243823d9c05f0622189400b918123b21ec43598d7b21260ccc8f7832513911ebe3d587af0f621e2402f831112721e723d8c78906d643d23d7c7ab00be0c444fb86350f1246042de90e08f57017c2e847a993d628ec3768a388f4f0dec3c447a58b6e16f487b47a38c6a0e723cfc21b061e017c188839d018a26d23cec63521c11e5e31a900a8f2b1e2402f83110436434c49c913e8f230f2419a478980be5a522b8c625002e09542b8877b8342059a243c69d090d1dd63ba836706ca44723bad1fd06d643e23b8d40f0e161dbe2a984c92b1909ce04582728edb0b6415c83ed05311d962a387e102aa10823b1c4dd027d1d3e15882ad1eb51d2e28a81008e8f04dc95c4011802205b239fc29918520a6a2ecc731066d13f63988369066d0e761ce836506d647921ced0f306ce443a14ec61b073a0a721c9c0f500dd074e01784fc83230e4c2ec819116362d5c0e942bd8e7e15b415e473fa84a30ea1f1c3e31dde09f48b443e385060f8a39ec0311855153630b854d08ab1154210850328491cdea3796f128991cd602f936e8e5f0daca9892e71f7d034602f80d0816f02dc62683768e4f025462247258f56074238fc575027d1c762a3804e8cbb208432e44878aee121c6bd44858042121238dc025003e36ea38cc6331f051c5e01380231b051c4601496c68e1f18cc7d1470d8c6647da383c4ad027d1c16882870186d60d9c87846ff86ce039a37ec6fd004a007c6f746fd9d4200846c646fb8c66438a37bcf69055645f2375cda3055637da35dc195088519be010866e844f4f043e84055811609f424c805509e102be2db83670d760d9c2db93430d7a4b8a02ac0250fae1f443b6880b0f7202bca8d8055044d1b9e3eb85ab101629b429846e5ac5a1b3e3af8bda8d97153421342e185c22df2362c02d04691b0689f90d522be053483a46b5a32a16dc8c746a784fe1eea347cedd0c563b6220dc80b2556523c20d468786420d94111468580521f043f4875f2c6e1f4a21ec43d081a2f6a341c08b0932542c3fc4673805630aa337c27d163d19960148fea8cc71d4c3af881b0cbb2034a60418182ba080a032c35500ca06022fcc06502c907ce2fc81f28cb3024c08244a381062cc2063c0c7019209d43ba428fa56a128c1478455027d192e325813e8caf0dac7df445788ae15b42224653855631bca1b8081007a53ca328c021004a362a30fc61f0c33010c30c461f8c3e3c7c01d8d9a8c3f00fc01e861e8c9f010c01f8f268c97115cb2a463d8c5e460a313c62723f216f48f346278b7216ec8f846038562180a30fc0371ba9186601e80391b4118461ef80708c0700f4b5d460186ca3efa2fec62f225117a6911862b2449178631792148bbb18bc85145db804a394a2e6c62f1ead17063178ff6858b0c7c16245b58c5e40822d1c62f22a1167e1878be88b17124460144fb811658f2166c4fb059a3d5a27dc2ab05624642167c2cf014e13ea2c4ce5904fa3d2a08ec5230239159616c82dd2a21155603e8a7a82eb083c0ba44f9810652aa1a0c027068104ae095818885fb13ac17e436d8a0e0db207cc4f901f1154609c861e8a9317cc39e45258bd62b82280c5930f4513f622b8bce89f304f4b7344f581165ad2278c07f157d135e2c7866e81470efc05144c5880e31fa261c083284513060148b20896f04d430c426f811609ba20dc0290835128e019883088cf0e6c62e444f8d3a303a223c59f03290fae09a816687bf0a6c1709460868301f4b0e4301805209fc3df87d7252208ac138826f06820b1c17f8301075e1fc217cc00b18850b16191919284c71b5462a8bae82d718c48c94163850a4f9a05cc50f098612fc05c842680d700340b1806e80bf017c2cd806a8223021c1b2888124f9027650d894501ba2312036c933130e037445a406b8222017c16283eb04c60444036809d00d6017c09f83df02d6004c17c8c470c810be6310801309160aec4bd89a1133e26b432784c1284a110c22f82f905a50fae131811100da0274035800d0026188409f83df0a2a1254288850d01fe109424582bb05a50d6664a827d04fe396a169c00d0026032c4ae897b133e0d6445b4263827e004c03582a305a60414131811100da02741ef83eb0a1a05aa1f5c00d0026188424583eb019604942898515088610940f28bd087d7003429282ca85a7044402f82c582aa1b92131c2ab05a20ac4036809d00d604fc1ef91b704fe24cc16280e50a12261a088c2d3054601b404e806b00be154c00b80130c4204fc1ef842303de098c088829f07b616ac2e48447031219cc7d38fa107d63cea223c01700260a7c0f7805f0aa60ac416882ab0f1243ac8db83eb8a424cecb2d42d18562086c168411180d60b4c151813f084601b404e83df00be0034009821b0222055428485030196109416582c50562) (q (ReplayFast.packedGroup 6 0x95409f850513c60f748cd89e7001a10940e5899b059a10344f7852313e6163428389fb0a1222fc0438013050e052c2fa81890c82093435394e909420d7a24fc0dd01ca04fc2ce85a7171d0afe002836500be0c44ad4820100c2280409e82be87fb04fc272859d0b4e1112072c05f002618842e795ec81bb0394002836507fa017c06e80e5000a0d9c79f911309a206b2208c63322490ff602f80dd01ca001420883fd085e0d9c24f8f3e87fb017c06e85d1082228d407280050c4a005c298853307fa3cfc877849f85560aec4d043fd80be005c00680130de21bbc51d8a392ab64ed41fe82ef1375104607283650009037607280dd000a004c310821b0916123c20881cf095e12b414d898706ca1b4a208c6210026123c06e8411039d11d63ce86810e01104631080130916039402f84af0a1a12b42858443073a0aec208821b053603944bd81ad09a60d62208c21b053603940d684d30cf20d644c840e581ba017c18880130c42086c4f580e50916123c15d899b08ea073c25784ad08221e920e7c05f0c4a005c0e785ce882309d43ae80130c42122c10d84af0a1e12b42858411093d11d610d8b270b3a1c1c257850f053622fc4c0841181be0d62072c7ab00be104407286c90e8106563a78f9681cb017c1888017002600340ca828705760392208c2bb00be0c4400b86250a6610bc073c99b055a039a0cac20100be0c443d589f701ba0654ad48a0113d618940ae815b0eba27cc36a89c9016a1afc2b88475082249922b8cf3d099e444223ac9390b76492a0cac625002e08040ae853281bb017c188819501ba15c415d847513d6266c53287ab13ee439c073c05f06220aac0734475832a11d22b8c05f002e56a40b38549aab6059223ac1ad000a017c1b28367222643bc79f82ad09a226820d6c00500be0d941b3912281cb017c18889eb1336299407280e79e763e5c49c8fac81bb065402f8311002e003400980e701ba08c40d685d113ed0afe2a489c8835b017c18889eb002e004c100800d050e06b44cd80e50b5611d42b889c902820afc49c8f268ae3017c18889eb002e004c100800d050e266c07286250a660cccaad8d7b14ca339c49c8f9688eb27ac4cd80e500be3d9c1568fac835b16ac00b801300be0c44100800d050e2f942ba89c9028206b415fc005002e419407c8f1b099e35ec83141ad915606b448b40dd81ce08040ca85710f3e0afc2ba80170c4a16ac29985310b2e001402f836506ce444c79f90ef063e273c49e847501ba273445d850f027d0afe3cf85ab0402001402f801706ca0d9c8898f3f21de0c7c15582bf13420ccc6bd84cf07391e7e0028365000a017c1b3906e8ae308040ca857119c21eac51a8951057603944d545d380be0d9c8644571832a017c2e8857085eb0bd44d4457586c651ca2b8c0e7040206540028017146a24044a8814113b20ccc1b18d7b28e626ac072836519cd039e0ca8201085e017c2e980050622005c00680130a8a27dc14380e70ae216f42dd90b10dfe3e4a2b8c5710b723e940f190bc8ae33e740f190b681cf017c18885d313ee10bc002857120de039c79f45718ae23ce437f90668ae316dc83280e71e6d1516002805f0fe910be02f85d3000a0c4487289f706ca5bfa0cac05f0026188424781950b9d090e48c80a51b5d065631080130916090c09f81950a1a143c320800d00de017c10d8bc1009a4c541f882050e8a029448c8f128487189400b824304d110b654889ce848715c40a28a8d0ade0ccc221805f073a001458a89cf085e272a0a2ca8d0886001402f831113c627ac121879f085a27cc2b781448487185c002805f0622005c2a28bdf028b0ccc58a89c8800b00147fa82ad202100160a2805f0622004c310821b0f4e090c002848b0b361c1c14a87ae800b017c18887a70aea090c2e7852313de189400b800d000a266c0a2919b02aa072c4f389e3027e10342b6917d0f6318d48e4424380be0c443d3899b0aea051431280170486072c2e7843784d204fa121c05f06221e9c3d88a0113e6051400986210436122c4f587bb048610dc3d9863913f619d48e890fb228a00a496147b3843612cc25887af853626043c48e9f22851e2613f827d1d8d090e3dd844900260514310848b0922090c3d3878900be0c4410d90f3227a54c43eb880b2a361ecc8e492b509621eba3ddc7a700be0c444f58013028a188424589f30aea090c3c48625002e086c4f1842d21e644f4a9887d710161ecc29785ce8f67124429a85a12a0a31448e447b180be0c443d38c1313351ebe59487a5853626023ceca53085a28623cac99f134a10344ce43d78a0a0f5a380c9a1135210b44ce457580be0c442ba87a713ed15d63c481450aea1e9438083dd0f2a1e723bac05f04fa09fc3c28cdf0ee91e9631080131916123a2bac14500261884af6878900be0c443d287012b36042c2ba47a5828a0f743c4805f06221e7449387958b7618d48c14701828a0f743c4805f062243cc1ce91db088f16ec4fb43dd8c4a005c009862107ba14ca0a2c78900be0c443128017088e1ebc3d887ab028a12d4380893921e51c0631280170a62165c02f8d7b056a15d63a081ef057626c44d586f11335051622387ab0f621ebc3c4805f06221e944fb839d0f9205542ba81450f6515d63c487b10f4a111c3d587c902aa28443d7805f0622) (ReplayFast.packedGroup 6 0x14c089877902ea225c42087390ace14642d785cf13ed028e055805f0622039c4f980dd01a6189400b800d00260a1c2fa80b50e8a28041df80a30f6a228407286b9259e013419681670b521d8c25a862f085d039600b93fb066502d602f831101ce27cc00b8013001a0a1c2fa80ab01ba034c31283ab07da0fbc1e683c903ea28044cd84230f5a1ed445080e50666059c0e7853313ee16a406e805f0ec60ad421780b5024e0ab42ae88a7222a16f492440e594021d244f985f50416017c10d86b9259e19dc4fd863b0dae258c185872b058e26d453c8fe28157017c18880e713e603740028625002e004c10d813d01ca0c7c4e48363028a06cc0a1814b069613243d584b5065a27dc2d4817d07da0f2486b82b5133603f405a82ad022e157c14b81dd1de249244c0891701562a1a0d9c3cb03430134196414b80261e44082414580be004c310814527c204f402f8311000a039418f89c901ce03743b1804d0b520cb41e58142828b04f407380dd0c4a005c29781a101ba004c310814481cb04f406e80130c42052c07281b3028b122c60f850f028a04fa0d9c0e7002e189409e814b01ca14bc06e81a18b421d8a072c0dd01ce017c18889f3001a1884acd838d01ca04fc2d086d90b4a27bc21391748297017c0738625002e12d421740e780be0c44073899b01ba166c09f814b0a2a144c08f819183b219020a5c05f0622052c4f580e71336304c50080dd01a6005c0068013183e03fc45f81fd035605742b08963046206064fd80510cea1df20a5c59b027e13b402f831101ce266c6098a010e9203740698017001a004c3b181550a12141c28184610ba2278c45f89fb13ce0a1c4fb85d70bf6052c479815327261de43d6804d014604f49cf415393ce188410d8099014e2e1c3b68980829708442ca80530c2a1e0c30e40e781ba0a8c073854105bd039e15180dd00be0c4407388f30b3a052c0b78181027e0f4c0a9416f884604fa0a5c05f06220dca073c05f062227241da82a301ba001400b821b02de083c19f80e702ca07f43a28a010e92166c09f814b02a61744190823b13ee258c2f681270af6435c15682a5259e228c9e7837f04f60b844c0412780be049c15692710b7a4482093c2ad24a5039e02f83111392001400b800d0026039c0a0831f06460a1c5d18a01024e054c09f856f0cfa46fa0a9c05f0622280415180dd029617444fb90e714ca19dc4f5850713f5052e00986210e4e13742878100824f2e8c06e86250c4210bcacd82630b0d039e1228fb281bb017c1888017001a004c0a581910402054c118828701ba27240a082bb13360cf415882ab22f503760a9805f062206442ba899b066603740d0815513c6039c00680130c42049c246842513ce173c29182cd081a27ba0a9c1a10322039c06e800500be1e7c1b281b303960c7c31a839d09b6042c15d815283430644073814b01ba001402f83110c4a005c006801303420e2c0f882550a320f7429785ab23360f5c21282bf046227cc14389e70286278c2c785f509ee0c4c830907f1e46335415581110d0e0bd2189c191000a103c02f84311e4a42bcba3908085eb179442942bf8296005c0d081910f3e08142ba82f50367001402f83650365050e00b800d0026050c118425581ba07c407380e509d1085e2d086d917d627ba102cac5042e23f20f8cc8b01b906460a580170ef6039c06e819109b61c7a0c8c0dd0322055458184e901b9064606e814b002e07c40b2820507e20fbc0aa800d043609940378509032107c606e815501ce052c00681f10a12141c072806f0af619041a4931507e251e20f8c0dd0323160c09f40e78576039a0a1c9f302860a1a073c0dd01ce139a0c4c23113c6014c45f40e783120374282800d0a06109428385090f56001402f83110c4a005c27580e70d6635ec199819101f227244cc81b38626072a0d6c62f0359039e217818901ba14140068503084a141c28487ab00be0c440c8835f01cd06463d5800500be0c441b289fb13ee0afc4f3418982960374284800d0a0a01bc283821b040a0fbc1f8860e8297037400b814b040201840ae8c3f09d6052cad4862501ba08040ae80610daa534c0c483fd0766020c02f80130c42141caf685ab032243ac87781cb21da0ac43ec419180be0c44155899b135a26c433881ac82970aec0a5818901ba001402f8625002e0ff420081cb062624dc0c88255027e136c3d14191800a0d8402f81b3039611cc009862101ca073c2468775135625ec2f79559107626bc4888b1b0322213c012876702ee07c2200c05f0622266c15582b121d50ff60c4800500be0c4479f8f2f06ce0ff44cd414b8312017c18882bb0a8a266c0a58f2f07fb0ab479d414b8576017c188854501ba052c28483fc86bf017c00684250e0a072c002840106ce06cc1898f3f005226744cf803f0c6a55d4206966b07390c4e1b382ab1e7d072e002805f2dfd062602f8311000a0d940c480dd0f5627dc1fe85090a0e27ec282800d0a0610944f381cb057f22fc02f82bb1336052c16681950932125c2de83131ecd072e06e8189002e0804030815d187e13aa0c4c00506ca037402f83110c4a005c006849f0a3209541ee813f2336141c28281cb084a279c4fd89e313360b3420689ef0a4627cc2c681892b520afc33b8a00831300141b2805f062203743128017093e))) (q (ReplayFast.packedGroup 6 0xb9c1328055088a0014199806b02a5059e0cc8beb15e228fc4e986bf1491054e1ea81fb09d1053e0298509027e017c36d874081b3017c5bc874280a7013407a805500be1894006806f262a0fc41b196cb009a03d4006806f262a0fc402f83f706ea0d8c17482c314ce076402a8743029e0364029414f801a01bc00b8013029e02840738189001a01bc050822d070216fc50c8a0d142619dc43f414f845a26644e588f11392278445d89db09fe0d0c1d783810cee4b2a029c00d00de26cc4db88ef1172014c05040f781ee03d402a844500be00340098621009a18ec0b785030a1201bc98a8a6707ee19ac065872d028a380431a8e2881ef015431280f500be01240ec804d0c7605bc98a8a670a0614241f883f706c65b2c02f86210cd61cb40068013019605140ef81610bc63bda07ac0f701ea053c02a8153009a05bc19683c90845054e07a814f02a6001207bc0f50226053c002801701ee4d040a9c1fb034103de0a780f50666017c2e586db0ec503d602a814f02a603d4102838b01ee1424069800d00e61114002818504362de40b3812302de015c1c68aa906a20e1419f858f19ca42b484e907b0ab20c6c1288965126211349d3877e80af25c447e8057141905be3128017086d059e1028dd91baa2aa46ea8005030a02846f189611332275449e8563068a0aa45a984d682a7053c006807300aa017c3128013088219040a980fd040a304c36a8ddf0c56378a0a9c507000a017c312821b03f61d1409f86d50dbe02841878b10829f19042838055171d052e31286d508fe081202acbaf16060d1c02a41458c4219ac1c88db68287017c77d8ec71cb63ae437f8e8280ab0154006800500be005c009821b0b3604fc281850900de09e4065804d04ca0fc41fb820706ea5422090c005002e004c0dd83d50241039e4ce88eb00a622da02acbaf00aa013400686170a1205fc037405581ce013402a82a301a60034002805f0026188410d859b0d9204fc0b785070a0614240fd864104ca299c36b83f70cd6032c185872b06ea1c0c1b788b917ce27141c889b5138e25f437682ce81cf039c5d74123959623c2050cadd014237da090c1d70205039e30b84df0b09028656e8ae71ba90156050899d00aa039c0be88eb0242013402f821b04ca0fc41fb82e706ea22dc4cd805315a637da089c10b07820cb2073c0a1133a034c0028185001a0124073839311d624dc2ca811302e62662089c3b7028207b443b40e7801a167409f85090225015631a80548143015431a80f700aa048c0be81d9088218b470140558142048c02a80a101ce050c310959b01ee05f46fd81d90881050e2d584c900be172c07c917f23462a048cb40f98ada0ad2073c0fb000a005c0739340814301544ce80a102e626640be88eb01f2166c15a40f9a10237ec0a08053126e03d445b40a180aa017c050859d02860ad44cd86a122fd028602a805f001a086c1c9870911d6108c0b7893707ce02848bf9081234644ac759814104fa5362050c59700be0034310959b0ada02842e5879513561ad48c6405581f2015400681231336050c1c982de8217017c085414381a600140c2805f001a167409f816f0a0e140c28481fb037206944d68071116e0dd44d58911082e0d54117837f0771048e00680f700de044e1a3807081f305cc5d7850709be142409181d902fa044c22080f8824726744cc88b701f205f402988ea82170fbc1fa837481cf017c07d861280ab05cc1ad80e7000a017c00b80550b3a04fc2c085070a06142408589991396276c4e688bb182603ec3a689e1268224f40be85fb0a4601241b889d28217042c18f968080ab0d6c073810b000a003410d859b027e1d8c28385030a1210940378113063e03e489e91c923b2110402a827926663b0a089c00d00de06444cc410b80be42441b390ae81f3383418f8dd881cf001402f8017001a1884acd82b509be15b408585cb0b3a0ccc9a080fb01ea0e4c4ce88eb133222dc0298adc81bb25d44bc867512d5028e17589c6800b00140d680a2800b028c0028365039502ae00985070e95028e06e805f0622005c07389f30156028c3ae80f90e822804089814b139205b435f8a848227017c18880f90e82280407389f302261afc0268c491391044e07c805f0e82039c051875d062227ac06e811303fa048c093d633237d048e5008a650cea15844fd411381f2017c3a08311014627ac05590c704060f3c53240f98d72017c18880a313d6039c06e80d30c4a005c0068013016a280436a814b079606cc0ad823101f231cc0a78561117e06044b140f980be0c4406e80a3016a280407389f313d617c406980131336040453283bd259e227c416812313c6144c072c5a5027d02d602f80130e8a304c23840a381ce037402f8625014602d436a8c130e8a0f4c2118b78816b017c18880e713e6028c4e4874114021afc2f9874901ba034c58389e30b1a03943b1813f0f5602d427685090a0e140c4fb899b117e27ec4f3815304220b5c2eb936c81cb017c18889c90156039c0028625002e16a42d081690a5e03e486790bb0b9e111a05ac0e700be0c4431280170f5612d4217812713ed028e05183cb016a013419740b580be0c4407389f3001a004c00b80a30366056c118858f01ba03ec4cd83cb0e8a28041de85f301ea22fc16480ab01a61ae458389e309fe) (q (ReplayFast.packedGroup 6 0x1408a85c5027e16942cd83eb02a504561ea805307e20eac2d5805d000a061402f8017001a004c08a8f611f5a3e347cb83670f52132c1438a0103e61ed445092cf0d724abc1998fa107d6148c087411580a6017402f800d123218ec31c807328d611046da8da71b5213343d440f78c9a1a8c02e8005030a017c10d810f061e04744e288ef137a083c2c985df025a41247fe900d0e261c541b39041136a04540a7891303a21e84420816701ee0cfc18f850082cf014c4dd804d087e044c30689bf027a1ae42f88566829f086c187800500be06941cc81670331045610d830f138a26f42ef8005030a102c08a853d0e4a244a096c21b0d460c3c4de800d0a7604b40b79008825b086c351830f00ba2714087812d137a14ec0a7821b061e017c0069027200e109c31f895f283e09446e8414f84361a8c18789bd0a7601744e285df00a626ec00680130c420d9c17987e70fc64a2c955927910f2053c0b9848f0b5604fc29085a5086a110c213901882e7003480d816f81ca109a0a7c3670b6e539c057827325261bd41de867f09de2da2096c21b0d460c3c4de805300be00340098fdf1fe63f8453083670e26109c1798feb0c7e1f8ca6b895f24f23f9c11e8272823b213410d9666822b00343108427085214fc31c8668821f189400b8baf0a5d03de4d989dd0d4a274a077c21b061e014c3ae895f15b20312053c053085a2c547da40a192322f4203dc2ab200101c60298443014210b46ec405d96c2086c3588053000a017c3128017001a004c310872b0e520fb41fb83a707360e940e1813f0b4a166c2d0852f084e172c24594dd0cbe0eb436d87430572246427980ee80a700140298b0700ba043c03d8b0700ba0034038821b014e013402f86210a0e140c28480f70cd601bc0b0872d07ee09942208d8480f72c1c02e800d014e017c33083a50e56045409f850900de01ea08ac053002e166c36c86e2814f2c1c02e8053000a029c08a83bb021d0456583805d00a6001410d829b01ee043e09f859b088a053a07bc071001a004c2818a72814f03dc1dd80a681ef2c1c02e804d00a6001400b813f0b360fac06cc1690db63122053c071160e017402680530992001402f8017001a141c2818509266601bc0b081452d161be475c836d02e64c541f5816507e21b34a3c407180e2029a064cd931c3a12647184071960e017400680710b3604fc284806f0a0e15a2053cb0700ba0034038859b027e142403785030a0e004c0ef807b019501c6583805d009a014c0028017002618841f58169034e312403895ed16f101c6583805d00a6001425b844509d501762d48053000a017c00b800d0026188402e815d027e141c281850900e203240dd80a7077619ac1cd80f6814f004c029805d02ba001400b8071037a06ec2d4813f0a06142444c846702c20034009813f0a061424064850700a6189408e817f02ea1adc112838280e316a402e813f0a12140c283805302ba00143128017001a004c3108071038a03640eb83a3074e0e7c0a2811d0cd61adc7398801014d03662d4813f0a12140c026800d0026086c06c81df019618440c140d98b5204fc28185070c42086c33580d907520a5a06cc6210b52017409f85070a0619ac13a816f0c92005c002805302ba004c03881c50b561424276804d099202640c18049021e230446588d5118a164408a80d905460c9a087c05f0422043c609812d05ae1ab2096ca4514ba284c4aa8a270e9217ec413410f821e04544aa80db135901c62d4805d027e1424281850709da014c0ae800d09aa013409e800500be1894009862104360e640d88a9d06ea0f6c30983ab07e20f1c21184eb044a15e4a038641106e0124a8981df0d6e02643968649022a291452e8a1314ae25544d688d50b2217543a485ed04160f6202ec5a9027e014caab85a9009a001402f8625002e0034009821b0a0e140c284842500e204b402e93bd07be4ccc93f81df028a0fb473980a710021adc36b854b065e14cc0d3816c814f22e44be80a713710176096800d2aae142403885030a0e13b40298049027a00140c2805f002e188432483bb0cd605bc1d393eb0e560b8404c86d7075607e4544816d079a017408a8a4d14ba284c4aa89ad11aa16343a485f301b6181c3bf411585c61a2c43887811052045446088cb09522312096c00d2aae142403885030a0e004c310821b019204b41dd866b074a06ba096c053001a004c28185090192141c222800500be005c10d829b02c205d4396872907da0e6c0dd81c30dae07dc0ad8b7717ca12ec2f1812d07e6179c4d6417584360a6c0ba417f801a004c28185090192141c02680530992001402f801704361ac418495f307760e540b0814503761be40b98eb882eb0514106417383c207dc1ff8e5a82df140c283805f0c420eec3578e4682cf0f041ba414f896e13a2090c3f107ee0dd207bc87b07e20dd207ac05f072a0dd2029cb0700a50366252840d08a5014e20f805280d7017c3a240558c2e05fa029c0530a1201ac02a83c701b1015602a80530a12111409f84e900aa013407a821b00a60b9c13280f7001a059a035c04d01ea086c02982e704ca142407b8055001a04fc0a786db066601ac09081678726054e36d8333040a003410d85a10dbe109c187816682430b9c1039617056e0482035c14f00a6142402680f50436) (ReplayFast.packedGroup 6 0x66a03dc053000a4f3415d806b12320044050807b0576017c006821b017a01bc6d78e031c26391402682ab06ce0994038899a817b015c22e846f1c5618d470140a780ae00341f783f1175a4c52035c05f0e8a0f4c035407b80a600149e682bb12323c4c0298005279a0aec48c801100f60aec02b8005001a188407388b70a160424999866b097502860298005279a0aec008805700be0034310821b01421104039850b266619ac1ac80a503f21d1448c82ed04fa042416888b68143004402b86e100a600149e682bb014207e4035824281430aec029805f04361d1448c8daf1c0637cc7098e4506ce0aac4cd8acf01ea265a039c8e7116a01444ad406b8022001402f80170a920faa008c053002601ac02b80110a1e03fc30b850d027a086c15d80a500e60a54256829b06b2261c499897b069a2642039c0570022143c0358053002603fc15d80a50c2e1aec28680bd01410046035801100e6015c23780a6817b01ac002805f002e004c3a0874518960cac0e2816d0af6172a053c05300ae0ec428b40738026014c310848b00ae0014006821b0a22125428a842501fe1a3415d83df014a4ccc039401180d6015c30b8053000a017c00b80130c420044053850d091602f42bd85cb01c902f600980530c42015c286848b01b21454288861724b2004c02980ff0886017c15d8741014a2f4400980530c42122c22182bb05fa00342128133017226843ca81b706423e0a05cc0530886065405c81db017a0b3206cc05f29fe015c30b8005002e004c07240a780d6015c0028017002603bc06c84ab0972029c5e940d981b20aec035805300ae03bc28780a50c2e1aec2858005002e004c10d80f3038a029c14a870705360d644bd8983116a26440f280b9072e0b32079c21b00e220dc32040ef80d6015c30b8053000a005c00986210916029c072c1c50216060a053c0d905760044035805300be172c99b857b0e82246405380a517a1029e02b8513009a029a06cc06b00ae014c00282c1279a0cd402e811b07da570a05ec4cd0896281a05cc24f1f19004600b806b00ae185c00840a7839a1902035c05700a6001402f81f702b607e40ae875d00d602f434880d9094e0aec48c80a7017246fc7d5924305561c02053c2bb00a61d74093863f014e525a06cc05f0c4a5b2a05ec15d000a07e40ad805f0c4a5b2c00281f903ee0adc035821b106e014c0ae875d02b6015c02f84a7014e02f47b28f611ece3d6439889191476144423a40bd800a07dc0ad815d00d6086c41b81f9056e017c25380a7017a4002053c0a7017a036415589b11632266206cc21b1c861e4c8bb40bd80a61d7402b80130c42246409982b10a2214344d889a113521c0424584d10d7e48ba053c0530eba015c0098621014e246409985110a1a122c17e83211f220ab438040a7843636bc7d58f4f1ee60944190896080d7057400281f902b607dc312817900d61b5403a82b70206029c05cc0530eba5062053c0530eba015c006801320aa246428885150a1a30a49b3868d014e0ac431787012341029e10d829b0026014c310848b0eba3e44165870080eb015c094800d04c24d3a039c359059625ea02bc3b300ad0176038805307860b5419a405780ba014c002800d0c42086c02680f7014e015c31d807104ca18fc66d80730e1221ec09f86690b36168436f846b0db612dc087888f098e18340a2880100ea49aa039cbaf00ae18fc039805300ae18ec053837901ee00141e383c5078224641f58205027e1b7c8624073814e01c4006821b009a015c132806f025e014c31d862106f20174002805f00260dd411783990cd2033c03981b9091e193405c407380a61d740028625002e004c1f581bd022616cc10286d512325064863407180be048202bc0a701ee0174029801301ca04fc2cd85a100e201cc08286db00ad01ce0068073078603d40774071801a01cc002805f034a06e43c680ee80af005c09f859b014e013430681690b42043c00680e500e6014c2218b3d040a01c42208057024604c41c682dd03162aa2053c0f7017a029c09f8017000a004c0e2805300be00342d280730dbe1b6c31d84a7035604b2053c13f002e001400980bd038a070c07b805d0c4a166c29980d9009a086c9b4800d0b4a168421380530886166c02f862504361adc36d84a706662a0c07980c50a5610b4053844b058a474a079c33300a6110c03a8b632065036600b859b000a004c0e2804d01b102f60268baf017a04fc08c80bd001a04fc2d085a501ee017408e8c2301e6068c0d5806f0882045208ec0f7017a04fc00685a500a6017c08e80730dbe1b6c31d84a7025b2464829411d80ba03dc5d780bd000a069c09f801300a6188402f85a1021e172c245800d0b4a109c026811d0c764c5453382e70cd25b0a08ec5a10b4a086c07786df061d03be312821b0d6e0454077900304a23fba08ac6250d6e373205ecbaf000a0fac05e805f027e1d1408a40bd800a014c05e865907a200145d783eb027e04562d285a1021e054a05ec005175e0fac07b805f017a0f3409f82050b42043c3a0800d0b4a1684213805f0db2085c8668367213502f65d780530eba0aec1f883ed0026005c00281bb01ee013402e80530c4a188410d83d5022a02949c3812f017a0c2433686931232414c35b837707d61b5c199411581ee04545b08f74822b))))) (q (q (q (ReplayFast.packedGroup 6 0x46e29d86e4800b001439e4119800a30aa08ac0051931044e0028be0821f00149c6410d800a2ce204dc005013502ce00280b282170014a494105800a182a07cc00525ed03de00287ea81eb001459a40f3800a220a078c005279503be00292f081cf00149c840e5800a4cd206fc0052805037600292de81b300149aa40c9800a4c8205ec005271d02e600292a28037001400d40b5800a18a203cc8df101601e2058c24104921ef2056c029250a08fc9f840ab8c5e4452053c27f055631bc95993e6814b11540e040a3800a2ada050c5eb09b1027603490f680f718d4884405d8af2017202bc057088901e6045830080eb00fca684073893207aa038c535009d01b6002926080d714ec01482ff29aa29aa032c2ff00a1018613f941480bf00b412f8cdb0902524423e80f11fa1017634c813710c1015e07c844280a700d462140518042094418f87bc809b1a746064017800a101cb0c4013800a19ca008c08b003a19ea006c3e100dd00160288057000a142c006850f00de004430b83e0800b005c00980530c42122c0028051009a004402b846f26ce145c092811f014201e40a182bb12f61d544cf40178026014c310848b000a0144026801100ae003410d85110a2a1254346807b084a0f7c055899f019625ec3aa8142800b013402b821b0132005c00285150d1a01ec14d81be802f014402b807500a6004c287801702020b5407f40178576014402b846f001a143c037850d00ea026402680110c2e014c02f821b135a005c1d583ed052e25ec0af89970672017448c806519220294086405d809a22dc10882e300a2012402b84ed00a61df496580a5067601844cc401780a6015c286850f009a22dc4d680510092004402f82070e8a029448c877c800b017404c8051009a015c310821b002e267c5c38005023e0aea002c0990e66086c14d8053000a017c0098161277a28a403580ff034a069c4f38a250dde1c82035c733009a267c00880530436308c04e835880bb0264028804d0022015c029805f0026188410d849109160174050829b0a2e199c5c3845f074a040417e829707e201c41b182070e8a266c4cc80a51232174c18f8f6080bb124400b801300a61884245809900a2012402b8005030a017c335805d0a2e058423493bd0cb6264c4c388b5132201ac06980ff0c3a06940d387791302263c423852480d701344bd801300a61884248848b002202b4611806c80bb1884248866b002e004c029848b00a2013402b800d0a26047c212865b057625ea00bc09900a2004402b800500be005c009821b0c920a6c0a2872d277a0e6c1f681610376047c103405180ae014c002805f001a004c310806b0146029c32091670a26142c24580510576017460980ff03f60b543f283f7266619ac39681450e060324039865b1dee0e1c06e40518026014c31080570146029c320850b0916144c03580b1009a004430b805f12ba040436e82fd00a22464032874102ae3244052814b1b35029e051806b03b2037c02689ad0022014c002818500be004c05388b70202081c3a28937014a24645c289b0814701ac058804d00ae014c00986210a221454286807b0916268408080e705fa014431783e880f7015c28a8053000a004c15d856103f603fa032c01100a6004c2ab8918809b019402b80130546014c08080b501560132032c2a30022015c029805f03de019403580a300a202c405c82d101b2144c05e80a504a22cf48e0836700f50366035801100a6036406f80a5014e081a06fc2e7071d036602b86410a2a110205ec01100ae014c00986210a26142c052848b040e029c06c40b98162028c5e840b180ae014ca3140a380ca01ac02982a30022017c158833d0146246423f87410e8a0f34364820481470ac4032805300ae003400986210a2214342458425017101ae008817c80cb014c02b8005001a004c310821b19b6019428a850d092a1a34245936707be4ccc03582b1059501960298cdb00ae11bc008861700be188432080a30a1e019402681250e82055c64880a1029601e419e82b10179028e02b846f00a6336c15180110c2e017c006806f00d62464158824f0e821d140ab86d707da02c40958b6280d7014c15181ef0022017c5e880a5167a01ec0358367238101ee02989eb01be22fa035c2ab17a10146008805f1b5e380c72286ff1bbd004600980530c42015c03d850d0916001428a93cd00220034288806f084a086c15d805100d61104051868d0d221cfc16940a38562076a035c05100a6001402b807b0a2a4f3400986210a1a122c288844305760bf40358011001a01bc174931506920d3c085813301460bbc57c89ea80a301ec31d8053000a015c03d8515279a0aec00986210a1a122c008800d0a2201bc22184411b5e38ac7198051099e231a06cc051116101ee035807b009b014c31080570a1e144c221821b0c820b9c0268265023e049415d8919014201e405ec05f017a051439486d70a3502f68db86352475028602b850f0c42086c140407b80d6004402b84ed00a6001402f80130c4208b49e682bb123201ec0cd850b08ba11bc24582fd01422f44052805103f2231c45888b711b6229446a8187058e17dc1de834510d24b2c44b837f0e760dd41ae88be80a3014c02889a112ba1b7471584cf1c65014602980df11f625ac02882ab1c050286008807b0c7e) (q (ReplayFast.packedGroup 6 0x25c3c787c30b92029c04e9379012e17243c787c3014e027404880951efa396403e8503027e074c0d8409d8122025c2e4878f0f86029c323840702d218cc07c8ef2801f0a140078162812f02540ae80971e66392c0eb804703d5025e0ae8095012e3a3c31a81ea812f00fc0eb40958c6a024404a809d018200a43e185c90f1e029c04b85891cb23ca403e953f1f41025e3c787c30b92029c26480970052020c2ad8ee100d206fa060c7c30b921e3cb5480a78272095a04ec09502ba00a404e8e4b1e3609f403e953f1e7502762ad81d0812b18d404a878f1716024404a81350b921e3c3e1825701ea056a04ac15d0122027404a80a703ca03040ab85c30f6d025679c80951e69029e048815d013a029c04a80c18052156c74940a7812205740689108813b04f409b809d214d02562e1869f2a51024604886330c5e06f2048c635012a07643e184b30f1e0244270818b080e1f0c2e480a70f1e1384b4085392dad029e06c80c10219024604a81d90f8612ccb5180a70122406415981a12a8a22240d1941502ee09fc85040918f8612ccb5180910c8e101cab980130e6a00a4084825102f2020c88d862f090a079c13f92668213187c01485190a4e36fc29c868517d62ab2053c09503b2101c07887c309661244b5180c502123de470c80a7241104260628647080e00a439a810904a200a40c381830a764d92084cda700c238a2062cbb90565025631a80950396025406281ab0f1e172404b84c9021239347518083043207c40df801d09aa503a084c09516d6025406281ab02123f9440481ba82130aac03e87c309621e3c26480970b924c9c3eb954722ae07c40df40c5812a44d415d809503561e3c2e481dd099207b403e80970a32073418796070a9e3c0c01f82ab2236076c3a98bf31072078496880c50a3a2f4c075855300d204245a58dee83bb01f426480971e8644ec0139573037f0aac01f94f5063a076a0d5c1bf2cd2025604a81ab07f2191c06f9632812b18d40ee81ab0f1e1384b498025035607743c784e10b9202540f9920b04fa01f4a9f909f026a07dc5e941f383ba1f0c24881ab0f1e138413e81ed018a54e49a641ed8c8e101c39a41dd837e06ac323959b262d06ae31a81aa83af009413e807d0ab61d6c3eb8bbf1e7506ae0df81dd03ae07ac3e181ed004a00840f98c5103a606aa0f9c1dd03ae06fc0f581ed004a39b20f6c7c3096207cc0fa81ed0fee05dc3178e8483eb2ca4a0a8e5483e71f0c2588491012e172420381f303e231440e981ed1756187c0e3827d00fa52f20f6c1ed0f8507ce59481f303ea01f42ad8f252a7e3e320fac135005d07ce03e855b090a369a0f5c1e503d607be00e8c4283d707442ad81ce83cb3a4479a8025264e1f5c13e84c32215075e0ee81eb0f1e1f0c2e48097099212c40eb81ef18a207c40e9865103ca39f47288ec90f1213e20f8c7c30f1e08642818c8e83df3b0c59480250301075e3e1878f0992025c2038135005e075c0f6cc5104322eca0f5c1bf1e6207ac01281d083d7156c7464175810600fc0bb875b1cfe428c3eb817483cb01f413e81e51e4254fc7b941e580fa4c9c15581db0fae0784368826c83bb077434481df82d2068a0eec1bf03ba025cb4741dd83b21e3c2e484c92ae62f4c0f0802916ea076e041803f05561dca0ecc1bf2d1d075e7068f6b1d8600ec128810905561fe43bb951683a318bc74b41cf8c5e3cea0e6d6292c55072e1fc958083873d140138e4c837f18bc0ae8fec837b03d48bb41b983723faa0ddc71b1cc906e629a804f14c106de07c9262836703e48ea415d8c6a05720d8c589090a36aa0d7ce392e7638da0d6c75b0fae06b48d6862f1ee506b67bb96751f5506ae3178d94833718cc91041898c6639820bcc0290a322fbc5828179045105760c4819b02ba00a414785b4833309fc242415d8312066c159809102ba191c5dc83f902a206ac30f8199080e191c39a862f243e2cfc8e84199abf2101c323873503ce06645eb41ab856606862cd8b4a833706240cd8021004a06844048d84834300940148688833706241fc819b0342069601d803f093906860c483f9010e066c32384070e6a18bc0d08fa9167e3dca0d0c199167e3b243378e12833706241fc815d0c8e101c404819b007e1cd40d081a38c5e3e020d0c03f0342321c3df862f1cba09f45e6822a834300fc5eb419b82ba06241fc80870eb657e440688390c8e101c39a819b059a068459f88888343155476d419b880e191c39a87d707f220940cc8fa902ea397a0ccc4070c8e1cd407a862f24da1a1c8ff4195855631ba0c8c03b1b4d062e317920a831303d4b194183a47a09fc0c14151806612cca878d8102a210920c3d1dd04fe06020c1d4151f1d0606a0a8f6a82ff0c845e441798f822ab20bac27d177d05ce319924482df5b3c7c54169804a156a0b3c0292011058690c887d2429057e8ef92430d0e3e320aec62f02b9055e34f85c30c8e055a0aec0f7246a0fe47d080f524be1a1c8fa415b8c6648da0abcd7b0e6d00be017801a81bf1a6c06f4153904234aa0a7c69b080a03ba0a5c69b01dd0516015801a828700f433141338c563f62098c50909cd04be1918b1c825b207cba7412bad1e3f2a094c36711d9049e1428484824700ec49a412184fa121208fccdb0ede2d2a08ec2ff0a764ab203bc07728f5) (ReplayFast.packedGroup 6 0x3c03d809d00962dc4010803b0d3e02940688f0d01123c243318f10809702740258d99013a003c0148f0b014a2d2c2bb871880970274007807b0096369c6d480891b521a7c05280d1042636946d6861f0cc5012e04e800f0d3e3c2c0259464813b18d4007809d015600a40109545014a370a0b1c195249902ae31a800f00f6058c055816f014b034402280a50a8e150c1ab813f0d225104385416f801e18cc01f80810ea649e4068816f0c5e065490e416f810200fc34f866301a21a7c85c86d70aee09a43f940ab8156003a0b1d2750d3e18cc43085772079057e1098fba812b020401f809480972024025409d8c6a02740af800f003a310c10980d119b613240148fb70ca6407a0afc09d004a00a400e800f203239b49b386c7097204fa025c57708c6012c29740ab810200fc3a9927901a218bc06f409d80f6003c04e967919b6132405540c58c5e4262055c081007e0aac0ed94f5032e4b1204ec081007e1d4c93c92750426034466d84c9032a0312007c00f004202740558dab00523df4404937881570274007802100f6057c6d48221005200840558da482bf18d4007809d00f600a40af80d910123e1a0afcf7b2cee3de20aec635240d027631a800f013a055c0108fc90c5e202491a41578052178204ec635013902ae00e80aa81b34d9c0ab941e815751640ab88e2813b003c055869b004200a403d815d0c5e036404e86430146043c905415d80420094014801d030a03040ae927510121b5c29440ab801e00840128029003a01ecb8385b902c618bc0af80ab28b2202404e84bd1b29058e01481632cee00840148e230d0e22220b1c15f241e21f48e4415d82ba516440484bd1b21057676f8bed1c4903662dc802100520074155819504fe1f5c193928b09922f7424880d919b6516470f40d9a4164d9c71540c18c5e484a055c2ab04fe0c9c264942f2486336c721409da43a38f4404923a801f18d40074071a3d62cfc928400f813a01c403d800f1f1202ac7cf8dff04fe3dbc1b28485090636ac12680d881571014077869b0e1d027603d8071013a0304055415b8ec2515206cc02b19b650ec23e40c1807e53443eb819517c502ae0309246813b01ec0388643007e37fcb6c840501f20aac1d0870c80e30274038807b015603040b981a301b200ec9ef862f08ca36ba06ccb490c5e125c7d340c19f1609fc0b7818081573e1c7ca808704fe12146d48b4b01561d6c3eb95b91ed902ae327857d0155027603d80710c8602745b884050e6a05cc060803b27be11242328da51b461aa46d840c18c8603e404581ac813b190c7c384050e6a03e47b6815d1f323e6c7bd853b16b6106c3f34071801e01c403d80c1013a0362019c033188505168f481772165036603d80d8824f10140a240d9810200fc3ad87d701b10316b5e90b28183020401f875b018200cc0628109aace14d421484911691037e0ca923a818b1f5c0ca92288183020401f875f104249d4545923b2512482a04ac3652da101c603d8081007e1d5c954875b0fce01c404a815b02a10256321840501f21cd404a809d8102042204ac081007e1d5c9548007100a1d6c3f3809525422cfc92b4095a39620948f64071a4ea16e4040803f0ebe2084155974f074256aa007c07b013a01c406080c5001e3e247cf8095101236aa04ac1271cb1003e06280c100e201ecb6c880917c60254b80849b001e3f22062c0c100e2037c785807b10121164062803b27be36a2062c09d0eae4aa4062815b1cad03163ab92a902c603140bcc62f1f2d058e0ad8f94821b202401d861f10e650bc6d940df818201c403d809d01be00fc3ab92a90eb61efc317810d02b63bb2086c80902b649340b18e3281bf030403d803f0c5e3b9491580c524750306060807102a65cd2060c07100f6027406f80c102a60622060c03f0eae1d7c9548821021a056c060410d9dbe2a2c77240df80e201ec08680df02ba05ce22c93de82bb054c05540df821a01c432180df16b9055e29a858a821b01c403d809d007e1d5c954810d02ae056ea0b8aaa82af4c9c3f3815082a71a6c05141518c86100c39a80f90c5e47ac9298b5b24a1043604e9275007e1d7c4108a8b264e1f9c321840301f2559c29a941f009e05cc8ef8b5b05fe048c717407180f601c480e809d03be3b4c7688e53021300fc09d40c589362d22060c62f1dd902ae3198f9a814f101439a407180e2029c01f8f0f007e01ec04e8e49007e02ac24c85b92b463c54abc8535009e3c44b508478815700fc78640a7814e025405380ab00f602743af88211e1e2edc82140ab80f640d2053c07b013a029c06080ab25a5030604e8f0d0eae4aa43ad87d7018a030406cc195206d031681d851e818350cc02740ab8ebe054a053c5b9012301ecb8b4071812201ec04e875f10421d5c9549029205639b4a909289093240c4816807107c9027604480812d31024601f8f0a80f718d4048809700f6456204bc69f0c8e043a048c09100f65b1204ac62f1de101ee03d85c90f1e1f0c053809509c2024431a96d880f703dc04a815d0122191cacd807a812b03dc0488b810122057404a80ab0f8612cc80e809102ba025405596a3012e00a4060863501390306014809102ee03147de409d80c248ca04bcf6f012e02743e184b323990276323815121fd025e01480ab2d4601848f940958122))) (q (ReplayFast.packedGroup 6 0x9400e81270806310c31a8e2701e63b82093c0250052007476a810502b901d631a80748223490438e923a80eb01d408880a52cf1044631a807b025601c403a9701027618bc088803b1c7104468fa811d01121d6c3eb91ad0222049c91a413b901240aa03ac63500e904468fa965b24b501d6030811100ea031e10a805680eb0444063812b00ea0224038813b1c3600ec8e683a1055a485209dc0710256101409d803b028a190c07c9734828b02243ad875f0fae515492d967523e504ee708813b023a18cc093413b9c6e056c0d74111818e04ac03a80892d0218bc715803b0269031e0388061018e044423280570bc104460b780c780c204ac03a8071018e044466d8465022a132402b8365023a18cc09383e3174e125cb5c4127880a190c03681b6822304ac044807100c25b64204869f01e6047431980d1165256e43b0865d247e1b5c91e40c780ea01ec03080c719b6045426484df022203440e085352ade06243c38ec68223336c2648061022a01c406fd1f51d8a0ab424c827d284d031e0308075018e102434f80f323be3b0c156849904fa037c37394da818f01c4b6c407580f601c493a862f24921a7c60696da80e304ac030807100ea031c31a801d1886008401280d90172363a063c635025601d42dc807100420094014801d00065a3403080a306ca59dc768808d022e031c0e3819d02221e64122932e8147007437e81051c3101d60388025005201ec03a806080e35a34095812700e20224051811d0c6a036409a803b02e638b2051c12b00e20224093968d0d2e5b3c31a80d9026a00ec0b980a31c5104d61b2875b07421f9cba641278c6a01c4b4680650255047659f82ff01610196b6783650b72049c08e818b2cee4d74a7c8064823b047431786332482499c0a7926c824f1a5cb67862f0c66049c202967726ba03bc71e803b2bf1049e36b924280cb022490680651c4101c631a968d00f604acb6781270c5e49d4202924d1c6601b401d8070824f01ec095968d2d9e0df4030862f24ea119408a8eed080a18bc92690b500da0894928817f24a5048e08a900a81bf09f4695928d177d01e631a9019017239b203ad01b017239ba032c03b02750186030800f0256019409c8f0f00c2019400595731e12310c5b9406180f2003c095806500c200840148099001601d40788c430c6a18cc6e1862f01bd03c601485b480eb002c8048c430f2d018603d800f0256019409c800b00c203c43198075188618d40914075ae2e01d42f0410d8272484431a80aa81e300fc09c964b29a21f5c0ca863323e607248fb4061810601ec007812b00ca0184ab9803f026a1d6c3eb8633032a04340bb90a103924292030c0832ae600fc00c800b0eb61f5c0ca80f1188618cc54b81c900c103c68e786330c8606ca03cc07900ca002c62180f1004a18d473640f180f6003c095806500f203c4086c635028903c60058c430c6a05a47614079807e01ec007812b00ca04e403c80f1021a00a40128ed4821b04e403c855b1dd201d476a40f1825604e4b25961f239a059c042875f10422edc8fa4079826a55cc03c964d2ae605d203cc1691d810196007812b00ca01e407880dd011e00840148da5024e068a078c079032e019203cc63500ca0084012801d00f2003c095810d0c6618bc06f8c431c55037e2018809030e2fb4078903301be1b5c85487d52afe4902086c06500420094014800f025618bc70f80959db2025490540658c6a06840a880790c662dc4032808b021a20243ad87bf28ae054ca09827f27ce1272032c80900f63e6c6d488730dae3c9c0328f9882a318d40d08079001e01ec0a2812a82470aac041803f0ab61d6ca0a94f50c5e1f1413f81990946048c0a841458556020c01f81770ab61d6c3e287d70c6606540a2826f257e0664091862f02a2202422c81ad02a621cc85f41ad9c7e3f346cb41518806054434d80a3247505468568ee701e238ba0a2c03f0eb61f9c201814b02a2493c4398144829748bc0a59228834306845ba41ab8aaa08f43fc41a9848e090411384f0834718d47bc41a18c6a01ecb8b81a1282a09fc31981a28247020c09141a3a04a40640a7901e834301e403ac2ab010600fc03a941529ea1f140568199843e0bbc1254079801e04ac03c819901ba194401288090c6a3b0a0ccc021004a00a47058ec1011e049c3d84197804a1fda0c3cd9510123b920b7c62f0c6a482a03cc63500f10186030951e80f305bc02580791ee63dac7b8808b055a09fc27a87d70fa21ee49f38da310125aac7b44079809605bc007812b00f25a040c380a52d51061e042951f032a09fc3e887610f724f9c0c38e111c161a7c32e4187832a1f5c202808519b6026c26496ab10d63b0203cc00f0dd25c640c380850dae01e4404862f23f6066470940798c5e34e469e91fb23a247fc29d8078821f043c3864189a9ca205c20e416f8c6a05ba017c403005d043e321869b021e03448ed416f8c865c6434d810f2d01058e32186970e461ffa04ac08f024d012e03d9684801f18d40b1804b001e0254014816e812b2dd404a8089007e1d7c31791df05f203448e8945523f5058e03d804b001e18d409b864f02f2058c014902905f2406a0b1c0810eb61f5c31780d102c5060e0d48cda830359dc70f416facf20be42da40abaae6489c03491e6813b18cc6d9404b8c6a) (q (ReplayFast.packedGroup 6 0xc8c2689176822352148944107805217a4014801d0006041c073812b03c60da42de80eb0eb20c8c2689220820f00a4012868e81e3009473440eb83c60da42de95f481c7132422494f68127035404940d78c661bfc93840ab807e08ca049c09301565c8a06ac473018d032e99b8147298d02ee09d940e815718cc04940a3a44203c49344095ab061062049c093012a029405d917c812b02540498473014641f204ac13d012602547aa80ab21c204e48c38d7b0b562e2204ad5990127024c02f80950426029430f80bb059a464408790e301ae035205dc09300be084c30f80d10d3e022c3af875301e2208496890871ebe46dc0a282b109f21344b778bb721d203ac13a84911d72041c047803101950256049809500be02ea04ac0950426423c78f83672576422205dc0bb0c3d036699b84c927890256049805f0c32022c3ad80d9012a113c071970b1e5d038e04587570f361d7c410847301c6439cb7096ff2575038e3008c1d21d5037601880e680bf056402f40d9812604e402f804d012b04f430f8095064604f430f8b1d200d02568e380d9237d017e202802d00be006a049c21301ba41f404a80d1014a1a7c04580e3012a029410980d101ba050c095869f028a024c7ab81112321024e0458b4d0126198a0a2d1b72dc23d7a0a1d4cf0a6a024c8be95eb2309037604a80d1014a084c04580dd20fe421c24b8b4d090e50bc84640dd8116025406880a50d3e0374071d13122523d045a6814281bb025406880a50d3e051409580dd0dae50bc07140dd86ca022c06880a504261a7c06e80e30aee2d2c30f8753167e49e48de883f1ec5051604a80d101ae50bc8dc8f65022246fa071c089232646e40718f6481bb0c8c0a293f105e200f45fe87e901ba3d5a0a2c62b162504ee15e8044825f102c633412d87ee1592094c0010865029617c80a4824f30c47844123805258a2090c4c10df904762848c7480230874008411181065a42087c087074104367a98f511e9e0da42de85d8818f15dc06341099ed23e047c184fd1e4503c65a6866281c7597c06ecb4d0cb9031e063952c81ab18ac8c940c7abee139a04ac0bb0129028e2bc95f709ce4cda022c0450121025604a80c702560d940518f4122721a5483840a386ca022c051861f1696336c2bb84c901aa423c78f908d0b7a549c09680e30d7a57d206ac03d1ece3d9498293c481470d9404587530f32028c8478f1f0b7a03540cf40a3967e028cb7080f10dae3d8a051d1c101463d82063c095018e022c2158f41227241c46828d0106ce00f4a7a875b08262c7415782a70fae1f9c18c832304e20bcc1c4863727a1031e04a80c7027203745a588610c3e1a7407840dd8aee0374078803d16cd03c606e80d901bf18ac8e340dd8c56423206cc3670116104c58e83231ec9031e04a81390116031c5a588610c3e1a648e08e03025246f2063c577211247047b091bf007a04ba04ac095017715e4afb933708e6139a04ac095025602ae7aa907d2316028e1b58694812b04e4808804d2029024e7aa803d20f90246385948909ce141c3b2835680cb102403640619c720454778404b815640ac034901c802318d400880a30022012c09581390122018481580690bc1018600895730b69012e048804b0022002c0308065012604dc06382f90d8e03640128021012a02ec73640d98112047406c803b008637648558547283d03663ad83a10fae0ab4b2d8110818f03c409b8089023a031c06880d9008659245a680dd0dae430206ecb4d0c66430a06cc0d10eb646b41d087d7055a596c93486d724cd031e06380432db9031e3ad83a10fae0ab4b2d924124f648ea049c01100960244032809305f25b62049c06502ae5b6408e8069242e1b5c0b0406580ca0be4049802101b2370a049c2f90016042401d96cf023a0364716927b1c510196ab98065004218bc0c0816e812318d40088091012502ee236955e81274024008809301765a045a680d1201d02ee8ed810f2ae102ae17c902a812718d404940a385f259e2049c01100ea024617c900a80eb55cc804404b802201ec0518075002201ec025810d0255012e31a818500f602ac31980750096004400c809301765c94b6f8b4b01220d94043860502bd02ee9169641029502c6014901a815701ec36b96da81470be402d409381564842048c0211b8901d631a801100f601d417c927480eb01ec0089573018101c631a9678802318d40088061018e59e2017c6331f890046008863500e2018403d8075005e016431780dd1ce900be049802f0122025600e8c431b850246079862f1c5600cc0c3407580ea016431780dd1dd901d6049802f1b89016e31a96388023018400880750052008402d40758c6a01c400880250052025202dc6350145016603e812080235acc2da863500ea0244045806100e2024c06980f32cf2101400d8c2f00760944242875f0ea20044a3d82770c5e59ac3b485b10b5a124c29b840d00b601641078cc126d90256317809480f3010c03e807880eb18d403a40ad99b6132406f4075812203cc091806100ea02ec058407580ea022c05680bb8c5e18cc73a81150f1602ea091c061024639a2079c07f035201e63ad87bf035501d680c81151cd501c603a8025005200740308071188601e2038c06100e201d40938021004a00a431a8409014603cc73541278042) (ReplayFast.packedGroup 6 0x58249004091a00a1bfc82e4045800202c404b8009008a02cc5a696f7007a024401380c7201e131473440c78646031c26287850446399a063c6871ffd02ce05896f7007a025c0598091818e18cc8c380912315031e04081108167078c0008097027a02c4022833305760c4401180270166031c00986331d5d031e70b80dd0dd60c941b58bf4816704f419980b106220c8c1b28201176902c600085c5027202c443383310a5902c600085510ada04fc26d850b0885011609e83330402011204bc0f70001011615d82cd0d72036406586fa8003000406396da801300240268044812731343254045808a0022026c2bd281d009626d946280130024012844f009a5c648c3409181020ac4075404d804a0024317844f2b2d0026004804d004a113c0ea4009809a0094227800b0012007404891770126084c83c40938002458c14f92b122f10246026809104263f02048c025003a05dc02680250122113c8df4091804a0074958802500160024048829f009a4702048c04d000240e2026c04d004a18ac2278f16809b18bc012804d089e18ac109908c809b0094227800b00120074000803d2db60a7c3158093238d009628c80910162009404b91d1230e02cca5c804d2e3102ce20280d7169a47ec31986450166480206bd2031ee6035c87d85c51af65c6206bc633240235ec2d582ab0e5d025e01295b3004a5a2401280b1012218bc04b917d01ae41f409b804d2b2d035e20280d7169a4614322862b0166462206bc02901ae43842e28d7b2b2d035e01e80810eae18ac3cd91891af616ac32b40978c5e462a012c0b1012200947f68b6d2e2218bc2fe840501ae04e409b8b4d21a241c489880df012d035e02694a2804b02c4048802502123c4c09b81390a32035c810802920025b3428c943d2d5d035e8e092232246432401480d6821304247b0804d28c90426084811900525d1c8004119a322046488085c51af6066a08cd191009a1a1c9104109a382042489185c51af618cc9384109809a1a1c93840d7807e02043ab929b168e49bc36b80d6804b02c401281090b9a2d3431784051ebe191431580b31ec90426012809105f61704317813702123eca06fc64501671a7405a4025804a013402ec62f16cd009605880df004a02cc08c804d021218bc989862b2dee0824846805d238504260149318804b037c05880252e8e3fda012c0250232013498940df8162024408480290166013406f841121dd037e158810f007e037a084c62f232903ae1b594f4812f02041b480eb012e3fc2075c10901d619943988cdf0b560cda088c365012d02c60488001022204e409b812b2d0e5b4c0909697010202c48d283690c0a3fea090c1791eb50446000804d2db5025e01e92a681270d9c95d4091812e0004b4b80111ff500060008091022202940498c310b6a000a088c57708c61822086cdbf003e39a2048c001014a0242078ce75003e372a073c1bb0e3600846c240bbac0a3f7a048c093012202ec073805f2bc1039e80480bb8122024c05d805f021102ee049801d01ce02ec1098fc51e023ecc3438fae8177024c00e80e7174a02ec82a862f200902ee099868701764002075d02500523fc206cd1d521e247448be8325237503560e78f2e81970b140f18b9881771344301409da25200947584091812630c4a17902480030354000400398623fda000c0910af22d2c048847301960004049801d0122052c0a8815725e630c47c280bb1e650006048800308e6032c02f80030126024404e814525e6036400090f10dee475ca5895268003000421d40d981260244001809d028a4bcc0a38023000218cc6f4409d8006024c00e809101ba03ac04e92f301b2008c05d90e281b3379405dd70b2516036204ecc3101e237e2001c0bb01390006155800300020d9497283150e8e0784a5889f8821320540918e6a817702442bc8b4a813b024423980cb012600740488121019204ac04e8109017600a40118dec8213042434391530042388a084c02900461a1c6fa40bba2760084705409da8020442048c0bb00be024404e8093003a366c0118c431e4502ee048809d012602ec78e8029021a3c8a04ec13b0212017c0488093013a04c20abcf690046368a04ec719004602720a8c7171ca6007c6d241319b42008c7ab410981760424086c45b01260074239844308ae04c4006410981260074048815101ce04ac084810d1e850426048809300523e142de810882a3070c01485da8177024405d80928297052c6cf80291b49052e01080231e8902ee6cc80211e050246048805f0176024c00e814b188618cc85280231bc5052e7d980bb8122017c05d41478c6647540118e14817702ec049801d1886024c083cc31201103766fb802322f902ee048805f01ba024c05d81470c66041a0a3c023261d051631981451c46009c6cb4145803e008c76e40dd827603720a1cdcf003e39e209dc1ef0125037604880dd00be03ae0498c3123290376048805f0122024c06e80eb020f30c471140eb8126008c81240dd8126000c19180eb01ba024c6188df881bb024c011810701ba3f3a083c093004603c600f8eb081230244b988fc481230244afe8091202e11cc049809101e20074073812b03c616f42e8820106220dec5e140918126041c2398090820f041c7f9801d00060734073812b03c60da42de80eb0eb2)))) (q (q (ReplayFast.packedGroup 6 0xa4c1a7830d073e00bc067810709225a04082809b007651ec8e840e58c5e00c43cb81050fde4742071c6350c5e02da06fc0070062310c03840b380d20412039d70b26ae4a2c5ee8c20805f0234ae04007ae2e001c045807100020024319862f005e008c02980b31b9e409482c8073208d02ce0a180011de63b646cb8eff007630f2017c0090002022c06f8053184e02cc0488e7b20b600bc81340df80120004045810d00a6038c80b90132012037c80640a18d3653b2003c62f2072033404580710012014c61380e5000e407c82088191809001e14180090c6a18bca0a80070076372a003c2830936022c003875308a2218c93c881b0caa0284aa340e5984e39c46c28e6b1ce600ecb0794a4816718d407280910166486a072c0911de9038e7628ecf1d962ae476040b1806202c206fc5b701d1011e023803b01d9037606696b281b318d4029967881af040c145805c81ab040c144805c819b18d4051c62f0145032e44391a90dae0a72061c0c325f5031e27086c302020f3c3f240c58d2e190c0c740c38292152a060c00100b502de00091de816b133c268920a8167009c04580b30123022c1b3809106ce022c58e824529e902ce24c802724720074a3d803b1c7501ce29d803b00e5004e009801c81630a2411a403f807e02c2050c0a1252502c60238190810301fc040409d80021532012c02501390026239800880d3000403440adad0644ca053c647014d02a694b96ee80f30d9c03c40a5855613ea051c001205d010604284cf00821d7c21e8a5481373844ab98e0a812f099c4c54093ad0645e203ec1170056554a02bc07d00ad022605b940e806f00dc95d4087861e153c05d8bf280f32c8c3ea401f80fa01e400f92bc80f301f4b1240758ebe20e44108459281e1c2c2a984c90a3a11dc29a8491084101868288fd6805f14ec602402980520892007c0012d66003a00ec01d2d0e0026404805f001100a6071944e801300740048075003a00a400096a8801300740148009025600bc0308b4b19b6154c2648fe100fe0044ac6901680c3101404d8e68805f101404d8001239a02b48a040299fea007602f8809003a00bcb89801d00123f4c0178001080a01840348029013618ccb928b4b0afa39bc03c8fba80c3007480d402f9ff60076404805f0039008e202882e803b00bc0458023003a021c0308027093203cc5a5855301863fca030c0870012008c017806101162d2c66d85530992563473d408780120074011802f00c2021c01384991696336c2a984c929ca114440e882125521d8428e80110002091caa381b8810f004489a4061800201a4202809b025500be00e80012d65008e011802f01162d2c66d8553099256348134023803a004402f85a2803b00042028ff700d2022c030809b1fae003c00e808b080a1a6c05a864300465c6c20a401d803a022c08f8ebe803b00748034061801204aa02bc27d04e100762db8499003a5234061400f80023ff2004c80900125a1c0048061001e015c319808700be00240c280010f9e1b02043c05f22c9015e030800900ad01860308089005206140438365026a0246124824725c9022600480c100c300247fd405780be452a007c00f001246340a69083169615f4b6d400f80120004b71924880132024b3b8009000218f48fa4009acee017c004802f000201a408a87110112015c24c947b001e18bc120868322d5003e000800f225d015e08a8049000201843178eb6801f1264044827d27ae1f5cadc400980be000400780570012189cb3b80012282460c7b78029007e02240c1400980ae003cb3b80011fd202240148091012616f41b48097289e08942be84c9089250aca8e8009103a1e6c94d8885033a4a7440186f2812f0da401480890002025c7ae86051e51025e2de80290112000434a9085007e060a049c00120910246000809101261c3c7ae409386d216f401480890002336c264951d258a207401f929b110a4bf48d94091800246d4319926480af59dc017c0012039003eb3b80570d36022400084051696336c07785530afa1324017800f22823d2c8b49077225e125c0f1803d063e02a423b400f800200bc0c2800f005246bc84287ed2cbe515202bd67700ae00048b64057801e0004b86402fa31e00448a640258052009c74e400184260002011d447207d00060638000803b009c0044001803a0004059401d8c665cdc000cfd7005e02447eb80250002024c01180e5003a5b6c18f80430c5e2c74938402380ae18bc890922106fa00a4011917700be390a049c0252db60294068869f0086022c31780012442028c934801d004e044c77e40918c663f5a02bc00108b2015a043c08b010e3f4a040c02704d5017612c86c4804b306c012813e809b069c06640458c8a566a004c499251e34aa000c213008a02c406a80451e260114ad9804500020134049844f0012017c02e82e50c5e3d5c04396f480bb18bc78f404d808a075402e8045800201340228081042602c4b7c906a8103011404b81850622032c06b82130102031483e40818d3a084c0c2857701221ae404082bb0012146421583651f6600fc15592e5021e2fec5cd8317004607a42b58845269205c4579805f02f9035e1098045036a29fc34394208197011410985dd20fd011602280c78aee32343ae4091ab5207fc1e586d4808b025c02280910167) (q (ReplayFast.packedGroup 6 0x640154025805600647fd800d005600ec01e90032a663fec03f8025023618b406891b0807b00f436b800d02d600aa01ec04f0a6a1264a828081100e16ac93c95e906b6015a01dd52b005500be0068ff6805701840a78ff88053030c027400d82a60182003c40b18f200a47d98fd70002102c00680071ccd003624b840b18f22d340068dbd0072125c2058c792df5003608a800d007a01da011cb4d08163f5c01180270006004c7334029892e00a40304023800a000424b80231e0a00ac8004023880a00147fe95730816042c0118e66805701742688fb3169e0252011c005000f1b5c7fb802700fe3ff480191750236001c7fc4021804236f200dc62d236100663168eba802b09fc3e6400d8056006c020800d06a65652006c041000a10242028407003200542c3838d001a3c142758405080e0234519400d880a00642048041000a00541c6858718fa045c011808f13ae00341e7894f028223fc021840700aa138a006c00d250d00560118019002a00bc08b803b01fa07ec048403b805e045c011808f0082188c1e8804301661b52017c2bb008200140178f05080a101c2758405080e02344d1402f8082001478282b12001008e02080050812100c011828901aa02a40178be50a9e45d44d3809713e10066020801904be02c200cc03b00820014202840700923c1400c81f9079e0f2c1e9806300e602344d18a3d13a228cc35f82b1237d018e20484050b3615fa00cc03b08120064202809300de01a40208005081200ec0248f050032100c20284070056018c0b685f902ca166c11a8067017e152c052808d141228742068a2e80c7101c78283ed027a101403183c1011a02644d18949147a27b40558631154901be034812500760124202840709c901a60208005007601247828019080a101c037816d079213ac202840700d101be01d802b013605ec2cc806e81371024202857e80d302344d188c901b62522024c019022e07f4047816d013616740b2402f808200ac14480d5005e08e201dc049008600340248043022e010400c802b00d200ec047816d0167055412f876a807700ec0204049880a101c275804105760014782808d13461ae409e821d0092097c058896d06560b1c12989d106521f1a054c04100560a24ac880d481331014203918122fe133c8c382b11345024e1e6809302da05ec2bf409387a60f340b24073880a0054203802b09ca142428192f480d3101400a8407079e047407d830314ea1392020c405080e010427580692ada140c2714069880a101c02084eb001a100c034801500e62acc2714073880a101c02084eb0806102400680690c9203ec55e811701a6024c00c801501320a341e181c50b96138c03e81630a0e153c46694e9148d0036202840709d6045c00a802b09c6185c28185052ada4fbc00640418126100c63c8405080e010c78282bb00820292021c0150056045c94380ff079e0ae409693cd00e501060468043134602a402080ab85624672054c74f234d0236054808d232d02a626984cf234d029615d8405080e13ac7828403231a0b3405a89a28137102400c84050afe05b2049c40500e102462048623080a005408b8c7701fa023c5d18262805f0e7c017408f802a0f241e580fc811b13448ce40438812101420384eb164a268a01ec03d00863c12016c03500590216048968c80fb14d4027917480f7001403d40798d3e14c41bb9448808f0044023405980fe3aaa018c63300621b5c5aa4031901200c46e8805900f221cc7e390170ff6014202cc459006220246e88fcd00b239ea03cc09d06ae1a4c1fd8b7e809b023cb9984e10ae6110c09f82950a26311c24480c7009901a603c8117011a00ac034807d010a07dc5f8876b188e12fa03cc117005601e494384e30c2e1414006407980e601e2042c2db00f101f616c8079822e023415c83ed079e0a6407f955d17e101ce1fd82db00f901a609682b907da559202ec085007a02a202dd0010c5a3fe2023c0052ccd00c60028092804700c40118289060e035201fd573204100d60c983c72bd100b6016802300690016319862f20aa1b5c002403b8512017415c403585160c1c06b402384b65252003c07f180900160038005098a01c4319862f008a404482a805f1e26008c078974720ad001601a80cd008e18bc319800700e201a4821905320aa412c02f85390a7603d46188dcb1f82415c01d944f2e8e0d0427080051c9100d6066862f0c6601c48109055006a00fa023c00700b6011c3cb87ef0009016e3178635016e011c097862f2e323b248fd80cb068200ec70940478c6a18bc05b862f23a200d431a862f2e3247448ef803f8db6116436540078c5e40e406c805b0c5e001c04580cd00f200fc004968d034a408461880310eb61f14b858fd901923f0418f8b3105ee02ac789403f806200fc12f91a92b260d4c186403f8f2e18d43178031007e011cae382a10526190c17b861b04ba30dc1868c39073e12449858073221501e6066862f00e2002404d9057012230840938c310b6e029403c902281370024083808b0c5e47448fa91ff1572480a02dc62f000e00c406f809b0182016c08280cf0166484a067d1cb2ae6479a04dc0df0c5e001c018809b00e202cc81040478c6a022c0239031205a40ac80c84970a7630c49fe409b8116023431a862f0062038c07295c70542) (ReplayFast.packedGroup 4 0x3c1432380210002016c2028015200218ac1589005017a021a010c05b0c8e1014800862b0142401200ad3631ff200547fd808b00a6003c00e80ad00c2008403a88731f6600e46de4015804a014c05d80ad101211645c6828f00425c0c30f8f0501064a040448014804b400431586d7200900060668000802701ac8294007800e3ffa005c00b0025008eba3968c8037002c05c401980463ffa005c00b0032310c00d805a8033006c00c80248037006c317803f004b00a431a802901460092014d67f00510006000805a805300940008ff8804b4034aa8804a80370be40384019aae63fda006c047001a190c20380f92c6a011c015400d805600347fd8019005e00a400d804f0a6a0094094803b005a31e401a403b8056006c0278535004a04a40068003006b022c3674025803601947fe401b801a00ac014803500360094a674035a006022c08d8c792c7630c2014c02b001a190c2d585c700fa00a4801801b01c212440948035011620d201acc7905261aaa014c00d0b8e5cf40274019803200ba012c54f1e0e04e403c4019807a003400c803b004a17fc015809f1ffa046c8018029006a0a44145830505c2031411b403d801a006401d85ff1ff616ac2e3807d010200342e3807d0b5600ac8c788350a3e20cc40d843908f500ee0138ff68033))) (q (ReplayFast.packedGroup 3 0x14474240038c5e0014023800322a200cc02c8770800700148bc4001802a3fdc0008003200e016c00a8ffd06ce003c00680071ffe3fec800862b200a002c6de80371e0a1384a278fb30072053400f8fcb009a399a005c00100161b5c02f829b031a45d42a780bb0b3d003e61880270016399a006c0011ffa000c803836700b600347fd804520023c14315883f200a005c3eb8c87200500360008ffd0006401c02d80af0116401455c96d48007016c202801500423fec00e8003001e0064003806d001a400cba58fca803300547fb40078032001a007c00f00b50086000801500b63fdc01080a722b9008602d83f90576) (q (ReplayFast.packedGroup 2 0x40e400296670a72001c319862f1f821f3c82a40078c6618bc6e590550dae0944009400380020374000862f0006408400397170001001e000800500f600c44048459051e5c0c073802316ea0002001c001000618bc810806108e61b5c04e890b00c21b5c008803110e618bc002936300361dc403f81871926) (ReplayFast.packedGroup 1 0x172b000201c400080052cce0004001800700220024618862f010a415a003c62f01ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38940 : (runProg 6 (evenMask 217) (s38940,get4 s38940 0) p38940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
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
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h111 h114 h116 h119 h124
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s38940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R (R (R (R Z7223 u10 10) u74 74) u83 83) u119 119),(R u1 Z3 1)⟩,⟨(R Z772 u111 111),Z4550,(R (R Z7728 u89 89) u119 119),(R Z772 u111 111)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5583,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2458 48),(R Z6813 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u1 Z205 1),Z3868,(R Z7323 u83 83),(R u1 Z205 1)⟩,⟨(R u21 Z1103 21),Z4763,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1901,Z6115,Z1901,Z1901⟩,⟨Z2807,Z6923,Z2807,Z2807⟩⟩,⟨⟨(R Z349 u67 67),Z4102,(R Z7449 u119 119),(R Z349 u67 67)⟩,⟨Z1325,Z5005,Z1325,Z1325⟩,⟨(R u48 Z2050 48),(R Z6349 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3147,(R (R Z7037 u10 10) u74 74),Z3147,Z3147⟩⟩,⟨⟨Z616,Z4326,(R (R Z7580 u83 83) u89 89),Z616⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2237 u111 111),Z6710,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3397,(R Z7133 u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R (R Z7253 u10 10) u74 74) u119 119),(R u1 Z38 1)⟩,⟨Z897,Z4598,(R Z7764 u119 119),Z897⟩,⟨(R Z1759 u114 114),Z5875,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2517 113),Z6845,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z258,Z3885,Z7357,Z258⟩,⟨Z1147,Z4802,Z1147,Z1147⟩,⟨Z1942,Z6166,Z1942,Z1942⟩,⟨(R Z2942 u89 89),Z6949,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z389,Z4162,(R Z7484 u119 119),Z389⟩,⟨Z1375,Z5064,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6418 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3184,(R Z7057 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z645,Z4390,(R Z7603 u83 83),Z645⟩,⟨(R u96 Z1558 96),Z5227,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6735 u83 83),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3451,(R Z7154 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z7273 u10 10) u74 74),(R u1 Z101 1)⟩,⟨(R u51 Z946 51),Z4652,(R Z7791 u119 119),(R u51 Z946 51)⟩,⟨(R Z1812 u115 115),Z5994,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6878 u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z291,Z4010,Z7389,Z291⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4906,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z1972 u110 110),(R (R (R Z6219 u10 10) u74 74) u119 119),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u51 Z3019 51),(R Z6982 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z518,Z4212,(R Z7515 u89 89),Z518⟩,⟨(R u32 Z1424 32),Z5106,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2162 u10 10),(R Z6526 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z7082 u83 83),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z668,Z4450,(R (R Z7629 u83 83) u119 119),Z668⟩,⟨(R u96 Z1599 96),Z5262,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R (R Z6754 u10 10) u74 74),Z2319,Z2319⟩,⟨Z3496,(R (R (R Z7184 u10 10) u74 74) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z180,Z3784,Z7297,Z180⟩,⟨(R u116 Z1034 116),Z4733,(R Z7829 u119 119),(R u116 Z1034 116)⟩,⟨(R u116 Z1852 116),(R Z6050 u83 83),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2775,Z6899,Z2775,Z2775⟩⟩,⟨⟨Z315,Z4054,(R (R Z7412 u83 83) u89 89),Z315⟩,⟨(R u96 Z1238 96),Z4931,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,Z6282,Z2016,Z2016⟩,⟨(R u124 (R u116 Z3093 116) 124),Z7002,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨Z550,Z4266,Z7541,Z550⟩,⟨(R u21 Z1477 21),Z5148,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2205,Z6590,Z2205,Z2205⟩,⟨Z3328,(R (R Z7103 u83 83) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4510,(R Z7702 u89 89),Z724⟩,⟨(R u32 Z1636 32),Z5330,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z6776,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3555,(R (R (R Z7204 u10 10) u74 74) u89 89),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R (R Z7238 u10 10) u74 74) u89 89),(R u65 Z20 65)⟩,⟨Z777,Z4560,Z7736,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5606,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2464 48),(R Z6817 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3872,(R (R Z7328 u83 83) u119 119),(R u1 Z212 1)⟩,⟨Z1133,Z4771,Z1133,Z1133⟩,⟨Z1919,(R Z6127 u89 89),Z1919,Z1919⟩,⟨(R Z2865 u52 52),Z6932,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z354,Z4122,Z7454,Z354⟩,⟨(R (R Z1354 u74 74) u89 89),Z5015,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2065 112),Z6362,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3154,(R (R Z7043 u10 10) u74 74),Z3154,Z3154⟩⟩,⟨⟨Z621,Z4342,(R (R Z7586 u83 83) u89 89),Z621⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,(R Z6718 u83 83),Z2242,Z2242⟩,⟨Z3428,Z7138,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z7257 u10 10) u74 74),(R u1 Z45 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4614,Z7771,(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1763 u114 114),Z5951,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6851,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z264,Z3978,(R Z7366 u119 119),Z264⟩,⟨(R u21 Z1159 21),Z4817,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1950,(R (R Z6178 u10 10) u74 74),Z1950,Z1950⟩,⟨(R (R (R Z2970 u50 50) u57 57) u60 60),Z6954,(R (R (R Z2970 u50 50) u57 57) u60 60),(R (R (R Z2970 u50 50) u57 57) u60 60)⟩⟩,⟨⟨Z398,Z4172,(R Z7491 u83 83),Z398⟩,⟨Z1385,Z5068,Z1385,Z1385⟩,⟨Z2128,(R (R Z6434 u83 83) u119 119),Z2128,Z2128⟩,⟨(R (R Z3205 u110 110) u128 128),Z7061,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z650,Z4398,(R Z7609 u83 83),Z650⟩,⟨Z1570,Z5233,Z1570,Z1570⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6740,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3456,(R Z7167 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R (R Z7277 u10 10) u74 74),Z141⟩,⟨(R u51 Z956 51),Z4670,(R Z7799 u119 119),(R u51 Z956 51)⟩,⟨Z1818,(R Z6015 u119 119),Z1818,Z1818⟩,⟨Z2734,(R (R Z6884 u10 10) u74 74),Z2734,Z2734⟩⟩,⟨⟨Z295,Z4020,(R Z7394 u119 119),Z295⟩,⟨(R u32 Z1209 32),Z4911,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,(R (R Z6229 u10 10) u74 74),Z1977,Z1977⟩,⟨(R u124 Z3031 124),(R (R Z6988 u89 89) u119 119),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z530,Z4224,(R Z7521 u89 89),Z530⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2183 u110 110),Z6538,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7087,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z679,Z4470,(R Z7688 u89 89),Z679⟩,⟨(R u96 Z1603 96),Z5267,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R (R Z6759 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3510,(R (R Z7188 u10 10) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3826,Z7302,Z186⟩,⟨(R u21 Z1045 21),Z4737,(R Z7844 u119 119),(R u21 Z1045 21)⟩,⟨Z1857,Z6066,Z1857,Z1857⟩,⟨(R Z2782 u114 114),(R (R (R Z6906 u10 10) u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z322,Z4064,(R Z7418 u83 83),Z322⟩,⟨(R u96 Z1245 96),Z4956,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6293,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3105,Z7009,Z3105,Z3105⟩⟩,⟨⟨(R Z562 u67 67),Z4278,Z7547,(R Z562 u67 67)⟩,⟨Z1485,Z5163,Z1485,Z1485⟩,⟨Z2214,Z6618,Z2214,Z2214⟩,⟨Z3352,(R Z7118 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z739,Z4520,(R Z7707 u89 89),Z739⟩,⟨(R u32 Z1640 32),Z5436,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6791,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3561,(R (R Z7208 u10 10) u74 74),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4570,Z7741,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1727,Z5712,Z1727,Z1727⟩,⟨(R u48 Z2468 48),(R Z6832 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7344 u89 89),(R u65 Z227 65)⟩,⟨Z1139,Z4775,Z1139,Z1139⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u116 Z2885 116),Z6937,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z377,Z4134,Z7466,Z377⟩,⟨(R (R Z1358 u74 74) u89 89),Z5030,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),(R Z6386 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3158,(R (R Z7048 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z628,Z4354,(R (R Z7593 u83 83) u119 119),Z628⟩,⟨(R u32 Z1534 32),Z5217,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6723,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,(R (R Z7262 u10 10) u74 74),(R u65 Z67 65)⟩,⟨Z930,Z4626,Z7775,Z930⟩,⟨(R u51 Z1773 51),(R (R Z5962 u10 10) u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6858,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z272,Z3986,Z7370,Z272⟩,⟨(R u21 Z1164 21),Z4853,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1956,(R (R Z6194 u10 10) u74 74),Z1956,Z1956⟩,⟨(R u124 Z2985 124),(R Z6961 u83 83),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z404,Z4190,(R Z7496 u83 83),Z404⟩,⟨(R Z1409 u89 89),Z5077,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2134,(R Z6497 u89 89),Z2134,Z2134⟩,⟨Z3222,(R Z7071 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z654,Z4418,(R (R Z7614 u83 83) u119 119),Z654⟩,⟨(R u32 Z1575 32),Z5241,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,Z6745,Z2306,Z2306⟩,⟨Z3463,(R (R Z7174 u10 10) u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R (R Z7286 u10 10) u74 74),Z158⟩,⟨Z992,Z4688,(R Z7812 u119 119),Z992⟩,⟨(R Z1843 u52 52),Z6029,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2754,(R Z6890 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z299,Z4028,(R Z7398 u83 83),Z299⟩,⟨(R u32 Z1216 32),Z4916,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,(R Z6250 u89 89),Z1993,Z1993⟩,⟨Z3041,Z6992,Z3041,Z3041⟩⟩,⟨⟨(R Z534 u9 9),Z4234,(R Z7527 u119 119),(R Z534 u9 9)⟩,⟨(R u96 Z1451 96),Z5139,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6558,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩,⟨⟨(R Z694 u10 10),Z4484,(R (R Z7693 u89 89) u119 119),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5280,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6763 u10 10) u74 74),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3517,(R (R Z7193 u10 10) u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3831,(R Z7307 u83 83),(R Z190 u67 67)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4745,(R Z7851 u119 119),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1866,(R Z6086 u119 119),Z1866,Z1866⟩,⟨(R u51 Z2792 51),(R (R Z6910 u10 10) u74 74),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z330,Z4074,(R Z7434 u89 89),Z330⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4961,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z6310,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3121,(R Z7018 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z586 u10 10),Z4290,(R Z7557 u119 119),(R Z586 u10 10)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨Z2219,(R Z6638 u119 119),Z2219,Z2219⟩,⟨Z3384,(R Z7123 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z747,Z4528,(R Z7711 u89 89),Z747⟩,⟨(R u96 Z1645 96),Z5501,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6798,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3589,(R (R Z7213 u10 10) u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R (R Z7248 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4586,Z7752,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5743,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z6839,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7349 u89 89) u119 119),Z247⟩,⟨(R Z1143 u85 85),Z4782,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1931,(R Z6154 u119 119),Z1931,Z1931⟩,⟨(R u113 Z2927 113),Z6944,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z382,Z4148,Z7473,Z382⟩,⟨Z1363,Z5060,Z1363,Z1363⟩,⟨Z2083,(R (R Z6406 u83 83) u89 89),Z2083,Z2083⟩,⟨Z3179,(R (R Z7052 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z638,Z4374,(R Z7598 u83 83),Z638⟩,⟨(R u96 Z1548 96),Z5223,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R (R Z6731 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3445,Z7149,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R (R (R Z7268 u10 10) u74 74) u119 119),(R u1 Z90 1)⟩,⟨(R Z934 u114 114),Z4642,Z7781,(R Z934 u114 114)⟩,⟨(R u51 Z1784 51),Z5974,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z6865 u119 119),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩⟩,⟨⟨Z286,Z3998,(R Z7379 u119 119),Z286⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4863,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1963,(R (R Z6205 u10 10) u74 74),Z1963,Z1963⟩,⟨Z2999,(R Z6966 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z450 65),Z4200,(R Z7500 u83 83),(R u65 Z450 65)⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨Z2141,(R (R Z6517 u89 89) u119 119),Z2141,Z2141⟩,⟨Z3234,Z7075,Z3234,Z3234⟩⟩,⟨⟨Z660,Z4434,(R Z7625 u83 83),Z660⟩,⟨(R u32 Z1579 32),Z5253,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R (R Z6749 u10 10) u74 74),Z2313,Z2313⟩,⟨Z3488,(R (R Z7179 u10 10) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3761,(R (R Z7290 u10 10) u74 74),Z164⟩,⟨Z1027,Z4706,Z7817,Z1027⟩,⟨(R u116 Z1847 116),Z6038,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,Z6894,Z2764,Z2764⟩⟩,⟨⟨Z305,Z4044,Z7406,Z305⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z6258,Z2002,Z2002⟩,⟨(R u124 Z3081 124),(R Z6997 u119 119),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z542,Z4250,(R Z7535 u119 119),Z542⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5143,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨Z2200,Z6570,Z2200,Z2200⟩,⟨Z3324,(R Z7098 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4494,(R Z7697 u89 89),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),Z5298,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6770,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3525,(R (R (R Z7198 u10 10) u74 74) u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3848,(R Z7316 u119 119),(R u1 Z195 1)⟩,⟨(R u21 Z1098 21),Z4758,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6110,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2797,(R (R Z6915 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z340,Z4084,(R Z7439 u89 89),Z340⟩,⟨Z1309,Z4981,Z1309,Z1309⟩,⟨(R u48 Z2044 48),Z6322,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3133,Z7029,Z3133,Z3133⟩⟩,⟨⟨Z599,Z4310,(R Z7563 u119 119),Z599⟩,⟨(R Z1516 u85 85),Z5197,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2230,Z6650,Z2230,Z2230⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨Z762,Z4536,(R Z7717 u89 89),Z762⟩,⟨(R u96 Z1650 96),Z5531,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R Z6808 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3615,(R (R (R Z7218 u10 10) u74 74) u83 83),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R (R Z7224 u10 10) u74 74) u83 83),(R u1 Z4 1)⟩,⟨(R Z773 u111 111),Z4554,(R (R Z7729 u89 89) u119 119),(R Z773 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5591,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2460 48),(R (R Z6814 u83 83) u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3869,(R Z7324 u83 83),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1105 21),Z4768,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1905,(R Z6118 u83 83),Z1905,Z1905⟩,⟨Z2840,Z6927,Z2840,Z2840⟩⟩,⟨⟨(R Z351 u67 67),Z4106,Z7451,(R Z351 u67 67)⟩,⟨(R Z1330 u10 10),Z5006,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2058 112),(R Z6350 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3150,(R (R Z7039 u10 10) u74 74),Z3150,Z3150⟩⟩,⟨⟨(R Z617 u74 74),Z4330,(R (R Z7581 u83 83) u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),Z5208,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2238 u111 111),Z6713,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3399,Z7135,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R (R Z7254 u10 10) u74 74),(R u1 Z39 1)⟩,⟨Z900,Z4600,(R Z7765 u119 119),Z900⟩,⟨Z1760,Z5879,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6846,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3886,(R Z7358 u119 119),Z261⟩,⟨Z1148,Z4805,Z1148,Z1148⟩,⟨Z1943,(R (R Z6170 u10 10) u74 74),Z1943,Z1943⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨Z391,Z4166,(R Z7485 u119 119),Z391⟩,⟨Z1376,Z5065,Z1376,Z1376⟩,⟨Z2110,(R Z6422 u83 83),Z2110,Z2110⟩,⟨Z3189,Z7058,Z3189,Z3189⟩⟩,⟨⟨Z646,Z4392,(R Z7604 u83 83),Z646⟩,⟨(R u96 Z1559 96),Z5228,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z6737 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3452,Z7156,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R (R Z7274 u10 10) u74 74) u119 119),(R u1 Z102 1)⟩,⟨Z953,Z4654,(R Z7792 u119 119),Z953⟩,⟨(R (R Z1814 u67 67) u115 115),Z5998,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2712 113),(R Z6879 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z292,Z4012,Z7390,Z292⟩,⟨Z1201,Z4907,Z1201,Z1201⟩,⟨(R Z1974 u110 110),(R (R Z6221 u10 10) u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3026 124),(R Z6983 u89 89),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z519,Z4214,(R Z7517 u89 89),Z519⟩,⟨(R u32 Z1425 32),Z5107,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,(R Z6530 u89 89),Z2164,Z2164⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7084 u89 89),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z669,Z4454,(R Z7630 u83 83),Z669⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,(R (R Z6755 u10 10) u74 74),Z2338,Z2338⟩,⟨Z3500,(R (R Z7185 u10 10) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3810,Z7298,Z181⟩,⟨(R u116 Z1035 116),Z4734,Z7830,(R u116 Z1035 116)⟩,⟨Z1853,(R Z6058 u89 89),Z1853,Z1853⟩,⟨Z2776,(R (R Z6901 u10 10) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z317,Z4056,(R Z7413 u83 83),Z317⟩,⟨(R u96 Z1241 96),Z4932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2024 u111 111) u119 119),Z6286,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u124 Z3094 124),Z7004,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z557,Z4270,(R Z7542 u119 119),Z557⟩,⟨(R u21 Z1480 21),Z5152,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2206,Z6598,Z2206,Z2206⟩,⟨Z3335,(R Z7104 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z735,Z4514,(R Z7703 u89 89),Z735⟩,⟨(R u32 Z1637 32),Z5368,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2362 48),Z6777,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3557,(R (R Z7205 u10 10) u74 74),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R (R Z7239 u10 10) u74 74) u89 89),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4562,(R Z7737 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R Z6829 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3873,(R Z7329 u83 83),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1134,Z4772,Z1134,Z1134⟩,⟨Z1920,Z6130,Z1920,Z1920⟩,⟨(R Z2866 u52 52),(R Z6933 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z360,Z4124,(R Z7457 u119 119),Z360⟩,⟨(R Z1355 u89 89),Z5016,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2067 112),Z6365,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3155,(R (R Z7044 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z622,Z4344,(R (R Z7587 u83 83) u89 89),Z622⟩,⟨(R u32 Z1531 32),Z5214,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),(R Z6720 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3430,Z7140,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R (R Z7258 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z4618,(R Z7772 u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6852 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z267,Z3980,Z7367,Z267⟩,⟨(R u21 Z1160 21),Z4822,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,(R (R (R Z6182 u10 10) u74 74) u83 83),Z1951,Z1951⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6955 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z4174,(R Z7492 u83 83),Z400⟩,⟨Z1405,Z5069,Z1405,Z1405⟩,⟨Z2130,(R (R Z6435 u83 83) u119 119),Z2130,Z2130⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7064 u119 119),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z651,Z4402,(R Z7610 u83 83),Z651⟩,⟨Z1572,Z5236,Z1572,Z1572⟩,⟨Z2295,Z6741,Z2295,Z2295⟩,⟨Z3458,(R Z7168 u119 119),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3737,(R (R (R Z7283 u10 10) u74 74) u119 119),Z146⟩,⟨(R Z957 u17 17),Z4674,Z7801,(R Z957 u17 17)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨Z2748,Z6886,Z2748,Z2748⟩⟩,⟨⟨Z296,Z4022,Z7395,Z296⟩,⟨(R u32 Z1210 32),Z4912,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1988,(R (R Z6230 u10 10) u74 74),Z1988,Z1988⟩,⟨(R u124 Z3032 124),(R Z6989 u89 89),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z531,Z4226,Z7523,Z531⟩,⟨(R u96 Z1445 96),Z5127,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6541,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7088,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z680,Z4474,(R Z7689 u89 89),Z680⟩,⟨(R u96 Z1604 96),Z5269,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R (R Z6760 u10 10) u74 74) u119 119),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3512,(R (R (R Z7189 u10 10) u74 74) u83 83),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z187,Z3828,(R Z7303 u119 119),Z187⟩,⟨(R u21 Z1050 21),Z4738,Z7846,(R u21 Z1050 21)⟩,⟨(R u116 Z1858 116),Z6070,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2783 u114 114),(R (R Z6907 u10 10) u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z323,Z4066,(R (R Z7419 u83 83) u119 119),Z323⟩,⟨(R u96 Z1247 96),Z4957,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6294,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3108,Z7011,Z3108,Z3108⟩⟩,⟨⟨(R Z563 u67 67),Z4282,(R Z7548 u119 119),(R Z563 u67 67)⟩,⟨(R u21 Z1486 21),Z5167,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2215,Z6622,Z2215,Z2215⟩,⟨Z3375,(R Z7119 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z740,Z4522,(R (R Z7708 u89 89) u119 119),Z740⟩,⟨(R u32 Z1642 32),Z5441,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z6793 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3564,(R (R Z7210 u10 10) u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3658,(R (R (R Z7245 u10 10) u74 74) u89 89),(R u65 Z29 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4574,(R Z7744 u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1730,Z5720,Z1730,Z1730⟩,⟨(R u48 Z2469 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3878,(R Z7345 u89 89),(R u65 Z231 65)⟩,⟨Z1140,Z4777,Z1140,Z1140⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R (R Z2890 u119 119) u128 128),Z6939,(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩⟩,⟨⟨Z378,Z4138,Z7467,Z378⟩,⟨(R Z1359 u74 74),Z5057,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2074 112),Z6390,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3163,(R (R (R Z7049 u10 10) u74 74) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z632,Z4362,(R Z7595 u83 83),Z632⟩,⟨(R u32 Z1535 32),Z5218,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6726,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3436,Z7145,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R (R Z7263 u10 10) u74 74),(R u65 Z68 65)⟩,⟨(R Z931 u114 114),Z4628,Z7777,(R Z931 u114 114)⟩,⟨(R u51 Z1775 51),(R (R Z5963 u10 10) u74 74),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6859 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z275,Z3988,Z7372,Z275⟩,⟨Z1167,Z4854,Z1167,Z1167⟩,⟨Z1957,(R (R Z6197 u10 10) u74 74),Z1957,Z1957⟩,⟨(R u124 Z2988 124),(R Z6962 u83 83),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z405,Z4194,(R (R Z7497 u83 83) u119 119),Z405⟩,⟨(R (R Z1410 u83 83) u89 89),Z5078,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2135,(R Z6498 u89 89),Z2135,Z2135⟩,⟨Z3228,Z7072,Z3228,Z3228⟩⟩,⟨⟨Z656,Z4422,(R Z7616 u83 83),Z656⟩,⟨(R u32 Z1576 32),Z5242,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,Z6746,Z2308,Z2308⟩,⟨Z3464,(R (R (R Z7175 u10 10) u74 74) u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R (R (R Z7287 u10 10) u74 74) u119 119),Z159⟩,⟨(R Z1012 u52 52),Z4690,(R Z7813 u119 119),(R Z1012 u52 52)⟩,⟨(R Z1844 u52 52),Z6030,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6891,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z300,Z4030,(R Z7400 u89 89),Z300⟩,⟨(R u32 Z1218 32),Z4921,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z6253,Z1996,Z1996⟩,⟨Z3044,Z6993,Z3044,Z3044⟩⟩,⟨⟨(R Z536 u9 9),Z4236,Z7529,(R Z536 u9 9)⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5140,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨Z3321,Z7094,Z3321,Z3321⟩⟩,⟨⟨Z695,Z4486,(R Z7694 u89 89),Z695⟩,⟨(R u96 Z1608 96),Z5286,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2346 u110 110),Z6765,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3521,(R (R Z7194 u10 10) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3832,(R Z7309 u89 89),(R Z191 u67 67)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4751,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u51 Z2794 51),(R (R Z6912 u10 10) u74 74),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z334,Z4078,(R Z7435 u89 89),Z334⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4968,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6313,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7020,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4294,Z7560,(R Z588 u10 10)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5185,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2223,Z6642,Z2223,Z2223⟩,⟨Z3385,(R (R Z7124 u89 89) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z748,Z4530,(R Z7713 u89 89),Z748⟩,⟨(R u96 Z1646 96),Z5514,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z6802 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R (R Z7214 u10 10) u74 74),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3665,(R (R Z7249 u10 10) u74 74),(R (R u65 Z34 65) u67 67)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4590,Z7753,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5745,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6841,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z249,Z3882,(R Z7350 u89 89),Z249⟩,⟨(R Z1144 u85 85),Z4785,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1934,(R Z6155 u119 119),Z1934,Z1934⟩,⟨(R u113 Z2930 113),Z6945,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z383,Z4150,(R Z7479 u119 119),Z383⟩,⟨Z1371,Z5061,Z1371,Z1371⟩,⟨Z2084,(R Z6410 u83 83),Z2084,Z2084⟩,⟨Z3180,Z7053,Z3180,Z3180⟩⟩,⟨⟨(R Z639 u9 9),Z4378,(R Z7600 u83 83),(R Z639 u9 9)⟩,⟨(R u96 Z1549 96),Z5224,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6732,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3446,Z7150,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7269 u10 10) u74 74),(R u1 Z91 1)⟩,⟨Z941,Z4646,(R Z7787 u119 119),Z941⟩,⟨(R u51 Z1785 51),(R Z5978 u83 83),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u124 (R u116 Z2672 116) 124),Z6868,(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩⟩,⟨⟨Z287,Z4002,Z7381,Z287⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4868,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1966,(R (R Z6206 u10 10) u74 74),Z1966,Z1966⟩,⟨(R u51 Z3016 51),(R (R Z6967 u83 83) u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4202,(R Z7512 u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1414 32),Z5097,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,(R (R Z6518 u89 89) u119 119),Z2144,Z2144⟩,⟨Z3235,(R Z7078 u119 119),Z3235,Z3235⟩⟩,⟨⟨Z665,Z4438,(R Z7626 u83 83),Z665⟩,⟨(R u32 Z1580 32),Z5258,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R (R Z6750 u10 10) u74 74),Z2314,Z2314⟩,⟨Z3491,(R (R Z7180 u10 10) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z165,Z3762,(R (R Z7291 u10 10) u74 74),Z165⟩,⟨Z1029,Z4714,(R Z7823 u119 119),Z1029⟩,⟨Z1848,Z6042,Z1848,Z1848⟩,⟨Z2769,Z6896,Z2769,Z2769⟩⟩,⟨⟨Z308,Z4046,(R Z7407 u119 119),Z308⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z6262,Z2004,Z2004⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6998,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨Z544,Z4254,Z7536,Z544⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨Z2202,Z6574,Z2202,Z2202⟩,⟨Z3325,(R Z7099 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4498,(R Z7698 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1630 32),Z5303,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2352 48),Z6771,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3533,(R (R Z7199 u10 10) u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3854,Z7318,(R u1 Z199 1)⟩,⟨(R u21 Z1100 21),Z4760,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6111,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2804 51),(R (R Z6916 u10 10) u74 74),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z346,Z4090,(R (R Z7440 u89 89) u119 119),Z346⟩,⟨Z1311,Z4994,Z1311,Z1311⟩,⟨(R u48 Z2045 48),(R Z6334 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3134,Z7030,Z3134,Z3134⟩⟩,⟨⟨Z600,Z4314,Z7566,Z600⟩,⟨(R (R Z1517 u85 85) u89 89),Z5198,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2231,Z6686,Z2231,Z2231⟩,⟨Z3393,Z7129,Z3393,Z3393⟩⟩,⟨⟨Z764,Z4538,(R (R Z7723 u89 89) u119 119),Z764⟩,⟨(R u96 Z1652 96),Z5536,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R Z6809 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,(R (R (R Z7219 u10 10) u74 74) u83 83),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R (R Z7225 u10 10) u74 74) u83 83),(R u1 Z8 1)⟩,⟨(R Z774 u111 111),Z4556,(R Z7730 u89 89),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5602,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6815 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3870,(R Z7325 u83 83),(R u1 Z207 1)⟩,⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z1906,(R Z6119 u83 83),Z1906,Z1906⟩,⟨(R Z2862 u52 52),(R Z6928 u119 119),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4114,Z7452,(R Z352 u67 67)⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R u112 Z2061 112),(R Z6351 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3152,(R (R (R Z7040 u10 10) u74 74) u83 83),Z3152,Z3152⟩⟩,⟨⟨Z618,Z4334,(R (R Z7583 u83 83) u89 89),Z618⟩,⟨(R u32 Z1522 32),Z5211,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2240 u111 111),(R (R Z6714 u10 10) u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3424,Z7136,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3674,(R (R Z7255 u10 10) u74 74),(R u1 Z41 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z4602,Z7768,(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1761 u114 114),(R (R Z5887 u10 10) u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3974,Z7360,Z262⟩,⟨(R u21 Z1149 21),Z4814,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1945,(R (R Z6174 u10 10) u74 74),Z1945,Z1945⟩,⟨Z2965,Z6951,Z2965,Z2965⟩⟩,⟨⟨Z392,Z4168,Z7488,Z392⟩,⟨Z1380,Z5066,Z1380,Z1380⟩,⟨Z2121,(R Z6430 u83 83),Z2121,Z2121⟩,⟨Z3191,Z7059,Z3191,Z3191⟩⟩,⟨⟨Z647,Z4394,(R Z7605 u83 83),Z647⟩,⟨(R u96 Z1560 96),Z5230,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6738,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3454,Z7157,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R (R Z7275 u10 10) u74 74),(R u1 Z103 1)⟩,⟨(R u51 Z954 51),Z4658,Z7794,(R u51 Z954 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6002,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2713 113),(R Z6880 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,Z4014,(R Z7392 u119 119),Z293⟩,⟨(R u32 Z1203 32),Z4908,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1975 u110 110),(R (R Z6222 u10 10) u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3028 124),(R Z6985 u89 89),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z522,Z4218,(R (R Z7518 u89 89) u119 119),Z522⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,Z6533,Z2165,Z2165⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z7085,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z670,Z4462,(R Z7631 u83 83),Z670⟩,⟨(R u96 Z1601 96),Z5264,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,(R (R Z6756 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3505,(R (R Z7186 u10 10) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3816,Z7299,Z184⟩,⟨(R Z1036 u83 83),Z4735,Z7832,(R Z1036 u83 83)⟩,⟨(R u116 Z1854 116),Z6062,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2780,(R (R Z6903 u10 10) u74 74),Z2780,Z2780⟩⟩,⟨⟨Z320,Z4058,(R Z7415 u83 83),Z320⟩,⟨(R u96 Z1242 96),Z4936,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2025 u111 111),Z6287,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7005 u119 119),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R Z559 u67 67),Z4274,Z7544,(R Z559 u67 67)⟩,⟨(R u21 Z1483 21),Z5158,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2209,Z6602,Z2209,Z2209⟩,⟨Z3337,(R Z7105 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z736,Z4516,(R Z7704 u89 89),Z736⟩,⟨(R u32 Z1638 32),Z5422,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z6780 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3559,(R (R Z7206 u10 10) u74 74),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R (R Z7241 u10 10) u74 74) u89 89),(R u65 Z22 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4566,Z7738,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5663,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z6830 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R Z7330 u83 83),(R u65 Z221 65)⟩,⟨Z1137,Z4773,Z1137,Z1137⟩,⟨Z1922,Z6133,Z1922,Z1922⟩,⟨(R u116 Z2878 116),(R Z6935 u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z366,Z4126,Z7459,Z366⟩,⟨(R (R Z1356 u74 74) u89 89),Z5019,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3156,(R (R Z7045 u10 10) u74 74),Z3156,Z3156⟩⟩,⟨⟨Z626,Z4346,(R Z7589 u83 83),Z626⟩,⟨(R u32 Z1532 32),Z5215,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),Z6721,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3432,(R Z7141 u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R (R Z7260 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z920,Z4622,Z7773,Z920⟩,⟨Z1770,Z5955,Z1770,Z1770⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6853,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z268,Z3982,Z7368,Z268⟩,⟨(R u21 Z1161 21),Z4841,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1953,(R (R (R Z6190 u10 10) u74 74) u89 89),Z1953,Z1953⟩,⟨Z2979,Z6958,Z2979,Z2979⟩⟩,⟨⟨Z401,Z4182,(R Z7493 u83 83),Z401⟩,⟨(R (R Z1407 u83 83) u89 89),Z5071,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2131,(R Z6442 u83 83),Z2131,Z2131⟩,⟨(R (R Z3208 u110 110) u128 128),Z7068,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z652,Z4406,(R Z7611 u83 83),Z652⟩,⟨(R u32 Z1573 32),Z5237,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,Z6743,Z2300,Z2300⟩,⟨Z3460,(R Z7169 u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z149,Z3739,(R (R Z7284 u10 10) u74 74),Z149⟩,⟨Z989,Z4678,(R Z7808 u119 119),Z989⟩,⟨Z1825,Z6022,Z1825,Z1825⟩,⟨Z2749,Z6887,Z2749,Z2749⟩⟩,⟨⟨Z297,Z4024,Z7396,Z297⟩,⟨(R u32 Z1212 32),Z4913,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1989,Z6237,Z1989,Z1989⟩,⟨(R u124 Z3035 124),(R Z6990 u89 89),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z532,Z4230,Z7524,Z532⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5133,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6542,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7090,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z4478,(R Z7690 u89 89),(R Z692 u10 10)⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z6761 u10 10) u74 74),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3514,(R (R (R Z7191 u10 10) u74 74) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3829,Z7305,(R Z188 u67 67)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4740,(R Z7849 u119 119),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u116 Z1860 116),Z6074,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2785 u114 114),(R (R Z6908 u10 10) u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z326,Z4068,(R Z7421 u83 83),Z326⟩,⟨Z1250,Z4958,Z1250,Z1250⟩,⟨Z2030,(R Z6298 u83 83),Z2030,Z2030⟩,⟨Z3109,(R Z7012 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R Z564 u67 67),Z4284,Z7550,(R Z564 u67 67)⟩,⟨Z1489,Z5173,Z1489,Z1489⟩,⟨Z2217,Z6626,Z2217,Z2217⟩,⟨Z3378,(R Z7120 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z745,Z4524,(R Z7709 u89 89),Z745⟩,⟨(R u96 Z1643 96),Z5455,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z6795 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,(R (R (R Z7211 u10 10) u74 74) u119 119),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3660,(R (R (R Z7246 u10 10) u74 74) u89 89),(R u65 Z30 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4582,(R Z7750 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5727,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6837 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7346 u89 89),(R u65 Z233 65)⟩,⟨Z1141,Z4778,Z1141,Z1141⟩,⟨Z1927,Z6150,Z1927,Z1927⟩,⟨(R u113 Z2921 113),Z6941,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z379,Z4142,(R Z7470 u119 119),Z379⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z6397,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3165,(R (R Z7050 u10 10) u74 74),Z3165,Z3165⟩⟩,⟨⟨Z633,Z4366,(R Z7596 u83 83),Z633⟩,⟨(R u96 Z1546 96),Z5220,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R Z6727 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,Z7147,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R (R Z7265 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R Z932 u114 114),Z4630,(R Z7778 u119 119),(R Z932 u114 114)⟩,⟨(R u51 Z1782 51),Z5966,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6860,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z276,Z3990,(R Z7373 u119 119),Z276⟩,⟨Z1173,Z4859,Z1173,Z1173⟩,⟨Z1960,(R (R Z6198 u10 10) u74 74),Z1960,Z1960⟩,⟨Z2991,(R Z6963 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z443 65),Z4196,(R Z7498 u83 83),(R u65 Z443 65)⟩,⟨(R Z1411 u83 83),Z5083,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2136,(R Z6502 u89 89),Z2136,Z2136⟩,⟨Z3232,Z7073,Z3232,Z3232⟩⟩,⟨⟨Z658,Z4426,(R Z7617 u83 83),Z658⟩,⟨(R u32 Z1577 32),Z5247,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6747,Z2310,Z2310⟩,⟨Z3465,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R (R (R Z7288 u10 10) u74 74) u119 119),Z160⟩,⟨(R Z1014 u52 52),Z4692,(R Z7814 u119 119),(R Z1014 u52 52)⟩,⟨Z1845,(R (R Z6034 u10 10) u74 74),Z1845,Z1845⟩,⟨(R (R Z2757 u50 50) u53 53),Z6892,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z302,Z4034,Z7403,Z302⟩,⟨(R u32 Z1219 32),Z4922,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,Z6255,Z1997,Z1997⟩,⟨(R Z3051 u115 115),Z6994,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z538 u9 9),Z4238,Z7531,(R Z538 u9 9)⟩,⟨(R u96 Z1456 96),Z5141,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2191,Z6566,Z2191,Z2191⟩,⟨Z3322,(R (R Z7096 u83 83) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u10 10),Z4490,(R Z7695 u89 89),(R Z697 u10 10)⟩,⟨Z1624,Z5287,Z1624,Z1624⟩,⟨(R u48 Z2349 48),(R Z6766 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3522,(R (R Z7195 u10 10) u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3842,Z7312,(R Z192 u67 67)⟩,⟨Z1095,Z4754,Z1095,Z1095⟩,⟨Z1873,(R (R Z6102 u10 10) u74 74),Z1873,Z1873⟩,⟨Z2795,(R (R (R Z6913 u10 10) u74 74) u119 119),Z2795,Z2795⟩⟩,⟨⟨Z335,Z4080,(R Z7436 u89 89),Z335⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4971,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7021,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4298,(R Z7561 u119 119),Z590⟩,⟨(R (R Z1514 u85 85) u89 89),Z5186,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨Z3386,(R Z7125 u89 89),Z3386,Z3386⟩⟩,⟨⟨Z749,Z4532,(R (R Z7714 u89 89) u119 119),Z749⟩,⟨(R u96 Z1648 96),Z5521,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6804,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3613,(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,(R (R Z7250 u10 10) u74 74),Z35⟩,⟨Z883,Z4592,(R Z7759 u119 119),Z883⟩,⟨(R (R Z1737 u33 33) u50 50),Z5746,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),Z6843,(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨Z251,Z3883,(R Z7351 u89 89),Z251⟩,⟨(R Z1145 u85 85),Z4789,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1937,Z6159,Z1937,Z1937⟩,⟨(R u113 Z2933 113),(R Z6946 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z385,Z4154,Z7482,Z385⟩,⟨Z1372,Z5062,Z1372,Z1372⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6413 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3181,Z7054,Z3181,Z3181⟩⟩,⟨⟨(R Z643 u9 9),Z4382,(R (R Z7601 u83 83) u119 119),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5225,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6733,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3447,Z7151,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R (R Z7270 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u51 Z943 51),Z4648,Z7788,(R u51 Z943 51)⟩,⟨(R Z1787 u33 33),(R Z5986 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2673 116),(R Z6874 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z288,Z4004,Z7382,Z288⟩,⟨(R (R Z1198 u85 85) u119 119),Z4904,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1969,(R (R Z6214 u10 10) u74 74),Z1969,Z1969⟩,⟨(R u51 Z3017 51),(R Z6969 u83 83),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z512,Z4206,(R Z7513 u89 89),Z512⟩,⟨(R u32 Z1418 32),Z5100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2158 u10 10),(R (R Z6519 u89 89) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3236,Z7080,Z3236,Z3236⟩⟩,⟨⟨Z666,Z4442,(R (R Z7627 u83 83) u119 119),Z666⟩,⟨(R u32 Z1581 32),Z5259,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R (R Z6751 u10 10) u74 74) u83 83),Z2315,Z2315⟩,⟨Z3493,(R (R Z7181 u10 10) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z178,Z3763,(R (R Z7292 u10 10) u74 74),Z178⟩,⟨(R u116 Z1030 116),Z4718,Z7826,(R u116 Z1030 116)⟩,⟨(R u116 Z1850 116),Z6045,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2770,(R Z6897 u119 119),Z2770,Z2770⟩⟩,⟨⟨Z309,Z4050,Z7409,Z309⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6266,Z2007,Z2007⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6999,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨Z545,Z4258,Z7537,Z545⟩,⟨Z1473,Z5146,Z1473,Z1473⟩,⟨Z2203,Z6581,Z2203,Z2203⟩,⟨Z3326,(R Z7100 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4506,(R Z7700 u89 89),(R Z721 u110 110)⟩,⟨(R u32 Z1633 32),Z5305,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6772,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3540,(R (R Z7201 u10 10) u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3861,(R (R Z7321 u83 83) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1101 21),Z4761,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1899,Z6113,Z1899,Z1899⟩,⟨(R u51 Z2805 51),(R Z6921 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z347 u67 67),Z4098,(R Z7442 u89 89),(R Z347 u67 67)⟩,⟨Z1312,Z5002,Z1312,Z1312⟩,⟨(R u48 Z2047 48),Z6338,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3135,(R Z7032 u119 119),Z3135,Z3135⟩⟩,⟨⟨(R Z612 u74 74),Z4318,(R (R Z7578 u83 83) u89 89),(R Z612 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5200,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2235,(R Z6694 u119 119),Z2235,Z2235⟩,⟨Z3394,Z7130,Z3394,Z3394⟩⟩,⟨⟨Z767,Z4546,(R Z7726 u89 89),Z767⟩,⟨(R u96 Z1653 96),Z5537,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z6810 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3617,(R (R (R Z7220 u10 10) u74 74) u83 83),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3635,(R (R (R Z7226 u10 10) u74 74) u83 83),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z775 u111 111),Z4558,Z7734,(R Z775 u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),(R Z6816 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3871,(R Z7327 u83 83),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1121,Z4770,Z1121,Z1121⟩,⟨Z1911,(R Z6126 u89 89),Z1911,Z1911⟩,⟨Z2864,Z6930,Z2864,Z2864⟩⟩,⟨⟨Z353,Z4116,Z7453,Z353⟩,⟨Z1351,Z5014,Z1351,Z1351⟩,⟨(R u112 Z2064 112),(R Z6357 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3153,(R (R (R Z7042 u10 10) u74 74) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z620,Z4338,(R (R (R Z7584 u83 83) u89 89) u119 119),Z620⟩,⟨(R u32 Z1523 32),Z5212,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2241 u111 111),Z6717,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3427,Z7137,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7256 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4606,Z7769,(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1762 u114 114),Z5943,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2520 113),Z6849,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z263,Z3976,Z7363,Z263⟩,⟨(R u21 Z1151 21),Z4816,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1948,(R (R Z6177 u10 10) u74 74),Z1948,Z1948⟩,⟨(R (R (R Z2968 u50 50) u57 57) u60 60),Z6952,(R (R (R Z2968 u50 50) u57 57) u60 60),(R (R (R Z2968 u50 50) u57 57) u60 60)⟩⟩,⟨⟨Z395,Z4170,(R (R Z7490 u83 83) u89 89),Z395⟩,⟨Z1383,Z5067,Z1383,Z1383⟩,⟨Z2122,(R (R Z6433 u83 83) u119 119),Z2122,Z2122⟩,⟨Z3193,Z7060,Z3193,Z3193⟩⟩,⟨⟨Z648,Z4396,(R (R Z7608 u83 83) u119 119),Z648⟩,⟨(R u96 Z1561 96),Z5231,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6739,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3455,(R Z7163 u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z7276 u10 10) u74 74),(R u1 Z104 1)⟩,⟨(R u51 Z955 51),Z4660,Z7798,(R u51 Z955 51)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6014 u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2724 113),Z6883,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z294,Z4018,(R Z7393 u119 119),Z294⟩,⟨(R u32 Z1206 32),Z4910,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u110 110),(R (R Z6226 u10 10) u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z3029 124),(R Z6987 u89 89),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z529,Z4222,(R Z7520 u89 89),Z529⟩,⟨(R u96 Z1440 96),Z5116,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z6534,Z2170,Z2170⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),Z7086,(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z671,Z4466,(R Z7632 u83 83),Z671⟩,⟨(R u96 Z1602 96),Z5266,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,(R (R Z6757 u10 10) u74 74),Z2340,Z2340⟩,⟨Z3508,(R (R Z7187 u10 10) u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z185,Z3823,Z7300,Z185⟩,⟨(R u21 Z1044 21),Z4736,(R Z7843 u119 119),(R u21 Z1044 21)⟩,⟨(R u116 Z1856 116),Z6065,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2781 u114 114),(R (R (R Z6904 u10 10) u74 74) u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z321,Z4062,(R Z7416 u83 83),Z321⟩,⟨(R u96 Z1244 96),Z4938,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6290,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7007,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z560 u67 67),Z4276,Z7545,(R Z560 u67 67)⟩,⟨(R u21 Z1484 21),Z5160,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2212,(R Z6614 u119 119),Z2212,Z2212⟩,⟨Z3339,(R Z7106 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z737,Z4518,(R Z7705 u89 89),Z737⟩,⟨(R u32 Z1639 32),Z5432,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z6785,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3560,(R (R Z7207 u10 10) u74 74),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R (R Z7243 u10 10) u74 74) u89 89),(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4568,Z7739,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z5681,Z1725,Z1725⟩,⟨(R u48 Z2467 48),(R Z6831 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R Z7331 u83 83),(R u65 Z225 65)⟩,⟨Z1138,Z4774,Z1138,Z1138⟩,⟨Z1923,Z6134,Z1923,Z1923⟩,⟨(R u116 Z2879 116),Z6936,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z375,Z4130,Z7460,Z375⟩,⟨(R (R Z1357 u74 74) u89 89),Z5020,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),Z6381,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3157,(R (R Z7046 u10 10) u74 74),Z3157,Z3157⟩⟩,⟨⟨Z627,Z4350,(R Z7590 u83 83),Z627⟩,⟨(R u32 Z1533 32),Z5216,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6722,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R (R (R Z7261 u10 10) u74 74) u119 119),(R u65 Z65 65)⟩,⟨Z921,Z4624,Z7774,Z921⟩,⟨(R u51 Z1771 51),Z5958,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6854,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z270,Z3984,Z7369,Z270⟩,⟨(R u21 Z1162 21),Z4850,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1954,(R (R Z6193 u10 10) u74 74),Z1954,Z1954⟩,⟨(R u124 Z2984 124),(R (R Z6960 u83 83) u89 89),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z403,Z4186,(R Z7494 u83 83),Z403⟩,⟨(R (R Z1408 u83 83) u89 89),Z5072,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2133,(R Z6494 u89 89),Z2133,Z2133⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7069 u83 83),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z653,Z4414,(R Z7613 u83 83),Z653⟩,⟨(R u32 Z1574 32),Z5239,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2301,(R Z6744 u119 119),Z2301,Z2301⟩,⟨Z3462,(R (R Z7173 u10 10) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z152,Z3741,(R (R Z7285 u10 10) u74 74),Z152⟩,⟨Z990,Z4686,Z7810,Z990⟩,⟨Z1840,Z6026,Z1840,Z1840⟩,⟨Z2750,(R Z6888 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z298,Z4026,Z7397,Z298⟩,⟨(R u32 Z1215 32),Z4915,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,(R Z6242 u83 83),Z1990,Z1990⟩,⟨Z3037,(R Z6991 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z533 u9 9),Z4232,Z7526,(R Z533 u9 9)⟩,⟨(R u96 Z1450 96),Z5138,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6554 u119 119),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3317,(R Z7091 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u10 10),Z4482,(R Z7692 u89 89),(R Z693 u10 10)⟩,⟨(R u96 Z1606 96),Z5277,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6762 u10 10) u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3515,(R (R Z7192 u10 10) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3830,Z7306,(R Z189 u67 67)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4743,(R Z7850 u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u116 Z1863 116),Z6081,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2786 u114 114),(R (R Z6909 u10 10) u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z328,Z4070,(R Z7422 u83 83),Z328⟩,⟨Z1255,Z4960,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z6306 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3115,Z7017,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4286,Z7551,Z565⟩,⟨Z1502,Z5176,Z1502,Z1502⟩,⟨Z2218,Z6634,Z2218,Z2218⟩,⟨Z3380,(R Z7121 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z746,Z4526,(R Z7710 u89 89),Z746⟩,⟨(R u96 Z1644 96),Z5459,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6796,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3578,(R (R Z7212 u10 10) u74 74),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R (R (R Z7247 u10 10) u74 74) u89 89),(R u65 Z31 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4584,Z7751,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u33 33),Z5733,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2481 112),(R Z6838 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R Z7348 u89 89),(R u65 Z238 65)⟩,⟨(R Z1142 u85 85),Z4779,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1930,(R Z6153 u119 119),Z1930,Z1930⟩,⟨(R u113 Z2924 113),(R Z6942 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z380,Z4146,Z7472,Z380⟩,⟨Z1362,Z5059,Z1362,Z1362⟩,⟨Z2079,Z6398,Z2079,Z2079⟩,⟨Z3176,(R (R Z7051 u10 10) u74 74),Z3176,Z3176⟩⟩,⟨⟨Z634,Z4370,(R Z7597 u83 83),Z634⟩,⟨(R u96 Z1547 96),Z5222,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6729,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3439,(R Z7148 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,(R (R Z7267 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R Z933 u114 114),Z4634,Z7780,(R Z933 u114 114)⟩,⟨Z1783,Z5970,Z1783,Z1783⟩,⟨(R (R u51 Z2600 51) u52 52),Z6864,(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨Z283,Z3994,Z7376,Z283⟩,⟨(R (R Z1195 u83 83) u85 85),Z4860,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1962,(R (R Z6202 u10 10) u74 74),Z1962,Z1962⟩,⟨(R Z2997 u114 114),(R Z6964 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R Z7499 u83 83),(R u65 Z447 65)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5091,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2138,(R Z6506 u89 89),Z2138,Z2138⟩,⟨Z3233,Z7074,Z3233,Z3233⟩⟩,⟨⟨Z659,Z4430,(R (R Z7623 u83 83) u119 119),Z659⟩,⟨(R u32 Z1578 32),Z5250,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R (R Z6748 u10 10) u74 74),Z2312,Z2312⟩,⟨Z3467,(R (R Z7178 u10 10) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R (R (R Z7289 u10 10) u74 74) u119 119),Z161⟩,⟨(R Z1015 u52 52),Z4694,Z7815,(R Z1015 u52 52)⟩,⟨Z1846,(R (R Z6035 u10 10) u74 74),Z1846,Z1846⟩,⟨(R (R Z2759 u50 50) u53 53),Z6893,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z304,Z4042,Z7404,Z304⟩,⟨(R u32 Z1221 32),Z4923,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,Z6257,Z2001,Z2001⟩,⟨(R u124 (R u116 Z3080 116) 124),Z6996,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨Z541,Z4246,Z7534,Z541⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5142,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2198,Z6569,Z2198,Z2198⟩,⟨Z3323,(R Z7097 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z705,Z4492,(R Z7696 u89 89),Z705⟩,⟨(R u32 Z1628 32),Z5293,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R Z6768 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3524,(R (R Z7197 u10 10) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3847,Z7313,Z194⟩,⟨(R u21 Z1096 21),Z4757,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6106,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2796,(R (R Z6914 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨Z336,Z4082,(R Z7437 u89 89),Z336⟩,⟨Z1307,Z4980,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z6318,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3132,(R Z7027 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R Z591 u10 10),Z4308,(R Z7562 u119 119),(R Z591 u10 10)⟩,⟨(R Z1515 u89 89),Z5194,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2229,Z6649,Z2229,Z2229⟩,⟨Z3388,(R Z7126 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z761,Z4534,(R Z7716 u89 89),Z761⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3614,(R (R (R Z7217 u10 10) u74 74) u83 83),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3668,(R (R Z7252 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z894,Z4594,(R Z7763 u119 119),Z894⟩,⟨Z1749,Z5800,Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z6844 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z256,Z3884,Z7353,Z256⟩,⟨(R Z1146 u85 85),Z4799,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1941,Z6162,Z1941,Z1941⟩,⟨(R u113 Z2936 113),(R Z6948 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z386,Z4158,(R Z7483 u119 119),Z386⟩,⟨Z1374,Z5063,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6414 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3182,(R Z7055 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R Z644 u9 9),Z4386,(R Z7602 u83 83),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5226,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6734,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3449,Z7153,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z7271 u10 10) u74 74),(R u1 Z100 1)⟩,⟨(R u51 Z945 51),Z4650,Z7789,(R u51 Z945 51)⟩,⟨Z1796,Z5990,Z1796,Z1796⟩,⟨(R u124 (R u116 Z2674 116) 124),Z6876,(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩⟩,⟨⟨Z289,Z4006,(R Z7388 u119 119),Z289⟩,⟨(R (R Z1199 u83 83) u119 119),Z4905,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z1971 u110 110),(R (R (R Z6218 u10 10) u74 74) u119 119),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3018,(R Z6970 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z517,Z4210,(R Z7514 u89 89),Z517⟩,⟨(R u32 Z1419 32),Z5104,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),(R Z6525 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3250,Z7081,Z3250,Z3250⟩⟩,⟨⟨Z667,Z4446,(R (R Z7628 u83 83) u119 119),Z667⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,(R (R (R Z6753 u10 10) u74 74) u89 89),Z2318,Z2318⟩,⟨Z3495,(R (R Z7183 u10 10) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z179,Z3764,(R Z7294 u83 83),Z179⟩,⟨(R u116 Z1031 116),Z4730,(R Z7828 u119 119),(R u116 Z1031 116)⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨Z2774,Z6898,Z2774,Z2774⟩⟩,⟨⟨Z310,Z4052,Z7410,Z310⟩,⟨(R u96 Z1236 96),Z4929,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z6274,Z2010,Z2010⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7001,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨Z548,Z4262,Z7539,Z548⟩,⟨Z1476,Z5147,Z1476,Z1476⟩,⟨Z2204,(R Z6586 u119 119),Z2204,Z2204⟩,⟨Z3327,(R Z7102 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4508,(R (R Z7701 u89 89) u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1634 32),Z5306,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),(R Z6775 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3553,(R (R (R Z7202 u10 10) u74 74) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R Z7322 u83 83),(R u1 Z201 1)⟩,⟨(R u21 Z1102 21),Z4762,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1900,Z6114,Z1900,Z1900⟩,⟨(R u51 Z2806 51),Z6922,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R Z348 u67 67),Z4100,Z7446,(R Z348 u67 67)⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6346,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3141,Z7034,Z3141,Z3141⟩⟩,⟨⟨(R Z614 u74 74),Z4322,(R (R Z7579 u83 83) u89 89),(R Z614 u74 74)⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨(R Z2236 u111 111),(R Z6698 u119 119),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3395,Z7132,Z3395,Z3395⟩⟩,⟨⟨Z771,Z4548,(R (R Z7727 u89 89) u119 119),Z771⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6811 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3618,(R (R (R Z7222 u10 10) u74 74) u83 83),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38940 ok38940)
