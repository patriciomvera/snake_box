import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25902 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 8043537107742221467678) (lf 1597579) (lf 1597579)) (node (lf 67624059232283) (lf 1071945231933227028) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577650887) (lf 9224443978236673507354) (lf 16577650887) (lf 16577650887)) (lf 69827243499579)) (node (node (lf 117110136316053) (lf 9150503887250951602216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515681) (lf 115454224252961) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 1126030756914511922) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 270361) (lf 8043618185729653817398) (lf 270361) (lf 270361)) (node (lf 129206375243915) (lf 1099009158747635745) (lf 129206375243915) (lf 129206375243915)) (lf 65978214719560) (lf 3473785)) (node (node (lf 1071961176731410598) (lf 9150566957436944203852) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948497) (lf 7305604288900155785236) (lf 16174948497) (lf 16174948497)) (lf 16846315731) (lf 8043492068447412797464))) (node (node (node (lf 1269899) (lf 8855247890182446678046) (lf 1269899) (lf 1269899)) (node (lf 4094124085) (lf 909815645750247450) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9002893904764476096550) (lf 14564368585) (lf 14564368585)) (lf 2072701)) (node (node (lf 10330573028833030774804) (lf 9371765739143089799212) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 117111747322053) (lf 945863684692525124) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 8781695121958818873412) (lf 14967070935) (lf 14967070935)) (lf 3522847)) (node (node (lf 3691372583) (lf 8043681238323460374586) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849541) (lf 7748326142271943819276) (lf 121509793849541) (lf 121509793849541)) (lf 16846282987) (lf 3539327)) (node (node (lf 16174686353) (lf 9372026969911710318676) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 9076689878363098628116) (lf 48933972369477) (lf 48933972369477)) (lf 136905641205973) (lf 7600770212876601507868))) (node (node (node (lf 774704907479523466) (lf 9371783745845017919518) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16980091053) (lf 141298384650278) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 9224317884044176670758) (lf 67626072694811) (lf 67626072694811)) (lf 69827243663423)) (node (node (lf 120407194820747) (lf 9372026947921477763116) (lf 120407194820747) (lf 120407194820747)) (node (lf 117661167575234) (lf 945864778902454305) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 9003056051943247773766) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 1450153) (lf 9298122885732774887482) (lf 1450153) (lf 1450153)) (node (lf 131405666967755) (lf 909804095509250060) (lf 131405666967755) (lf 131405666967755)) (lf 69826438094895) (lf 1144046259834699888)) (node (node (lf 16443154581) (lf 9372081028500401651824) (lf 16443154581) (lf 16443154581)) (node (lf 121510330785941) (lf 909811792090644506) (lf 121510330785941) (lf 121510330785941)) (lf 69277286588470) (lf 6862972507520915324956))) (node (node (node (lf 1187857) (lf 9298239963929923944478) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 1071947978161569825) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 1071965570347876402) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056895)) (node (node (lf 8117288054694580748428) (lf 9371873826633658515502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107132035269) (lf 1157552661139882058) (lf 128107132035269) (lf 128107132035269)) (lf 1876163) (lf 3375457)) (node (node (lf 12684992653) (lf 9150512912042392404040) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 9002902897670079692812) (lf 7583965263) (lf 7583965263)) (lf 1144045712696787118) (lf 6862963493724590800912)) (node (node (lf 3825639449) (lf 891789696731193356) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 8560181047596826542106) (lf 1761367) (lf 1761367)) (lf 66528440295513) (lf 8043699236229295472668)))) (node (node (node (node (lf 11342651537) (lf 8855211861385427648542) (lf 11342651537) (lf 11342651537)) (node (lf 67624193450011) (lf 747686059164614682) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 909818389160411174) (lf 8120901719) (lf 8120901719)) (lf 140204713140459)) (node (node (lf 954862087519273109) (lf 8855401018067335692328) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105505) (lf 130849266090017) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 8560181070686570725444) (lf 14832738461) (lf 14832738461)) (lf 3408153)) (node (node (lf 1319065) (lf 9150485880549023481910) (lf 1319065) (lf 1319065)) (node (lf 8634058124478159274122) (lf 1126030759531855982) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136904835899593) (lf 3391869)) (node (node (lf 3288702993) (lf 9372026965513663807564) (lf 3288702993) (lf 3288702993)) (node (lf 5772050515) (lf 7305658332095684329492) (lf 5772050515) (lf 5772050515)) (lf 68727597867061) (lf 8043618169236979400728))) (node (node (node (lf 24740957921293) (lf 8043600158137004769310) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074909) (lf 1044919782924886042) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 7748524314949199642662) (lf 16711884953) (lf 16711884953)) (lf 8389615677)) (node (node (lf 1515673) (lf 9371783753541599313964) (lf 1515673) (lf 1515673)) (node (lf 1026932878649893058) (lf 1071964470836232225) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038159) (lf 7748542346939895201862) (lf 14967038159) (lf 14967038159)) (lf 3359023)) (node (node (lf 11678318759) (lf 8043699252721969889338) (lf 11678318759) (lf 11678318759)) (node (lf 121509793800333) (lf 747674507313201164) (lf 121509793800333) (lf 121509793800333)) (lf 8389533773) (lf 1116999920441557020)) (node (node (lf 3892740147) (lf 9298140915524447191126) (lf 3892740147) (lf 3892740147)) (node (lf 64327135158341) (lf 747682203894595610) (lf 64327135158341) (lf 64327135158341)) (lf 139104664330421) (lf 8855148809891132719132))) (node (node (node (lf 918828892453732493) (lf 9298077834343338311710) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341883) (lf 1157532867514368038) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9224471006431507546150) (lf 121510733439179) (lf 121510733439179)) (lf 115457138711704186634747966)) (node (node (lf 981886983818403978) (lf 9150404811357684154414) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 57729259987013) (lf 1157552660871446598) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 9224444002425929318470) (lf 1810649) (lf 1810649)) (lf 3457353)) (node (node (lf 1908905) (lf 9298140900131284402234) (lf 1908905) (lf 1908905)) (node (lf 16040730831) (lf 1125976880844259340) (lf 16040730831) (lf 16040730831)) (lf 140203907735787) (lf 6346382602065745772560)) (node (node (lf 65424767508531) (lf 141300398063649) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307415701) (lf 1107970178647736346) (lf 119311307415701) (lf 119311307415701)) (lf 140204444672215) (lf 6863008536317934354460))) (node (node (node (lf 10035389090458612408332) (lf 7379517376979811090472) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 516145) (lf 1098969576328445985) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 1044946171204288562) (lf 1810525) (lf 1810525)) (lf 2105599)) (node (node (lf 1288063580436160538) (lf 9298239972726016966702) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 15638077641) (lf 1157562556744679498) (lf 15638077641) (lf 15638077641)) (lf 133056612303042) (lf 3490145)) (node (node (lf 7449485359) (lf 9150548940839411433544) (lf 7449485359) (lf 7449485359)) (node (lf 5436448785) (lf 9002920912068589207564) (lf 5436448785) (lf 5436448785)) (lf 7584161841) (lf 9297933711458680799248)) (node (node (lf 8120639513) (lf 1157552656979132428) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9224263834251578359834) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445145505848) (lf 8043735265026314502172)))) (node (node (node (node (lf 11275534480) (lf 7600842271570151194654) (lf 11275534480) (lf 11275534480)) (node (lf 8254873627) (lf 882790193923629082) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 1098969576328544294) (lf 5973385241) (lf 5973385241)) (lf 140204578660539)) (node (node (lf 14429708441) (lf 9298140890235679752232) (lf 14429708441) (lf 14429708441)) (node (lf 1663171) (lf 141304022384690) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 9224263857341322543172) (lf 6376087583) (lf 6376087583)) (lf 3522841)) (node (node (lf 15369412777) (lf 8855401025763917086774) (lf 15369412777) (lf 15369412777)) (node (lf 42336231399437) (lf 1126035157578367094) (lf 42336231399437) (lf 42336231399437)) (lf 136905372803241) (lf 3506557)) (node (node (lf 11879702701) (lf 9150548944137946316878) (lf 11879702701) (lf 11879702701)) (node (lf 133605361361107) (lf 909808493555761172) (lf 133605361361107) (lf 133605361361107)) (lf 68177774944308) (lf 6198817663272125448220))) (node (node (node (lf 24191134990349) (lf 7527109338470707314718) (lf 24191134990349) (lf 24191134990349)) (node (lf 8389107741) (lf 1071945232335880218) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 9224263840848648126502) (lf 67626206978075) (lf 67626206978075)) (lf 139105067245789)) (node (node (lf 32437673631771) (lf 8855355984270085161004) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 1157559257807093828) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 9076707920249398837318) (lf 778329) (lf 778329)) (lf 3359035)) (node (node (lf 10920940896786848227366) (lf 8043708259921224646714) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 990906280989720716) (lf 7748380185467472363532) (lf 990906280989720716) (lf 990906280989720716)) (lf 8322416716) (lf 1080971123556745246)) (node (node (lf 64325524299827) (lf 9372026971011221946454) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 7748380193164053757978) (lf 64327672045637) (lf 64327672045637)) (lf 9150688575524852891828) (lf 6862945485923151052828))) (node (node (node (lf 13892837515) (lf 9298086841542593069086) (lf 13892837515) (lf 13892837515)) (node (lf 4228243487) (lf 1157533967026012198) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 1044942872669356082) (lf 122610245066955) (lf 122610245066955)) (lf 140204578889967)) (node (node (lf 85837127537679366701088780) (lf 8043618181331607306286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101460473106039095364) (lf 1107994367903711265) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777873) (lf 9002956974950468698186) (lf 1777873) (lf 1777873)) (lf 3539279)) (node (node (lf 475180) (lf 9372026955618059157562) (lf 475180) (lf 475180)) (node (lf 14966972619) (lf 8560172032700990390284) (lf 14966972619) (lf 14966972619)) (lf 132507191861423) (lf 6862900443329807499280)) (node (node (lf 65425170161703) (lf 141303753916449) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206549) (lf 7748515301152875118618) (lf 134705007206549) (lf 134705007206549)) (lf 140204310192311) (lf 7822257242551085383708))) (node (node (node (lf 1712273) (lf 9297996775047603634216) (lf 1712273) (lf 1712273)) (node (lf 1564861) (lf 1125991177113255974) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1126010965704917042) (lf 6241869853) (lf 6241869853)) (lf 3416479)) (node (node (lf 1302683) (lf 9297996781644673400884) (lf 1302683) (lf 1302683)) (node (lf 50033081294923) (lf 1157559258746617938) (lf 50033081294923) (lf 50033081294923)) (lf 16443547845) (lf 3457393)) (node (node (lf 11142328850567662002214) (lf 9372026963314640552008) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027448525) (lf 9224317869750525509644) (lf 14027448525) (lf 14027448525)) (lf 132507191877809) (lf 9298239956233342550032)) (node (node (lf 12416622761) (lf 1157562552583929868) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 9076707896060143026202) (lf 135804250415303) (lf 135804250415303)) (lf 9445854497302812360888) (lf 9150566931048665137180)))) (node (node (node (node (lf 109962438312080) (lf 7527082316872943042590) (lf 109962438312080) (lf 109962438312080)) (node (lf 104466222637210) (lf 891797393312587802) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 7453367402570055188518) (lf 14564384981) (lf 14564384981)) (lf 9372081034555501002938)) (node (node (lf 14362591384) (lf 9372062974519473537064) (lf 14362591384) (lf 14362591384)) (node (lf 46184589230149) (lf 1157533969039278148) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604047) (lf 8781596042767016542276) (lf 8523604047) (lf 8523604047)) (lf 3522845)) (node (node (lf 15302295720) (lf 9298276005921082507318) (lf 15302295720) (lf 15302295720)) (node (lf 6241755205) (lf 6125012663782550487052) (lf 6241755205) (lf 6241755205)) (lf 1117024664621449384) (lf 3408255)) (node (node (lf 11879686313) (lf 9372026966613175435342) (lf 11879686313) (lf 11879686313)) (node (lf 1089988771796639938) (lf 7305793440084505690132) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 139104664576181) (lf 6715326497336932417564))) (node (node (node (lf 95118293049483) (lf 8043618172535514284062) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058221) (lf 1107974029354909722) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 9076707902657212792870) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 49481915793435) (lf 8855364991469339918380) (lf 49481915793435) (lf 49481915793435)) (node (lf 47284235075655) (lf 909835981346619425) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056857) (lf 9002956972751445442630) (lf 1056857) (lf 1056857)) (lf 3408193)) (node (node (lf 1384615) (lf 8043735281518988918842) (lf 1384615) (lf 1384615)) (node (lf 52232104534087) (lf 9076545758776975998988) (lf 52232104534087) (lf 52232104534087)) (lf 1957999) (lf 918844288233209928)) (node (node (lf 12416622741) (lf 9298276025712291807322) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400518164) (lf 9076545766473557393434) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827109511223) (lf 8043555121041219354652))) (node (node (node (lf 113260302041226) (lf 9150566932148176764958) (lf 113260302041226) (lf 113260302041226)) (node (lf 12819325103) (lf 1157540564095877158) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 1126007667169984562) (lf 138003407855819) (lf 138003407855819)) (lf 9445881521099733975230)) (node (node (lf 86322065875085) (lf 8855355985369596788782) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595147973) (lf 1157562556476244038) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 9224416987425234813010) (lf 1712289) (lf 1712289)) (lf 3359067)) (node (node (lf 401453) (lf 8855355999663247949896) (lf 401453) (lf 401453)) (node (lf 16040845519) (lf 7453376395475658784780) (lf 16040845519) (lf 16040845519)) (lf 1144046262788374734) (lf 9150296708473952649232)) (node (node (lf 16577388711) (lf 725164211797442572) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406036) (lf 9076680874462378754074) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144050661371592886) (lf 9150422815860589019164))) (node (node (node (lf 46732801155093) (lf 7896107275837910876200) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548465) (lf 107760797122610) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1126015363751493682) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 1826975) (lf 8855364995867386429492) (lf 1826975) (lf 1826975)) (node (lf 6040436811) (lf 1157559260223012968) (lf 6040436811) (lf 6040436811)) (lf 66528037642313) (lf 3375481)) (node (node (lf 12819226791) (lf 9298086866831360507980) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 9003083041655174840332) (lf 14027432137) (lf 14027432137)) (lf 16846332147) (lf 6862891440528599253016)) (node (node (lf 16711622825) (lf 891801246838079508) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 9224317877447106904090) (lf 135804116164807) (lf 135804116164807)) (lf 2056315) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 1589386) (lf 6862963501421172195358) (lf 1589386) (lf 1589386)) (node (lf 4228341811) (lf 1157559254585868308) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061571270) (lf 9224470999834437779482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68177976049722)) (node (node (lf 117110136348821) (lf 9298077839840896450600) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105529) (lf 115459526115378) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 1126035154961088562) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 270353) (lf 9297996782744185028662) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 1099009159620100206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 65978214719528) (lf 3506553)) (node (node (lf 3288719377) (lf 9298140910026889052236) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 7453178241490100633620) (lf 1728595) (lf 1728595)) (lf 1126035163149394130) (lf 8855148807692109463576))) (node (node (node (lf 1663115) (lf 9150395795362336374814) (lf 1663115) (lf 1663115)) (node (lf 4094124077) (lf 1157536165243994138) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9076680881059448520742) (lf 16711885013) (lf 16711885013)) (lf 8389615733)) (node (node (lf 1261056277933719577) (lf 7527109346167288709164) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 125907840344261) (lf 945863682545041476) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 9224416979728653418564) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 29689901285415) (lf 8855337977568157040698) (lf 29689901285415) (lf 29689901285415)) (node (lf 112713566560397) (lf 8559982881516640485388) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819) (lf 878288799225069596)) (node (node (lf 32439284441139) (lf 9298276022413756923988) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 9224263830953043476500) (lf 64327403610195) (lf 64327403610195)) (lf 136905641074869) (lf 7822131141761518780444))) (node (node (node (lf 918820095555379338) (lf 8043681222930297585694) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228341815) (lf 882796790993436705) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 9003056034351061729318) (lf 67626072629275) (lf 67626072629275)) (lf 69826975227999)) (node (node (lf 837756402579759242) (lf 9372062976718496792620) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117661570228418) (lf 945864784204152902) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 9224416980828165046342) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 15637815465) (lf 9371909862027747311674) (lf 15637815465) (lf 15637815465)) (node (lf 14027448523) (lf 945832893065084940) (lf 14027448523) (lf 14027448523)) (lf 69276749652046) (lf 1144052856904466556)) (node (node (lf 1098981675520925844) (lf 9372081032898448162936) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319301) (lf 945840589646479386) (lf 134704470319301) (lf 134704470319301)) (lf 65978684325942) (lf 8043564128240474112028))) (node (node (node (lf 1225023081257508876) (lf 9372026940224896368670) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 17114325175) (lf 1071947981584711718) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 1098987168514752562) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056893)) (node (node (lf 8117414157133615939732) (lf 9150548926545760272430) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027399365) (lf 1157555959674814538) (lf 14027399365) (lf 14027399365)) (lf 1990891) (lf 3408225)) (node (node (lf 103365905588364) (lf 8855392028460266979400) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 9076689873965052117004) (lf 5436465169) (lf 5436465169)) (lf 1974385) (lf 7527046280379342618640)) (node (node (lf 8120639541) (lf 891789700690919436) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 8781541976481743814682) (lf 65426915254355) (lf 65426915254355)) (lf 66528440295481) (lf 8855355975473992138780)))) (node (node (node (node (lf 13490135185) (lf 9297933719155262193694) (lf 13490135185) (lf 13490135185)) (node (lf 3959840795) (lf 747682209196195866) (lf 3959840795) (lf 3959840795)) (node (lf 5973401625) (lf 945847186716246054) (lf 5973401625) (lf 5973401625)) (lf 140204578857179)) (node (node (lf 116560313385109) (lf 9150548923247225389096) (lf 116560313385109) (lf 116560313385109)) (node (lf 9445588753034933305504) (lf 141303216980018) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 8781541999571487998020) (lf 6376087639) (lf 6376087639)) (lf 3424537)) (node (node (lf 1319057) (lf 9371864823832450269238) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1157562559160598638) (lf 1679437) (lf 1679437)) (lf 136904835899561) (lf 3416479)) (node (node (lf 3288670225) (lf 9298276018015710412876) (lf 3288670225) (lf 3288670225)) (node (lf 6040485971) (lf 7453232284685629177876) (lf 6040485971) (lf 6040485971)) (lf 66528305913909) (lf 9298239960631389061144))) (node (node (node (lf 42333143965709) (lf 8855256897381701435422) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107765) (lf 1044923634571608090) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 8560181054193896308774) (lf 1794139) (lf 1794139)) (lf 8389566557)) (node (node (lf 1777817) (lf 7527172396562072010796) (lf 1777817) (lf 1777817)) (node (lf 1026937276696404162) (lf 1071964474259128388) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587351) (lf 8560199086184591867974) (lf 17114587351) (lf 17114587351)) (lf 3391797)) (node (node (lf 12215189671) (lf 8855355991966666555450) (lf 12215189671) (lf 12215189671)) (node (lf 990906280989769924) (lf 7231871351402665394188) (lf 990906280989769924) (lf 990906280989769924)) (lf 8389533741) (lf 878304192522305566)) (node (node (lf 3892756531) (lf 9371927891819419615318) (lf 3892756531) (lf 3892756531)) (node (lf 46734814781461) (lf 7231871359099246788634) (lf 46734814781461) (lf 46734814781461)) (lf 9298276040563618513108) (lf 9150296715071022415900))) (node (node (node (lf 11745239179) (lf 8043708244528061857822) (lf 11745239179) (lf 11745239179)) (node (lf 4228309039) (lf 891803990382395425) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 891820483057057842) (lf 138003542139091) (lf 138003542139091)) (lf 115457138711704186634616894)) (node (node (lf 981886983952621706) (lf 9297978763947629002798) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 57729796874311) (lf 1157555959406379078) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810641) (lf 9076897071433748742214) (lf 1810641) (lf 1810641)) (lf 3359055)) (node (node (lf 3959808045) (lf 9371927876426256826426) (lf 3959808045) (lf 3959808045)) (node (lf 131405532717255) (lf 7305793435686459179020) (lf 131405532717255) (lf 131405532717255)) (lf 132507192090799) (lf 6862891436130552741904)) (node (node (lf 65424767508519) (lf 141300800765985) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 1125984577425653786) (lf 134704738771093) (lf 134704738771093)) (lf 140204444672183) (lf 7379535384781250838556))) (node (node (node (lf 1187981) (lf 8855256902879259574312) (lf 1187981) (lf 1187981)) (node (lf 1056831) (lf 1098969579348983846) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 1071967769371164722) (lf 6241869909) (lf 6241869909)) (lf 2105597)) (node (node (lf 1288081172622204954) (lf 9372026949020989390894) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 15638143177) (lf 1157552661676752978) (lf 15638143177) (lf 15638143177)) (lf 16443580645) (lf 3514795)) (node (node (lf 4228243495) (lf 9371909869724328706120) (lf 4228243495) (lf 4228243495)) (node (lf 7583965257) (lf 9224281840953506480140) (lf 7583965257) (lf 7583965257)) (lf 111225898279995991730552880) (lf 9371720687753653223440)) (node (node (lf 12416639157) (lf 1157555955514064908) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822150) (lf 7748542322750639390746) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 113643749955257345633878072) (lf 8043744272225569259548)))) (node (node (node (node (lf 13423018128) (lf 8043564129339985739806) (lf 13423018128) (lf 13423018128)) (node (lf 94905178124558541550665754) (lf 882794047985975322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 1107976775717503014) (lf 8120901705) (lf 8120901705)) (lf 138004481663163)) (node (node (lf 14429905049) (lf 9371927866530652176424) (lf 14429905049) (lf 14429905049)) (node (lf 1728707) (lf 891820483057057825) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 9002920942854914785348) (lf 6376054863) (lf 6376054863)) (lf 3391773)) (node (node (lf 15369412781) (lf 9150666024534118629430) (lf 15369412781) (lf 15369412781)) (node (lf 6241755211) (lf 1157562559697469558) (lf 6241755211) (lf 6241755211)) (lf 132506789159081) (lf 3539325)) (node (node (lf 11879702697) (lf 9371909873022863589454) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 945837291111596052) (lf 133605361377491) (lf 133605361377491)) (lf 65978550091828) (lf 6346391615862070296604))) (node (node (node (lf 41784394776589) (lf 7600896314765679738910) (lf 41784394776589) (lf 41784394776589)) (node (lf 12685107381) (lf 1157555956453589018) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 7748542329347709157414) (lf 52232909905995) (lf 52232909905995)) (lf 139105067245757)) (node (node (lf 50029859676187) (lf 9150503889449974857772) (lf 50029859676187) (lf 50029859676187)) (node (lf 5302198343) (lf 1107993271278157892) (lf 5302198343) (lf 5302198343)) (node (lf 778321) (lf 9224281872839343685702) (lf 778321) (lf 778321)) (lf 3391803)) (node (node (lf 1333122668064800809) (lf 8855364999165921312826) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1695823) (lf 8560036924712169029644) (lf 1695823) (lf 1695823)) (lf 8322416684) (lf 1135014319085289502)) (node (node (lf 64324987412501) (lf 9298276023513268551766) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 8560036932408750424090) (lf 51132995510293) (lf 51132995510293)) (lf 9298276040562678857908) (lf 8043537106642709839900))) (node (node (node (lf 13892968587) (lf 8043735266125826129950) (lf 13892968587) (lf 13892968587)) (node (lf 8523341871) (lf 909818394999078950) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 1071964470836232242) (lf 138003676356819) (lf 138003676356819)) (lf 140204578824415)) (node (node (lf 85837127663781805736280084) (lf 8855274920576303972398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098593321028) (lf 1107994368642302022) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105561) (lf 9224317903835385970762) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 475182) (lf 9298276008120105762874) (lf 475182) (lf 475182)) (node (lf 16040714443) (lf 8781532961585907662860) (lf 16040714443) (lf 16040714443)) (lf 140203773485263) (lf 7600770206279531741200)) (node (node (lf 11437512784544570728498) (lf 137449759055994) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704470204565) (lf 8560172040397571784730) (lf 134704470204565) (lf 134704470204565)) (lf 1144050661371822294) (lf 7896044218846057807900))) (node (node (node (lf 1220629) (lf 9371783751342576058408) (lf 1220629) (lf 1220629)) (node (lf 1564833) (lf 1157562554328760358) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 1044950569250865202) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 12819095707) (lf 7527172400960118521908) (lf 12819095707) (lf 12819095707)) (node (lf 49483258363979) (lf 1157560358258262098) (lf 49483258363979) (lf 49483258363979)) (lf 2007269) (lf 3482023)) (node (node (lf 11879702695) (lf 9372062992111659581512) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 8781695091172493295628) (lf 14027448521) (lf 14027448521)) (lf 1153054011731607728) (lf 9372026932528314974224)) (node (node (lf 12416622745) (lf 725164212334313492) (lf 12416622745) (lf 12416622745)) (node (lf 14564384967) (lf 8560235090792355086362) (lf 14564384967) (lf 14564384967)) (lf 9445854497302812229816) (lf 9298140883638609985564)))) (node (node (node (node (lf 1155211) (lf 7600869293167915466782) (lf 1155211) (lf 1155211)) (node (lf 137451705696443) (lf 891801247240732698) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 7748515307749944885286) (lf 14564384969) (lf 14564384969)) (lf 9372081034554964132026)) (node (node (lf 14362787992) (lf 9372080988917983051816) (lf 14362787992) (lf 14362787992)) (node (lf 5100863557) (lf 909834887673495620) (lf 5100863557) (lf 5100863557)) (node (lf 6375989279) (lf 9002956971651933814852) (lf 6375989279) (lf 6375989279)) (lf 3359007)) (node (node (lf 15302295724) (lf 9372062982216054931510) (lf 15302295724) (lf 15302295724)) (node (lf 5167947789) (lf 693631311784656908) (lf 5167947789) (lf 5167947789)) (lf 1080992018976014504) (lf 3441023)) (node (node (lf 11879686289) (lf 9372062995410194464846) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970819895490) (lf 7453376399873705295892) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 139104933028069) (lf 6862900449926877265948))) (node (node (node (lf 112711552835723) (lf 8855274911780210950174) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058205) (lf 1157560354500165658) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 8560235097389424853030) (lf 67626341195803) (lf 67626341195803)) (lf 69827243729007)) (node (node (lf 49481915809819) (lf 9371873825534146887724) (lf 49481915809819) (lf 49481915809819)) (node (lf 118211393167559) (lf 909835987185123398) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 9076743949046417866822) (lf 729121) (lf 729121)) (lf 3440961)) (node (node (lf 15637749927) (lf 8855392020763685584954) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556295) (lf 9224119711366920847372) (lf 61028197556295) (lf 61028197556295)) (lf 69826572574799) (lf 1144026468625399884)) (node (node (lf 16443187381) (lf 9372063002007264231514) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 9224119719063502241818) (lf 119311307530437) (lf 119311307530437)) (lf 66528440148023) (lf 9297933718055750565916))) (node (node (node (lf 113261375783050) (lf 9298140884738121613342) (lf 113261375783050) (lf 113261375783050)) (node (lf 12819325087) (lf 1044926379994693665) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 909835981346619442) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099197104318)) (node (node (lf 103914386186389) (lf 9298077843139431333934) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490512069) (lf 945866983227408458) (lf 13490512069) (lf 13490512069)) (node (lf 9445732885817342951584) (lf 9003083080138081812562) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473755)) (node (node (lf 499757) (lf 9150503904843137646664) (lf 499757) (lf 499757)) (node (lf 8781650092566125297862) (lf 7748524300655548481548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144046262788374702) (lf 9297870661063897497616)) (node (node (lf 1107989974287311014) (lf 1157509776025010188) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9002984002601856041108) (lf 9224254827052323602458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144050111280234678) (lf 9297996768450533867548))) (node (node (node (lf 46732801187861) (lf 8043681228427855724584) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548449) (lf 141300398063666) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1071984262045827122) (lf 14832853205) (lf 14832853205)) (lf 3358983)) (node (node (lf 1318945) (lf 8855419039062914973748) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1157560359734657128) (lf 129206509478091) (lf 129206509478091)) (lf 66528037642281) (lf 3408249)) (node (node (lf 131404458746023) (lf 8855392030659290234956) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 9224470992137856385036) (lf 16174948557) (lf 16174948557)) (lf 16443662547) (lf 8043483061248158040088)) (node (node (lf 1531963) (lf 909815645347594260) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 8781695098869074690074) (lf 14430134471) (lf 14430134471)) (lf 69827377979483) (lf 9372062967922403770396))))) (node (node (node (node (node (lf 581671) (lf 7527046288075924013086) (lf 581671) (lf 581671)) (node (lf 4228341787) (lf 1107974028952256532) (lf 4228341787) (lf 4228341787)) (node (lf 5973401685) (lf 882796790993535014) (lf 5973401685) (lf 5973401685)) (lf 69277487677498)) (node (node (lf 98966516727957) (lf 8855364989270316662824) (lf 98966516727957) (lf 98966516727957)) (node (lf 1450145) (lf 141301337702450) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 7453376426261984362564) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 1319071) (lf 7896107283534492270646) (lf 1319071) (lf 1319071)) (node (lf 8634004080183119200394) (lf 1157559260625666158) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 61579698176040) (lf 3539321)) (node (node (lf 7583703087) (lf 9150666036628746534988) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 747678905359712276) (lf 50033618231379) (lf 50033618231379)) (lf 2007157) (lf 9150296712871999160344))) (node (node (node (lf 13624369291) (lf 9297969747952281223198) (lf 13624369291) (lf 13624369291)) (node (lf 4094124061) (lf 945844442769276954) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9224254833649393369126) (lf 14564368537) (lf 14564368537)) (lf 68727732084797)) (node (node (lf 10330573028833030774804) (lf 8043618180232095678508) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 125908377215173) (lf 1157540566109143108) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 9003083072441500418116) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 100617059377319) (lf 9298059835337991585850) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 8781343810401557757964) (lf 121509793849485) (lf 121509793849485)) (lf 16846250187) (lf 878304192388087836)) (node (node (lf 31889461510195) (lf 9372081013107238862932) (lf 31889461510195) (lf 31889461510195)) (node (lf 51132995625029) (lf 8781695095570539806740) (lf 51132995625029) (lf 51132995625029)) (lf 139104664461525) (lf 7895918118056491204636))) (node (node (node (lf 918828891648401546) (lf 8043699237328807100446) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228341807) (lf 882796797234806822) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 9003083055948826001446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 69826975227967)) (node (node (lf 981871590655615114) (lf 9372080991117006307372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1646665) (lf 945864782056669254) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 9003083073541012045894) (lf 2105567) (lf 2105567)) (lf 3408201)) (node (node (lf 1515689) (lf 8855419042361449857082) (lf 1515689) (lf 1515689)) (node (lf 131405666967751) (lf 1044912086343630860) (lf 131405666967751) (lf 131405666967751)) (lf 69276749652014) (lf 6346364587667236257808)) (node (node (lf 1499191) (lf 88520619204628) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1044919782925025306) (lf 117112149942421) (lf 117112149942421)) (lf 69277219209270) (lf 6862999529118679597084))) (node (node (node (lf 10035389090458612408332) (lf 9298275992726942973982) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819226783) (lf 1071947979437228070) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 1126008766681628722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056889)) (node (node (lf 8117414157133615939724) (lf 9371909855430677545006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270277) (lf 1157559258209747018) (lf 14564270277) (lf 14564270277)) (lf 1925315) (lf 3440993)) (node (node (lf 1433647) (lf 9298113886230101524552) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 9224263826554996965388) (lf 5436448841) (lf 5436448841)) (lf 7584211049) (lf 7822194185559232315408)) (node (node (lf 3825541145) (lf 1157533965281181708) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 9002902905366661087258) (lf 65426915254343) (lf 65426915254343)) (lf 66528306077785) (lf 9298077833243826683932)))) (node (node (node (node (lf 13490266257) (lf 9371720695450234617886) (lf 13490266257) (lf 13490266257)) (node (lf 8254873651) (lf 88521021210650) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 1044926379994791974) (lf 5973385289) (lf 5973385289)) (lf 140204578857147)) (node (node (lf 116560313417877) (lf 8855419032465845207080) (lf 116560313417877) (lf 116560313417877)) (node (lf 1614019) (lf 141303619682354) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 9002902928456405270596) (lf 6376087631) (lf 6376087631)) (lf 3473689)) (node (node (lf 12148121769) (lf 7896134305132256542774) (lf 12148121769) (lf 12148121769)) (node (lf 5436448843) (lf 1157560360539963508) (lf 5436448843) (lf 5436448843)) (lf 128108474212521) (lf 3441021)) (node (node (lf 7583703081) (lf 9372081008709192351820) (lf 7583703081) (lf 7583703081)) (node (lf 6040502355) (lf 882786895388885012) (lf 6040502355) (lf 6040502355)) (lf 68727329169461) (lf 9372026936926361485336))) (node (node (node (lf 42334217707533) (lf 9297978755151535980574) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009373) (lf 1157552657918656538) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 8781541983078813581350) (lf 51133398278219) (lf 51133398278219)) (lf 8389566525)) (node (node (lf 14563877013) (lf 7600977387255553949740) (lf 14563877013) (lf 14563877013)) (node (lf 1026937276964839618) (lf 1071964472111644740) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587343) (lf 8781560015069509140550) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 12215238823) (lf 9150503897146556252218) (lf 12215238823) (lf 12215238823)) (node (lf 8117504253868195217548) (lf 7305658327697637818380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7583932461) (lf 927848736225869854)) (node (node (lf 1482805) (lf 9150666042126304673878) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 7305658335394219212826) (lf 64327135158293) (lf 64327135158293)) (lf 9298276040563618513076) (lf 9297870667660967264284))) (node (node (node (lf 13892722827) (lf 8855364983772758523934) (lf 13892722827) (lf 13892722827)) (node (lf 4228309023) (lf 891803996489564198) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 909834881834975282) (lf 138003542139083) (lf 138003542139083)) (lf 115457138711704186097745982)) (node (node (lf 1286173) (lf 9371765740242601426990) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 1098987171535028294) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105565) (lf 9224471024023693590598) (lf 2105565) (lf 2105565)) (lf 3457359)) (node (node (lf 3892690988) (lf 9150666026733141884986) (lf 3892690988) (lf 3892690988)) (node (lf 13893198023) (lf 7453367388276404027404) (lf 13893198023) (lf 13893198023)) (lf 140203907735759) (lf 8043483056850111528976)) (node (node (lf 65425170161715) (lf 141303216980001) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206597) (lf 7305793443383040573466) (lf 134705007206597) (lf 134705007206597)) (lf 136905775308983) (lf 7527109337371195686940))) (node (node (node (lf 11879456909) (lf 9150404808059149271080) (lf 11879456909) (lf 11879456909)) (node (lf 466993) (lf 1157559255793827878) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1098989367538040882) (lf 6241869901) (lf 6241869901)) (lf 2105593)) (node (node (lf 10551960982613844549658) (lf 9372062977818008420398) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8560262142083443769540) (lf 1071972170840522834) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241477) (lf 3539297)) (node (node (lf 7449468967) (lf 8855419050058031251528) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 8560235083095773691916) (lf 5436416017) (lf 5436416017)) (lf 132507192074449) (lf 8043618164838932889616)) (node (node (lf 12416639145) (lf 1157559254048997388) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 8560199061995336056858) (lf 119311441748167) (lf 119311441748167)) (lf 136905775554793) (lf 8855401011470265925660)))) (node (node (node (node (lf 13423149200) (lf 8855220868584682405918) (lf 13423149200) (lf 13423149200)) (node (lf 138001394393243) (lf 882790198017556506) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 1125991174495420454) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501134042)) (node (node (lf 14429905055) (lf 9298239969427482083368) (lf 14429905055) (lf 14429905055)) (node (lf 1613893) (lf 891820489163980868) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9224281871739832057924) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 12081004712) (lf 9298239977124063477814) (lf 12081004712) (lf 12081004712)) (node (lf 5167996941) (lf 6124985642184786214924) (lf 5167996941) (lf 5167996941)) (lf 136904835670185) (lf 3359103)) (node (node (lf 11879702673) (lf 9150666037728258162766) (lf 11879702673) (lf 11879702673)) (node (lf 8929206034056162730178) (lf 1071938082557018132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 68177573347380) (lf 6420178592157042720796))) (node (node (node (lf 41784394874893) (lf 7822257243650597011486) (lf 41784394874893) (lf 41784394874893)) (node (lf 12685107373) (lf 1098966830100152346) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 8560199068592405823526) (lf 67626341195859) (lf 67626341195859)) (lf 1153060609606779068)) (node (node (lf 50031738724379) (lf 9298077842039919706156) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839069255) (lf 1157560357318737988) (lf 5839069255) (lf 5839069255)) (node (lf 778273) (lf 8560235114981610897478) (lf 778273) (lf 778273)) (lf 3506491)) (node (node (lf 11879653543) (lf 9298086856935755857978) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139655) (lf 8781397853597086302220) (lf 44535523139655) (lf 44535523139655)) (lf 7516815404) (lf 1144021519950659638)) (node (node (lf 11363716799950966136882) (lf 9150666044325327929434) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135043605) (lf 8781397861293667696666) (lf 64327135043605) (lf 64327135043605)) (lf 2023543) (lf 6862963500321660567580))) (node (node (node (lf 13892968607) (lf 8043744273325080887326) (lf 13892968607) (lf 13892968607)) (node (lf 8523341855) (lf 1157536166049300518) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1098986069003108402) (lf 138003676356811) (lf 138003676356811)) (lf 140204578824383)) (node (node (lf 85837127663781805736280076) (lf 9297996778346138517550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 1157560357452955718) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 9224471026222716846154) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 1417261) (lf 9372062984415078187066) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 9002893890470824935436) (lf 14966972615) (lf 14966972615)) (lf 140203773485231) (lf 8043492064049366286352)) (node (node (lf 11437512784544570728486) (lf 1157506477490077708) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9003002018649834406084) (lf 8781532969282489057306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371822262) (lf 8043618171436002656284))) (node (node (node (lf 29139004497941) (lf 7527172394363048755240) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105535) (lf 107756703334433) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 1071972167417741362) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 12819095707) (lf 8855355988668131672116) (lf 12819095707) (lf 12819095707)) (node (lf 5235114059) (lf 1157562557281550418) (lf 5235114059) (lf 5235114059)) (lf 1876165) (lf 3506545)) (node (node (lf 131403519221927) (lf 9372081006510169096264) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 9076842996352382992396) (lf 16174948559) (lf 16174948559)) (lf 1153054011328954544) (lf 9372080975723843518480)) (node (node (lf 16711622837) (lf 747686058761961492) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 8781596019677272358938) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302006923448) (lf 9371927859933582409756)))) (node (node (node (node (lf 10403029131) (lf 7822230222052832739358) (lf 10403029131) (lf 10403029131)) (node (lf 1126004373065261210) (lf 891797397272313882) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 8560172046994641551398) (lf 16711885015) (lf 16711885015)) (lf 9298289549712696230074)) (node (node (lf 117659959279768) (lf 8855220876281263800364) (lf 117659959279768) (lf 117659959279768)) (node (lf 5637734469) (lf 1157536168062566468) (lf 5637734469) (lf 5637734469)) (node (lf 8523603999) (lf 9076743947946906239044) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 7231817308207136849932) (lf 114912724082885) (lf 114912724082885)) (lf 1117020815994978472) (lf 3473791)) (node (node (lf 16174686381) (lf 9372081009808703979598) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954113218) (lf 7748524305053594992660) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139104933028053) (lf 7379409283991684235292))) (node (node (node (lf 112711552868493) (lf 9150422816960100646942) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091061) (lf 1125988427864424474) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 8781596026274342125606) (lf 67626072694859) (lf 67626072694859)) (lf 69827243728959)) (node (node (lf 102815008792731) (lf 8855419034664868462636) (lf 102815008792731) (lf 102815008792731)) (node (lf 963883583378350274) (lf 909835985037639750) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 9224317901636362715206) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473729)) (node (node (lf 128104984289447) (lf 8043744288718243676218) (lf 128104984289447) (lf 128104984289447)) (node (lf 61029271330891) (lf 882782497342373900) (lf 61029271330891) (lf 61029271330891)) (lf 69826572574767) (lf 1080977173353726030)) (node (node (lf 12685058197) (lf 9298276037806919712880) (lf 12685058197) (lf 12685058197)) (node (lf 119311307530389) (lf 882790193923768346) (lf 119311307530389) (lf 119311307530389)) (lf 69826975031351) (lf 9371720694350722990108))) (node (node (node (lf 113261375897744) (lf 9371927861033094037534) (lf 113261375897744) (lf 113261375897744)) (node (lf 17114325179) (lf 1044926381672955942) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 945864778902454322) (lf 138003407855771) (lf 138003407855771)) (lf 9445881518900173848766)) (node (node (lf 121506572230805) (lf 9150512897748741242926) (lf 121506572230805) (lf 121506572230805)) (node (lf 128107132035271) (lf 1157540566511796298) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 9224471030620763357266) (lf 1925349) (lf 1925349)) (lf 3490139)) (node (node (lf 368653) (lf 9298077857433082495048) (lf 368653) (lf 368653)) (node (lf 5436465229) (lf 8560181039900245147660) (lf 5436465229) (lf 5436465229)) (lf 1080995317913600174) (lf 9371657637358869921808)) (node (node (lf 3825655833) (lf 882794047046451212) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 7453376403172240179226) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929) (lf 9371783744745506291740))) (node (node (node (lf 46182978256917) (lf 9371846801737359360040) (lf 46182978256917) (lf 46182978256917)) (node (lf 2105533) (lf 141300532297778) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1099009158747635762) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 270367) (lf 9372026952319524274228) (lf 270367) (lf 270367)) (node (lf 129207314784459) (lf 1126027460996972648) (lf 129207314784459) (lf 129207314784459)) (lf 62129453998121) (lf 3424633)) (node (node (lf 16040452263) (lf 8855401037858544992332) (lf 16040452263) (lf 16040452263)) (node (lf 16174948553) (lf 6125012668180596998164) (lf 16174948553) (lf 16174948553)) (lf 16846348531) (lf 6862900447727854010392)) (node (node (lf 4094124083) (lf 1157540562887917588) (lf 4094124083) (lf 4094124083)) (node (lf 16577650899) (lf 9003083049351756234778) (lf 16577650899) (lf 16577650899)) (lf 69827377979451) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 17583095846) (lf 8043555122140730982430) (lf 17583095846) (lf 17583095846)) (node (lf 8254906427) (lf 747682203089248282) (lf 8254906427) (lf 8254906427)) (node (lf 5973401673) (lf 891803990382493734) (lf 5973401673) (lf 5973401673)) (lf 140204713140467)) (node (node (lf 116558702772373) (lf 9150512894450206359592) (lf 116558702772373) (lf 116558702772373)) (node (lf 2105521) (lf 141302814277682) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 7748524331441874059332) (lf 16980353229) (lf 16980353229)) (lf 3522833)) (node (node (lf 1319069) (lf 8855337975369133785142) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 1157560360137310318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 65977744687144) (lf 3375485)) (node (node (lf 3288703017) (lf 9298239989218691383372) (lf 3288703017) (lf 3288703017)) (node (lf 49483795300435) (lf 7231871355800711905300) (lf 49483795300435) (lf 49483795300435)) (lf 68727597867093) (lf 9297870665461944008728))) (node (node (node (lf 1155085) (lf 6863008537417445982238) (lf 1155085) (lf 1155085)) (node (lf 8389107771) (lf 1157540563290570778) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 7453376409769309945894) (lf 16711885001) (lf 16711885001)) (lf 8389615709)) (node (node (lf 1253525) (lf 9297996777246626889772) (lf 1253525) (lf 1253525)) (node (lf 954875284611965122) (lf 1157552660737228868) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 9224444001326417690692) (lf 14967070879) (lf 14967070879)) (lf 3506473)) (node (node (lf 100067236446375) (lf 9371846811632964010042) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912724033677) (lf 9224065668171392303116) (lf 114912724033677) (lf 114912724033677)) (lf 137454927306954) (lf 981891931620196380)) (node (node (lf 3624304691) (lf 8855419057754612645974) (lf 3624304691) (lf 3624304691)) (node (lf 64327672045651) (lf 9076843000750429503508) (lf 64327672045651) (lf 64327672045651)) (lf 139104664461493) (lf 8043492070646436053020))) (node (node (node (lf 918828892453707914) (lf 8855355976573503766558) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228341791) (lf 882796795087323174) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 9076897053841562697766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 115457138711704186634747998)) (node (node (lf 981886983952629915) (lf 7896026214343152943150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 48933166964805) (lf 1157540566243360838) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826977) (lf 9076870049835984470086) (lf 1826977) (lf 1826977)) (lf 3424585)) (node (node (lf 15637881001) (lf 9150566947541339553850) (lf 15637881001) (lf 15637881001)) (node (lf 14027448519) (lf 1071933684510507020) (lf 14027448519) (lf 14027448519)) (lf 61580100878382) (lf 5829873768000938803216)) (node (node (lf 31339772796967) (lf 88521021857818) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 1071941381091901466) (lf 134704738771141) (lf 134704738771141)) (lf 136905775538391) (lf 8043591149838238384156))) (node (node (node (lf 1225023082331373585) (lf 9372080983420424912926) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 516153) (lf 1157555957258895398) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 945866977925742642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056881)) (node (node (lf 8117414157133615890572) (lf 9150666020136072118318) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638012101) (lf 1157560357721391178) (lf 15638012101) (lf 15638012101)) (lf 1990851) (lf 3473761)) (node (node (lf 3288719399) (lf 8855401035659521736776) (lf 3288719399) (lf 3288719399)) (node (lf 7583965261) (lf 7748542315054057996300) (lf 7583965261) (lf 7583965261)) (lf 7584161873) (lf 8043555114444149587984)) (node (node (lf 8120639529) (lf 1157536164304470028) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907539) (lf 9076689881661633511450) (lf 65427317907539) (lf 65427317907539)) (lf 113643749955258445950812216) (lf 8043708243428550230044)))) (node (node (node (node (lf 13490266265) (lf 6862972508620426952734) (lf 13490266265) (lf 13490266265)) (node (lf 67623924949019) (lf 141297579343898) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1071947978161668134) (lf 8120901717) (lf 8120901717)) (lf 140204578791643)) (node (node (lf 12282224793) (lf 9150566937645734903848) (lf 12282224793) (lf 12282224793)) (node (lf 1630403) (lf 141303753916466) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 9076689904751377694788) (lf 8523604059) (lf 8523604059)) (lf 3490073)) (node (node (lf 15369347241) (lf 9150512902146787754038) (lf 15369347241) (lf 15369347241)) (node (lf 5167996997) (lf 1157562559563251828) (lf 5167996997) (lf 5167996997)) (lf 136905372803273) (lf 3473789)) (node (node (lf 7583703057) (lf 8855392031758801862734) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 891794094777843732) (lf 120410953392339) (lf 120410953392339)) (lf 68177774944340) (lf 9372080980121890029592))) (node (node (node (lf 42334217805837) (lf 7379535385880762466334) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107757) (lf 1071941381091762202) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 9002902911963730853926) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792889672658288700)) (node (node (lf 1269787) (lf 8043699245025388494892) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1157555959272161348) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 9002920943954426413126) (lf 14966972575) (lf 14966972575)) (lf 3506487)) (node (node (lf 1384489) (lf 9298077849736501100602) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 7453232280287582666764) (lf 990906280989769868) (lf 990906280989769868)) (lf 8389238829) (lf 981891931754414110)) (node (node (lf 64325255864371) (lf 9298239994716249522262) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 7453232287984164061210) (lf 48933972254741) (lf 48933972254741)) (lf 9298276040563618382004) (lf 9371657643955939688476))) (node (node (node (lf 11745353867) (lf 9150512888952648220702) (lf 11745353867) (lf 11745353867)) (node (lf 8523341879) (lf 891803994342080550) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 945863679390810162) (lf 138003542139035) (lf 138003542139035)) (lf 115457138711701987074490430)) (node (node (lf 15944730714125) (lf 7600896323561772761134) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 1157559257941311558) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810593) (lf 9224480031222948347974) (lf 1810593) (lf 1810593)) (lf 3490127)) (node (node (lf 376876) (lf 9298239979323086733370) (lf 376876) (lf 376876)) (node (lf 131406606491851) (lf 7748515293456293724172) (lf 131406606491851) (lf 131406606491851)) (lf 140203907735727) (lf 9371648630159615164432)) (node (node (lf 65424633258023) (lf 141303619682337) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 7453367395972985421850) (lf 121510330671253) (lf 121510330671253)) (lf 140204310421719) (lf 7600896313666168111132))) (node (node (node (lf 1450129) (lf 8043618178033072422952) (lf 1450129) (lf 1450129)) (node (lf 96718788214909369626001440) (lf 1157560355305472038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1107996566926999602) (lf 8389369947) (lf 8389369947)) (lf 2105585)) (node (node (lf 1288081174635479071) (lf 8043618184630142189620) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1663051) (lf 1157555960211685458) (lf 1663051) (lf 1663051)) (lf 1908965) (lf 3375473)) (node (node (lf 7449600047) (lf 9298239987019668127816) (lf 7449600047) (lf 7449600047)) (node (lf 7583965201) (lf 8781596011980690964492) (lf 7583965201) (lf 7583965201)) (lf 132507192074417) (lf 9371783738148436525072)) (node (node (lf 16711622839) (lf 1157560353560641548) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 9002920919765170602010) (lf 14564384979) (lf 14564384979)) (lf 136905775456473) (lf 8855419025868775440412)))) (node (node (node (node (lf 13423149208) (lf 6862999530218191224862) (lf 13423149208) (lf 13423149208)) (node (lf 138001528610971) (lf 1157532866709061658) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 7305793449980110340134) (lf 8120901657) (lf 8120901657)) (lf 9372081034555501134010)) (node (node (lf 12215107736) (lf 9372026945722454507560) (lf 12215107736) (lf 12215107736)) (node (lf 46734412161093) (lf 891820487016497220) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 8560235113882099269700) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 15302230184) (lf 9372026953419035902006) (lf 15302230184) (lf 15302230184)) (node (lf 5436448837) (lf 7305577262904345001996) (lf 5436448837) (lf 5436448837)) (lf 1117024664621449416) (lf 3383707)) (node (node (lf 16174686383) (lf 9298239990318203011150) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 1098959680723894292) (lf 981902380739748034) (lf 981902380739748034)) (lf 139104664576213) (lf 6641539521041959993372))) (node (node (node (lf 95117487743115) (lf 7896044219945569435678) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685107357) (lf 1157559254988521498) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 9002920926362240368678) (lf 52232909905947) (lf 52232909905947)) (lf 1153060609204125884)) (node (node (lf 50031738740763) (lf 9371864818334892130348) (lf 50031738740763) (lf 50031738740763)) (node (lf 5839118407) (lf 1157562556342026308) (lf 5839118407) (lf 5839118407)) (node (lf 761945) (lf 8781596043866528170054) (lf 761945) (lf 761945)) (lf 3375425)) (node (node (lf 12416524455) (lf 9371873833230728282170) (lf 12416524455) (lf 12416524455)) (node (lf 61028331806795) (lf 9002758782482003574796) (lf 61028331806795) (lf 61028331806795)) (lf 8322121772) (lf 981891933633462330)) (node (node (lf 11363716799950966136852) (lf 9298239996915272777818) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400632852) (lf 9002758790178584969242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827109511255) (lf 7527046286976412385308))) (node (node (node (lf 95668115996810) (lf 8855419026968287068190) (lf 95668115996810) (lf 95668115996810)) (node (lf 12819325111) (lf 945847192018108454) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 1107993268392067122) (lf 138003676356763) (lf 138003676356763)) (lf 140204310388927)) (node (node (lf 85837127663781805736230924) (lf 9371783754641110941742) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502125765) (lf 1126008769299300422) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 8781695129655400267858) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 3288702989) (lf 9372080998813587701818) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 9224254819355742208012) (lf 16040714439) (lf 16040714439)) (lf 140203773255855) (lf 8855148803294062952464)) (node (node (lf 16577454263) (lf 693631310643806220) (lf 16577454263) (lf 16577454263)) (node (lf 8117540287063797563540) (lf 9002893898167406329882) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1117028513516011702) (lf 8855274910680699322396))) (node (node (node (lf 46731190542357) (lf 7600959370658021179432) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548473) (lf 107762944606258) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 1098993765584617522) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 1564831) (lf 9150503893848021368884) (lf 1564831) (lf 1564831)) (node (lf 6040420427) (lf 1157555961688080488) (lf 6040420427) (lf 6040420427)) (lf 1908841) (lf 3539313)) (node (node (lf 16040468655) (lf 8855365009061525962828) (lf 16040468655) (lf 16040468655)) (node (lf 14027448465) (lf 9224416948942327840780) (lf 14027448465) (lf 14027448465)) (lf 16577896691) (lf 5829873772398985314328)) (node (node (lf 12416524441) (lf 88520618557460) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 9002956948562189631514) (lf 14967038163) (lf 14967038163)) (lf 9445854496202495295672) (lf 9298239962830412316700)))) (node (node (node (node (lf 13624254603) (lf 8043591150937750011934) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261210) (lf 1157533966220705818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 8781532975879558823974) (lf 14564384921) (lf 14564384921)) (lf 9372076526007534436538)) (node (node (lf 14362787998) (lf 9297942734051098345516) (lf 14362787998) (lf 14362787998)) (node (lf 5637767237) (lf 945863679390810145) (lf 5637767237) (lf 5637767237)) (node (lf 4649007398023202455582) (lf 9224317900536851087428) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3490079)) (node (node (lf 30239724216359) (lf 7527172404258653405242) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 7305604284502109274124) (lf 114912724082829) (lf 114912724082829)) (lf 1117024664621220008) (lf 3506559)) (node (node (lf 16174686377) (lf 9298239993616737894484) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 8781541973183208931348) (lf 1744981) (lf 1744981)) (lf 139104933028021) (lf 7526983236581629083676))) (node (node (node (lf 112711552966797) (lf 9297996769550045495326) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992669) (lf 1157562553523453978) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 9002956955159259398182) (lf 50033349713947) (lf 50033349713947)) (lf 69827243663455)) (node (node (lf 120409073885339) (lf 9298140892434703007788) (lf 120409073885339) (lf 120409073885339)) (node (lf 113263121064130) (lf 1157536168196784198) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 8781695123058330501190) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 15637749927) (lf 8855401027962940342330) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879407095878) (lf 891789696731332620) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 62129856700463) (lf 1080980471888609364)) (node (node (lf 16443220149) (lf 9372063014101892137072) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 891797393312727066) (lf 121510330785989) (lf 121510330785989)) (lf 69277286588502) (lf 6715398554930970476572))) (node (node (node (lf 113261375897738) (lf 9150666011339979096094) (lf 113261375897738) (lf 113261375897738)) (node (lf 12819292335) (lf 1157552658723962918) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 1044943972181000242) (lf 138003407790235) (lf 138003407790235)) (lf 2105473)) (node (node (lf 6936696433977169445004) (lf 9298086850338686091310) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012103) (lf 1044946175029739594) (lf 15638012103) (lf 15638012103)) (node (lf 1990885) (lf 9003083092232709718120) (lf 1990885) (lf 1990885)) (lf 3539291)) (node (node (lf 11879686285) (lf 8855365006862502707272) (lf 11879686285) (lf 11879686285)) (node (lf 5436465225) (lf 8781541968785162420236) (lf 5436465225) (lf 5436465225)) (lf 1144046262788145326) (lf 6641602564839673528336)) (node (node (lf 8120639543) (lf 1157532865769537548) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834291348) (lf 7748524308352129875994) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440393833) (lf 8043681221830785957916))) (node (node (node (lf 99516339658901) (lf 8855355982071061905448) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515697) (lf 141300800766002) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1108016358136594482) (lf 16980353243) (lf 16980353243)) (lf 3408145)) (node (node (lf 270365) (lf 9372080995515052818484) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 1157562558757945448) (lf 120410282221707) (lf 120410282221707)) (lf 66527500509225) (lf 3449251)) (node (node (lf 16040583343) (lf 8855419052257054507084) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 7231817312605183361044) (lf 14027399313) (lf 14027399313)) (lf 16577880275) (lf 7600770210677578252312)) (node (node (lf 4094124059) (lf 1157552657516003348) (lf 4094124059) (lf 4094124059)) (node (lf 135804653068487) (lf 9076870025646728658970) (lf 135804653068487) (lf 135804653068487)) (lf 68727731871803) (lf 6862945487022662680606))))))
set_option maxRecDepth 524288 in
private def p25902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b140f1866b1382162432f86fb0bce1a7407f80cf01d626c4048809310c61cd412680e881d71a74334866f01fe19b44df85bb0e6a023c431849701d51b16334866d0cde26fc0f1866b1382162432f86fb0bce17ac34480a10f1a06b44ea80a7140619ac33685af09a616d437186c50cd219bc4e0847901fe26fc32f84c512160a5427883c313fa3734150897110fa00243b9836d097a0b441f382af080626c26e6c6690cde1d0439d82a90056002c3b9490b89e6242a4eacdbd014e2752050c1e301fe105c03a80a09b97040423c807501ad1a9637986a49ac319b43348d609b9319b433583c31b8f15ec2d5468b8dfe1a2a35dc6bb04dd3716462873a9b8713b428b4dc186ae157a6dfc68b0dfe1a026dec66f0cd21d0467946ad8e2e1ab26abcd5701a936ee26b84cd00460cb2347c6eb0d1d36e66da8db7059233966728a5e9b6f29440b68aca9b6b2abc0b68a489b67008c0014db18cde19a40be855a9b5f2b24570833b15ed367e0ec85d481af08c406b487d8cde19a443e84f91b3d21f6337866910fa25c2386c69b0dc119d633a86828d371c5c34d46d58e1a1b526d6c1c50b8936ae09c8d9c9b5319b433485770ba6369e1f083889b4719b43348da29b4b19b433581c109e616b26d1c4010ba53686053809a9b070ad414e48c58cde19ac3348d83118a27026cfc4ff112d367627981189b332ad41878ae690fb13ec43e48c58a5a23126c1c66f0cd214a429788c0931b0b9c15446878cf21a1a39dc6f10cd21cec67949898c2e24760fd8150922f117c516490b8cda19ac26984cd0b5a16bc2bd83d6916f13bc337866d02761462450c1490a311bc613e82870cd219bc4c4866b131a14ac0b188b68d9319d43784037850e09f4001810d002a00dc0b145b38de61b222d7c5b309be16ba1efc07307bd1cd6334866f122e19ac48e8529121614ac45087351b32360a6cdc01f0005366601d80029b2f063c1b780689b2b110c56e4d93820202926c8c70b0e11363e1db86e90df53636336866f0a311c3637f870c8d2319e43484d8b950e083457f4d89961e08345464d8793be087a6c2c0a7012d360e334866f122e19ac48e828704fa14ac0b188a09b032b6419d8b0a930319bc33689810a5226d26bfc02101953596337866d0cd235942ac4d7d87f635da6bdc021000535e60aa814e8f6b1ed411382230f751ed63da822f0fb535de14782c29aeb12f43258d530dc135ce083823704ae0a2a6b8c4ef023135be0c8816293bf007400145758cde0df42ba49dd93ba277c1454d6d898a131c1454d6b8cde15d26b4c6b904dd359e2b285469acb138c2e94d63851a0aaa6aacd5504dd35862bb85d49abf0a3c0014d5d8a46156a6adc52709d1356600e80408dfb19e437646738ce61bf26abc4bd0d261c2c37146e98e161b4a33bc6770dd212f26aac6b71aa71c5c38a4d51884e17d26a7c4ed0555353628a85f69a970a841ea4d498afa13a26a3c4f5065535161058c049a87095c10c4d41837204dc08c4d3f89ea13a2358c7170d6134f629084e8857b0a3c15e464f8cc2193a69dc66308f209bc06b86b91a731c2c3494d378cce15ac13786f10de61af269ac6630cce14ca699c4bd0db21c5c3704d3189e613a236bc7170dad1b2e38b86ca9a5f070408d499d8cde19ac334899d0a7a265a44ec66b113a236a690c28704ea148c0c04d018afe3402688c33305f12336337866d1a410bfe17f85210cde19a42ac827505fe1484335866904fa233417f83531a2134b616282c905522ad2691c5790b55344613a82ff0a4219ac33484cd098a09f46888462922719bc33684fd09fe244a690c4fd09fe26b2688c5811a4533e6290889f8cde19a42ac42ff8cd619a413e8275113e0bfc466c2190c350bfe17f8d210856227c08e828704ea2a140c08cf9151604743368669050609d42be8a8f03b605b44668d11071934ae1d4838a9a4b0f841c6491b8ace140217fcd21099a13142318d250af215f417f8af112360014563491b95de0a441a68af3039e047413a828303b60afc48d85df05be2baa48dc66f0cda19a448d89130a76243a17fc2ff146e2c3448cc20b1a310bfe26684c508c6137c17f811d04ea0a0c0ed89189a5305b40a7491988562462693c3a9053d2466336866b034e24641c548cd8cda19a40b688cd119216dc1c642ff839e2c34215838b05220e7c1d48ab5055a0bfc0014d25913e33e6335866919f1348e10c86169a43227c33586690b0233e667c86169a3f001455f4d1d960e0cec56a49198b16163448c4d1b862a0bda03ec0cf00f934660e781aa9a2f06cc0d44d1582aa0542689c01b00b534462dd8d0f8b7a23b267ec5bb133533ee19d82f8913b19bc3358cfd113933e613e82750431227e335866909c6149467d8619113e10ac08e8275050e060427282f7062a343c0b68cf89a1f33f40a74d0d861e0bda685c66d0cd20fe42e94d09841606aa683c01b1a0b01ac02d4d0385420caa680c66d0cd233fe1fe85d299fb19bc335852d0a5e23a244fca2315c605b40a9820b14fd227644f8529113933ee0fd8ce703f613940a8815d19f333cc4f54cf7819e00d267ac4e519e7006c0014cf194662b8c21f8aee99df057418a88ae99db13942718ceb87f60e72674c52d0a5e26da673c16d02a533960b68af699c72bbc0b68a5899c3135c26982bb05d9) (q (ReplayFast.packedGroup 6 0x19bc3358009136e17f44a2494388560e324a0c6230c0523fe335866911fe22944a185fb128124de31d860492272b9c31d8dc490e7133426284670cde19ac571887311921ff2488ca2d15c2243622182f891ff19ac33488ff12792236337866d12da26d427f888c921321ac2ec48dd9336237429e8994920f24342dc899091cb19bc33689ad0b72244243ec66f10f923860b28152912b0ccc0b2855e911319bc336866b112921f644488cd12cd1fd63368669001221f43fa84fd12e5231e078809e913314f40a9486d912e19bc33489330a7a24da435c1c5035521a6337866d10d2244c48384fb121121a6337866d10d621b427c8868910f19ac33488e111be22162fd82f890ef221444384f910ed1fd6336866910fa22622ddc66d0cd21fd42dd85b90b6e231a2ddc6690cda1fd439a85bb11c9017e078805e92a32c1c0b68a6e911713e4445490b961a2bcc3558ab491ff26a42fe89aa918307ec0a948ad8b7a181244ac9bd112a13fc4b748a58c0217fc0c640eb861e285a027c2ef099a09f402784d7065e19bc33584c504ea087c23388a5118222b407588db92562316295892e81d70bbc0758443113522b6337866b1159230645284d705de1334197866b029623fc46d85fd1181229617784cd098a119c33588c501d6226c22188a4918b0bbc26684c508ce135c19788c5118123fe17780eb0422226a47ecd1f14a923ae164829a91c705744f548c9862a27aa462c8a30c0222ba460c2ef099a131423384d7065e27c451f8cef02ba228c05b8804915b25142958948914b22942fe88be91370c544f848978a8214fc00448739466110c585486388860bda3fec98312fe14ac45747f98e7619bc33589770a7622b42958978814b03fc03b81e50149165e2cb85a509d11fd64648d0f11c51ef61bc847d09b515ae333856a8f1f19ac0fa859f0be5039e08380e68eeb066c0b1470d89da2632384c4bf09860cba362c41b09520dcc26d435d81fa0d7433fc4bd0e1a03ba196c0ff044a02d4069406f80de050400a418d831a006c362418d899a135c0c6867f065a008c36246838afa185a33fc28704fa19fa027c4d7099a0a1c13e804e85130b9c28b418d831a0b9c0c684ed0e110636362866b0cd219b44e180090512133413e801b004203943fe80ff0f7a13e427d8975113600340c6800f0eea1e3c1b781e9082e019c34186f30d1a029403b8075134a23fc150810d1b891ef6543866b0cd209f413a8021043228b410589568f1b19bc33682d91b851dce0f381328ed715fc685474f8646007c021418d801219ac334818d031e226c00687748e871bd4342c6eb0d091c2633687088e8315dc2e947098cde145a378c5770da713ac27446c58cd619a43a180028d7313cc6974689851e1a22355c4f11b911a862bb8da9073e16aa34ec7110d2f1bac34b469389e213a2155c2ab0fea1f7405b87ae85570aac42080b312951a2616d82a88cff058c6e2467985420cc2338c28f0af633aa1dcc3b90422082c54844098cf21a821dcca3f041a283a1b4c0090cda19a44aa84fb10e50aae05a80b110b9092e1088150836f06dc3a7802f0ed506de015802d0f7906d652f8afb039e2a1a034c28f05b60aaa004c27d1b7a133414486690cde00243fc80e50e8201a400140eb94460c544ed400b84fa09d4292821e8013002c00486710da619ac334866f138211e46de866d137e135c266828704fa03ac1988295054213d44d08587081e0ee403b878d001e058c08b40eb8e7636f4143827d02c6231206bc30f13b9028627a82aa80d3135c266828704fa0094027c163065e3712005c0090ce21c24355866b0cd219bc4e0823108f21d0433689bf0cbe002c034804f11fa16240f1862f036a000c01085f90cd219bc13e8275043a08344a840699b7a19bc33487410cda26fc43e851f13d2033c6bd8a2c809f19a43378dbd0e82043446286f1000636f426b84cd00460cba005c6690cde19ac4e080090ce219b44df82310d56002c47e8741006e19ac334866f13820024338847901fe1a4c06b815d1181002e2c481e3036d0026334866f01fe19b44df868900121e3420b81e90145002637d8dbd0cd219b433789bf0cbe02844d88409009e1dcc4ea80a70012002c44b851f03ce27a44ff85e9019e03aa027c6690cda19bc4df806911fa0da402781e70cfe225a027c6690cde01a447e80a113621ae407f866b0cd219bc4e082310cbe0da413786e30cd219bc3a080030cd219b433789bf081219ac4e0847901fe197c0278863092e094425e88eb06c6014c4cc404f8cde19a404787350496013c475467f8cd219bc33f80ff001e25c41b68066814319a433786b90cd6270411880ff0cda26fc32f80910126218c39a81df049a09bc05386690cde01a447e869d01fe36f433689bf01420da43b9800913aa147c4ff89e9019e03a21b4c66f0cd2062c0c48897021a2302050c66f0cd2002c00787730316225a034c69d0d1219a433780ff0cda26fc050878d00d212c420489b10122024c4318735049a03ba034c6690cde19b44df868901421e340f1866b1382162437d867f01fe1d0432f85eb0d8a01ec4d08003121627543b9836913fa01a21b4cdbd0cde19a41b4836d0de225c41508dba93fb19bc334818b112e003c4b8836d00c52756004800b10f9242e334866f0cda26fc34480a10f1a) (ReplayFast.packedGroup 6 0xa342bc86929a2f082c505c1a902a227f60d68d16923714841478d2e91cb23944fe891b14162ed421f82f707160c2c187839f1a9e307a505ca0b0dfe2ea268bc155023529961d4838894170fa450582f7087e37545d64a0b87d20c3c6ea8bad140f305c21f84f51b29246e4fe891b14ca2ed421f820b0dfe0bdc17c80bb02a60f8c1f38dd6923727f42fc8dd90dfe0e241c68a07141610cc216891b175a376c5db85df07460ea42e185bf1756073427a864d1a2e35426edc9fd1bb21bfc1c4838d086610b448d8bad073e282c50385210af213cc6ed82f5066a377438a85dd0bc2178c2d585b1097a18840d68537034e056c0e68a0e8e2b17e42e185bf039a072438a4ddd8ad2056429a4ddb861e0bc46a88baa92370e7c5058a070a4217e41478d2f176e177c1d183a90b8616fc5d581cd01421934162871f123619da6ecc3e907c60f9c6ea8bad149e10fc10582f705f202ec0a98dd7862609441ae4dd587c214841478d2f058235dc162833305f20bd421f838514ba2eda6e9c0a7010d374633b871e9b9f0b1415f4d178e3e0cd433b46f383f61bca4fec9fd1a2e0bdc17a842b066623026a6c1c50b85230602f897302ca230268bc30f180a296e1468d7a93fb296c4fe82f5066635340a9816500bd27f61c4839f06160c3c6e6801d13fa07ec0d48151035a055408d804709e613d406c8c211a2e2e1a6e6c30b062a0c3c5958d4f89ea0ab252dc3e107d2353c6168d0f14b62cd26dec3331aed353e1f48dbd1a9e301a6e4c3ad0b2536f66de81a902a206b40aa815d07d2353c596811b1b8b13844ef4dbd83f614841f48d4f1b7a30bc2ef8dc505ee10ac1c2858f0b2618840d1861b0c7217026e2c315061e2cb460b8dc3851a277a6dec57909e6365421583850c3a18846cb8b2d13be0a3460b8dbb861e0a7a6cbc15d062a14da6cac2f707160c2c187839f055a305a6a7c52107c20a3c6978d7705820ccc16282f905ea0e1418a8d0f166e29762ef858f0a52140252dc3151aee25c619982f491cb303447289710dfe2eca4b8cd4f11ca0e241c6843314ba296c2fc81ab039a07240a881a902b2056c4b88a0f0b7e1c843264d5185720bd4162830b0551353e4728d4d871a10ac0fd897291cb0f841f48c2b1aee0ccc4728999176534ee2c681a89a5f15e46984d11803a03640644d0f851e277a685c31505e925c60d6839f0bba162c621857909e616c2472c28f05ea0c544ef8b328e2f0c3c14d470b8856344237fc43f07191bce2e2838d0c7210ac30f46ed8856285a375c0ff1a751b9e0128970814b104405246e591ca0022361c66d1a9917ae33285ea8bd319942f440d581fe0352069c0ff01a5034607f80d08c971984325464d8cc21932323c6610c8d1926330864880c7040c03145e78cca179a032c10300c9028e08080a28c5f198c31746998d861a6236ec6eb0db91b3e37586ce8d3f1bac34f46cd8de61b32363c6ff0d8d1ace38586b2800f1c5c00346d98e2e1b6225ec6ed09791b8e37384bc8dc31b9425e46bf8dc612f235ec6e1097909be35f826e8cf71af413740078cf6001a67ec28d19e503b607e80ec81d303f407440678206019a077c0fd01dd243e292890e99df19b46a84ceb8206365a196c47106592b261468d4e933b225c4ce40e3820e038a154c28d0551038608380e081bf041c06f40e5820e0392182c291060915ce3378572854f0a3415342ad851a0ab21ccc29307310e5e1498396872b0a4c1ca42c1851e0b0215fc28f057d0e6e149839a873b0a4c1ce430985220c22181c29106050c1e14883068c6f19ac31b45f78cda17da32ec6690cb917d633685f48be719b42f945f18cda17c232dc6690cb5196633486588c6b19ac31a470d851a1c32351c6ff0d45285e310861c8dfb158c199855c8d8309bc25e86fd0d8127062e2838d0c7210ac4e047158c7210ac219861f0c9a07ec38a81510e2e056c35bc6b704dd283e13786c30d8127f64fe838c940703c402c49ff803601ac02249d593aa27f6215897293ab0be44e1c33300bd2706290861b0c4214cc4dfc5630ab50b0e14782c29367158c2ae42c386ae0b0a4d8c02101e201ac02c49ab86ae017a456c1ab115a0e324d4c06b00ad017e010805e934b10f417c49a18aca30aa483c907112e16ea4bcc97914cd1aa638b86a893370c3c54c4999887e0be24c9c42b05f1241e39a866d0cd2241a4c8c63b0aca00224c6c8a507191a0e33586690d0524ce004866f0cd624ca4c1c62315f124ce49985fd132d25e654581cf160d25d65658ad515922b644b0863b001125ce0788d7e921f19ac334845f0afa1852434c58d13650a9626b84d3054a0bb23fac8690fe91cd63368669121e33f439a490f8b6e16f448749618aca2b2a43cc5df0b8521de337887710f213fc27d895e90f319bc336899509fa2582434c86910f125c622d830892db19ac33484590c2921a62de886892d7117c17f49698b7a06aa483c907132523364458b0690ef19bc3368876911f2b644668b1290fb21f4537488d95922bec1f48aea90f719b4446888f09f221ea43eca5107d2296243cc66d10fa21e2482c66d0cd224144b4896a919b0fa457a488b95960fa4577487d8cda21f4466888a92d316e42de896890f321f44b484fb10f1259e4b38d95144d259e220843d1445224e3368669001226ec27d889292af))) (q (ReplayFast.packedGroup 6 0x39de21f838a9ceb0ab4739c39f071539c616282989cdf14d4298815b0c5d39b62b2854505ee054c2988639085607ec31086189cd70b5415f4e6985b20afa727c5310a8a186e31086390c33186c27186188b7b05b40a7852d1c9e151a227c5bd0a890dde010805f12e603c422b805706ee0d6a1f9c3f312e6113c26d45b389da0b6415f83331cc60bd223bc433067a0be2168c56502d205bc0ac815b06260b420b7c16f0c8a15120b4c56502a2053c2998535048a05a423b822705a30c3436086e30bc616cc16885009ccf053c1f48c2d19fa2cb4732c3151cbd398e18586889cc30cec15c4e5f85ea14fc29a4e5d85be0afa72dc69f04dd39664e18dd49a0b006c6ea83331a09395e0e881cb0d8127564ea8bcc9cab0b7c1604e5386161c32366c33f0d9a1b8a728c2d90581393e178838c9c9b0e7c1564e4b89da2b2415484190906136a724c28d09da13a2723c0a7002d391621f8baa9c870b6c1604a1782ba0c5450b8cdf88560bda25ac0af0bf212d46a685df1bba1acc66f4d4d998a23ac65246b382b6170c2df81c50cc2093c326812d02561c643908165025e1acc0a98503042614ac0e481a3141e16445804cdf829e14d466f816509f2353409644b5815e17e425a4e418b8616fc330824f1ba2193271fc315061e2d4c645838d05e20ae416281391c7301ac00a4de787d2379c645435d885202ec51784f51c66296c5f183e91aa20ce471e82f7085a38e45f183e906b938f618582f11a9e0e7c1c34e3989ea38ec29a8cdf09f213f471c435d8bf215e41ae4a1782a214dc0fd8a1686bb13d41ae4e3b82aa388a71cc28d0a0e0b1471bce2b014138ce21f82f707160c2c1cf8d4e9a831afc69c832c945f28bc6f886ff1a822f54712c30f1c170bd4703c3331bf70afc16287169a8328bc6f8828f1a820bdc17a8433085a0ccc15f82c51bf6337c0ae8df50bbe277c5bc4dfb8bf228bc6f88d410dfe12d62bc84f306bb0d7425a4d41862a0c3c6a04df187c235dc19982f905ea10fc6d5c315061e2f546a0cd0f16a5337e6ee8d35029e054429a853702ca09142b38227025204bc2838a5d8bbe17842f18b010d8128be5178a5d16e70bd419982db057d12d66ee814f02a2059409681c50b8617746fd8537044e12d252ec30b1c56353a517c3e307c235dc19982f501a234d40a8814f048a0b041628165025204bc28385e30a0a15a471882f9087e28bc70581fd178d034627a815501a20e160978116817710a429080bb1be10d760aa84f31c4504d60aa8e2481a30c2c29682a9058a141205dc3e907c60f9c5b980d1026a27f405d82f7087e0e1414f8bcc81770c4c1878a97179a10fc17c8c4b041606ac05d81cd06b927f61f4852109ea17c42ef872905ee0bd41c283330b2627f44d9472989ea0c2c6a782a9073e0b1452e45f197ca345c6314135826a148434981370be20c3c17b843f1436287c6d545f189e62f3468b8c4a81a32dcc1f383e307d20f842908cdf1c1a034417b82f5070a0ccc4d9815502ba17c45b085df1c0e164a2f8c9df09c2388a068c5b5062a0c4c187830d1696323454b8a93097a177c4ef8699189603441d68e3281a313845a580af173203446a080d90be21ca2706c3e90a420a3427a8e0d05ee0bd41c2833313be26cc0aa815d02362d840d68e358bbe164a719c1b30b25383627a828d06160c546a782a9073e0b1452e8dea99bf04d4290813719be0bdc17a842b0666227c7068109020a0262706ce151c25337e29081370d2604d41878a99152a36aa5b9c3e112360b046bb82c506660be417a843f070a0c541878a5d16e60b6c5eb4b7385b6343c5aa44299c1a2dcc65f83e91c660fa42148cdf07120ea452d8ca088530fa42da8579085136ae6d58139037e04a40958ba584be0a2a214c4f307120e7c52d8ca107562e940e08d41011616c421485f49c671bfc5fd4b739c1a38cc1f08d7706660be417a843f062a2dcc5fd4e338dfe2fec718c28f1af538be09c812a96e7343c5b94e2781e2015a706c5211c1a389c6f883e918bd38b61878d269c570e7c1c44e279c1a14847138e2b07d237c2715cbe11c3e38a627a8d169c4f383471085211be1389627a8e238272045a710ca5b1bc9387e6448be11c3b0c3c70dc43f05ed385610a8e149c2715e4290861f0c3a1954319828a826f06ec09b8d9c9bcb0fa46448e131bc938660d981a69c2f13d408d4e15842e0a2a709c315061e2d746e18c889c2310a40454e0f837a046a706c1350a420d5c15f857502fa1572705c2f505f20c4c18684330d81382637f8bc48df71bec6c8862e826b05d409a81289c0f04e4702c1ad0229380e09c81149c0305946ffc139025137f618783a9053137ee1c481a7073e06b42d84df182fa37c26fcc5bf0a0618e42b1852d1bef25c42ac4df1825a04a40e285c50c7215842ad83751be137d62e181c5025604bc2838503058a14b46f9c971057d12d62e285c30cc209242f182130d621acc35b8719096a19326f8c19f1ad537be1878ded87560a7a6d6c6391b5926fe2e085030c7226fa6f5c9df16c137a60e2812c9bcf0c3c6f2c29f070a0bda6dec6ff05f20f846de4de382fa04a26f0c357057d1bf60a782f50a6a059437e4ddf875a0e226edc1c502a605940964dd986660afa4d9c14f0a6a05944d94dd787560e226eac30f05e936560b281288d27) (q (ReplayFast.packedGroup 6 0x5ac2d9813d027622dc0bd812b13fa22dc09d84ef0da6000408c8117026e08e46b7828b1c6f133c26c810702160cac0214d6d82ba053a2d9c5b31da6305c0a982f71d4637bc0fd842b087e2cb45c48d11175916ce277828f1c4a3a8c772416b9aa213bc2da816b0b6604f409d88b702f604ac08c8117047207ac6b6828b0212041426a8dcd880602626a8c4ef0a4239f40b58ec514a229347698c171baa0ccc2ae82f71d4637bc2b7842b087e2cb45c48edb175905ae2d9816a9a0b0c541878b3c97eb0c541878b2a93fb046408b81eb0472070c1458109099e041c26a83d5010d270e0e285f09383373476145f1823206860d681a682d738cc5f940bb81762392048c16b012206842f881651cfa30f40028cb6935306742b945f182ca17c40028e7d1352306c6ea83331d4626ae6838b30935339f4277828d18163a8c68b89fd176117c60b28e7d185217c46438dd506663a8c366cd0716b517c662e8ea3123212d45ef416b82ca0684048816b0be200141f48e7d0d9a307c6ea86ff0666017c5da46cd87d239f452d86ff176917c60b2830d1ca236aa186c28d1af638cc5f1416b82ca068473e809102d60c3400283e90dfe14842f88bab061e37bc37e8b7d02aa1ae41c4860d87522eda2f8cea302ca270c1f3cdd51656007407889a8861b02440d0816b1d46059418689ab0be20ccc306843f0dfe0bdc1f183e70d9917c66ea82f9087e2f32186ce7d1da60bdc76e843f175905ae29084ef02ca0a340b583e91aa20ccc71e855d0dfa055408b85131c6d05ae71985210d26059473e84ef17e605ac0b38a5b143a28645df85f1039e06ac0d381fb029607f40d789c10dfa09bc1f183e706260c3433b4bf394b62eb20d0c09102ca06845f98e591d4634140028dff17e934160b28b5b1a0a321a72cccd7196e3abc64c4d339a6611125facc1b1d5e30ea5f9c0910342296c5f98bf519fa2dbc0ae8151041631d25f9ca5b09ea0a3404881a102ca3a8c72c8bf3000a3a925fbc46f0d812fce2908d2f17e626fc2ef8bf71a2e31da5f9cbf31a2e31ca752ccfd166139661468165196a2f7c72c8c291232317272cc521137e34bc2ef8cb893fb277c59844b5851a277c5ad41a1834227f425a8dab07d21bfc5fd8eaf17a936ae5f18e1d191512d64fe81a102ca36ac25a88e5000a394672c8c8a896b10a471f82f7086610b425a4e4b991637bc5cf4dab93fa06846f349fd83420d744728a5b1c6600145f141a1834202ec47281651d4627f46d586ff000a2bb26d5c3e907c60f9c576843f05ee0be4366c313061e0c345498a970d992bb658f8d05179927f600289ab815e39644ea8ea5189518366838b1e834313d4146852102ca0bbc30683330aba3b8c05082a909060dec1978d6b0342344a306ce3305ea0c2c6a7839f14b60e2416ec521051a34bc1f489fd17c1024604882dd0c1a2bb45778ee91cd2394416c834706aa392a306c5b30a4205943068e25189e26ac48c8bd08c1b39f42778c1b061e375437e833302aa157415f8513022d0b7604882dd0c1929de16f8ec700de15cc1ba82be8c1b16cc6f886ff07e60bd417b833308560afc162871711822f521f9c6ff1b550b760b284ef1cfa0a3c29084e90b663b1416e8e250a420d5c6bb8561113e0f8431c86530c1a1bfc2e281cf14ee0fcc5de4ec5851e246c7518ee5061e0bdc21f8ec313be3b12772cb2b180a345c4ef8baa81233b940488edf1dd3389464c4d559aaa1932048c16501213b9e61f8729187528be51784289dcb059471880911dbe38945ea8df10dfd3b7e76f8b72812314841ab82bf1aee15742ba819f03420044048805c9b7b10fc6de4ee389ea15d40cf819d022d3b860cf85749dbf13d47314edd98523b4c4e182f49da70c3c60b8e331da62eb276dc4ef1a2238540a381b902313b660a381bb8376367276bc39f1dab10ac1c54ed3851a0c54768c9df16593b3e18a830f1d9b33cc5954ecb876a36ea764c15d00653b1e277814905be146a761cb371d862caa762cbab176e3b0e1d482991d830e2475fc2c507c20b0275dc2f50a5a151a74bce971d76053a75ec30f055e15940ba8503058a104c15f82d10666190c2a14ebb8a5a3a542a34eb9866615046bb83e10b89373e2f08dcf0a013ade16281749d133a245d94eb583f630a419d82f9181610ac105897317613ace1cf8dba9d6308f431b434583de17ca16ec34505ba0afa757c2c90e2d3ab66bb82c106660b1417a852d0a0137ce34482db061637ca755c5df137f04a4096812f038a26fa754c1c5034d3a9e18782f71d3b10ac2c08e9c9d4b07ec68c4ea38a42057418a86fc9d430c3c74fc2f708563a761cd839f053d0fd61fa84da9d370b6c1fd82c09d330d5c6be4e9785ea3a561998d7c87830f041cd49b3866626ca749c3e11d093a4603a8d929d1f0bdc18582ac9d1b001464344538896114c26d4e8b9a8a2eaa744c20b18193a1e1e183989d0b16041ce4e838a421b4a6fac2af061e39e423b8df50bc20b42740c33b05e939e60a7815102ca07ec09681c50b8a18e42a0853d1cf20be273fc12f02e939d621f82f7087e0c2c73a4e539ca60bd273ec13f025136b617b814f02a214dc215816503f618840968dad0c3139ee29086929cf310ac30c86210a6505d62b28504827b05d409e81288da715e43694007800e1af2564c2e71591) (ReplayFast.packedGroup 6 0x15d40a7815d0b6633f459245b382ba16042fc830d07363a141e183e116f2177c359457585ee10ac0a58e931b590e566ee820303fa082c0fd8383072a05540ae814b022e04bc1fac2dd074b2ed41868b34872b10ac2fc8d350a6e18842378619088a18e436c86dd0e0e18bc2ef85c1039e0724530826e870b0c2c18a87291a9e0f0c5bc830d17f90b5e09b80910b020b5c7508ca085af13d409b82d717f6345c63d42d7826a024216ac4f502aa046c0d6830b0a5e353c1cf859483a313d42c082930786028416b82d519de114c2d583950c620fd209bc0910b020a4c290813709de13a209bc1d1012204dc2d98521029e054c0fd83851d4616041498d2f074a0a4c6798b54870b05542ef838508560bdc296852f0a0629e470643a5861e0bdc215861f0c3a18e431083a50a6111a65db820b18210e162ef8384874b1604742839b07c20e7c2df84f905310e162c0861f0c3a18e431085bf0b1e0f841cf839483a302440e885b2870305541c24237800a312a0e8cea705260744751813700063a6400d80051695074609b81d11d4605942908581074a11a41878dd50dfa0bdc1998155085615842ae86550ac614c4310861d026a086413c8233046e35ac08a837b070204bc02485050592194a234c13508d215d435ac2931d99194e5b08eab165915d609689bf038a177c0d58c5488d33a2c4df85df17ae082c62a43a59d4604dc29085811bfe1ad41878dd50dfa0bdc19981550856227c2b0855d1aee0afc1d2865307da15d41be811504f209fc14284688d6b2cac610830d0bbe2eac6a2815107f63ab22d9c091026e3a8c753829319e62d4225ace951ba911a626d83c103850e962ae8ee1057d0c3614989de83a314841498d2e826f14842c082931a7d04d61498d7a8177073c67e8b448123024405d8137026a1ac466b41cb847206441454135826e02ec048814f02a605540ae81fb16de04d461e8cfd19320c3c17b842b039604bc09181cf18e904d609b80bb0122053c0a981fb02aa04d464c830f05ee10ac09c81cb822e045426e84df09e606b430e8cdb0c42383209bc0910d620c3405d8091026e053c0ac815b074a04bc091800503a2073c0e58c4f061e375417b829b06661234162835f057e0cfc5608ac50d9e09ba1d2c0bb026e0c34048815303f6053c0aa8521022e04541d284df09e606b4746830f05ee10ac30e862108d238340028cb888d3001465a43a59236056c0ac81550a42045c08a84df07e618e41d2830f1baa0bdc199842b091a35dc15f861d07c20b14310823d0c6e16fc2e282990a6211a433281df03a2073c207836115021b021d2cc971936177c75683e10b7d04de1d2812f061a02ec0488137000a048c0e78c5d16e6034463943a589ea045c0aa8136861b0244358830d017602441d2812f029e04e425a45919c4a325a25acc3b18360c3c6ea8333096a23ac61444b58a42246c6bb8c3f07c216ca1d2c30d017602440a7815302aa07ec2908117022a137c27981ad1bc60e921f9c61f0c2e11fc75843a5987630fc60d85df061e164437682f6861b13d404882130176024409b815d02a60c341d284f502aa045c2908693027213d40aa8117025e30ec61f8ee70bbe0bd46fc82b10a0d0e9625a8bdf04163172186c4f502aa045c48d813906190d765138a2505150c367738b72826f02440a740bb812202ec186835d026e053c0ad815902aa045c08d812f0246073c1f98c53061e375414f829b05ee0ea41d083a506be10cc5808b031cad0fce0e08c531bde2e5209bc30d06ba053c0ae800502a607ec09b815b09ba137c6f886ff07e60bdc17a842b08661ad2186c4f506ba0014719814f061a05540ae8117025e0b745a38d0f178d0d76358835c827b13bc09e442984722aac60f8e7d025606440f58ba486bb23941ae8429145e053c0a9815502b205740fd81371c46379c26e84df09e61bcc0e2812b025e1c5418782c91a9a2aa62ef85068e2b2aa45568ca518a638fc2ef871505ed1bce26f84dd0de504de6458dab1c962d7c1878cdf1a2102ee09b8005017535be2bc85a90c3902ee04886b1017529d60aa89fd829213bc08b4137812204dc358c4ef0427053c0b5c1550292045a09bc16b026e148404885f91ade29d40a781531d4605540ac815b03f6381417b842b087e3724097812303a2073c0e582130d6225cc4fe4dc99b92045c08a84df09c206b430e86211c4237ac5f24e21875216526e4cc89169632345e685df1a2204545cc81ad1b9138160aa830f0a5e14b46448c8d0bbe140c2c88a79825e381253ac091026e05ac6b785f9029e054c0ac815b1c4204bc09181d1039e072c72882f505ee0ccc21f82bf04260b14358829b14f229d435b4e51861e14b41ab82bf058a14146284e2182b605542908e2105ea0bdc199842b086610fc6bb83e10d6a137c08b46b583f617e430f861d0c7218842e2853103a2073c1b08213067e1b3c35a4e2182aa0c3c2978e051c4238f60e781a69c4331546288e0d8bbe16426b7c4f31236354609e812f029e048c0aa81cf0d722e3c6f78c4a93fb286450e86b685bb073c091416b826e024476f82dd05ee10fc290869302d604bc0a78123039e317c6318bbf1c1a16ce2ef8df885bb053c1858d4f073e38cc1c480d11c420b720bdc37b1ad505ae27a813d9af2045a09bc52101220bbc05d84ef1aa2)))) (q (q (ReplayFast.packedGroup 6 0x1b320e4c591196905be0b4809102d6045464b8aa3153e159470085471cda0ccc19d833d05a2373c6434169812205ac08a816f061e3754199833b02d239b40a78cb502ba0a3c6798b6c82df325c60d816d1cda053c185831502aa27fc5a74169861e05940b68e5f02ba26aa0adceb902ca37a208ac16b022a0e94048815b02d205740b781c905ea0bdc19d843f1c3e2bb40b28e6c83930c3c0e4830f08ee0cec1788e1f15262a5c379416f82b605a40ae8091051e05bc75d83331aee0f8437f83a11cda33cc59143a1861e2f4c5088a151be905be0b28129025a04bc0e28eb905ea14b418782f90a8610fc3308bd314223af20b4c09108ee053c69a8e5f061e05bc0e4833b05e2387c54981690719072617c843f177905be048814f1cbe0c3c73c83e11aee0b0419982c505f20f9421f8bd282b702440ad81c902de054c75d820b0676387c5e6830f1cd907260ad815104160f8a0adc09108ee113c0ac815b02de054c75d81fb0406082c19983371aee0f841c4838d08d610ac1788e4f1cda199c29d8bd3145217141d081c90d81113e048814f02a239e40b28e5f04160f84094830f058204bc75b8bd2874b04540b5844f012238c42d98e011d760cec1d2830f1895113e08a816b1c62113c71d85b3815e0f8a227c0af012213cc1f1816f1d760cec7028e6d1bca32245328cc087c702440a781511cf2059472f81fb07d20c3c4ea416f82ca052c2d94115812205ac0b7811507c6113c048816d029e3aec19d84f30c1a38147368e1e889f05b40a78155022e04bc091844f05ee39b421f8bc4889f05b40a7852d089e16f2306c16d029e3aec1998d7707c238241c682f11cd90f8e08a82cf06762ea423b843f0dfe0bdc1f1830f1486291c1688c1c822b0454167833306761bf436584f30c1a381470d8bac8d97055408b811b1a2e04bc0d68bb3034e06a42b28503029616e42a2460d89e635dc1f086ff071218345d542cf9baa391417c416f82de02440b582cf02da053c75d833b1c6200841bb8d511c0a0e967368c5e86ef138400142cf812238c4167833b180d0b3e6ea8c0482df02440b583a502de04560b68e3d029e0b740d68155025e04520b7c09108ee1b2c1bb812f0db20cec19b8c2b182e292c52789a10dfa05d4281830f0a6205bc0ac815b059e178c5fb82f68db3375417a8c1d062a15941f381650a8d0dde29c82ef022e05540a7815102ca07ec1bb46cb8122137426f84e1142e1b6419d8ed0874b02440b586db025e1b2c14782af012211dc36e86ef0dfa05540ae811b035a06a40a580af00063b3c00e8e6d07491bf623b814f1a6a397c18782f114863074379c38d07c60b42377cdd505ea290c5238c1d0aca05d4281841305a11b7614784f30db20ccc6bb82bf07c20b141c48175183a0ea462146db81221b6c0b68e3d029e06b40aa81148db70a3c048816b0db6045c0aa814f1d9e397a36dc28f02d6137426f84f3142e1b641998d7707c20e241cf89df13811b6676782f48d9f345408b4445895a0d6a1b0c2c5058105ae1b0809109ea05ac22246cb82da0b722bac01b163111161468003004213d429c8151029e05940b68e5f1cfa0c2c15482c505b23ad47338e331cc22eb21b0c361051a000c2ba815d088915d6146800306c202440a78e5f062a1116010801b163638cc5a14361851a0d8400144298c5e36446b443e58aca14042db854286c302441b0801b09ea345c0ae82d7074b008459143618122006c27a8d17052a34d40a78e5f06160c546a7839f00422c8459189d708ee0e241f4816987c605a216bc4f502aa034408d8e6d035a052c0d441a59d76053a0c2c39f08560e6a048c09105ae13bc0b58150826f04ec095409183f6069416b84ef09ee04dc04883a5030a07fc214857505ea0bdc215848d085e052408b8155029e34d429b853502ce18842b183610ad6186428c86ef0c72177436585c10b7e0cfc54483e51cad10a60c281a5074a0b5c09b809108520c3c17b80b5088a057401a457585260c541878574888b0a4c001801b168d061616b84f7026e024414983830bf2061409a8cf316490e9616b80910e1a0c2c17b842b0b020bbc1cd83bf054233f4197814900e200520c2c15d062a0bd40c282f6870b0f0c6a741a585ae13bc09b8091070a05440a98d1702aa05740b2811b1cfa06b41d281cf03490fd60ae8150870b0b5c27784f7026e02441c185f904160e1417a82f7030a05540ae814b022e04bc09d83f4830b12340a785370a6a11bc0c28361088a15ac36486da870b0c2c18a830f0e1a0e12214c4ef155e307c09d811708520462359c4ef052639a416c80a105520efc1b8865399fa0cba1c2cb53061a2f5216bc38505ad16ce435812c870b0c3c17b8e9d01210b5e09b809105260e140a8815502ba0b5c2baccf316a50b5e16b81370122160427a85b302360bdc0d6842b07360e7c1e18e350ae90e1616b8137070a314c16b85b305ee10ac27a81fb026e0244329814f02aa046c2c0839b1d0a0efc1e183e11d62186431c85bf0bbe31f2329c2f505ee12342158ddd03f604dc048814b048a34d429b85350c4211bc11385670c3218e42c0839b1d0a0f0c1f08a5d0b7d16ce16b813701220c2c18a87291a9e0f0c2baccfd16f10e1609b809104160e141cac13517a90e161058137012213d41c28ddd05ea0bdc215848d072a) (q (ReplayFast.packedGroup 6 0x288a05fc4cd0bf213141628037001200bc2fd86270c5202fc230862309ee19b433580ed061e0e84572857b0b56224c16040ed899a131423080090cde19b43358669153a2ac418a857b0b56035444985d30fda16dc6cc40bf861619bc3f782a901aa0c6c18a8a9c817b00bc31384130cbe0d9435e869b0cee13fc297830b0c4600dc00485fb0bf20b1433784cd098a03f405f846112ae0aa405e8d9910ae18f407640bf805e00dc00485fb0cde08b405e80bf10ae0954076422d861600bc3118037001217ec2fe85f9058a19bc336866b12ae0aa46cc85b7127e0e4c44985ab12760a5c55840fd8e061c7c00485f9099a13142da85e704ce078c327853901fa1184149857f1ab503f6337887b117a043447d402f806e00242fc866f0cda19ac32f84cd098a26f420987fb08c226dc452848f12ce253c05785310a660d94236802f0fee02f407e8860805f03fc116802f1aad03f607e825508110406337866b099a17e42628461136e11b44b380af0012123c33689bd0cbe366431e85b90b6e24544d78093012a1e2c4308101081303b420484bc8ff719ac33780370bf209f413a87fb129e04d410f47fb8cd619bc01b85f9099a131445289b7026a119a01bc0370ff613e42b2852b0c4614a447485fd0bf6230c2fc827d04ea086c2fc866d09ae1334262892d11da0cac355846091d317e426b84cd098a09f413a873b0656230c355821b08c223a2461c6b316091fee01b84f90bf20b14336866b09ae133426287fb0aca14b44c5832b1ac6230c23089b9087a225457748c3873e135c266866b0cda262c19586ab0b1e2c1444ac66f0cd20bd417b8333114a23842af47fb8aca14dc185830f05522abc359c6b306d719bc334814f112a0be201bc4f90bf20b1427b866d0cd6135c266827d04ea0dac1d08a9d06560a3c160803713160a5c4d188931372229410d8952806f17e4336866b0a56188c29488b315ca1cec2fd8981112600dc2d7436b939613e41b585f9058a19b4334865f09ae133426289930a56189c31486230a5225b457288c30e761aac6b1832f15ba11841cf8027007e26ec3fd8441086a03541c48d39080e1afa4c9c4f90bf20b14336866b099a13146b1839f0b1e2b94355846113722294154830b0a6e055408d81ad035229fa4b6c5fb0c462b943558add1ce6358a493c20d02a5243e335866913261852449c4cd098a0e3c23048919b522bd2438c5df15c90da64388369114a224a438c66f0cda19ac44888a50bf6253c4a984fb10e12246335895711da13ec44885fd10dd23b6336866b137217f44a348e98cda19a44dd88a512a9239614382750256060246ec8a50cd619a449385fb1249234e57b82c91595233e3378669050e09d40c088c186a61562341c27d04ea1a0c48782189177177c2df48b98b0225b2435c3fb0739212614880028fcb19bc334834b0ab11ca60948a6e8e2b134c266838f07a91c1e1d483868dfb05246c646f382a6225c17c46ef914a054a36ecd910d7d1b6e36486948db30e7c14e46cd859e29fa365cebf0a0d0e961d2866f0cda19a446e46b58a7623a2359c8a502a11ac62ef85c08c1b29cc58981cf1521171657583a915f116f6012830888d311a446745b3951a082c51b4591880235da234c66f0cd211a446b454388020b022a0c2df0a2d11de579863b15e911a629d88d288bb2bfc31d8afa889f10042ec43e7800a29521f2c42b03f618621f1c5df15a90e9644b866f0cda19a4473853b11d90e865708abf05922a721c2cad9156e0b2457f42d5850e0a0c13e827513d2279416489dc85a3225c3378669117214f445d42cf841a06aa136c1030dc61b8433a868b00ce09b46c940e181c2039411d808a842711ec23341d1847e058a0e4c1970ae5056e42480b10fc904562b28534817702ec048806d0526056c08a816d034a0cec001801b1ada2d2a08acc17067604540d2415b817601b40488e97022b05b408a8e5f02ba1ad208ac3150d6902ee0ad86b10122056c27a814f02aa057408b812f022a048c05d80d11cd904560ad8091029e057403681151cda33f459941698b0211741cd415b82b602440b68169067633f4596815d1cc905a6048806d02b6394c0b4416f8c72150a0b4c16d02ca045417a8e5f06660cec0ae8d071659056e177806d012214e4359816d02ca13d42fc85b5022a0bd472f82f706660cf419b853f0a82225c0aa815d085614c408b811b026a11bc09781f102b605a40b58d07166505ae2ef850282d314c43318c431cde29a40ba85030e22104c33b415b83a206fc1398107020a131c50482190cba0aaa08ac30b070a04d408a815105aa0344621411586160e14744872908d101b608a806d027b04ec73e8165027901b608a84ef012201b40ad8dd506660cec0b4816d042505a66fd8c2882b701b4048811502d614e460d8a771d1901b6048811509de056c1878dd51bde0bdc199833b085610fc036814f02a605540fd8e4f0a56389408d81ad1c4223045c086b917c901b60ad830f01220bdc21f842b1baa0cec1998def022a05940b68e5f112e05747038a4d165a2e245d68d1300da3b6a0adc11509de084c048816b02ca05b40ad83330676305c6bb83e10dfe017c5d5415b85ea0b3c18a83e6822b05ac048811502d205bc1878dd50676056c73681c882b7375419d8333061e059472f815d02b6) (ReplayFast.packedGroup 6 0x2f411682930d5613a426b84c5029e05941c7835b07423a84557438f8cde19a429086b30abe03f44b8422d8cda19ac2d5839f017a00bc3378669071e1acc0a7815106d605940fd842b0abe18641998ad905ea0ae407e822d111d0e3e336866b0b560e7c05e802f09ae13141ad83a115de05440fd838f155e10261878298871f19b433585ab073e19a414684e90a4e0e3c1c543a1829e0b46143827d02ca0b446838162823f043443a40bd805e2afc08f8ae7017a0ccc1d0840915c619bc334855f000a05f452a4409805e19b43358565001214042dc85df15ca16b40d681a714fd0e86337866909c6156457185650a0200242ef863b15ca15e4574411f817a0ccc55f802f0cde19a426684c504fa09d408f84e30afa15fc2ac8ae9043611845718e7f06d1047e33686690baa00140ec8a54817b2afc01784f70cde19b4335866909ae134c262811f06b62b8c2b2800912be265439e899705da0d9405e84e307422b9c2e983e105710f9e0b2816d0b850e862db82b8817b13a434980bc86cb2b8c57485270c76188c2748ae70aee2b9208fcabf023e2ba40028a5502fa0b2e09681c50d99047e2908db107cd00be3378669017600bc08f85210ab615640b283331b62104c47e411f817600dc26b84c506b6047c01784f7099a0d941d0865305950d961d281650cde19b43358565137a39b4297814e823f135c05d84c506b600bc16284f7099a234c5718aaf05520cbc08f8091160d047e3368669050e09d42be85d51a0e01ac0c08125002900be05d802f058a13dc26b84cd15d20e1408f8d63073e0aa41b2832e8723123c720436595b219bc33482f506663604158855f0712059457a8153061a0ee205dc2c5005e02ec1b2411f86160aa407e40bb858a02ec33786690a42156c16083e1113e0ccc0b2811f0826102456e40bb817618f416282bf066637546f98aae817700dc16285651bb202ec6b3850302ca04bc094816d072229ba31ec2c5006e2b8c6ec85651ace140c0b2816d025e170e0948a54823f03ac01b82c50c7a02ec0488ae2817715946ec82c11ace140c1f08165025e170c094811f14aa375405d463d81d61dac31e8565160d18f614785810ed600dc162850309d204bc2908b071bb2359c0b2816d0e51119e0b284138cd619a40a983e505f11026335866902a60f8e1f2838c871f10ac30c40eb8cde19a429083570ab100de0758037005e0b141b2842b0cd619a41c78618872315f46d1438f84fa09d4718821886cb2ba415f833305ea0b56185868901f902f62be80bc82b3133413e801b00420392075c2d50cd219ac01b842b02b215f430a85210cda175430c81fb09ee0b1426b84cd06ca03ac0ec838f1b860cbc154438f9b72054a1b2c66d0cd2056416a857d19fd0b560ac84f7005e0b1426b84cd15d20e141468d63073e0aa4185832f05aa15fc20442d595b22bd417a82b1071108b6355889082b313e4004802f058a13dc0ac83851626358c2ef85b7073e2c3c355838915e9056601b842b09f20024337866b0cd218640fd822d09c6139c2bc82d506ca2b9c0ac8d2d0ab20c2c4b843658bbe16e4189c1ab15190b561f18ace845b19ac01b842b0cd2185429084d7098a0d6c3358037085619a430c81fb058a13dc116815102a60aa40ae81651a0e0b52165c2c505520e82116c4d7099a0cbc0a981651a0d056626b84c506b613e40048037091e104c017866f0cd6197c4e88ae715aa2c1c68e82cb132e11bc2a3867704a61c7c32540eb8cd619a426684c504fa03aa076c28704ea06043378ab114da2c14187816d11b103ae2318d430c3100de27c8009082600bc162866f0cd6197c143828304fa09d407585310a660c2c1b282a901da03f40ac815d006e0c3c18989dd05f2126425e868700ca01ac3b8403789ee0b1418582a90cde19ac4db83a1153a0a5c4cf82c107c20e3c01b8adc81d700bc16284f701d60c2c29782a901fa08b41c88393153a0c6c4f382c107c200dc56e8581081333d42744393861e053c17c836b112e2aba1c8c3a1061e2a6417c836b06762aba116c66b0cd21394273898881fb2ba41878ab681d70bdc0178ae909f20b1426b84cd01d60cac6b1839f01fa2b94355838b15b903f61cf866d0cd216142ef858915ce15f42e983e101fa0e1c56e40fd8cde0a0c13e838f078a070c47d40eb805e2ba427c82c509ee19bc336866b12fe0aa41d08a9d05820f8401b8add0b021dac1c785ab017b21c457340378cda19ac1c38707073e348c572402f858a19bc336866b09ae133426285f9006e002401785fb0c4602f407580fd065625fc230822d05ee371c572422d8cde135c266832b098a25fc23080090cda19a41cf83911126174c4be85b7053e2ad207ecd63045a03f41cf82950d560e4c1f0838705ee2b721c9c0090cde19b433489a70b6e1d041c5890a845b17e426684c508c21aac07ec2f715c903ae337866d09ae133426289b5130a119c1978dc3065502f60178037001217f42fc866f0cda02f44a6827d04ea086a05ec02f006e00242fd85f9099a131413e8275017a02bc233821f12ad02fe31d8b04817b0b1401b830b005e0aa400480bd093202fc0048885153902fe27b82c506160aa4075830f06360e8468789e6817b0b14185802f055203ac076841306ca189c32f86bf017a34e405f40ed93920c3c4e540eb81d6))) (q (ReplayFast.packedGroup 6 0x3b427e8aaf061e18f432284f907411916336866b131614ac45944fd81da03f408884d705ae13346a384f509c20a1c141827d04ea159427e863d8cde19b43358987130a162447a40ed89ae0b5c2668d4709ea03f45828565027203b2151c2d709ae1334151832a83cf079c22e45c58cd219ac26e84df0c2e07ec30a842b0de5170e67e89e889ff1384143828304fa09d427ec30f062a33cc4ee43e78ce61b82117c3a90539044e74a82f881fb0b5c27784f309ea044c07e8ae10aca08bc179cae115ca2a74337866d0cd6135c26984cd137a22242ef82ed15ce1dac56e83d50752267a117c2d709ea2a7426b84cd1a8e13cc57284ef15c2159411784df09ba19ac334852f0c462ba430b81fb07ce0532117c66f0cda13f44c2887f0b0e13fc14c40fd89ae0b5c2668d4709de13cc27a811309be1374337866d0cd619a407e8af9154e0c3c39d8187023e2bec31d8aff0c2a079c4c389850c7a16dc38a897c83cf19a433584df09ba1854215853b05e5061e16b84ef1b5e0bd208fc4df0cd219b42e983e109ea13bc55384f30ed62bac2e2838881fb13cc27a82d70cde19b433584cd098a15940c3830f1562047c07e89bd0bbe36643b581e7154a2adc230843d136d03f618784f509e62ac416b84df09ba19ac334852f0c4603f430a842b0725079e334866b09ba137c30a842b0cda174c3b583e1071a2a920c3c5650012135c16b84cd1a8e13bc27984f509be19bc33686690cbe134c27e898510fe079c27f895905da170c4e7864712f6103c2398187161a179c2e9870319c225dc24c83370ced061e0f3863b0c8a045411781870851191e558839f0531170e337866d130a134c26685df0c7a161c1ea876b05322ad2089c2d709be1374336866b0cd2135c2668ae30b862bdc0898b070ba613d42798d47155e2c1418784fd0c462c2c30a86170e2a07ec31e852b02a118f6337866d130a161c4bd44fd8cde19b43358987110613ec4c54047803a0364023411389ea170c57b82d715c619bc336866b09ae1334557832b061e13cc58285df131622044c2852b09fa22cc14c81130b1a23da1d0c3a11155170e2768aaf0cde19b428f82c505ae1c5c57145af869a35da296c66d0cd2367a293c6690cde2302234c18d0cde19ac35a88de88cf036404643e5801214a40c6436b835a0e7c2d7421f801206342b28982815f02bc33484cd098a09f413a85f908820844232821f129622644ab43398bf6210219ac86d08d10b5e2708db285a314b446242a5877209f413a821b0cde19ac49189250a52247a116c0251091047e29c84d7099a1314177835b045a047c19d8d4709ea266c16b411f8a720bbc11684d7098a0d6c2b284f70cde19b43358997132a161c2c4898f11f20a940888876817b0f94116811f017a0b4419982f50cde19a418a833513e21484233855a85a319bc334855f0ab2059429082d111360cd606886b285a335b44f886ef05ed08b611680bd09ae1334262835b07ca0cbc16882d7062a2792168c28704fa058c19a833b05a21fe219ac28704fa058c336866b0cbe27ac46489cd05ea057439d8335067222d41b588b287cb33f408f436b8c4618ac2ef85e51ba2191a168c66f0cd60b4216bc66f0cd62584565898712ee188c44b8e6d1b0108b605e822d05ae135c05e822d159e19bc33584c506160c544f6836b06b62c14168c5650676265c29782d11acd0dae33586690a72006c035804502aa230c0a8836b07ca2c3a16bcacf0cde19a417a833306762c1444a85590a422c3a08fc0bd045a00bc27b866f0cda135c26984cd06560bb416b83e1023e2ac418789590e76256c2b285b7160a2c344b88d64823f135c266832b09a613dc176811f0a4e19ac3348393085605440fd88a50c3203f216bc02f09ae133419584d309ee0bb411680bd05ae170c08f830f153218f4293c66f0cd6149a31ec39305e20ae208fc66f0cda19ac4ac895d12b60e842c484fb1156047c47945c38526134c26b84f705da0a1c13e8ab1061e170a16bc4d309ae13dc176828704fa0b5c558830f0e72170e1d088ab19e6058a16bc4d309ae13dc17682d7158e37f454c42d785720b5c38b8aa485af19b4335838d07120bc44ae858712b508b601784f70cde19ac26b84d3099a08b416b86ab06560bb41d085278a5a14bc4b743a18cde19ac4ac852b12b90b5e336866b005e02f411683a10b560e7c16b8d6103b236a4563800514b10b5e01780bd045a0e84336866b05ae16aa1c7c3e907110b5e1d0839f09ee19bc33584d709a613142e1835b071e0f5c2b282d7132e257c29782ed054225da1ebcaef119a0e2216bc4d3099a0cec53e82d71b4a0f5a1c7c4cd098a09f413a84610436149c4ba833b071d170e3378669099a131413e82750b860ccc2af889f02ca1484230821b02a618f445288950d9b14b44ab463d95ea223c1c445c38a4e14844874527898a134c201866f0cd609f413a821b05ea14b429782f9135e253c452888e874319bc335866909a6131413e827509c615dc2bc857b0806086c1d085590ab60ccc0b282f505f2054c296852f114a223c4d743a1899a131423084f709ae0d6c4ba838f0aca0cec7308933111d0e3e26284d308060e3a116c66f0cd2135c26984cd098a09f413a822d09c615dc2bc857b0806118410d814f02ca156c1ad83a1071f233447f8b0a845b) (q (ReplayFast.packedGroup 6 0x2adc0688af50176044c07684031626071448240d1801a19b4335857b0db216aa05dcaf50226223a02fc05f06ae2bfa02fc0bb005e017c2918b0b0aca0024271800d0cda19ac54880d11626177c2dc8b0f034216b205dc02f00be148c05d40d180be138c6d1405f805e00343f28b0b0aca017c3b58af5022603ac0d680d10a0604bc08c40eb9522069c0e280fc81a32c3c337866b09a613342c4858b0a6614c44cf80d107a9017e548802f0fca2c2c2b280091626017c07585b70b7204040768af4820300bc148800d0af613a2076c66d0cd60e241b581a681d700bc3f280bb9616159402d405f962609f413a821b005e1f94585856505220034337866d161e177c4a684e90772160c1a686e680b71404162834d057d00de1848d7708563492017c10100b600bc02f84d7099a00dc195832f0616343c07582f4806f017c02d802f006e003416a403780b600bc05d8037066a03b205dc05b01760cd4017805b058a03b614d8ab681d728fc1998e331afa2bd201bc05b005e0034337866d058a00dc28b8afe80b7103c02f828f02020034001801b00b6003402f828f0006008420984e901d60a1c13e801b02c605642078317020219bc0768d7d19da0144309815b13b628cc0ae818681db017c14780030042104c6d180eb050e09f400d8163081e0c5c080866f099a131423180ed19e2061c0ae85c2882719ac33484cd098a09f413a84128b87040403689ee8abf01ac0204541893a09546ba450d84aa193205dc02f00be0034337866d0a2e256c05d8afe89ff0f846ef44fd8fc22114058892882b719bc33584fd11b619bc335815b0a56211c05887e289fb228c3db80b11009113e3c98807016a200a075c0eb00bd104e2c0821908c61862207c4d7099a0cbc67e832a8743035467586750d290e4e2b28aee86cb04bc2834357801a19bc3368540862f0f9439d40ed8cde19ac07688af117e14a445e40ed82aa19bc3358ce901d900be336866f001a00bc28b82df00bd016e344805a861b06b4006811882270034336866b0d4102f60068e4c805f02f4089800d005e17e402f830d06ae0c5c16d88dc86af135c266832f066b017c0068688861b044c080866f0cd6135c266828704fa0cac186805b02c61cec2fd88b5130e0bd429d889511c50c3626b84cd065602f408988a5001a00bc2fc866b02a20c34097850505a20c5e02f828f04fa09d46c3430d817a044c21585f900be0a3c13e82751b0e0da2089c1010bf2017c26684c5061a044c230430d82020bdc186810105460e4c0fd86cc861b0c5c02f800d1cc50a8e0a8852f0c0502f602f800d017a0ccc6bb83e105460c3419a830b055a0e7c1ab838715d50d5e6be805e866b0a8c18bc2f702010c3615181011a1a2a9a151c101087a110c4528aeb145a0fd418689e8817b040417a82f912220c5421e89e9061a2baa02fc66f00be059433482a3023a003405e82f319ca0cd42af405f801a02f402f82f315fe0a8c08e810109ae13141438275062e0d6c0c08daf110d0c5e080800d017a0bcc02f8aff062e225202fc1010cde19a402f8cf90a42156c0b283330825017e15182ff023a135c262828704ea0d6c0c0805e85e7003437e42a385460bcc00680bd066b040419982f5062f040418783150b862a9a179c00d017a0a8c52f831705e6003405e81011baa2a9a18bc00d017a19bc3348daf02fa157a179c00d050e09f471182cb99fa058a151c8b702020034337866d0a2e0b1417387171491040600682a3020202f445b8ae08203003426b84cd02022a743298688820304041798ae482030a541658ae3066a2b842b28009001a00bc147866d0cd60a7414d839f062e16ac080857906c90406335866d0cde26f426b84cd0656261c006839f081e16ac2bd85770af2040457442f3852a0b2c571833515c21594006802f0b0a0a740ba85010b0e04bc1794335916e0a8a165c66f0cd20cd42ad852115d20b2c151c2a3050e09d40c088fd05460cd60b2835701d635dc57483e11afa054c4c68adc85af008450142a394aa347c1518a5505ae05b457142d78cde19a46e042a394aa347c1518ae305ae11a452a800d051e0cd4570856500120d9402f82fe866b397416bc2a315c60034337866d09ae13141ad82d70a822b8216bc3331acd0a8e52a866f0cd2157c1ab8d1e822310040ed40fd8cda19a422740d7929202c43f9400d85ae035c006866909ba19bc33584df01fa185c574855b02ca054c0a7821102ba288c6e289e681fb19a426e81fb0cde0034470855a81af13d427f80d681db19bc33587fc81af19a426e866f1bee003202dc287050609f413a831501ad003607e813905ae003402782ff14aa1714533404f89c235ea006c2d701da0a8c07e810f09be19a433684d309ae143427a82ed001a0aec2e984e102720a1c13a81810742000c010805110e6013c088400d874203f40768139050e09d40c0800d021e0a8c16b84df09ba19ac334827d00b6008410c861710e60ee419a43a181fa03b408782a313fd04464898ae881db03f408782d701da2b8c07e84d7099a13d427984ef1a8e044454e8ae515c2159431e831b13fe279a076c4ef01d9079e00d8376830f22c408fc53b05e903b627980fd05ae135c26684f51a8e04440768af715f22a9c18781870e7618f408f81e681db03f408884d705ae13346a3810f09ea) (ReplayFast.packedGroup 6 0xda057c02f0016149445c868300b619ac26984c5119e16ec1f08403015e2a1c52f81b5071238f42c688ca815f016c006866f0cda14643c6812f14ca29ec16e8a4880bf002c67c8353005d016e005802f0a4a22e4337866b0cd22a1402d855b02ca054c0fd820b0c32117c513405b805e002c29288b900b62b1c26284d30d06100c01e857915e22bcc1798aeb0bbe19bc336828304ea2bbc1c985030a0226b409782c505621fd46b38d9503b5016e017800b0a4a22e401e857915e21a0c57982f315d6177c05d839300b500fe336866b03520e242c58868807b00bc00585250cd619a413e82750c2a185c22f8218801700bc00584e30a4e002c02f866d0cd2197c143827d04ea02fc0578009031a05342bb821b007e27345838a8b062e14ac3148627041a34644aa88a914ce058c01e88b70ede2bdc0c7836f035604042f085e3039a10d4360403f815e00242b28159007e362c02f88b702da0834520403f80be02fc057818d0012189c314852b062e09f413a821b0cd20a1c454860502c600f401f8441004e1dbc1d087dc82b302bc0c680090a56053a0a6c05f015e06340ac8009029a14ac10f814f02da22dc536414d815e0634311805e815f02fc00580af0aee017c0a68623151a17ec2fe866d0cd20e341f08908829b00bc0a6822d0771053602f814d0c8218fc13e8275015e086c337866b050e253c29e853b11aa24d40c0811d00aa20fc0ec866b0cda254c2da890303be0754077869f0d5d053613e8275001602bc10d8577017e017c336866b160a2a2c311820d12a619b433481ab038a17640d483e10b160e22057c0af160e056c2dc816700be06ac0a6415b82ce19b4335827d04ea086c0ad895282cf017c057820d1515056e05780bf00be17ec08040af80be18ec05f8383015e28ec091c22d005d02fe005805f02b6048c2bd857f02ce02fc586416782b6002c091857f00be0534106827d04ea086c337866d0cd6188c4a9894f02ce061c58385df15ed061e2b2845c829b0534545416784fa09d40058123043615fc0ad866f0cd60a1c141894f116e06040ed88d5120614f44bc412382b6017c005866f0cd60a1c13e827515de048c2bb8af104362a14311820d129e14f41c988d515d622dc0c0415b85e6002c02f815b15ee2bac2bd821e82b70024005805f072615ec0c680090aca05663118b04829b18ec547412388ee2bba089c0d710b5040658388ad1515034605987da817b235446b85fb11a102561da859481070a446cd400b805e0a4400684e9001600bc291805f0106188c5828a8b0cda003433585ad035a03f402f4083801600bc291805f1516083413e82750436020c301866b00be0834453866d12a619bc4a7818d005e148c4e6800d0cbe10ac2478095125e11b41b380bd06d215a408685ad11e2053458281af0362094c2f286c0817b19ac337894f031a00bc29189cd001a19b457b8519116e04346908a670b5a23c446a8167160a06bc0d882531a6d02561858536810700bc006866f0cd605540418523151608344718095129e0b4417d8e23005e34846834095805e19bc295852f001224ac2fd82fd12ad020e0178291001a13a2005c02f05220034274805f0106002c2fd802f062e0c04424802e8017017c04188a50a7200bc1438275017a002c0c0809505f622740aa814c8017017c04188a50cda19a40058d9f01a1002e01782910cde19ac4a78d7b001503460c68565116e117205ec05f031a020c452866f0cd609f413a853d0436253a04ac99d08d1020e02f80830c46063431d827d04ea086c3368669128208341dc8a8f0ba617541f080950aca14f4543800d0cde19b428c812f00be08340e28123116e290204ac05f005e0a44006895708b613a454282fd0e0e0e1c05e8a7a810709f413a821b00be0034336866b0cd2020c2e980950b5a06b40688a8f01fb08340d440d18cd219b42e98539005e0a440068287050609d44c8863b062e03440ed8181120e03ae17d84e881a300bc148800d0cd213a417e894b041a22dc5434083801a19b43358083012a16ac2d6839f035a017c07e80eb041a0342075c4d3098a2a3c53d89910d5603ac54340fd80be0034337866d01a2083454789910c762a1c1f28e710a2d03ae3c6840281a3017c49b81a9151d025602f8b0d1b1224da041c66d0cd217540e280831b120c4a041c66d0cd2175413e8275043614e4006866b099a131414385ab0b5a0e7c29681811a020254068808308ca0ee44684083805e0a44266827d004a030c04189df01cd034668085391b52338a05dc02f0a461f9202fc00d0cde19b402f80bb05122bfa05dc05f005e003406880eb058a02ec07685651616148c29340ed8a0a0e0429a40bb850e09f402f80d101d60b1400680bb0a0a04bc16581168177034402f800d01762c3c156839f005e19bc33485650a522c2c2ca8523035a156c08c8139119d03ae00682a881a3017c017866f0cd20c2c19189f102ba053c08a81651aba2c2a02fc05f01762c3c337866b09ae134c2668ab705e62bfc176838501a22bd41ea83a905322594294896281a32adc02f8ad909ae134c27b82c905da03441f0802f05360a74185839f072e116c15240d1805e0ae4199829b06160c6c01189f119ea0c1205dc05f05e62a4406886ab15ea02ec08980ed038a38bc30640d189ae134c26282ed070a))))) (q (q (q (ReplayFast.packedGroup 6 0x83c1008209080a074c3f880b110b1074e09285b5021603ec083866503d2105c2f486f90e021c1435686c9141e10a408984350162126c24b874d0fce1fac0e981830aae17443df44358a72042c082875506ae060c42b854f102510a629c810b020a104c058875506ae0d8c42b854d1095104e29c810b020e1d341ab83630fde15343f34405899e09ec2fc8635020a041c13686270fe509b6058847910b50496082810702121e04058877a822719940f4841707ce17a205ec5390216041407d8107021220e43b689490faa1e244a3866308f207a420b85e90e021c0c3648357128a1534498849b06c619da031c4cf04f617e431a810b020a03ec08384d9050a042415586610226104c41c876d12921f543c4849d08f202f4092818f031625144378d6b0a22144c4a38921082e0db4371826d0cea033c0314125820e1f54267827b0bf218d44a484790462041441c849d04aa04243c4810b0eda198407d84d9050a049450787210e0a193c2da8405128a35ac27b8429128e143c490836d082a1b02214c4cf04f617e431a894902121e2420b86230bd5101607d8a0f0dee04243c4810b0eda1354140836f06ae1b0427b84170bea251a092c1051072127412a81090f12042c3b6866109aa0a0407d81e503ba07a40f0886f1202251c47780ef128a0dbc09285f503ea16d42e689390c9e24f42028dd0824b13dc28a856b12421bd420a867681df136414285111ad502f6267827b0bf218d408281070556044c20987d5129208c441c849d04aa042c3b6866109b20a1429c8573128a14f40c7836f017a04243c4810b0eda041441c80fb050a09cc0c080ef1202049443781e500ce19d433d40ef83ba396c07744218802076404e4113820a041c30085fd0225104e08281070bf60346068883e8207288418a89d880f701ec14f403181fe040c018440f8cb23a0c32e41f583ea168c2fb43e5878e0f3400643e385820dcc6bb43d789ea0f141564257873e02320efc3a91c6906d612b811b03be3672057c3710b0202bc2c08e85036a0e6a1eac3ab07150ee6291830881430a3405043a785b213b428d43a58216041c0214111850204141398109012e044404c43a38ca215621c9c3e101310e46082810903b2025a1c3c10b020a01621c2c10b020a0d3402c43818c4614da1b5cd930d161aea1b4c2310c5d0d9e27585ed0a39039e01080f112e6030c24080e686af063c1b7856a866b07a420b80a31b7e019a191c25101dd0c5e1468291090e0caa189c1e90bcd0c36220838a8603108420c82c085ff057c0b0800a85fb008c1a6830485f7148c1a9830485e713d408c42d59c060b460f58e2e8597186430f85790c6d0ae62ac8561032e35aa152c4f51a9e0c1c1548421094611ec1b9800c85330afc6bb803d894200f2145c31105350a2636e862e850f10f41c54283828a045a13ec145023109d609c823c84c7120c006423d822e08e408c42358baa176c20e85f6843f12b432d41ed8c72187a0f1c2c9053900f620d803c83bf07b40eac199046a002a0e6c13b0a39072e0858109027200420dac419095200320d8c6510ba506be22c83068343006c03589ff008608fc071418d8046149418341878b9a0d120bac4b7097212ec2fe8249085105ae1fe857f0731059e0fc86c282b7078c2c485e682b312ac13185d10cb105362a58572824735ac2b981018c6a148405fc6d30c6d02ee2cc823d09d2148431a40af88fa120c1cd40098012072a02fc0091c25016e0048452807f002470a403d80121ef201bc0090d8900be0048d72801b002426d400b85160026005803d0af200dc006866f0cda00fc00488a115f10026005803d0af2017c01b8b05005e1494335866904fa09d408a830b0012186418380250431002602d802f00161494341803d0af2017c01b8b050aca00245468b0d0856117c1c685b312d100fe005803d0af200dc0ae89ed010600ba01bc02f00161494341866b0cd20a0c13a8037038a076c45b80af007e2a3c0d581fb0416186422f8a3a815f00bc005866b0cd22a1c0d581fb0416245c30c403f806e071402d805f10f2177c1f083e9007e15944b08a8b05820b140d38507025e0c3201fc05b006e071443c83e907c2177c28082c5058229f409181ab0416287a01bc05f0cde19b401f80af0176177c01b856502d6239c09788e4806f02bc05d85df00b600bc005852511721a0c02f85f909a613144e6803708060f5c44583a3074e1b9445d838d0ace0e4205dc02f00161494341805f160e359c19980bb14de25ac2de82fe81770ccc02d802f00161494341805f160e00dc56a8023061204ac215812f071a0ac40ba40af82ca02bc09680ba815f059409685df02ca017c017800b0a4a008c057834d074a0c244b58a66815f016c017800b0a4a22e4341805f09a613142018db707d21b9443c856512f100fe017800b0a4a22e4341805f001a19bc336803f015e339428b82c5017e299c44b810114a221f415c410180be016c017800b0a4a02ec05f8a67112e008c3c6834d1b6a0c2439a842b0e0d02fe017802300be002c292896b02da0014184834d159502ee02f802f001614943418950815f00fc017800b0a4a1a0c006866f0cda02bc4508afa807f016c017800b0a4a22e4341866b0cd2134c26288b7150e00dc201888d07c600fa01bc05b005e002c2928023069a) (q (ReplayFast.packedGroup 6 0x1cbc112812500c603ec083814d1002062c0c482ab08be215c333836f0446090c414820510b213ec12380650d021a8c3b9424783ca062c0678d930d1a1a943b9422383ca062c13782230d0a091a22fc10b020a136414284538ae609b62a68267885201720c4c12503ca042c08280b10eaa062c11280fb09b20a1433082490446283c13780cf0e421a1403284b306de193442b85390ae50536082807d0162042c3aa872f024a018c07d810704f6133c0c4814d04ce07740f481e11052216440f80ef10ae0dbc10282ab08a616d42e68855092a192c38f867704da11762cf863688a7041408380b10e5e0814155810b0eaa0dbc11284d5050203ec3c785f5068a09b442d861909ee1614588862f0e1e1c4436486770c860d5a102c4d5098e0a0413985cb0bea103c1a2414d840a053221ac28104e6076a214c4d9050a153c2b9414d80fa02c40c4810b020a1d5403180fb020e09ec26c84cf050a10a40c1818f1026215c0a68573082614e42a8854f1086212c15582cb06da126431a864d04da3742214c07d0162062408581050eaa0894092806309aa03ec50786bb04de1c4c345868506d6210c21a881f085221640b385850b3e09b421dc62f10b510a603e80b1020a10d440f812502161d5407d8189044a1aec345826f0d0a0dac421841310ae283c389827b099e10a431b85a90862214a21ac0fb00fa02c40c482250d761a2c7488124886301dc6c9442980fa08940588063020a041c136885b0c5e1624295881f021a113a209c4d9050a144c6b5436b86da0cfe6c98247819e01920c4c1050cce199442b80ef10b101f6092810b020a03ec083827b099e04243d3874d048e01f43f986370312167c2ce87c701121fa411081e100f210444e282230f6603bc3f7818f06d5088e0c5836a8313133c13d810700fa1fcc31a86370af204143d382470e4e049426c82850fe207a420b81891ad61fbc1118609067e08843e385a709d10cfe083810b0e9a0dbc0c781e90cca03ec1378685020e042c033874c8447041c085874d050a136403e87f3024a1fc40f48417031235ac3f7818f0cca133c13d86370b0a04143d3824700c603ec155849d03fe283c39087050c9a15942f54189820e1fc433284cf04f618d431b8585020a1e9c123810b0e9a1c9c07d84d9050a13dc74184eb0bd615cc38287ef031e283c11182210f721f1c0b8c10d0a3102f626382730c121bc4207407d820a041c3d3824702161d3409284d90c42089c05e87f103d2105c214861900fa13dc0b881890306063c3dc87c30fde153c4d441718c42186420b81e90cc6041c08287a7098e03ec1398a0f0d6e1c1436886f70d5217a42da865d0a72104c69b87ef0a9a153c3f387c309360cfc002817080fb18840f4841708521864331810702161d3426380fb09b20a141398d6b0fde063c1b78a0f04de1c14342868f00fa17a469b85b50a72197203ec6210c32041c14284d91ad61fbc27c87df0e261c14085874d082e07a408280630a5213f4218862f0b0e1624675807d1b2510c620b84d5098e041c26c84cf04e618ac23983130fd216d4150865d06560cc4176801f06960ee2214c663020e042c3a681050f4e018c26380fb09b20a1413984290cb20aac24e843109ee35ac3f7818f0aca3552218c105020e1e9c24e866302161d3407d84310fde063c1b78a0f0d821c1431585ea8863041408387a7093a198c085874d01f6136414285730a72193438d871f0e4219cc50785eb030618ac3e186770aa20d8c3f344298cc6041c085874d00c6041407d84d90b6a10a427b85e90df21c146a98a0f0312060c0c787b90f861fbc4d4854f0a72192415544298b6a018c331810702161d3407d84d9050a35ac57e87ef031e13ec2958a0f0f661ee4382815b021a1f1a05ec2270cc6188408281070f4e091c085874d024a018c26a828101f6136414280bd0c320aac1048d6b0bea17dc57e87ef0b6a16142b2818f0c921c643908d91141e18bc0f084730f8e168c3f442098216042410485150021082608581090025074e077850f003102f631084d5098e0a0413980bd0cba19642f985210af2187205ec1050212074a031c4c7020a09cc08485f900c6196405e81d38b96172404e40bd80c6133c13d85f90c6a041408380bd03a602dc05a85ff0f59074e2fc84c704e619642da865b0216041c20281d308520824059874b06de0d8c3eb854d0f9d10a6100841703d2133c13d85f90c6a0344331843b0862042c07d810709b20a14089867709ee1c0c6b585e70c4a1b0413580b30e96063c3eb426b821604143a8818f1075074e267827b0bf218d40688201098e09cc32d86590b6a09ac0e94405820a041c41e80b30fb10346082810701a109ae0858107041202cc128874b0f820dbc2a787d68413042c082875106de0d8c41d854d10650806082810702121de4059877c83a7099c135843b086203ec20b86770e06074a05ec5f9098e09cc03186590b6a133c13d8635021613641428109017a35ac21a82010eda25243c48947128a07a420b84050d0e1a4467580cf1b250806085810501f6080410481250162216442d87550852215a21ac10b01f6041c08487d50fe61fc43a6877b0fde080410484298cc607a420b818f141e101638281d38c46179a05ec5f9098e09cc03186590b6a196c267827b0c6a041408384f7017a) (ReplayFast.packedGroup 6 0x15342b940b183ca0414052872b00fa041c0b381310162122c247883704460aaa0f2c105014a1cac031810704f6136426782850cce198433189d310760aac41f8d6b017a18da098c105014a041c3cd872b00fa080426a82810822102c20a8835106e20bc11182ab016609ac0c481310bea17dc0fa85cd0b3a205c41380d1045601d40f0824f0dd504c6059826b020a20ec0b3810b0ea20a1413984f70a2a1ffc0f280650d021a1435186f5026215ac08e85390a7a06044074189820a042c3a881070f3613642678027005619e441840b389b20a140594167820a042c3a884d9050a0dbc1b6883b105e02ce2878d6a816301f40828107014a1e6c238810b0ea2080407d84d9050a19dc35f84bd0e221a9c69c86870d2202c441d8d6b01de143c3ff882f031607941b540b180fa041408380a50f3611c408587510402018c26a828104f613642678563031e02c42c286370bee034427b85290a5620c422780b3106a035c40b81e11b960dac0138679105d035e082810b0ea2035c099c02700c9035e26c84cf066213bc08682a10a3502ce082858d102e04343ff81e5026502c608281070f3609ec2678369107e18dc2ce859f106a205c0f08430814b01f4100810b020a03ec083827b099e042405984910e9602c4155866101ae1f5c1b780a50c6a18dc16585850a4a059c202859d0b3e1f443e2808908d6104403c86bf13f61ba421f83b682cf133c13d80a50c6a02c4165852509ba18dc2c2810b020e01f4059874b01ae1f5c1b7810505561984248820109b207a420b8209045213e43e58189020e01f405980d70fae124408280b105561984085874b06de080420b806301f619dc38f889902cd08a607d8adf0bd610bc1f342098bba042c083874b0fae0dbc07d84d9099e13dc28b85eb0e0619dc0c4c46d08d61f3468187d0814b0624085810700fa02cc3a580d70fae0dbc0c7810501620aac33080a50922080403180fb01a218642378b090aca2bf4104840503d2105c36086770c5a1c0c2f541898216041c03e80b30e96035c3eb836f031e041405882ab0cc20294248820100c6135414080fb04f6133c29c864d0e3a1c7c364856b09ee074c31a80d108de19dc20b8405031217da0e9c27b099e148416541898b0a1c646c8871f01f6041c237862f0cee08ac20887c50b461f4206bc105020e02c41558661014a042c03e80b30e4a1244100806309b20a1408485731ad614e427b81010c9a034438d871f0e4211bc33980d703a6101206bc10b020e1d2c07d81e9082e17ac33b862d06c6283c3e781830aa21f02058c10b020e01f4059810509b20a1405884530fad02c6083807d01661c9408281090162035c0c4840481af042c08380b30e961f041b786670922080407d841701ae1af434d832281af041c13d84cf08de1f6c06b86348163029403e80b3098e041c13980b10cba196c2da8229080a091c23787db01af182406b424780fa080420b81e90216041c059874b06de063c33380a5092203ec13d84cf02261b0433b84fb0e061ec42f385850c6e03443da822b021a1f12114c10701661c94082810903130814111809c8163042c08380b30e960dbc33387250922080407d855501ae02c420282230fa6102c33f40b1882e02c206bc1070e4a09ec267846f08d61f6c3e880bf8b2e18da058c10b020e1d2c1b7818f0cce03ec25e868700cd0296085810700fa02cc3a5872504020414134825504a2093415587c10f9210a410287d7080a0dbc19a407d820a041c03e8839017e2514052825504a20aac21488d0814b041c03e87d5020a20e439b84d9050a02fc4a285731ad6040406b823108f214e40848789014a251c20b81e90162042c3b6806301f60624155849d0c9a1c7c3908677141e0d8c0c189310aa223420c4c4d9050a15cc085876d020a20e407d84290a9a2344498818309360d8c3604167893a1432092c6fb0bd5040613d84cf020102fe03e80a5128e042c3b6818f06de04243c4810b066a1db2052c0b100fa1cdc0848789020e1f54085876d020a20e403184d5050203ec13d84cf045202940f281dd03c221bc48088ef01de08144a282ab06de127405f86370be6059c06b85b5124211e420a8540817f04243c481070faa041441c80fb0b0a168c2cf893901ae11d42088288816301f439b81051072018c083827b09b2133c14286670cc2198c4e989450556035c30480bf1ad5029603e8247045202c40848789020e1f54082883900c6135414080fb04de35a435d868f1b221a8c0c4886f014a24e409285f709ee04ca0c4c07d048e08a405880630311091e39b81051072041c12a824d055608144804229820e01f43ea8105107209ec2678229046223bc22e80d6831304243c481070faa042c3b681051072135407d826f1ad21a3c6c8814d1242059c0928939082210c20a6c68f0d0a10541b541258b0a167406b84790c5d02c6085876d0316063c43780ef128901f6031810b020a03ec083812500fa02c4112872f0eaa053425884b9096e10442058415082e214c42a884310b2062411182ab048e103c507818b031e20042098856881f135408281e503c2200440f85a302cd091e26a8281020a1c84389864b0b6a17cc2c2859d0875088e26a84c7050209cc2e485f5081e17ca0c4c1050e5e041c121824910520814155414d820a01f4058810b0eaa))) (q (ReplayFast.packedGroup 6 0x17cc51a87ab0b12177c3cb802d82e228aa00cc4d50502042c08280fb020e09ec267810900c601f405280b7016a1ddc3a380190f52199c0c7836f016200b429c80650556074c12486350c9a1eb438c871d1aa611bc1138d910d921af4317856b082e161427b85f70f55019601685390162041c03e80a5016e042c08280b50e8e00643d4836f0cce1c8c07d827b099e02ec03283570dea19dc237846b0f5a1e8c31a86370c12165a032c07d014a02dc05a80bb005a02c4083810b020a1d1c00c87a906de199c03184d5050203ec13d84cf09ee01942da86510c6a1eb423782270a561afc370844f1b2219cc31785850bee1eac27d815b0f2204343cb406589ee02ec083810b020a1d1c1b7818f0cce04243bb84d5050217d43d581e909f21e74083810b020a1d1c084877701f6136426780a30d1a1a2c33a86e100ca11b423580270f3e19e43d1402d8162041c03e80a5016e042c08280b50e8e00643d4836f031e199c39181090eee018c26a828104f61364267802d0c6e1eb42378227017e0aac30c8249161214a429d85650f3e1e8457e80d10822102c20a84170f461e943ce87ab054217cc28485c701d60caa068c1050212041c3bb84d501f61af43608d5303ba07a432587990f5616d41a240bf820e01f405280b7020a02d4267827b0c6e1eb423780b102161d1c00c87a906de063c33384c701f61364139865d0cb602ec2be861d0dc6149433a85290f3e04cc19740bb820e041439181090eee102c20b87a504461eaa016c0b1020e01f405280b70216041405a874700321ea41b7818f0cce1c8c084877700c603ec2c2802d0f5a11bc113862f0e2219dc208840b082e1e8c3d287ab0b46088c3cb82ab03c205d2016c0b1020e01f405280b70216041405a874700321ea41b7818f0cce1c8c084877701f609ec26786350af200b42cf85a90b4e1eac3d184e903d2105c23586090cee0aac12481ff04dd00b6267827b0c6a02c4083807d014a02dc0858105016a1d1c00c87a9031e199c084877701f6136414287970442078405d82ab05960924292826f0d0a33ac013832f02c61e7c016844e8177041c0828797099e09ec31a857902161d1c1b7872302121ddc26380fb04e6197430485b509d2165c2cd87a301121eac23580790226159450040b180fa029405b8107020a02d439181090eee131c13d84cf04e6122c2478439086e12343d282ab0f4202c432e865b0ba2173c0a687990a4a13a430e86370b4a169c3d18797011201e40d189f68163041c03e80a5016a02dc082872304f6133c058822704421eb43cb86370167169c05d40b1814a01f405b80b5020a041c24782ab091a1e842ab8795048a154c29c81090eee1c8c24587a504461eac0f4810b0e8e00643d4836f031e018c07d8d3709f21e7415d80bf02b22b5c096800514e1006603e80a5016a02dc082810709b20a142b98019091e1234155854d0f41006603e80a5016e02d406880b1020a041c39184d9050a15cc6b581010f5a089c237866309ee042c084806301f619dc25e86e10e221a9c34886c70c5e02cc3ce82d3052a035c3d580ef0031035e2c281050212041c3bb84d5099e07a42c38d9307be1e8a059c105020e13641428d6b09ee042c3a380b308261eac3c8818b0ee503460828109020e1ddc20a84170f3a02cc3d540b1814a041403e80b7016a041c39184d9050a15cc6b581010f5a089c331853902161d1c084877700c603ec259836306da1e843ce81310aa202cc15587950f5609240c181e91aa9029603e80630216041407d810704f61364267828504020294395879b0ea20794058840503d2035c259836f06c620ec41985730262154409185390556203c0688253030608c46aa40d780fa08040588405082e07a40f28105020e02943cd847102161d4403180fb09b20a1406b82ab091e19dc25e871f02ce15cc29c864d04d2043a0b3c07d040202c4202841701f6041408380a50f3611c40f280d70556123c0fa40d780fa08040588405082e07a40f28105020e02943cd847102161d4407d84d9050a035c25e81890ae6059a0c4c1e500fa08040588405082e041408380a50f3611c407d80d7097a1a4434386770e0607a408587510e56136414282091ad610a427b8101101e17ac06881830b0e0dac0328835031220ba104c105014a079403e82010162101420b81070f3611c407d80d703eb12f40f4810b0ea2059e135810f8d221a1c19f40d780fa02c42028105020e02943cd84710e56080403184c704f6133c139848b087210dc2468837106604c441d80d702ce154c0fa80bf0c6a196457e80d10a56173c27d844f09d2043c3ff40bf8ca202fa0fac10505760d2c41784f915bd02fe26a84c704f6133c20185810c3a02fc1cd4167882e0414083879b0e56131c13d84cf04e6197432d85b50b9e0534292861d09d218dc2d385850b4a205c189883500ea363a0a6c4c709b20d6c1fc8ada81af0294082807d091a20cc098826b091620dc10080b1080a105c0f4810b0ea2041c3cd872b098e09ec26c84cf04e613dc06b865d0cb616d42e785e90e06053441782bb088a1494092c6f10c6e187206bc4f7014a09ac082883b00fa08040588405082e07a4083879b08e2042c3a8872b00c614e4080835701a21bd41188685024a161c2c485290a5620d440b883101ae113a098c4d9050a) (q (ReplayFast.packedGroup 6 0x131c085810709b209cc518865d0aca28ac27585ed0a2e028c01d815502ba276469783170091028e510830f1c92284a01dc4d90166006c1c38e3705b21112016c03b005a0894014808900c6041408380c70032131c13980a30cba15f430e8525144202c40528529016601f600d807c8167041413d84d9099e0a14197816310090296085810504f60a1442d875b101611c405281628163089408581050a56057442d875b08e20e82051c03b005a089401486390112018c0828107018e00644e384d5050203ec08485390ca2148451c861d09be16042bc85f3146a028c51585df0ad2159c42c878508e2170445d824303ba122c20586c0814728d411285630216041408484f70a32145c05880a310b21e14411875908e201d41ab86db01a502c650681ad027638f450440a38216041408480a310b61d6c3c3882506ae01d437a86970659028e26a8105099e14a42c485871032352c40e402d805202240318563020a041c063801909aa0a0405186510a4228e4058883f0c3a14ac26f8579100617cc51a883d0b12177c0168816816302c404480a30a4200a4328810502161d4439580630076006408380c709aa0a0413d84cf0c6e040451585f5107a13e441780b513b200ac0598830816b1354085810709b2007c3a7830906960bb2059c4d9099e009c3498330816302240518105020e031c00c827b099e28840588637016a02cc41840b58a420c3c3498a128167148426c84cf0d260caa058c019020a041c0638a210112028c29080290ca2018c085875106de00ec41c847102121df44e384d5050203ec13d84d9099e0a14139883f0c3a08c429485810af220c41ae85f3065e10cc41e8027082e355a051c03b020a20e4238810b0ea21cac014808900c6041c0638019098e13642678273146219742b28a2b01461494304883f046214a4418832f014b009c1d040a38afa09ec2678124805302240318019020a041c063827b099e074c1658a310a4a00a4420853d0162203a014c105020e031c00c80630112074c13d84cf0596149401d810b050a0894052847101461d741d080270052058c40640a39442028c51840b19462288405883870036040c08f40b1850a09cc0c08a310aca28ac2b184c709b20d6c058813b074d02c65108a13061e047a052ca311442041442e80a38a7a14ec0d240898032041408380c7098e09cc51e80890146196c05285ff0bfa2172052c3391071028e0828107018e006451e80890c4628d42638273014a02c441c872b101e17ec05188408163131c08282730bfe17f4397881310ba028e32c8555014502960828107018e006451e80890c4628d42638273016217fc2fe872f10ba019432c80a5109502c60828107018e006451e80890c4628d4263827310721cac2fd8065108220cc32c80a58aa6028e2bb8d308113041408380c7003228f4267827b0c6a018c01d89c710b620fc2388601044a219c0448207020a042c3ad818f01f609bc34b80d5005200ac29b4089821204143c3873303ba07a4416820510c901960b2810b020a0ccc02e40638032041408380c7021609ec26c84cf050a018c31a8a3d00ca15cc044885b107e1804136886681130a1426c8105099e09ec03186350032041c0638a3d00ca35ac2b984c704e6188c51a80a310721cac2fd80891081028e263810504e617fc2fe872f10ba022632c85490de1019641d88570bfe2182031c105020e031c00c80650146018c214884d0aae0292031c0a300ca0414031881102622052031c0a300ca00ec00c8105020e031c13d84cf021202c4290806301661e0c3988861011218da059c10509b20a146b5854d0e5a040442840638a4219440828107018e271c26a8281021603ec13d81090c4211e4118861d0af217cc51a80b30a9a20cc3bf8753109e09140c181e90b1209bc031881a816708c423c82810216041407d827b02121e0c41d875710be09140c181e90b1209bc41080638d2e018a058c0a300ca00640828107018e02960b78a308147019400c8105020e031c085827b09b2133c14281d3059615cc292883b109a028c40a80570296006c0b1880881472884085810700a60bd418580430205019601d8019020a041c063827b09b2133c142833300ca02940e982cb0ae614940518856814b0ccc085810504ce0ccc085810510c2182402e84cf04f6041443086370e6204243c18639020e05942a28a31011302cc2cb8821011201d44f94065866600640828107018e131c26c84cf050a09cc310861900ca15cc32e88570afa187429280a394420bc4423832f00360e1a032c6210c320ccc00c8105020e031c08586511472283402e842902fa282421a81cf1055018e0e1807301a500ee00c8105020e031c08584d9050a1e6c3d3872300761ea42b98d6b02021eb42ff8a3d04da186201dc105020e1e9c3cd80c70032131c26c84cf04e6018c03287ad0bfe14a42958a3d0f3e1e4c30c865d0afa18742928a21065e00ec03ec2f506660e1a03cc16500ad01960828107018e00640318a310aca28ac391827b099e18d431b80bd0f5e0b2c29e853b0a4a06945104063820e041400c80c700c61eb4267827b0c6a148431b8107020a1c8c08487770166165c3cb87a3011201e44f940638ac6041408387a70f36031c00c84d5050218842ff852b147a1e4c30c86510a42187451c84df0af2) (ReplayFast.packedGroup 6 0x424692809883970a4c67940d581aa04460848105012e0264140827307fa072c0ed40d581aa044410d83910549044606a811105a6086c0828109012e076400282d904d1044606a811104360e440028a6a843703541578298822303541578299043613cc088839101aa0a94082810901320f841c884d9099e0c14000801d004a02f4197824305b20ab2121c005148a298c1268a528223035415782990212041404c83e104f609cc10c801908560e3416540d582220a44121829705a20414084809907c20c1406a85251a5d0a6626a84c7020a04246e641118222090c168810502120e4c55d83050dfe286a121c2fd022227e414b82d1020a042404c83e10486375c54a42438042090a088c29705a204140848111012e026415b81c507c20be4181821b06260c5c14c8a9a862f08b46848a128627044416882fd020a042404b82b701320f840e28dd704362814189806d13f50c4e1168d0913e50c16082810706090c0e08281070486370c181830592860312181c24309e213642678025065e0ab2121c24301a90bf60838109010e0be616c82d0852f0b440838109052e021c16cc39f020a04246d38098852f0b6414b89f885b30b640d9829715990b6608281091d52025a169c105021213fc04c42d195860a5e0e5811084370354082810704f609cc14b821b004a030a121c6930a4a090a06ac4c701a90b2e0828109012e02640ec840114ae001456142bb862a05741c042b7820a042421042ab80420312152c00514ad0a66559820115410a5e263827b099e09cc10d84610031090e263827b099e09cc10c8242824b15f4092428987920f3c006425389de094a142c48307b109be276851c83ab13bc6b881d50235037e07280de833708fc0058199033507460cc81d08337066c00840e5810a022c24280e483930dd42a881c883d715ec1cd41258a42049201ec03d1ac5026e0f5809a84db38442d8425b8436096c062403d855a00f41cd42639ac60aa420c826284d707046ce41b589e606d2057c525015d044e291811284d30424083808713e9099e06c80c284bb0a3c6794251819a094212ac37d1351094e0a4811884a306b4046424f852236ca051c0230145093619d83891cc20a5c17a42498612182c2ac424786f6067e0cf8572848b0cec4cc424388c60062120c31105ed087636b83ea81ab09cc267827b043a0352115c20d026508a62928308844f345c604415983960562076c56501d9056613a8dff0272388c09581190322097c0ac422585a2002204ec591013a015403c422388020b0a081c3a9020508861058153835604840a9409d83b210042a1812b001e027210fc355068e0032107c311053d082618d815d02290816120861684030e0c036404380d6010a091c1231ca902ce1058ce68147028c05941f587563b040ad40b385fa0d3405941e9838a38ba0f2c30b13fd0786159829a83bb0ea473b41d3800a2eba0e6c4f309ea326a0dbc6510c3d06d627a8bd68363057467b41af84160fd20d1c31b053d065e1d5818d9b060e220c5c441041e25020c4c19d1ad5061e18d88ea82fb2f6c1058c5882eb04e46f1417183b238ba0b7c20b02a1059e0ec812a82b70eac14e40e3897e132c1ad4045875a39da020c041008a122407141239cba04fc094812b0112048a0acc2d10015053621f86ff056e0be206bc31f01ad052e26f83ed06020e6209dc20b0267376c0d54131861e3a02092c6510c29048e15d81230576147c1ba85510ae5048e0cb851e823f08446734113803e0d0418f8304821f0fbc1cc41039b4e040a059c299061102be22c80b3015e0c22086c47b0019042e199859082070d8414e410187ba13241ed40fb99be0e6a077c43d1a1903ae2c983e1038a17742eb40d7864a003206ac4650031034627981b4818f0a94182405f8032017a03ec37100f902fe2bd8e86817b14846a440bb88f20da205bc4f107a6358a05ac521074502ce29281ae816313bc0e640a58afa06c203ac25d00e9028e0118384811310740c3408189ea0aa203ec4cb09a20dcc15482a709e20f6203cc1d9025901de0f98081038501d630884a50cb501962bf83fd0739018e2bf83f9073900ae1a983b8805308340a84019820e0064085802902aa01e2014c06500320c2c0314019805600640828107018e042c13d84d9099e0a144ec816302ba00a419781030ec500a60828107018e0064015828504f6058c4ec815d02161d843b3807d0bf21d24112847100521244084874505020bbc29284470dbe1a64069807300ea01dc3af87651ade070a03ec10b04f6133c31a8a3d0bfe1da2015c019020a041c063807d01122884011830b04f6133c1398307060614942918635147a087c1d2810b020e09ec14289d902c600ac0ae81b70f7217ec3dd40898616042c08382ef0206006c021407d820a041c0638019021601940aa815d13b201e600d804080cb00640828107018e1364267806500f2288403e832e80f3053c011810b020a01e2032c019020a041c063827b050a018c0b188af11460194510818d04f6133c31a8a3d0bfe22d2032c2f500ca053a031c01b0749012627585ed0a2d00ee27585ed0a3100b621e82f680530224014802d00761824267827b0c6e0a44697403b820a041c063801900c60224014802d144200ec29c8651012228e201dc6070c12133c13d86370ac6)))) (q (q (ReplayFast.packedGroup 6 0x8667128bd0802f0b9c00b410b821626920fac5dd0b1d076672182db04d20afa0e9c2b70a6d070e0028be882e30c4474f413799e62c7a06fce2d17c902fe6798b1a8163160418b40639c5a2eda01cc03905fa2f3c01c817100c50226279815880c7018c5f880bf17de0ea4044838f17b902260318bf1017e2fbc1d4803901122fb471a81ad1bfe380c0b28d78811304dc044822f058a02c205fc4f302b200e205bc0f700ad01f60e080b7001e02fa034c2db00f900e60348baf0072001418f8bdc802f391c00b80ab050901f6160807d07fe087a034c03909ea2ebc5f88bc1000a2f74034868909060b6c0708b8305722fbc1e380df007213d40318baf000a2f74715806881c313d40bd40df87c2086205fc3d3011500e65d78bcf007202fc5c183a703ea018a05fc3a701370e946af4039975e2f3c1d38bf11782018c147800300722fbc15c8a6517060f8413e4039851e018c001803903ea2e0a026c1491cba01341264039838200e435c40778afe0a4c0b581d901c20d1c2ed84e9094a183c1094063857a2fac03184f503a604e413a82f3044a037c05f8399038601dc04d4063979e0af40318bdd17d6074c09c813d044a2fb41be839885d3129c13d42bd97d60ff41748bef17e20af40e983e1027a21e45f642e989e605640e942bd83d2074e03181d317b90436174856d0a3d018e5f58063057a04340ac406397d62ebc15e831317de0eb45f8816b0602018a1d6cbc10b6a076c15c8b82862715ec1898670857b0fec5f5421984320af218bc3fb062d0e9e0028bdc874b10042c8805104f509f613d80511aed076e01e83fb02b2368413d826103b606e413e43a387d221e20efc2e503bd03b65998b2f01da2ce2169c4a105a50e8621e844317850d4607e8c4c86870d0c1a8432b878a0caa1cec39d04160844632439d977e08345f44289851208e611c8162872f0f141cb419d833a147a1c9ccc90c4633121c8c0e71799077e171800c81db03b459884f5051a000c73a836a81f710f41c5839f055a0c2c01640ed966e2ca417784f501da04bc55482c501420e7c1e28e3503662c52076c119165e06b407d8b2b1c6a0e7c05082c51a9e0c2c0768e0d0c46024459d40fb9c1a188c59d8e35073e0c3c0ef8b310b0203ea1c6c3fd19be0d1a0cac45103290c0e0ae824a82fb05f4108820d177907be2448dd2837f06fc0054089811207bc18182c0870f0c3c29b43858af218cc2d642859ac60a14154437f984a10f460d437d873e078a057c0a700960042012c025015d0dee08782fa86eb0ea40c642338622382a0f8c1f10465099e00e826686d700842ba41b1862a06c21abc2c506660af21a8c351001903ae26f81b3075a38640758dde86970d2c63c844318cd0d2e21f844118e10c7e2008e42854b05741a541ed83f607b2123c51d048e145a0cac449001906462ef86cb10f101060c88195008109b61e5826c84df16141ab423184620a920bdc2db02f5044e22a8112849315fc18f419f8a460922024c2a9029601242f684c3033e09ba1b4c2c9052d0d8e18d8ec886c30dd42b0435d895200341f8835a86b3107c04b434980b20d641a44357867e0eb41da8c4e86ab0574694434d84ca06020c1c36d03050ac624982b0854b02ec23c82a48563101c158835f043b087435e434986920032004c25900110c16239830480270b94050842500250d2e18a8114868f15fc1ce41e18622078417a434581b235621a0c0a70025098e278826284af00d414f80cd04ad0cfe5c98b9707522e3202dc00d0982130c02d858107ee0e7219cc0d901090cd601180ae8297358c024837b0295049631085210afa19440928617085607ec69d838a865b160406f432b9ac6137c1cc417b9c8605ec15f4325847a058a112c4df025604640948225022d0c8e2c082931a790c7e1fc8317873a0c4e1cc83019aee0f8c251847b06020032182c62f0daa0eda181c4270be50bfe00f80ae85fb13d40ac42a18542068203ec07d1cd50ae60d98e3c84370c6c0ae853682f712a410d410f877a043a05ac6510a4202d415c857102f5086e1548d6306e2086a17dc0a7002e00441bf82ec85f30c6c14d4107841a0a8a070c4df07fa041c0b5408781c2021a086c4df021a0e7216cc6510a42156a169c41b00190a5e1ab8743052d060e0c18066852f0dbc14b42338466096400542d183520e2c2c68602844b097c11242cb82ba365c15bc5ff02a10aae10d8d62854b1a74069429985322d241058b26853308441068b1a818703c40614297831e019a144c27904fe070a06fc3c5003100e60538085007208fc06f428181e2026213dc0a7013106de2be8521036d09ce17082a884d312a41548371043d098e2bd83c30031093616f801484872fe41068bc2803300641cc411382261134006403d89be21ac1fd810c8033006401e42258032089210fc01904c5086e00c828883ab00640ea419b8032066a10cc019043d02be00c80ae81af006406b414b80320f92088c01905fd034600c80d0818f006406340098032002202dc01900b500fe00c803e806f006401b400d80320032005c0190015043600c8d7709460f8c1cc814b0219041e0ec812b0bae142c0fc85a1084617da015c0230055041627a811681ab008c17d401981aa006413d82730432041408382aa82130c5466f40d581aa0444541842b020a) (q (ReplayFast.packedGroup 6 0x64e0a384ef0afa19440c881fb032a002416c856f007e350c2ea85110d9d0646328857d0a420fcc0fa811a8013051c27782590322064c004811680ff001403f824d196d01fe10b824d198a13bc5328d2b1a2e0f84215807f17c5093653a8d28834b28745f28a190752299469581a50812089e21682b0842f01f4645807d01662f3407884ef0292270c6c241df80fa345c6948ce7179a05740fd80f104ce2d2a03fc02100fe0a02070c1ad04a501fe0788973018a085c03f819080fb0384137807c817f39b40d282f1044901f605f81df00fa13d4002828d007a35ec62e8e75177d077e03e800503b300f462d407d83b2038403e81df097e033a03ec28d1af6038427a8005048e345c03e8ea3026d07be65b835516b501f61468a5b026e0d545f1401780fa005a067c4c1019d062616c824d0311077e27a81de832b09c40de819081c30a3467980e1078a02841eb8379032a0f140f7419581c213d41eb822707ee06520f7c1ef065d06561e2825506560e5c172819484ab0b8c18e82a684a300145b242478492316a070c28d00fa36cc070422983ee0ce2070c4f5051a03841148d7b19e6091a114cc791af6345c5fc40e1851a03846bd8cf3045103861468d7b19e6038412884f51a2e070a114c4f501f600e468b8228802f13d40a4801684a331c45a48bcb0696346a124cd170071091e118820d1a2e0fd4590423198ee319c5e1821107422502114c3031681077e1138081055a0f3c0ef422786420c740ef82aa84470014659421f800a32ba07dc4f501f5075614a8bf48323051c0ea4069801e01a20a3c14703210866250827a81730e7c05c417b887a0b42092c389024a0f840bd4087877a021a089c4a708c102e610580b904a206a206bc5f50709007e00f852502260c1c184834f01ad083e18d838084030bbc01e41ed875632da03bc24f00ed01c610f805b00e20d020f5c2ad079a0a820f2cca900da32ea0edc33b1a1506d638b82b31ba9036e005803f0193036c06440cf88aa033a0c3c0fb18b504ae0358010819731cc6278187168500be065802f018904a601e80231abd048e193827280ef0a4c6bd8076823f0a4c6d9410b873e10ac0f540eb827600e2067c023068608a2066c15d005102fe1468db2809313b4173870d0092091c2f7828481630ea4107409d8666018416b405185de014201ec09d03b202c401e828f00060334010828f016200f411980be819b0a3c00180211779027601e809c816300f4028809d9c6200e204dc537046200d204cc16d09ea0b72028c1d900a102360e0808c80a30144705830f00a338c4028803d001e2f4404d817d17b6042c04c409b809a2f4c147809b013a02f45ea816d1a520a94736815503ca2c7204ec00f17a208045ec409b801e2f440da806d17b203ac04d8b7e80c70c5401640519c4a0142029c31100590146028803d1c622eaa028c159007a0144031809d00a60a3c4ef8bf512e21642031c0b11c4a097403140b19c4a097401e83771bfe00840b28d6d1639018e5fa800f184601b41bf82f680a72eac279806280a300f4718800f043100f60ec8053007a014404e803d00a60334028cc0900a600f41578051189a003c15f80cf18e20d2c108830d07aa02e41cf80b11721033e0678c6d02070ea40d140cf92360d5463540cd80a600f40288c6f189a003c0918c6902b204e426e84df09e604ac63681c507520e2c13c86b1085607b41a5405380a6345a058c0cd1ba5014e110803d02763064028803d09e6040c61b4051801e00f4633800f055e05bc0ae8254807b07646de80511bc20b1401e800f189e0a2c00782da80a336f401e800f00a20abc16f831105ee003c01e8c75009a31cc028805318160abc16f834b0622024e0b68e6c80a7003c1578dff02ca35b416f4051807a003c6de8c4e807b36f401e404b924e0484167403d807a012c712800f1836082c68c82231939012e712800f193200f40598c1a807b05646ff813906ee012c09580530022024c6bb400f80a20a3c6bd80cf007202c4007805107f60b0c067803d044e345c638811f18d5033e1fd85ae80a312d474d828f1af602c40288bbd063e3162028c28f049201446bd8e9b016200f40be8d17013334645ec4051896a033a007c28f00060fec1608d7700a2014c04c800f0251033e12e8e9b0162092401e8159026a076c6128b2b170e05f45d580cf088602e216ec1cf0be204bc16e433f8282045a196c31110c509e66348c6d11c204b2137c4f50659023604681d18232074408d4191837235c2096c12d02520714097819083b313d40ec404d851e013400141f1852a09ba020c279008101f603e826a8327064c0f8414b89da052a18fcd7d0666243218bc0051951095612a8ca8862733cc59f425584ba2d9a112c225071500ee1b38255007509be19f826f075631da021c02101b2010a180c0a705010b7e62e82db84ba2d0a15fcb4104ba316a15ec3ab1daa25ca15cc1fb0dd90ade1f486fe809313ac173804884fb001462d4269800a2e3a0fcc1f90ba908162338ed71a2107d6290857d0ca208140fa424d8a4219441b082d8843f160410f41f58ca215f429081b70c2e11fc31b417b83ea0292034c17b00d108be0028c5c816b03541a980b4844b0e7c747413f8756083a091c13f1cfa048c16f8e5d09d6072428d407787fa01da10fc44b0781) (ReplayFast.packedGroup 6 0x5c458f401f814e075c07280f3012d007612780630012010c35c815500fa00746338c4f18f20c3c0e98d0c803b018c00480430d72007c279804702aa070468b815103f6007412140638012010c35c801f09e6011c0aa81c100fa018c06a815103f600740be830f1c3a00b45e5401d88ce007413383d10225018e00486b902aa070427980291a2e09740a881fb040a070a00fc07f003e01f403180b11686313c1888863178638c411740b180861ae40aa802900c501fe00f80430d720554031843d00fe00a401e82410127001459f407f80c6010c35c815500fa00a401e823680c7010c00f800900c600f412886b902aa07040584063800a031200fc0430d72055400480630496054401c81fb003d018e02184f3038200246388249003e03c40688d848087010c0f380628087037402180d70126032403180470012343403f823081bb032406cc20d1415035e0498c671a2e00e471883168127010c06480ef00c6024c12e821e8127010c06480630752024c06ac25d04f9024e023800901250326064800918f2345c00280dc8193018c02180c9001238b470e8dd518060ccc4d840c980120974111409383160e2c01c807f8856007606c801d04b63442023c1bd02c2046a021c04300c601fc03e80470036357c746404780fa002421e802d0616024c02381b912820464114817c8127041c62a4047928207ec0be8267008e03d4088407f80c6002403e825d000a3242021c06300fa002464a8c9300fe046c0aa838104960c2c021803880ff06b41a840638012024c277806301920c3c06a807f16e2218c0278b2080ff00b45bd8b7707521024164807f16c90356277800901aa035c06dc2cb05ed035e66c8eaf046632f206ac02d0012001414f823307523332064c00901922d9c5b48b6b07520c340278038819300240648cd319a2057410740c98012032408180cd18d903260818cd480c701f400480930192018c64f81cd05762d3a031c00900fa018c5aa8b57087a250417b820d1a09018e27784dd001201f40318ca302ba0c5415282f51366329a064c00900fa2d3464a83f5041a3132058c31104ad024e06a8005012600f46314093800a0354064809303b202c401e8b3e81ab0324004800501ae03540258cdc81ab002406d80d5062200b4004803d1999036e01e8cae81af032400280d70012036a06eccbd1c622fe206dc04b007a32f206bc0090752035c0588287007a2d9206bca651a2e0f84180803881ab012c5bd40c980fa0014064803d18950326002807d019200f464640c980fa032401e8c8681930314106817b00fa00f464240c580fa002401e8c90803f25cc01080f10186037410c84608013002419a800500121604007829300fa007c6258c5b02e20c4a00fc01f000a002403e81cb016b003c27780b31d4e2d2c75180e081670884038c1350071007e00f83230011007e002801f0012003c2c082930166316c189828b058a043c03840b38166002400782931a2e35ec1238be117c60a9409b40b3803e0024007858101663a8462d40b3801e0a4c68b8d7b049a2f8a00fc009001e01f46258c8b0012003c0ef4009849e007c0048005012700f462e401f825202cc0498009000a38745df80210006139427380c502aa057400f8b3e8167093c004827c812702cc10080928167002403e82368127002403e824f189901fe1d48a6507c237541ab840880eb044408b40098252002200fc06b0689002600280750d7209ac0cc8155038213cc2bc8009016634a468b807f04da024c00f816304ee035a049c07509e6070435c8155000a002405980b51a2e34a403f85210af2024c062c3871a1a0ae40a84093996200e40498d1881671ae40aa81c109e6345c694807f0166053a03fc07f17c502d603e8d17179a01fe48e807e816705940c44075800a002403a80b3016a32ec48c8bdf045a01b465440b5816a073c71e89191a3206b40fd80c501922f94102824f00da05da064c3a90bbe34ac358858f0856186a062ccc117c2040c1028b5c816b332c06483a91a56299405a8083196102d65698ad1061e102411382f4816701f464789191c7a2f3468c81ad009e024e0fd807e80eb00140048075016a0314059809319523a8c5ad409382ee024c7518b60818b002405a807d190a3a8c5a580b383ce036a049c3a9024901d60bf808302fe0024002857d016601d465b8ca9012632d203ac1e7016616d468b814701b2006c07880c3018a07ec03a80d4816701f464581df0166013c5e6417f849e01f400480050b6a03840f7817702fe064c270831104420a7c1d48d7b17c905fe68b80e1028e05dc0c980f102fd064e5ae809316bd05fe120831108560a7c6bf83a903f6339c6624177995e040c5ac4147848e2f8c0b681a481c332246428c8b054a2d2a06dc6510afa06440fd80d481270c3c04940d5835206ac0d681c5023207e411a40c999962d8c0818cba801300240a4826a816f05fc05b407f804203c4061826703a100ae0eb85d48013051c277807d00fe14840048291004603541a9802b09d21134305819f0ac215bc2b6817f0662002c0888e0e801301fc002819303ca01f403f8005032614e40ca8009039e03840d34009828e32c466581dd1a1a2f9c21580211baa0ccc06d817f02ee002406440db8a4215742b0856f0caa036a064c0c9001506566428091191d))) (q (q (ReplayFast.packedGroup 6 0xb2461d402989c20562011c1551c0500864fe8155005100760f981f70231004e1b282f2801b13b43868ac905ce1c24241814b00a60cba004c24f007a00240068061007a008400e80130046002403d84f3070602d2011c009001a012c0e5801c804333f400ec01d002700240068005007a2e3a006c03d001a004c019807b09e6001462d8cb11a32345c0fd803912e6072c67e842b19520f54642401380f6004c010800d002616d401980b1000a2ae455e8cad195632140b681cb19520eac6b3838907160a7414f846d0561004e03d85770066004c02f85ed0cae00aa009c00d000a2af455c807b09e616d465580131cf60c8c6428ca907560e2414e829f0716101c166831909160872009c00d000a316c03d84f3006632cc1678d17038a00e40e58a5b118e32a464283e11bad003603d80330026017c00680bf0012001403a89fd0292055400d806b039638e407b805900ae038c0b7825f006e231c0114075801a004c019807b09e6024a02fced909e6044403a811b028606fa006c01300f602a42bc852109e60c8c0198ed9017e00144fe814904a605540af81110caa05bc0a881fb00be185c318859f0a3a043417582d3001a029422b806d17cd004e0098005017e00cc051807b09e600245058d170165004e00980330152001404c828d018638cc04389df17c1021e719828d00f613cc04340c3996a32dc0b685650a8e047400483331a0e006c035804185ae0164020834c802701ec019800900250306088833f0301024e09189fd0292094c56482e71352024a05fc0050162312c01981cb00d631746ea8e1d06660b5c5df40b199fa00ca054c005015200cc03d84f3141607ec058839c8153001463280a318ba10f403d84f3044a03bc04b40a3839600ca009c4f300d6004c52d80a303d60aa2051c01b064e0ca400680f9069100ce00e8033000a01ec59f8c5b1896028c63285791bde34346dd818518b9028e188807b005a317414f810b05ed024e2d1851e80fb05140dd4033803a026403d84f30126001462d807d00650266131807a812f0804625407b849e01ea04ac23b015101ee051809700f6026405f81e7001200f40308d1700720024080806b007a006c4ef8e2705ae07240028ca9195e32141d481b3012a0a7c294873e817f00f413e809780f6079c04b809900f6028c01e8009016b345c0028a0b016707ec01180b180d625cc38582d6810f021c0b680be8153006c2af40978012028c01e809704d1028e1468cf300f502660e5807a812f00146318ecb189501ee00e803d00f609f401e8093000a01f60ae8ea31a52318203dc03d003a001462d807d18c501860028b9a80a713441708284809f177c666404b800a2e72024c31501b5005627a801480870cd4642403f8422110c15188628077002c088833e8067093c00e8093000a00740198c65030e3172019c01d000a312c6328c5d00a6316a018c149064a27f2017c14913fa094c1738ac9051208e42d1819c8043052401d89fc803b0074010803d09ba028a010c24f003a00c427a8009004200ba018c04f003900be11080050072008e5e68b811bde2f7a010c04b09ea137c00280b3016a2d940b88c90803b04a4018801d004200bc0028d17004500560a489fd05ce08f43ba80148047149458f8023018e0c2c18e8321019e003400980611d9100be1168021804200bc00280091a2e2e02017c00500420074018802f1a2e00cc13181cf1c322f92019c039163e2f9c0848064805f00bc01980991a2e00cc29c800900722f9c02482a517c100ce019891900da00e2019c28d006600fc05e8cb11c6632ea01fccad1c6632da019cbe7017a2f8a018c0050042012c68b8be8805f2d6458f8e3316b5008652d801d8252001400e80970042345c5e64021801200c40aa802f00420854019403180420a0c08b811b028200fc073823b018500be004815102de07ec1c8401d800a00740048b171a2e2c7c09a802101e22d6c1d5838907160a741f0842b058a0a04463806f015200ba00ec097003a160409a811f0442010a00ec01d049e00240a981fb0416080c0fe803119522e6c15e803880630c4401881ad05ea0bdc14f81a7091a10ac23581c702420a6c0a7835f081a055c4b98a19143a1b02018c00902360554694829f03da2e7a00ec0971416093c10581fb0012031406081cf034e06b400e811b02aa00c401c80b1004200ce11f80c2806300c418882f50516090414f803500660db4246840d08d601ec6a040c5836e10ac1208ca907aa2e6a060ccbb174204fc65840b181ce00e2056c1351645025e04b80050096088409a8be8812f025c00280d916c9025e04b80050096324204bc009012e001402580b1062202b2058c24f196502b60258ded1745025e002804b1979021e6bd8be280fb2cfc15d8c6480c735ec592401d8cc2199456981cf0b810026031801d001e0a4c03e8005189633cc00e800f00fa002464880cd1695018e00e81cb00c600740078009010e00146328b3f177e047c1968c5a810f04d400e407f815a021a031c01d052633cc004824f00c6137c00e800f000a02cc187817116ca218c09a8b1e80c7002400e824f000a01fc00e800f0012345c09a839d00c501fe149800300ca0ff403f80c104f5021e26480868023045c11e8775002101fe032816b07fa0ba410940639a322f9a021c00f0072) (ReplayFast.packedGroup 6 0x960048c2c8043003c002800705260084020800909ea345c6bd8bac8043003c00280070042317c27a8d17026a2f82010c00f0aca011c27a8d1700420cd409a8cfd00720a9458f402184c6003c03b802102aa041470b812f035a140c07e804f199d0086007829302a235ec1ce40078396001c002800f18962cfc630820918bd001e002800f00420a4c679811d004a001c00d8b5f019a3322012c00f19122d740d180cd035e0e7c661816917c1001e007829319e6047401289e11696278c0178b59000e2c5c6bd807f02720bea017c00f052633cc19a822b16c900962b2800f02ba0a9406685350636010c6484021800a003c0048c2b185a305c2b281cb165a01c40ae8534803700140078c2d00ee331c0488cad004a0bfc5f181af16bd001600d82fd0009006e017801b052633cc010806318a22cf462c815d066a3134682811480c7006c002802f052633cc099820b023e04d402ecbd3163a0a9401c4021852633cc017801b0042314459e82a5023e3132010c22b000b006c002801f8042301401080050032007a017c02f00420172017c06300ce02041498d7b049e2f1c635802f036209bc5ca408180c6019c27a82931a2e01dc1278d7b17fe00e406680911801018e03384f5052633f45a38d1700c5019e00d8c53052633cc5a981af0729004e009858e803700cc00d8067006a2dd401a8067168a00d40338081041602b2040c03500ce34640d581e91665019e01a803300ce137c0ac808080cf00cc01a8067010300840048b2880cf00cc01a829300ce3abc04082c9066a0a741cf839b08b60a6409940819af603aa033cb47049e04c45a0405d8012303a01ac15d0636019c02e81a3053614dc1d883b50c5a3b2401a80d30d2a19d404040678636057401a81a300ba086c18d8067053602ec387867506c602060c18d6c80cf057418d8ec90a6a0fd42fe85ff040e0c6c14d82c706de063c331847501fe35b403383690cfa19d429f869b0dc603a415a849e80bb0c6c14f805d01020c0c1c1831b02ba054429b829b03fe0b1c67b830481030c6c0ae81a311d614dc14d85871d9235b429a82b5052e14f42df405d810a16040408077052a057418d813d0272017467b88eb174d0216181808100ee05740b78c8281030014181808106220e340d78c12804301cc1498cf3000a008460f8b2b019a076c0404021803600141498cf30042098c27a80d9023e35ec68b808101da076c5da4073852633cc002824f001a078459a80731d01006e002801b00ee0194215811f19f6003200dc00500ee019421582930006047c00d800d1a362cd2010c005049e04f4042800d0526000c4fe802102aa016c2c0816f02e20daa042c13d052600244fe815519e635ec00a816f1755008e0d381ad0046053a005c17302f2002a040c00d066a016a03ec00918090106007804080f700cc595407580662cc2039c03303a901c618d8b2c80d70004598405b80d613d402d406180d63104127800d00c230c452d814d177501861278061188101ae612806b00e2093c0f0800c80e3093c01e8c3080d700cc59d4061801a38c46de8bba80bf0024006405d801e0dea02dca5b1776345c60a4031829213bc28d856f0061016668b8bde80af2efc70d8c5a800f0c3c17a8dbb066e0cf41d983af000d01561b9805c80a73874503404d80a22e12025c04d009600240da8b86809b00245c2404b89ea0a340048d7b1a2e2df2023c00f006f002417e8c06805f00fc64040198032098c01b8c15051a33cc15d8b28803313d400c8323181d006627a858100320eec1df805b04de0b8c040830b064e2ca4017815d022a303200ecbb1003a218a020c009180d00ee290855c805b0c54764809d1a15005e0208017008e30fc0208037184200ec622830f005a312402584ef02921b3c0fd81910122311a025c041006e30847578c42808f011c09a8bb7006e308401d8c45064631240e58b37049e0cb40064047801e30bc01b8c2109de310c16481cb05f22cda01dc03b0083093c006403b840230bc01b8131184100de60884f5051a345c6bd8bb6803f047c0064017840230ba006cc09001a30cc0388033035e2cba006c00d1832005c0238c0880270e7c05082c5035a162c0094017809630da006c00d003e0ea400b8c36803f010401e8c26802f302461a803d00fa309c164815b1716029c0e086b9011602140aa839f033608fc0b7838f007230e4000801e801b00346198033006d00360268c27007600345c58017183205241358103186d005e0068b8b0706005a025c4f11812296c124404780662cbc02381af0071011e01e8c2706ea296c60c40018002277a006c00d073e0eac5648c18801b01cc0138383032e0e3c60c800d187101060f18c34807700cc5974037965e057409a803902a2082c6044033800233ca00ec30f186500062708001028a007409540018076000403580f70066027c1ac8036800300040358041016e00ee27081110076025408d404180d61384000804100a6015c02580f7008d014e148828f0082038c035816500aa014c019809f06ba0dc46bc89fe80a7138401480c0808301ac27080011a0e01640208265008f011c01d404b851e0a4403580e30002015c257835b06e2389c0d040418052000403580411a0d00de149828f0002016404f84a9080500ce000825f04c2015a015cc1b1852)) (q (ReplayFast.packedGroup 5 0x23c02a40038066093c01e8003027a13cc0028007003207c40c680ca800737fc09c8029015e000a006c001001e00140068c4e801f0004007800d801a0bbc09e802902ea00cc6bd8133041601745ea400f801a025c09e813918a2059c009400d8112006409e8c4d18aa00146288c4f01062cf46b6816500f2315c09680071bd20e8a000c01d000201f40048001001a001460d814d175600b403d400180020072006c051000d000600680011bde0024026804b000d00060068009003600041878d27053e005c1cf800e8037001400d800d0012018471680170d720554004814f02ca38741878dd50a6a397c199856300762ed2006c24f0012003401e80050012001c0198b3106220a2c74082c5005600c461e401b80360076127805e8037001400480ef00360124035401b800a03bc17780090039001e0028007003e006c0118c5d167e312c0128def0206068c5c7802118c500960118007167e006c26e84df005d008e00d801f000e0024012802309ba137c0178019165900be0ae831500920fd46b68d0b1b2e14d417b81fb02ca397c19986210ac610ac2ae861d199100960028007158a2b045ad8c8702ba0c540d18d0d1baa054414d804908d61234105835f081a34ca011c01b003e001c0118b4b1bde0c3c58b8d2716c23acc0464023803e009400480230206056400b402580360c540ae801f0b0a008c6f78e1d0092026a011c00902b2305a010c39f0119007e00d8005006e13d4146801f1af6016200fc0091c660bf45f94007800a001c010802913be2f7c09d8c5c800f006c01082fd000e008c0008def191a01145e640078046009c00f8cfd005e001c5cc80010049001e0138001004a001c21f80b91ced009670e8024805f312c000830f00ad009606f800680470224010c005001230a400f800d0002014c5d6401f85de006a003c0071799006e004824f001a316c00cce2f038a37fc0b28022802705d40148d7b00262f241228c7e802700a46bd817500660adc5e382a51635003e279808c800f00045a540058012004c00380330032001429c82930036093c6bd800d001e2fd401f815105ee016c0ae842b0122019459c401b8066082c09a800f800e003c58c8bab006a2eb200cc033000e0014149824f1af6003400c8b190092006a00cce290027001c127800d00660064003801318090066003801880373a8c02d4013800e2ca401a8040800f05d4002c0090026001c002801e8027001c0028072800f001c002c13d0009001e00780250066047c004800f001a2cb40ae83151cbe053a002c00f000a001c131802118c232fc6628025023a01dc00d8cc719920e4c2ef801301f9) (ReplayFast.packedGroup 3 0x84f5000601a4003800114b6000417e84f50012000c1468005017a0032002c00500020bf4127805f029a00cc005800105fa093c02f800917662c641528bb4801b016c00082fd000a093c07d805e801700040198014800b0014004800105fa01d4000800b004e0052005c00500020bf40048c3b049e017c27a8003051a302c06c8061017a30f4152807480070004002800300120bf452d824f00be38cc07d8bb900da0182001c00509ea002417e8c0b14b6345c5d8400180020034019800304fe09dc0b182d4800700cc127803d027204f400182751c46004400581630eea02ac093806f05da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25902 : (runProg 6 (evenMask 217) (s25902,get4 s25902 0) p25902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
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
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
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
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s25902 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5203,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1476,Z6218,Z1476,Z1476⟩,⟨(R u75 Z2235 75),Z7485,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3121⟩,⟨⟨Z501,Z5387,Z501,Z501⟩,⟨(R u96 Z1653 96),(R Z6505 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z7729 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5658,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1907,Z6689,Z1907,Z1907⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z3862⟩,⟨⟨(R Z1196 u85 85),Z5808,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2076 112),Z7193,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2936 113),Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5243,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u32 Z1520 32),Z6318,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z7594,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3158⟩,⟨⟨(R Z588 u11 11),Z5453,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1749,Z6542,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z7755,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3467⟩,⟨⟨(R u3 Z953 3),Z5712,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1955,Z6939,Z1955,Z1955⟩,(R u113 Z2718 113),Z3886⟩,⟨⟨(R u96 Z1247 96),Z5849,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,Z7263,Z2138,Z2138⟩,Z2986,Z5065⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5267,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1560 96),(R Z6408 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z7617,Z2314,Z2314⟩,Z3226⟩,⟨⟨Z659,Z5505,Z659,Z659⟩,⟨(R (R Z1815 u67 67) u115 115),Z6573,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z7784,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5741,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨Z2006,(R Z6984 u89 89),Z2006,Z2006⟩,Z2807,Z4720⟩,⟨⟨(R u82 Z1353 82),Z5871,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2169,(R Z7436 u89 89),Z2169,Z2169⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5104⟩⟩,⟨⟨⟨Z353,Z5308,Z353,Z353⟩,⟨(R u96 Z1604 96),Z6433,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,(R Z7701 u89 89),Z2342,Z2342⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z719,Z5565,Z719,Z719⟩,⟨Z1856,Z6608,Z1856,Z1856⟩,(R u113 Z2509 113),Z3758⟩,⟨⟨(R u82 Z1138 82),Z5765,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2038 48),Z7006,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2839 u115 115),Z4802⟩,⟨⟨(R u32 Z1425 32),Z6065,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z7455,Z2189,Z2189⟩,Z3060,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5218,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1482,Z6298,Z1482,Z1482⟩,⟨(R u48 Z2248 48),(R Z7580 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3133⟩,⟨⟨(R Z508 u73 73),Z5404,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6517 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z7735,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5669,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1923,Z6698,Z1923,Z1923⟩,Z2668,Z3874⟩,⟨⟨(R u32 Z1215 32),Z5813,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7218,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z2959,Z5007⟩⟩,⟨⟨⟨Z261,Z5253,Z261,Z261⟩,⟨(R u32 Z1531 32),Z6325,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z7598,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5463,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R Z1761 u66 66),Z6553,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2432 112),Z7769,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3536⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5720,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1968,(R Z6960 u89 89),Z1968,Z1968⟩,(R u54 Z2748 54),Z4180⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5855,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2144,(R Z7412 u89 89),Z2144,Z2144⟩,Z2991,Z5069⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5283,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1576 32),Z6412,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z7631,Z2326,Z2326⟩,Z3233⟩,⟨⟨(R Z669 u73 73),Z5529,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1821,Z6580,Z1821,Z1821⟩,⟨(R u112 Z2477 112),Z7793,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3656⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5745,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨(R u71 Z2013 71),(R Z6991 u89 89),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2815,Z4753⟩,⟨⟨Z1364,Z5914,Z1364,Z1364⟩,⟨Z2177,(R Z7442 u89 89),Z2177,Z2177⟩,Z3031,Z5127⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5353,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1629 32),Z6437,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,(R Z7706 u89 89),Z2348,Z2348⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5582,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u68 Z1863 68),Z6628,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3762⟩,⟨⟨(R u21 Z1152 21),Z5776,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2045 48),Z7013,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u54 Z2853 54),Z4811⟩,⟨⟨(R u32 Z1432 32),Z6080,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z7460,Z2203,Z2203⟩,Z3077,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5227,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u21 Z1486 21),Z6309,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2255 48),(R Z7585 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3147⟩,⟨⟨(R u75 Z545 75),Z5410,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6532 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),Z7740,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3439⟩,⟨⟨(R u82 Z924 82),Z5694,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1931,Z6710,Z1931,Z1931⟩,Z2672,Z3878⟩,⟨⟨(R u96 Z1229 96),Z5825,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2115,(R Z7240 u89 89),Z2115,Z2115⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5057⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5259,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1535 32),Z6334,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z7604,Z2305,Z2305⟩,Z3190⟩,⟨⟨Z621,Z5477,Z621,Z621⟩,⟨Z1770,Z6560,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z7774,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3589⟩,⟨⟨(R Z1014 u4 4),Z5727,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1976 u118 118),Z6964,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4240⟩,⟨⟨Z1314,Z5859,Z1314,Z1314⟩,⟨Z2153,Z7416,Z2153,Z2153⟩,Z2996,Z5077⟩⟩,⟨⟨⟨(R u71 Z341 71),Z5290,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R u32 Z1580 32),Z6416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R Z7691 u89 89),Z2332,Z2332⟩,Z3248⟩,⟨⟨Z693,Z5537,Z693,Z693⟩,⟨(R Z1840 u4 4),Z6593,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2481 112),Z7800,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3688⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5749,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u71 Z2018 71),Z6995,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2823,Z4773⟩,⟨⟨Z1378,Z5946,Z1378,Z1378⟩,⟨Z2181,Z7446,Z2181,Z2181⟩,Z3044,Z5141⟩⟩,⟨⟨⟨(R u71 (R u68 Z386 68) 71),Z5371,(R u71 (R u68 Z386 68) 71),(R u71 (R u68 Z386 68) 71)⟩,⟨(R u96 Z1643 96),Z6446,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z7711 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3331⟩,⟨⟨(R u75 (R u71 Z761 71) 75),Z5606,(R u75 (R u71 Z761 71) 75),(R u75 (R u71 Z761 71) 75)⟩,⟨Z1873,Z6644,Z1873,Z1873⟩,(R u113 Z2556 113),Z3829⟩,⟨⟨(R Z1173 u7 7),Z5785,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u112 Z2058 112),Z7021,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2876,Z4899⟩,⟨⟨(R u96 Z1450 96),Z6100,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z7466,Z2223,Z2223⟩,Z3100,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5238,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6313,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z7589,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3154⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5416,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6536,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),Z7750,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3458⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5705,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u54 Z1941 54),Z6933,(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R Z2676 u115 115),Z3882⟩,⟨⟨(R u96 Z1238 96),Z5834,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2133 u73 73),Z7248,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2979,Z5061⟩⟩,⟨⟨⟨Z281,Z5263,Z281,Z281⟩,⟨(R u96 Z1556 96),Z6342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z7610,Z2310,Z2310⟩,Z3211⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5484,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6569,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),Z7779,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3615⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5733,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨Z1988,Z6969,Z1988,Z1988⟩,Z2787,Z4556⟩,⟨⟨(R u82 Z1347 82),Z5866,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2162,Z7421,Z2162,Z2162⟩,Z3006,Z5097⟩⟩,⟨⟨⟨(R u71 (R Z348 u67 67) 71),Z5304,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨(R u96 Z1600 96),Z6424,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,(R Z7696 u89 89),Z2338,Z2338⟩,Z3260⟩,⟨⟨Z702,Z5555,Z702,Z702⟩,⟨Z1847,Z6600,Z1847,Z1847⟩,⟨(R u112 Z2485 112),Z7822,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3733⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5757,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u71 Z2023 71),Z7001,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2834 u115 115),Z4781⟩,⟨⟨(R u75 Z1406 75),Z6042,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2185,Z7451,Z2185,Z2185⟩,(R Z3050 u115 115),Z5145⟩⟩,⟨⟨⟨Z475,Z5376,Z475,Z475⟩,⟨(R u96 Z1649 96),(R Z6495 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z7717 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3339⟩,⟨⟨(R u75 (R u71 Z768 71) 75),Z5628,(R u75 (R u71 Z768 71) 75),(R u75 (R u71 Z768 71) 75)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6664,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2645,Z3858⟩,⟨⟨(R u71 Z1191 71),Z5794,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R u112 Z2067 112),Z7031,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 Z2924 113),Z4910⟩,⟨⟨(R u96 Z1457 96),Z6198,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z7473,Z2229,Z2229⟩,Z3105,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5211,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u21 Z1477 21),Z6224,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2236,Z7487,Z2236,Z2236⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z504,Z5388,Z504,Z504⟩,⟨(R u96 Z1654 96),(R Z6506 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z7732 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5661,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1919,Z6691,Z1919,Z1919⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z3863⟩,⟨⟨(R u32 Z1209 32),Z5809,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z7194,Z2083,Z2083⟩,(R Z2942 u89 89),Z4933⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5244,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u32 Z1521 32),Z6320,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z7595,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u54 Z3163 54)⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5455,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1750,Z6543,Z1750,Z1750⟩,⟨(R u112 Z2429 112),Z7758,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5713,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1957,Z6940,Z1957,Z1957⟩,(R u113 Z2719 113),Z4124⟩,⟨⟨Z1255,Z5850,Z1255,Z1255⟩,⟨Z2139,Z7264,Z2139,Z2139⟩,Z2988,Z5066⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5272,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1573 32),Z6409,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z7620,Z2315,Z2315⟩,Z3228⟩,⟨⟨(R Z665 u73 73),Z5507,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6574,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z7786,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩,⟨⟨(R u82 Z1028 82),Z5742,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u71 Z2007 71),(R Z6985 u89 89),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4732⟩,⟨⟨(R Z1356 u89 89),Z5872,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,(R Z7437 u89 89),Z2170,Z2170⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5110⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5309,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨(R u96 Z1605 96),Z6434,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,(R Z7702 u89 89),Z2343,Z2343⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z720,Z5574,Z720,Z720⟩,⟨(R u68 Z1857 68),Z6616,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5770,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),Z7007,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2840,Z4804⟩,⟨⟨(R u32 Z1426 32),Z6067,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,Z7457,Z2192,Z2192⟩,Z3061,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5220,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u21 Z1483 21),Z6299,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2249 48),(R Z7581 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3143⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5405,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1658 96),(R Z6520 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z7737,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5679,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,Z6700,Z1924,Z1924⟩,Z2669,Z3875⟩,⟨⟨(R u32 Z1218 32),Z5814,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7219,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2962,Z5052⟩⟩,⟨⟨⟨Z262,Z5254,Z262,Z262⟩,⟨(R u32 Z1532 32),Z6326,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z7599,Z2295,Z2295⟩,(R u54 Z3175 54)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5464,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R Z1762 u66 66),Z6554,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2433 112),Z7770,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3564⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5721,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1971 u118 118),Z6961,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u54 Z2749 54),Z4212⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5856,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2145,Z7413,Z2145,Z2145⟩,Z2993,Z5070⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5287,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u32 Z1577 32),Z6413,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z7688 u89 89),Z2327,Z2327⟩,Z3234⟩,⟨⟨(R Z670 u73 73),Z5530,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1824,Z6588,Z1824,Z1824⟩,⟨(R u112 Z2478 112),Z7794,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3680⟩,⟨⟨(R u21 Z1044 21),Z5746,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2015,Z6992,Z2015,Z2015⟩,Z2817,Z4757⟩,⟨⟨Z1369,Z5922,Z1369,Z1369⟩,⟨Z2178,(R Z7443 u89 89),Z2178,Z2178⟩,Z3032,Z5138⟩⟩,⟨⟨⟨(R u71 (R u68 Z380 68) 71),Z5359,(R u71 (R u68 Z380 68) 71),(R u71 (R u68 Z380 68) 71)⟩,⟨(R u32 Z1631 32),Z6438,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),(R Z7708 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5583,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u68 Z1864 68),Z6632,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u113 Z2550 113),Z3763⟩,⟨⟨(R u21 Z1159 21),Z5778,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2047 48),Z7015,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2865,Z4812⟩,⟨⟨(R u96 Z1440 96),Z6088,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u11 11),Z7461,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3078,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5230,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1489,Z6310,Z1489,Z1489⟩,⟨(R u48 Z2259 48),(R Z7586 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3151⟩,⟨⟨(R u75 Z548 75),Z5411,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),Z7745,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3452⟩,⟨⟨(R u82 Z927 82),Z5702,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u54 Z1932 54),Z6712,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2673,Z3879⟩,⟨⟨(R u96 Z1232 96),Z5827,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,(R Z7241 u89 89),Z2121,Z2121⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5058⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5260,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1546 96),Z6336,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z7605,Z2306,Z2306⟩,Z3191⟩,⟨⟨Z622,Z5478,Z622,Z622⟩,⟨(R u3 Z1772 3),Z6562,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2458 48),Z7775,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3591⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5728,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1977,Z6965,Z1977,Z1977⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4248⟩,⟨⟨Z1317,Z5860,Z1317,Z1317⟩,⟨Z2154,Z7417,Z2154,Z2154⟩,Z2998,Z5083⟩⟩,⟨⟨⟨(R u71 Z342 71),Z5293,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨(R u32 Z1581 32),Z6418,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R Z7693 u89 89),Z2333,Z2333⟩,Z3251⟩,⟨⟨Z694,Z5538,Z694,Z694⟩,⟨(R Z1844 u4 4),Z6595,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2482 112),Z7802,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5750,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u71 Z2019 71),Z6997,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2827,Z4776⟩,⟨⟨(R Z1383 u11 11),Z5951,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2182,Z7447,Z2182,Z2182⟩,(R Z3046 u115 115),Z5142⟩⟩,⟨⟨⟨Z459,Z5372,Z459,Z459⟩,⟨(R u96 Z1646 96),Z6448,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),(R Z7712 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3333⟩,⟨⟨(R u75 Z762 75),Z5608,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6648,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R u113 (R u82 Z2557 82) 113),Z3830⟩,⟨⟨(R u71 Z1180 71),Z5787,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u112 Z2061 112),Z7023,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2890 u118 118),Z4900⟩,⟨⟨(R u96 Z1451 96),Z6174,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2224 75),Z7468,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3101,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5239,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6314,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z7590,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3155⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5417,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6538,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z7751,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3460⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5706,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u54 Z1943 54),(R Z6935 u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2677 u115 115),Z3883⟩,⟨⟨(R u96 Z1241 96),Z5836,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2134 u73 73),Z7257,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2983,Z5062⟩⟩,⟨⟨⟨Z283,Z5264,Z283,Z283⟩,⟨(R u96 Z1557 96),Z6344,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,Z7612,Z2311,Z2311⟩,Z3222⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5487,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1796,Z6570,Z1796,Z1796⟩,⟨(R u48 Z2467 48),Z7780,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3616⟩,⟨⟨(R u82 Z1019 82),Z5734,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1989,Z6970,Z1989,Z1989⟩,Z2795,Z4620⟩,⟨⟨(R u82 Z1348 82),Z5867,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2164,Z7422,Z2164,Z2164⟩,Z3009,Z5100⟩⟩,⟨⟨⟨(R u71 (R Z349 u67 67) 71),Z5305,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨(R u96 Z1601 96),Z6425,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,(R Z7697 u89 89),Z2339,Z2339⟩,Z3261⟩,⟨⟨Z703,Z5557,Z703,Z703⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2487 112),Z7827,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3738⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5758,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2024,Z7002,Z2024,Z2024⟩,(R Z2835 u115 115),Z4782⟩,⟨⟨(R Z1408 u89 89),Z6044,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2186,Z7452,Z2186,Z2186⟩,(R Z3051 u115 115),Z5146⟩⟩,⟨⟨⟨Z478,Z5377,Z478,Z478⟩,⟨(R u96 Z1650 96),(R Z6496 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R Z7719 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3340⟩,⟨⟨Z777,Z5643,Z777,Z777⟩,⟨Z1900,Z6668,Z1900,Z1900⟩,Z2646,Z3859⟩,⟨⟨Z1192,Z5798,Z1192,Z1192⟩,⟨(R u112 Z2070 112),Z7035,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 Z2927 113),Z4916⟩,⟨⟨Z1466,Z6202,Z1466,Z1466⟩,⟨(R u75 Z2230 75),Z7475,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3108,Z5191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5213,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u21 Z1480 21),Z6226,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2243 48),(R Z7578 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5393,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1655 96),(R Z6508 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z7733,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1920,Z6692,Z1920,Z1920⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z3864⟩,⟨⟨(R u32 Z1210 32),Z5811,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7216 u89 89),Z2084,Z2084⟩,Z2946,Z4934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5245,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1522 32),Z6322,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z7596,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3165⟩,⟨⟨(R Z591 u4 4),Z5459,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1752,Z6544,Z1752,Z1752⟩,⟨(R u112 Z2430 112),Z7763,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩,⟨⟨Z967,Z5715,Z967,Z967⟩,⟨Z1959,Z6942,Z1959,Z1959⟩,(R u113 Z2724 113),Z4148⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5852,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2141,Z7279,Z2141,Z2141⟩,Z2989,Z5067⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5280,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1574 32),Z6410,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,Z7627,Z2318,Z2318⟩,Z3229⟩,⟨⟨(R Z666 u73 73),Z5508,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1818,Z6575,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z7791,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3653⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5743,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z2009,(R Z6986 u89 89),Z2009,Z2009⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4736⟩,⟨⟨Z1360,Z5887,Z1360,Z1360⟩,⟨Z2171,(R Z7438 u89 89),Z2171,Z2171⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5116⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5310,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1606 96),Z6435,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,(R Z7704 u89 89),Z2344,Z2344⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z721,Z5576,Z721,Z721⟩,⟨(R u68 Z1859 68),Z6620,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨Z1148,Z5772,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z7008,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u54 Z2841 54),Z4806⟩,⟨⟨(R u32 Z1430 32),Z6068,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2197,Z7458,Z2197,Z2197⟩,Z3066,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5221,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u21 Z1484 21),(R Z6306 u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2253 48),(R Z7582 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3144⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5408,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6524 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),Z7738,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3436⟩,⟨⟨(R u82 Z920 82),Z5681,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u54 Z1927 54),Z6704,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2670,Z3876⟩,⟨⟨(R u32 Z1219 32),Z5816,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7238 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2965,Z5053⟩⟩,⟨⟨⟨Z263,Z5256,Z263,Z263⟩,⟨(R u32 Z1533 32),Z6328,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z7601,Z2300,Z2300⟩,(R u54 Z3176 54)⟩,⟨⟨(R u68 Z606 68),Z5473,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R Z1763 u66 66),Z6555,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2435 112),Z7772,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5722,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1972,Z6962,Z1972,Z1972⟩,(R u54 Z2750 54),Z4224⟩,⟨⟨Z1307,Z5857,Z1307,Z1307⟩,⟨Z2146,Z7414,Z2146,Z2146⟩,Z2994,Z5071⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5288,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 Z1578 32),Z6414,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,(R Z7689 u89 89),Z2329,Z2329⟩,Z3235⟩,⟨⟨Z671,Z5531,Z671,Z671⟩,⟨Z1830,Z6590,Z1830,Z1830⟩,⟨(R u112 Z2479 112),Z7795,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3684⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5747,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u71 Z2016 71),Z6993,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2821,Z4763⟩,⟨⟨Z1373,Z5938,Z1373,Z1373⟩,⟨Z2179,Z7444,Z2179,Z2179⟩,Z3035,Z5139⟩⟩,⟨⟨⟨(R u71 Z382 71),Z5360,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1636 32),Z6440,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z7709 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z748 u7 7),Z5585,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1865,Z6638,Z1865,Z1865⟩,(R u113 Z2551 113),Z3764⟩,⟨⟨(R u21 Z1161 21),Z5779,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2048 48),Z7016,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2872,Z4854⟩,⟨⟨(R u96 Z1444 96),Z6092,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,Z7462,Z2217,Z2217⟩,Z3080,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5231,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1502,Z6311,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R Z7587 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3152⟩,⟨⟨(R u75 Z557 75),Z5413,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z7747,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3455⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5703,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u54 Z1934 54),Z6904,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2674,Z3880⟩,⟨⟨(R u96 Z1235 96),Z5832,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2130,(R Z7244 u89 89),Z2130,Z2130⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5059⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5261,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1547 96),Z6338,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,Z7606,Z2307,Z2307⟩,(R Z3208 u118 118)⟩,⟨⟨Z628,Z5479,Z628,Z628⟩,⟨(R u3 Z1774 3),Z6564,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2460 48),Z7776,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3595⟩,⟨⟨(R u82 Z1016 82),Z5730,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1978,Z6967,Z1978,Z1978⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4512⟩,⟨⟨(R Z1329 u18 18),Z5863,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2156,Z7419,Z2156,Z2156⟩,Z2999,Z5091⟩⟩,⟨⟨⟨(R u71 Z346 71),Z5298,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u32 Z1582 32),Z6420,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R Z7694 u89 89),Z2335,Z2335⟩,Z3252⟩,⟨⟨Z695,Z5540,Z695,Z695⟩,⟨Z1845,Z6596,Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z7816,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨Z1095,Z5751,Z1095,Z1095⟩,⟨(R u71 Z2021 71),Z6998,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2828,Z4779⟩,⟨⟨(R Z1385 u11 11),Z6036,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2183,Z7449,Z2183,Z2183⟩,(R Z3047 u115 115),Z5143⟩⟩,⟨⟨⟨Z471,Z5373,Z471,Z471⟩,⟨(R u96 Z1647 96),(R Z6493 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R Z7714 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3335⟩,⟨⟨(R u71 Z764 71),Z5621,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6652,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 (R u82 Z2558 82) 113),Z3831⟩,⟨⟨Z1181,Z5788,Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z7025,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2892 u118 118),Z4903⟩,⟨⟨(R u96 Z1452 96),Z6182,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z7470,Z2226,Z2226⟩,Z3103,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5240,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1515 u89 89),Z6315,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z7591,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3156⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5427,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6540,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z7752,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩,⟨⟨Z936,Z5707,Z936,Z936⟩,⟨Z1951,Z6936,Z1951,Z1951⟩,(R Z2678 u115 115),Z3884⟩,⟨⟨(R u96 Z1242 96),Z5837,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2135 u73 73),Z7258,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z2984,Z5063⟩⟩,⟨⟨⟨Z289,Z5265,Z289,Z289⟩,⟨(R u96 Z1558 96),Z6346,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,Z7614,Z2312,Z2312⟩,Z3224⟩,⟨⟨Z647,Z5499,Z647,Z647⟩,⟨(R Z1812 u115 115),Z6571,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),Z7781,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3617⟩,⟨⟨Z1022,Z5738,Z1022,Z1022⟩,⟨Z1991,(R Z6982 u89 89),Z1991,Z1991⟩,Z2796,Z4636⟩,⟨⟨(R u82 Z1350 82),Z5869,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2166,(R Z7434 u89 89),Z2166,Z2166⟩,Z3018,Z5101⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),Z5306,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u96 Z1602 96),Z6427,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,(R Z7698 u89 89),Z2340,Z2340⟩,Z3262⟩,⟨⟨Z704,Z5563,Z704,Z704⟩,⟨Z1850,Z6604,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z7831,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5759,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u48 Z2032 48),Z7003,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2836 u115 115),Z4783⟩,⟨⟨(R u32 Z1419 32),Z6062,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2187,Z7453,Z2187,Z2187⟩,Z3052,Z5147⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5381,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1651 96),(R Z6500 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z7727 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5649,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1905,Z6670,Z1905,Z1905⟩,Z2647,Z3860⟩,⟨⟨(R u71 Z1193 71),Z5803,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u112 Z2073 112),Z7189,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2930 113),Z4926⟩,⟨⟨(R u21 Z1471 21),Z6208,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u75 Z2231 75),Z7483,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3109,Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u7 7) u11 11),Z5217,(R (R (R (R u3 Z113 3) u4 4) u7 7) u11 11),(R (R (R (R u3 Z113 3) u4 4) u7 7) u11 11)⟩,⟨(R u21 Z1481 21),Z6297,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2247 48),(R Z7579 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3132⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5394,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1656 96),(R Z6512 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z7734,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5668,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1922,Z6696,Z1922,Z1922⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z3873⟩,⟨⟨(R u32 Z1212 32),Z5812,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7217,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z2958,Z4935⟩⟩,⟨⟨⟨Z247,Z5247,Z247,Z247⟩,⟨(R u32 Z1523 32),Z6324,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z7597,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u54 Z3166 54)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5462,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R Z1760 u66 66),Z6548,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2431 112),Z7765,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5716,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1963,Z6945,Z1963,Z1963⟩,(R (R Z2731 u85 85) u118 118),Z4172⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5853,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2142,Z7281,Z2142,Z2142⟩,Z2990,Z5068⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5281,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1575 32),Z6411,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,Z7630,Z2319,Z2319⟩,Z3232⟩,⟨⟨(R Z667 u73 73),Z5526,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1820,Z6576,Z1820,Z1820⟩,⟨(R u112 Z2476 112),Z7792,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3654⟩,⟨⟨(R u82 Z1030 82),Z5744,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u71 Z2010 71),(R Z6988 u89 89),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4751⟩,⟨⟨Z1362,Z5895,Z1362,Z1362⟩,⟨Z2176,(R Z7440 u89 89),Z2176,Z2176⟩,Z3028,Z5122⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5312,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u32 Z1628 32),Z6436,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,(R Z7705 u89 89),Z2345,Z2345⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z723,Z5581,Z723,Z723⟩,⟨(R u68 Z1860 68),Z6624,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u113 Z2518 113),Z3761⟩,⟨⟨(R u21 Z1149 21),Z5775,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2044 48),Z7009,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u54 Z2852 54),Z4808⟩,⟨⟨(R u32 Z1431 32),Z6072,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2201,Z7459,Z2201,Z2201⟩,Z3075,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5224,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1485,(R Z6308 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2254 48),(R Z7584 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3145⟩,⟨⟨(R u75 Z544 75),Z5409,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6528 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z7739,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3437⟩,⟨⟨(R u82 Z922 82),Z5684,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u54 Z1930 54),Z6708,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2671,Z3877⟩,⟨⟨(R u32 Z1221 32),Z5819,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z7239 u89 89),Z2110,Z2110⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5056⟩⟩,⟨⟨⟨Z267,Z5258,Z267,Z267⟩,⟨(R u32 Z1534 32),Z6333,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,Z7602,Z2304,Z2304⟩,Z3181⟩,⟨⟨Z618,Z5476,Z618,Z618⟩,⟨Z1765,Z6556,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z7773,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3578⟩,⟨⟨Z989,Z5723,Z989,Z989⟩,⟨(R Z1974 u118 118),Z6963,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u54 Z2754 54),Z4236⟩,⟨⟨Z1311,Z5858,Z1311,Z1311⟩,⟨Z2151,Z7415,Z2151,Z2151⟩,Z2995,Z5072⟩⟩,⟨⟨⟨(R u71 Z340 71),Z5289,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u32 Z1579 32),Z6415,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,(R Z7690 u89 89),Z2331,Z2331⟩,Z3236⟩,⟨⟨Z676,Z5534,Z676,Z676⟩,⟨Z1832,Z6592,Z1832,Z1832⟩,⟨(R u112 Z2480 112),Z7796,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3686⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5748,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2017,Z6994,Z2017,Z2017⟩,Z2822,Z4767⟩,⟨⟨Z1375,Z5942,Z1375,Z1375⟩,⟨Z2180,Z7445,Z2180,Z2180⟩,Z3037,Z5140⟩⟩,⟨⟨⟨(R u71 (R u68 Z385 68) 71),Z5368,(R u71 (R u68 Z385 68) 71),(R u71 (R u68 Z385 68) 71)⟩,⟨(R u32 Z1642 32),Z6444,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z7710 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5603,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1871,Z6640,Z1871,Z1871⟩,(R u113 (R u82 Z2552 82) 113),Z3826⟩,⟨⟨(R u21 Z1163 21),Z5784,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2050 48),Z7018,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2873,Z4858⟩,⟨⟨(R u96 Z1446 96),Z6096,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2219 75),Z7465,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3086,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5236,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1508,Z6312,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z7588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3153⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5414,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1723,Z6535,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z7748,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3456⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5704,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u54 Z1936 54),Z6908,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R Z2675 u115 115),Z3881⟩,⟨⟨(R u96 Z1236 96),Z5833,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u73 73),(R Z7245 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2978,Z5060⟩⟩,⟨⟨⟨Z276,Z5262,Z276,Z276⟩,⟨(R u96 Z1548 96),Z6340,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,Z7609,Z2308,Z2308⟩,(R Z3210 u118 118)⟩,⟨⟨Z634,Z5480,Z634,Z634⟩,⟨(R u3 Z1783 3),Z6568,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2461 48),Z7778,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3614⟩,⟨⟨(R u82 Z1017 82),Z5731,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1980,Z6968,Z1980,Z1980⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4536⟩,⟨⟨(R Z1333 u18 18),Z5864,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2159,Z7420,Z2159,Z2159⟩,Z3005,Z5093⟩⟩,⟨⟨⟨(R u71 (R Z347 u67 67) 71),Z5303,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u96 Z1599 96),Z6422,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,(R Z7695 u89 89),Z2337,Z2337⟩,Z3255⟩,⟨⟨Z697,Z5541,Z697,Z697⟩,⟨Z1846,Z6598,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z7819,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R u21 Z1098 21),Z5752,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u71 Z2022 71),Z7000,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2833,Z4780⟩,⟨⟨(R u75 Z1405 75),Z6041,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2184,Z7450,Z2184,Z2184⟩,(R Z3049 u115 115),Z5144⟩⟩,⟨⟨⟨Z472,Z5374,Z472,Z472⟩,⟨(R u96 Z1648 96),(R Z6494 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z7715 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3337⟩,⟨⟨(R u75 (R u71 Z767 71) 75),Z5622,(R u75 (R u71 Z767 71) 75),(R u75 (R u71 Z767 71) 75)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6660,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2628,Z3832⟩,⟨⟨(R u71 Z1184 71),Z5792,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u112 Z2065 112),Z7026,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2921 113),Z4904⟩,⟨⟨(R u96 Z1456 96),(R Z6190 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2228 75),Z7471,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3104,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z5242,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1516 u85 85),Z6316,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),Z7593,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3157⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5429,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6541,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2427 u175 175),Z7753,(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3465⟩,⟨⟨Z941,Z5708,Z941,Z941⟩,⟨Z1954,Z6937,Z1954,Z1954⟩,(R Z2679 u115 115),Z3885⟩,⟨⟨(R u96 Z1245 96),Z5848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z7261,Z2136,Z2136⟩,Z2985,Z5064⟩⟩,⟨⟨⟨Z293,Z5266,Z293,Z293⟩,⟨(R u96 Z1559 96),Z6348,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z7615,Z2313,Z2313⟩,Z3225⟩,⟨⟨Z654,Z5501,Z654,Z654⟩,⟨(R (R Z1814 u67 67) u115 115),Z6572,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),Z7783,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨(R u68 Z1025 68),Z5739,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2002 u7 7),(R Z6983 u89 89),(R Z2002 u7 7),(R Z2002 u7 7)⟩,Z2797,Z4660⟩,⟨⟨(R u82 Z1351 82),Z5870,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2167,(R Z7435 u89 89),Z2167,Z2167⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5103⟩⟩,⟨⟨⟨(R u71 (R Z352 u67 67) 71),Z5307,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u96 Z1603 96),Z6428,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R Z7699 u89 89),Z2341,Z2341⟩,Z3264⟩,⟨⟨Z718,Z5564,Z718,Z718⟩,⟨(R u68 Z1854 68),Z6606,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2508 113),Z7837,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3741⟩,⟨⟨(R u82 Z1133 82),Z5764,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2035 48),Z7005,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2838 u115 115),Z4800⟩,⟨⟨(R u32 Z1420 32),Z6064,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2188,Z7454,Z2188,Z2188⟩,Z3054,Z5152⟩⟩,⟨⟨⟨Z497,Z5386,Z497,Z497⟩,⟨(R u96 Z1652 96),(R Z6504 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R Z7728 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5652,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,Z6672,Z1906,Z1906⟩,Z2648,Z3861⟩,⟨⟨(R u71 Z1194 71),Z5807,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u112 Z2074 112),Z7192,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u113 Z2933 113),Z4929⟩,⟨⟨(R u21 Z1474 21),Z6212,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2232,Z7484,Z2232,Z2232⟩,Z3115,Z5197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25902 ok25902)
