import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36224 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473693) (lf 7748524308352129875994) (lf 286731)) (node (lf 12148088965) (lf 6715299469142098378768) (lf 12148088965) (lf 12148088965)) (node (lf 1044953874766045320) (lf 8855419035764380090414) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1982658) (lf 909835987185123398) (lf 1982658) (lf 1982658))) (node (node (lf 95118293049483) (lf 3359055) (lf 137455329034356) (lf 95118293049483)) (node (lf 3288719401) (lf 954863186761662488) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 7896134315027861192776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 3342715) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1157507577001721868) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854496202495295672) (lf 945833992576466958) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407194820747) (lf 981891931754414110) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 9372026940224896368670) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 10805788698) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 16509747220) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 7453376409769309945894) (lf 40134926082057)) (node (lf 12215238823) (lf 9371702673355143708688) (lf 12215238823) (lf 12215238823)) (node (lf 113813212455051) (lf 1144030865665278004) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033337000) (lf 1157552661676752978) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 43431850270731) (lf 3408225) (lf 1098993765584617522) (lf 43431850270731)) (node (lf 16174686377) (lf 9372026936926361485336) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1144030867275890764) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 9076743914961557405704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 878285499884830736) (lf 100615582834835) (lf 100615582834835)) (node (lf 138001394393243) (lf 9372062967922403770396) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 17248141326) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 747675606824828942) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 85837127663781805736280084) (lf 1080959575597105187) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 91270270042150) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1126027458379579412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803498022609028) (lf 3359031) (lf 13556596786) (lf 900803498022609028)) (node (lf 12416524425) (lf 7600977371862391160848) (lf 12416524425) (lf 12416524425)) (node (lf 14832738507) (lf 963886880704348214) (lf 14832738507) (lf 14832738507)) (node (lf 138554572898476) (lf 630578717978099720) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113810124955787) (lf 3457387) (lf 9224416983027188301898) (lf 113810124955787)) (node (lf 34638307680295) (lf 9297870667660967264284) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361377491) (lf 9371927891819419615318) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 82472767504396) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301653) (lf 756688302966595608) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 7896017198347805163550) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 141298384551956) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599005) (lf 1071934784022134798) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882915343) (lf 1135014320964337722) (lf 52228882915343) (lf 52228882915343)) (node (lf 21743894600) (lf 1144030865128407084) (lf 21743894600) (lf 21743894600)) (node (lf 14967038159) (lf 13288874054) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 137449020801046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624369291) (lf 3293509) (lf 130855440597066) (lf 13624369291)) (node (lf 11142328842871013425166) (lf 6862900447727854010392) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131405666967755) (lf 8043708259921224646714) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654084813006) (lf 74770146295816) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 954862087518453788) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426915254355) (lf 10805641224) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280234678) (lf 137448349712396) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50031738724379) (lf 900805692213190684) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 10066599958) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578889919) (lf 1044917583901540372) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843104918) (lf 117661972848726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 7600959373956556062766) (lf 7047028807) (lf 7047028807)) (node (lf 1827025) (lf 16510099574) (lf 1827025) (lf 1827025)) (node (lf 3277079) (lf 91269800181786) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 11140481062) (lf 1597573)) (node (lf 12080971908) (lf 5829873768000938803216) (lf 12080971908) (lf 12080971908)) (node (lf 43435877294091) (lf 9372062977818008420398) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129453998121) (lf 1157552660871446598) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479126669) (lf 3227987) (lf 1044943972181000242) (lf 112710479126669)) (node (lf 7583703085) (lf 9371765728147973521432) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 981901280421822536) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 134149546344456) (lf 16577880275) (lf 16577880275))) (node (node (lf 151736094490645) (lf 3441021) (lf 151736094490645) (lf 151736094490645)) (node (lf 12416622761) (lf 9371873816738053865500) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 945844441829752844) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 6124994650483552600078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043492070650799079562) (lf 900812289282998307) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516153) (lf 9150368779262130241576) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 909815645750247450) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 135247849472020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728962057) (lf 3506477) (lf 9076689888258703278118) (lf 1188989886728962057)) (node (lf 10920724719606218145800) (lf 954858788178214928) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8043708269824413548682) (lf 954865387798216758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255299691) (lf 1108000967859552338) (lf 8255299691) (lf 8255299691))) (node (node (lf 25840603750411) (lf 3514795) (lf 9002920943954426413126) (lf 25840603750411)) (node (lf 1378133375302656034) (lf 6346391615862070296604) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948553) (lf 9371927887421373104206) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 9076842994153359736840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 878294295977984016) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004373065261210) (lf 8043537107742221467678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 945844441963970574) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 108861181181966) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121506572230797) (lf 918841538447507508) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 9150566937645734903848) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 1044926383820439590) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3350935) (lf 16375513138) (lf 1138699)) (node (lf 1417261) (lf 1135023663994601488) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 9298140897932261146678) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 5682236760618164142088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394321764490) (lf 3285391) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424633159703) (lf 8043537106642709839900) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 9372026973210245202010) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775538359) (lf 91268860657676) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 101715094462601) (lf 900827138058944536) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 7600878300367170224158) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 10804936724) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345000124) (lf 8560181040999756775438) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664234464075638292494) (lf 1080973869248479267) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 6863008546213539004462) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 14093533217) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 8560181045397803286550) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42332338626571) (lf 3227975) (lf 127557442535506) (lf 42332338626571)) (node (lf 131403519221927) (lf 8043492068447412797464) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 1135023666813173818) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654017433774) (lf 1098953083653881864) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974220062870) (lf 8043600157037493141532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 47834326425623) (lf 1157533965012746248) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 7748524300655548481548) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 50031738707979) (lf 981891931620196380) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 8043699237328807100446) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 1157533965952270358) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 891797393312530452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270367) (lf 139652205404286) (lf 270367) (lf 270367)) (node (lf 7047028745) (lf 7600977388355065577518) (lf 7047028745) (lf 7047028745)) (node (lf 1810641) (lf 17249026170) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 10335174682) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 106662426919044) (lf 3162407) (lf 127554489745446) (lf 106662426919044)) (node (lf 1324083581899038754) (lf 8043483056850111528976) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 9371765743541136310324) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551554600) (lf 1157562556476244038) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 1126008766681628722) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 954873082366459928) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1144030867007455304) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 909801896485994504) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 1144030864054665244) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 1098966829160628236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243630651) (lf 7453160223793056235534) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8043618172539877081226) (lf 1135014319756378152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499745) (lf 9371765736944066543656) (lf 499745) (lf 499745)) (node (lf 14832853197) (lf 1157555956453589018) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 1044946171204288532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325701) (lf 3522863) (lf 9002920926362240368678) (lf 92919001325701)) (node (lf 12416524455) (lf 7896026197850478526480) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 954873084379725878) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 1157555961688080488) (lf 16980517069) (lf 16980517069))) (node (node (lf 9961593097067841052682) (lf 3228003) (lf 8781695123058330501190) (lf 9961593097067841052682)) (node (lf 64324987412501) (lf 7379409283991684235292) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 1135024768069632086) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 639588116256112652) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 900827137522073616) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1071945231530573838) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084829) (lf 130851414065166) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282853224602) (lf 963877534855512118) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1450145) (lf 954862088592195628) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 1107976778603741222) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 10066739222) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1812062219) (lf 3473729) (lf 115462009143366) (lf 1812062219)) (node (lf 1450157) (lf 5829873772398985314328) (lf 1450157) (lf 1450157)) (node (lf 43435743043599) (lf 9372080996614564446262) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 7453124191697502322696) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8043555121041219354652) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 9372081032898448162936) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 9395650572) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972865490711134344) (lf 1080947480969109528) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058205) (lf 9297978755151535980574) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 141301337702420) (lf 67626072629275) (lf 67626072629275)) (node (lf 69826975227999) (lf 9076707889463073259534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 9150404811357684154414) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 15570575464) (lf 778321) (lf 778321)) (node (lf 3195157) (lf 8560199059796312801302) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 137453047332946) (lf 42333143965709)) (node (lf 131404458745999) (lf 954857689203441688) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 9371909862027747311674) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 7453160220494521352200) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 7896044218846057807900) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 1157552656710696968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 7748542315054057996300) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426501148682) (lf 783713199668355102) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325111) (lf 981901277603250206) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 1157552657650221078) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099197104318) (lf 1107976775717404692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319071) (lf 1135026965952036954) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 963886880167477294) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 115459526115378) (lf 2105561) (lf 2105561)) (node (lf 3522841) (lf 127553684439066) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 137450094542886) (lf 1122313)) (node (lf 100067236446375) (lf 7379409277394614468624) (lf 100067236446375) (lf 100067236446375)) (node (lf 12175328513094859710474) (lf 954876382780440628) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 132506789159081) (lf 1107996569813041226) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 1098989367538040882) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 981901277200597016) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9372081006510169096264) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 9002920909869565952008) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1252047977422454807) (lf 3473791) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450035) (lf 9150566931048665137180) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798001593970114710) (lf 747686058359308302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140467) (lf 9076473702282449567758) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 51129237069845) (lf 927837185984806947) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 954873083440201768) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 11140382753) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 1126015363751493652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 3309875) (lf 9224317884044176670758) (lf 110511187435657)) (node (lf 128105521160359) (lf 7527172381168909221904) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241755149) (lf 954876382914658358) (lf 6241755149) (lf 6241755149)) (node (lf 16913400012) (lf 1157562559160598638) (lf 16913400012) (lf 16913400012))) (node (node (lf 113809185431691) (lf 3178857) (lf 9076743951245441122378) (lf 113809185431691)) (node (lf 16443187381) (lf 7895918118056491204636) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 1117024663211278448) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 891789696731086860) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 116561319952400) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 8855220868584682405918) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1157562552718147598) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227422780) (lf 891790796242960398) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 17044242358287) (lf 918841538850160698) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 954876382243569708) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 1318962) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 127553416003606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403029131) (lf 3178821) (lf 135253218738246) (lf 10403029131)) (node (lf 1433647) (lf 8043483061248158040088) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 9371846811632964010042) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 9076437670186895654920) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854089) (lf 3178869) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 954858788983521308) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154915848402) (lf 137449759055994) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371822294) (lf 127552744914956) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1269787) (lf 1144021517937393688) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 8043618172535514284062) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 137449758998548) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 9076842997451894620174) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122606218076303) (lf 963883583041880142) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661570228418) (lf 8043618181331607306286) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056849) (lf 17248927854) (lf 1056849) (lf 1056849)) (node (lf 3326229) (lf 9224281846451064619030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9887797112474236461066) (lf 3342667) (lf 134156391448686) (lf 9887797112474236461066)) (node (lf 1071961176731410574) (lf 7896017195049270280216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 9371927876426256826426) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 9076491713382424199176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1125988426656464904) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 9002956940865608237068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407060603027) (lf 927828389891694622) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 8855419026968287068190) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 1125988427595989014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 14093533204) (lf 1056893) (lf 1056893))) (node (node (lf 319523) (lf 1144052856904466556) (lf 319523) (lf 319523)) (node (lf 972891882211819656) (lf 1135023666007867438) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9445732885817342951584) (lf 141303619682354) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293467) (lf 137449289236506) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 17314365450) (lf 3490077) (lf 9224263834251578359834) (lf 17314365450)) (node (lf 12148121733) (lf 7600743184681767469072) (lf 12148121733) (lf 12148121733)) (node (lf 1663051) (lf 9371927869829187059758) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 945864784204152902) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3457359) (lf 137455463252086) (lf 86321394720901)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 8855365006862502707272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 115457848393736) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243022086335823893) (lf 3375485) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639145) (lf 954875281658183708) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 9395511308) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1044913185855012878) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 1144021518340046878) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 10335821850) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 16778215444) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188972293469110281) (lf 3522857) (lf 7748524314949199642662) (lf 1188972293469110281)) (node (lf 1384489) (lf 7379481334988652527632) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 9371909858729212428340) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355079848104) (lf 1157555960211685458) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 25840603766799) (lf 3440993) (lf 1108000964973576242) (lf 25840603766799)) (node (lf 16174686353) (lf 9372062965723380514840) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 963886882314960974) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 9224317867551502254088) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118207768879251) (lf 702640709056036880) (lf 118207768879251) (lf 118207768879251)) (node (lf 138001528610971) (lf 9372080982320913285148) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 88520215904270) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 7453232281387094294542) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9371846801737359360040) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 141298384650278) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1126035154961088532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294115631236) (lf 3424567) (lf 14093533234) (lf 900812294115631236)) (node (lf 15637881001) (lf 954876380364521488) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1080980471016194102) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 3162479) (lf 9224471026222716846154) (lf 113811198697611)) (node (lf 30239992635415) (lf 9371657643955939688476) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953375891) (lf 9372026971011221946454) (lf 120410953375891) (lf 120410953375891)) (node (lf 1684415537855774774) (lf 7453160222693544607756) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210772) (lf 810731499300347928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 8043591150937750011934) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 270356) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598973) (lf 1125977980355887118) (lf 16980598973) (lf 16980598973))) (node (node (lf 52231030431771) (lf 927851479636181027) (lf 52231030431771) (lf 52231030431771)) (node (lf 2654280) (lf 9372026947921477763116) (lf 2654280) (lf 2654280)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 891795194289471510) (lf 3375377) (lf 3375377)))) (node (node (node (lf 909811796654784651) (lf 3342661) (lf 134153975529546) (lf 909811796654784651)) (node (lf 11142328850567662002190) (lf 7379409281792660979736) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300559) (lf 9371873833230728282170) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654084812974) (lf 909801896485748744) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 82209907429036952849072136) (lf 3277175) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 8043591149838238384156) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587159) (lf 9127862280) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 891789696731332620) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 116558701813788) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341883) (lf 7600959365160463040542) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 10805755926) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578824415) (lf 1071939182068416532) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8191210140627843104910) (lf 119860996104282) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528713) (lf 8855337970971087274030) (lf 4899528713) (lf 4899528713)) (node (lf 2105567) (lf 16509837430) (lf 2105567) (lf 2105567)) (node (lf 3293463) (lf 7453232287984164061210) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 108862791794726) (lf 1204363)) (node (lf 12081004676) (lf 6862891436130552741904) (lf 12081004676) (lf 12081004676)) (node (lf 58829979623499) (lf 9372080992216517935150) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 1157555959406379078) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3277139) (lf 1071965570347876402) (lf 112711552868493)) (node (lf 3288670225) (lf 954865385784950808) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1080980472224153672) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 135249057988616) (lf 16846315731) (lf 16846315731))) (node (node (lf 151736094523413) (lf 3473789) (lf 151736094523413) (lf 151736094523413)) (node (lf 12416622745) (lf 963886878959517724) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 1157540562351046668) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732002875) (lf 82472901722126) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8043618172539944263826) (lf 900827139132686376) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516145) (lf 7379517376979811090472) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1157536165243994138) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 909835981346619412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432581) (lf 3522861) (lf 7748542329347709157414) (lf 84122371432581)) (node (lf 10920940896786848227366) (lf 8855220860888101011472) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 927853687049044106) (lf 8043618185729653817398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960523) (lf 1157560358258262098) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789794827) (lf 3539297) (lf 9224281872839343685702) (lf 43432789794827)) (node (lf 1378133375436873762) (lf 6420178592157042720796) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027399313) (lf 9372026966613175435342) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863572) (lf 9224416946743304585224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 100615985488019) (lf 774698303698001936) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004373065261210) (lf 6862963501421172195358) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 1157540562485264398) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 111060204470286) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515697) (lf 9371927866530652176424) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1157552658723962918) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3375425) (lf 16509747250) (lf 1006739467)) (node (lf 1351112876781576204) (lf 1144030863249358864) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 990906280989769868) (lf 9150666024534118629430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 78074452492296) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837190414786698) (lf 3375473) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93694038668630720082395158) (lf 9371702679952213475356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 9372081016405773746266) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672215) (lf 7305658327697637818380) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119307280507017) (lf 918817891967852568) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107357) (lf 954863187164315678) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 17247387668) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 9002902898769591320590) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 1080973874818842696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179225630408775) (lf 7600878309163263246382) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 14094180434) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 9002902903167637831702) (lf 3490065) (lf 3490065)))) (node (node (node (lf 24740957888523) (lf 3260743) (lf 130855977467986) (lf 24740957888523)) (node (lf 105015105872015) (lf 9297870665461944008728) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 1144030866067931194) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1107960283042840584) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 909815644542287880) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077753) (lf 8560181039900245147660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10404224882845128286218) (lf 1135014318951071772) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 7896134291938117009438) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 909815645481811990) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204310257855) (lf 1071941381091704852) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270365) (lf 981902379597906006) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 954876382377787438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 108862456250418) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 108861986488346) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9463472261) (lf 3211559) (lf 130853024677926) (lf 9463472261)) (node (lf 1324087979945549858) (lf 6346391609265000529936) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300683) (lf 8043618184630142189620) (lf 58829174300683) (lf 58829174300683)) (node (lf 1621361843598065704) (lf 945866983227408458) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 945866977925742642) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 954875281389748248) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 945830694041829384) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 8043744272225569259548) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 1107974028415385612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 7748308128972945932302) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 116561320181804) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 8043618178033072422952) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 1107974029354909722) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 1126010965704917012) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187370117) (lf 3162419) (lf 9076707902657212792870) (lf 110511187370117)) (node (lf 11342766217) (lf 9371765723749927010320) (lf 11342766217) (lf 11342766217)) (node (lf 5167996941) (lf 8855337975369133785142) (lf 5167996941) (lf 5167996941)) (node (lf 16980517037) (lf 1157560359734657128) (lf 16980517037) (lf 16980517037))) (node (node (lf 9961593105863934074890) (lf 3260771) (lf 9003056051943247773766) (lf 9961593105863934074890)) (node (lf 11363716799950966136882) (lf 7526983236581629083676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 22683500627) (lf 1144031967324389462) (lf 22683500627) (lf 22683500627)) (node (lf 2023543) (lf 8559928838321111941132) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809042) (lf 918813493921341456) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124085) (lf 7600842271570151194654) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1157555955648282638) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 134149948997646) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 954863188103839788) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 1157560355305472038) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 108861718052886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5033287691) (lf 3506497) (lf 127556637229126) (lf 5033287691)) (node (lf 12684992653) (lf 6715317487938654404632) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534031) (lf 954873084648161338) (lf 52232104534031) (lf 52232104534031)) (node (lf 13503584177088541573166) (lf 7748272096877392019464) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 88520082333708) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421687) (lf 108861046964236) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972878685320454294) (lf 1116976278524944408) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 7379535385880762466334) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 141302814277652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186634747998) (lf 8560235084195285319694) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 105014032031895) (lf 116561924350028) (lf 105014032031895) (lf 105014032031895)) (node (lf 963883583378350274) (lf 9297978763947629002798) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 17248878696) (lf 761945) (lf 761945)) (node (lf 3227925) (lf 8781559988681230073878) (lf 3227925) (lf 3227925)))) (node (node (node (lf 42334217707533) (lf 3162443) (lf 130857453863016) (lf 42334217707533)) (node (lf 855780697969049742) (lf 7600842268271616311320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717199) (lf 8855419042361449857082) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 7748308125674411048968) (lf 16175194345) (lf 16175194345))) (node (node (lf 7674638256168252850316) (lf 3506553) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 8043618171436002656284) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1071945231127920648) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 8560199054298754662412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87421711769747) (lf 878304192522305566) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 1135023664934125598) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 1157559254720086038) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881518900173848766) (lf 409620) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1319069) (lf 1144034165206794330) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 981901278676992046) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 141301337702450) (lf 1777825) (lf 1777825)) (node (lf 3162395) (lf 130852219371546) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 22541666230281) (lf 3408169) (lf 891803990382493734) (lf 22541666230281)) (node (lf 100067236446375) (lf 7526983229984559317008) (lf 100067236446375) (lf 100067236446375)) (node (lf 12175328519691929477130) (lf 963886880570130484) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136904835670185) (lf 1126010968322555978) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7527046286980976582788) (lf 3490139) (lf 1107996566926999602) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 1135023664531472408) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 963886882180743244) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320661) (lf 9076707886164538376200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1252047979033067543) (lf 3506559) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 9298140883638609985564) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 1157516373229092878) (lf 1777753) (lf 1777753)) (node (lf 139105067229403) (lf 6125012664882062114830) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 33537051025421) (lf 927848737299611694) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 8043681228427855724584) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 11141390374) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 1071984262045827092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261177481) (lf 3326259) (lf 9076870032243798425638) (lf 110512261177481)) (node (lf 128104447402121) (lf 7600959357463881646096) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 7896134305132256542774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913399980) (lf 1126035157578367094) (lf 16913399980) (lf 16913399980))) (node (node (lf 96217938927759) (lf 3211625) (lf 8781695125257353756746) (lf 96217938927759)) (node (lf 16443220149) (lf 8043492070646436053020) (lf 16443220149) (lf 16443220149)) (node (lf 133605092925651) (lf 1144046260975550576) (lf 133605092925651) (lf 133605092925651)) (node (lf 69826975031351) (lf 909804095509004300) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 963877532305375248) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 6715425577628246376478) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 141297310679060) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498824769596) (lf 909805195020877838) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 34636696870935) (lf 927848738104918074) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663171) (lf 963886880033259564) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 1056818) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 130851950936086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624254603) (lf 3195205) (lf 137452242026566) (lf 13624254603)) (node (lf 61026184060967) (lf 9371648634557661675544) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 954875283671449658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 9224011622776840503304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322647) (lf 8043564128240474112028) (lf 135802505322647) (lf 135802505322647)) (node (lf 134155184283858) (lf 1157502079175065608) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144050661371822262) (lf 130851279847436) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8855274911780210950174) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 1157509776696098838) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 9224416950041839468558) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014031999119) (lf 981897981551394894) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 8855274920576303972398) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 16375881844) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162391) (lf 8781695096670051434518) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9887797121270329483274) (lf 3391821) (lf 135255903092846) (lf 9887797121270329483274)) (node (lf 8781505959783715618958) (lf 9297969744653746339864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 9372026955618059157562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175145169) (lf 91268592222216) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161207443) (lf 3244411) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 9371783744745506291740) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 725157614727577612) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812360888) (lf 747675606019375118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102814874558603) (lf 927848736225869854) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 9150566932148176764958) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 1157562553255018518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056889) (lf 15570108436) (lf 1056889) (lf 1056889))) (node (node (lf 417827) (lf 5756068777307456864272) (lf 417827) (lf 417827)) (node (lf 1044949476249747592) (lf 1144030865262624814) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 876579) (lf 135250735710258) (lf 876579) (lf 876579)) (node (lf 3375389) (lf 1044919782925025306) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 8560199061995336056858) (lf 1138821)) (node (lf 12081004712) (lf 954846693550129168) (lf 12081004712) (lf 12081004712)) (node (lf 50033081294923) (lf 9150666020136072118318) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 1157540566243360838) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787525) (lf 3162451) (lf 909835981346619442) (lf 112709673787525)) (node (lf 7583703087) (lf 9150404799263056248856) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 9371873840927309676616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 127552476479496) (lf 16443662547) (lf 16443662547))) (node (node (lf 151734483877909) (lf 3391869) (lf 151734483877909) (lf 151734483877909)) (node (lf 12416639129) (lf 8043699236229295472668) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 10805673996) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979499) (lf 1107963581577723918) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073868947) (lf 774711497837576227) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371806279240076607646) (lf 7379481348182792060968) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369947) (lf 17248239642) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 108856349179924) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989885655154697) (lf 3391789) (lf 8781541983078813581350) (lf 1188989885655154697)) (node (lf 57727112241161) (lf 7527055287578597376016) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439435) (lf 9372026952319524274228) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621220008) (lf 1098993768604794962) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43432789811215) (lf 3473761) (lf 7748542346939895201862) (lf 43432789811215)) (node (lf 32439284441139) (lf 9372080980121890029592) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 1117009269645836366) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 8781695088973470040072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615985504407) (lf 711647908310794256) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466222637210) (lf 6862945487022662680606) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 141296774037518) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 9002758783581515202574) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 85837127663781805736230924) (lf 1144009971319816227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 1117009267095699496) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 909818392851595302) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 84672461881366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502148) (lf 3522871) (lf 15570108466) (lf 900812294652502148)) (node (lf 15637749897) (lf 963886878154211344) (lf 15637749897) (lf 15637749897)) (node (lf 13758980237) (lf 1135023666544738358) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574827) (lf 7453115184498247565320) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113811198828687) (lf 3211631) (lf 9003056058540317540434) (lf 113811198828687)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605092909203) (lf 9372062999808240975958) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672243) (lf 84671790792716) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 84628054252200188107210760) (lf 878304192119652376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 6863008537417445982238) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 1318932) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980549821) (lf 7453376396575170412558) (lf 16980549821) (lf 16980549821))) (node (node (lf 52228882882575) (lf 927851487487967304) (lf 52228882882575) (lf 52228882882575)) (node (lf 2654284) (lf 9372080991117006307372) (lf 2654284) (lf 2654284)) (node (lf 14967038111) (lf 13556596769) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 945838390623223830) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155085) (lf 3162439) (lf 135253487173706) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 7600770210677578252312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 963886880972783674) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957436039342) (lf 945830694041583624) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82209907429036952849055752) (lf 3309943) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107986675685179542) (lf 6863008536317934354460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232641470487) (lf 88519813251080) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393833) (lf 909804095509250060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859659787) (lf 116561320050716) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228309039) (lf 8043681222930297585694) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 17248206870) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 1107967979624251412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843072142) (lf 136353670520952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 9150485876150976970798) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 17248993398) (lf 1826977) (lf 1826977)) (node (lf 3326231) (lf 7748380193164053757978) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 111061815083046) (lf 1597579)) (node (lf 1368103) (lf 7379400270195359711248) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 954863188640710708) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621361844068098120) (lf 1098987171535028294) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 95118293049477) (lf 3293523) (lf 1098987168514752562) (lf 95118293049477)) (node (lf 7583703081) (lf 8043618169236979400728) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 1117009269243183176) (lf 7583965263) (lf 7583965263)) (node (lf 1126035163149394130) (lf 137448081276936) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 981901277469032476) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1157552656979132428) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 675618012786769934) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539944263818) (lf 116561320149032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499769) (lf 8855256902879259574312) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 1157540563290570778) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 945864778902454292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 3359023) (lf 8560199068592405823526) (lf 92918464454789)) (node (lf 10920940896786848227336) (lf 954862086713147408) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 981896882577490058) (lf 9297996782744185028662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8255266891) (lf 1126015366369067090) (lf 8255266891) (lf 8255266891))) (node (node (lf 43433863667727) (lf 3162467) (lf 8560235114981610897478) (lf 43433863667727)) (node (lf 1482805) (lf 6715326497336932417564) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863540) (lf 6124958620587021942796) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118208171532435) (lf 783705503086960656) (lf 118208171532435) (lf 118208171532435)) (node (lf 137451571470490) (lf 7527046288075924013086) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885015) (lf 1044923633766301710) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 115458251046926) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 846764701413228684) (lf 918841538581725238) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515681) (lf 9372026945722454507560) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 1098969579348983846) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7748380190965030502422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812045835) (lf 3408193) (lf 16778215474) (lf 1812045835)) (node (lf 1351112876781576204) (lf 9372026932528314974224) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 639585917232857096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837191354318991) (lf 3408241) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 6862963500321660567580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206032956583854226) (lf 9372063014101892137072) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204444672183) (lf 7453232280287582666764) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119309428007063) (lf 116561320017944) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091067) (lf 7896026205547059920926) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 111061479538708) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 9076689875064563744782) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664369572614550798350) (lf 1117002666804314147) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 954863188238057518) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 17248698450) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9224263832052555104278) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42333143932939) (lf 3293511) (lf 134154512400466) (lf 42333143932939)) (node (lf 131404458746023) (lf 9371657641756916432920) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 8043744288718243676218) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 82472499068936) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 7527109337371195686940) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 945844441561317384) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 9002902897670079692812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404368998033204142090) (lf 1144021518205829148) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341871) (lf 8043708244528061857822) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 945844442500841494) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099734106334) (lf 1107970178647539732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270361) (lf 1135024766928781398) (lf 270361) (lf 270361)) (node (lf 128107132035271) (lf 9298086850338686091310) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 141300532297778) (lf 1810593) (lf 1810593)) (node (lf 3473689) (lf 111061009776666) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1122437) (lf 3260711) (lf 134151559610406) (lf 1122437)) (node (lf 1324087980348203042) (lf 6715326490739862650896) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 954873084245508148) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803273) (lf 1044946175029739594) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 1044946171204288562) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 954876380901392408) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9298276015816687157320) (lf 5436448785) (lf 5436448785)) (node (lf 204517216788532) (lf 7748524298456525225992) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 9371909845535072895004) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 88520215658510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 67627146502203) (lf 8559964868217642598414) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 15944730714125) (lf 900815587817930787) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056817) (lf 9371783751342576058408) (lf 1056817) (lf 1056817)) (node (lf 14832853149) (lf 1157560354500165658) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1044950569250865172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261111941) (lf 3195187) (lf 9224281855247157641254) (lf 110512261111941)) (node (lf 15637749927) (lf 8043618164838932889616) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 9150485880549023481910) (lf 51132458688525) (lf 51132458688525)) (node (lf 16174915757) (lf 1157562558757945448) (lf 16174915757) (lf 16174915757))) (node (node (lf 9961593105864873607183) (lf 3309923) (lf 9224480031222948347974) (lf 9961593105864873607183)) (node (lf 93091568025198314593337364) (lf 7600770212876601507868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 22683533395) (lf 1135026967092887642) (lf 22683533395) (lf 22683533395)) (node (lf 69827109511255) (lf 675616911396077580) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963857191877664914) (lf 927820693310300176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124077) (lf 954858789117739038) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619388) (lf 135249460641806) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282853224588) (lf 1144021519950659638) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105505) (lf 8043618180232095678508) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 1157562554328760358) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 111060741341206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033385995) (lf 3522881) (lf 130855172161606) (lf 5033385995)) (node (lf 1548461) (lf 6862891440528599253016) (lf 1548461) (lf 1548461)) (node (lf 61028197556239) (lf 8043681238323460374586) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503521126143666798638) (lf 8559928836122088685576) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 26939175854093) (lf 3506545) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669463) (lf 6862972507520915324956) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960776315090) (lf 111061479989322) (lf 120960776315090) (lf 120960776315090)) (node (lf 135805995245751) (lf 111060070252556) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7969822190145161576584) (lf 1134990677302861848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 7527109338470707314718) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 141303216979988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634747966) (lf 9076743918260092289038) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218076311) (lf 981896882039767116) (lf 122606218076311) (lf 122606218076311)) (node (lf 113263121064130) (lf 7600896323561772761134) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 15972810785) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 9002920917566147346454) (lf 3277077) (lf 3277077)))) (node (node (node (lf 42334217805837) (lf 3195211) (lf 135255500439656) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 6715425574329711493144) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491847) (lf 9150566947541339553850) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194321) (lf 84671522357256) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 8855274910680699322396) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 1098966828892192776) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 9002920912068589207564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120407194837147) (lf 900827138461597726) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1144030864188882974) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 1107974029086474262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 13288128532) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 1144046255204073507) (lf 1319065) (lf 1319065)) (node (lf 128106595147913) (lf 1080980470479323182) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 127554154201138) (lf 2105553) (lf 2105553)) (node (lf 3244315) (lf 134150754304026) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 40133852274697) (lf 3424553) (lf 909818389160411174) (lf 40133852274697)) (node (lf 11678318759) (lf 8043492064049366286352) (lf 11678318759) (lf 11678318759)) (node (lf 12175328519692063694858) (lf 981901279079645236) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355549880520) (lf 1157562556744679498) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1171471) (lf 3318163) (lf 1126010965704917042) (lf 1171471)) (node (lf 16174686381) (lf 1144030863786229784) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 981901280690257996) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320629) (lf 8560235080896750436360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1252047979033116695) (lf 3539327) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67623924949019) (lf 9371927859933582409756) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 9529729038) (lf 5973401673) (lf 5973401673)) (node (lf 139105067229371) (lf 84671925010446) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 51129237069837) (lf 116561320198190) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 11141128230) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 1099005860212703252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 9224443984833743274022) (lf 110512261243017)) (node (lf 11879653513) (lf 954873081829589008) (lf 11879653513) (lf 11879653513)) (node (lf 14027432139) (lf 8855364996966898057270) (lf 14027432139) (lf 14027432139)) (node (lf 16107798700) (lf 1157562559697469558) (lf 16107798700) (lf 16107798700))) (node (node (lf 113810124972175) (lf 3309929) (lf 9003056054142271029322) (lf 113810124972175)) (node (lf 134153036562613) (lf 8855148809891132719132) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 1144052858045317244) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923154006) (lf 1044912086343385100) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 981891930814890000) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 6862999530218191224862) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 88521021014036) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980599029) (lf 945833992576712718) (lf 16980599029) (lf 16980599029))) (node (node (lf 52228882915351) (lf 116561320296506) (lf 52228882915351) (lf 52228882915351)) (node (lf 1728707) (lf 981901278542774316) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 2105394) (lf 17114587355) (lf 17114587355)) (node (lf 3162383) (lf 134150485868566) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10403045515) (lf 3227973) (lf 115462277578826) (lf 10403045515)) (node (lf 61027123585063) (lf 6420178589958019465240) (lf 61027123585063) (lf 61027123585063)) (node (lf 100948774286038799349235726) (lf 8043699252721969889338) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 675614712372822024) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 44533509398537) (lf 3309941) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 8855220867485170778140) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155184308437) (lf 725157614459142152) (lf 134155184308437) (lf 134155184308437)) (node (lf 1117028513516011702) (lf 134149814779916) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50029859676187) (lf 878300893853155356) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9150422816960100646942) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 747686058896179222) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889967) (lf 10066509844) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 122606218043535) (lf 1080977167783411747) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436416071) (lf 9150422825756193669166) (lf 5436416071) (lf 5436416071)) (node (lf 1827037) (lf 17248977012) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 9076843001849941131286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95117487743115) (lf 3457357) (lf 137454926381166) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 7379517368183718068248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 9372062984415078187066) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145137) (lf 9127215112) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161240211) (lf 3277179) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 7527172387765978988572) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 88520081440780) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 9529622542) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407194820755) (lf 116561320067102) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325175) (lf 9298140884738121613342) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 1157516374034399258) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056881) (lf 15972810772) (lf 1056881) (lf 1056881))) (node (node (lf 12148121769) (lf 5829855753602429288464) (lf 12148121769) (lf 12148121769)) (node (lf 1044953874296258696) (lf 9150548926545760272430) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 23757406242) (lf 141303753916466) (lf 23757406242) (lf 23757406242)) (node (lf 3391773) (lf 1125984577425653786) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1204357) (lf 3408159) (lf 9076843004048964386842) (lf 1204357)) (node (lf 11544100996) (lf 9150269686876188377104) (lf 11544100996) (lf 11544100996)) (node (lf 58829174317131) (lf 9372026949020989390894) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1044943976006484038) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293082253) (lf 3195219) (lf 945864778902454322) (lf 95118293082253)) (node (lf 3288702993) (lf 9297978751853001097240) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 963886881912307784) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 130851011411976) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243022086335823893) (lf 3416479) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622839) (lf 8043708243428550230044) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 17248124940) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 1125977980355641358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6862900449933387776138) (lf 878297596123529256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516157) (lf 8855220874082240544808) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 891801247240732698) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 127550328553492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728896521) (lf 3457325) (lf 9002902911963730853926) (lf 1188989886728896521)) (node (lf 57727649128457) (lf 7600842263873569800208) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982156300482) (lf 9372080995515052818484) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621220008) (lf 1157559258746617938) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43433863553039) (lf 3490145) (lf 8560199086184591867974) (lf 43433863553039)) (node (lf 1378131176279400482) (lf 6198817663272125448220) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432081) (lf 1144030867410108494) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 9003056017858387312648) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118208171548823) (lf 756683904920084496) (lf 118208171548823) (lf 118208171548823)) (node (lf 137451705696443) (lf 7379454321087469649950) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 891801246435426318) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501002938) (lf 9529868302) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 103914386186381) (lf 900818886352863267) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 9371909852132142661672) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 945847192018108454) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 91269531746326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3359035) (lf 15972810802) (lf 900812294652559497)) (node (lf 8560118009301034123400) (lf 981901276663726096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432077) (lf 1144030865799495734) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929871) (lf 5534662808028219293704) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 783713206245908618) (lf 3244399) (lf 9224480053213180903534) (lf 783713206245908618)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361344659) (lf 9372081014206750490710) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775538391) (lf 693631311784656908) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107194376) (lf 900803493189935128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 7379517371482252951582) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 2105364) (lf 67626341195859) (lf 67626341195859)) (node (lf 16980353213) (lf 7748524301755060109326) (lf 16980353213) (lf 16980353213))) (node (node (lf 86440483642843358226989070) (lf 116561655914568) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 9371756733043346669614) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 13557309514) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 1125982378402398230) (lf 3440913) (lf 3440913)))) (node (node (node (lf 15944059559947) (lf 3211591) (lf 137452510462026) (lf 15944059559947)) (node (lf 97318524477583) (lf 954849992621932568) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 981901279482298426) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788145326) (lf 1044909887320129544) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 79724190736521) (lf 3342711) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 954863187030097948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 891801246032773128) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 945832893065084940) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738740763) (lf 963877533110681628) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 7600977379558972555294) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 141297310908438) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 10334978068) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1318945) (lf 138552693776508) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 9371846805035894243374) (lf 7047159881) (lf 7047159881)) (node (lf 1810649) (lf 16778535034) (lf 1810649) (lf 1810649)) (node (lf 3375385) (lf 9224119719063502241818) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 115459861659686) (lf 1597587)) (node (lf 30239724216359) (lf 954848892573417488) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829040082955) (lf 7896026217641687826484) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621361844068098088) (lf 1157560357452955718) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112710479093893) (lf 3342675) (lf 1107994367903711282) (lf 112710479093893)) (node (lf 7583703057) (lf 9371783742546483036184) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1135023667752697928) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 891787497708077064) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 1135023664799907868) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 1157555955514064908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243630683) (lf 7305586271203111387150) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 8043618171440365453450) (lf 1080956277062172707) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499761) (lf 9150404808059149271080) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 1157552657918656538) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 1044943972181000212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110510650499205) (lf 3457327) (lf 8781559997477323096102) (lf 110510650499205)) (node (lf 11879653543) (lf 7600878292670588829712) (lf 11879653543) (lf 11879653543)) (node (lf 981897982089117834) (lf 9371783759039157452854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630370142700265546) (lf 1157562557281550418) (lf 1630370142700265546) (lf 1630370142700265546))) (node (node (lf 9961448981879765196810) (lf 3195235) (lf 9224317901636362715206) (lf 9961448981879765196810)) (node (lf 33538661834773) (lf 6862900449926877265948) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 981902380738756694) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 78074720927756) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145171) (lf 900799095143424016) (lf 118209782145171) (lf 118209782145171)) (node (lf 137451705688218) (lf 8043555122140730982430) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384921) (lf 1157552657113350158) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 127552879132686) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 116561320263734) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105529) (lf 9372080988917983051816) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 1157559255793827878) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 9076545764274534137878) (lf 3227913) (lf 3227913)))) (node (node (node (lf 5033271307) (lf 3440961) (lf 111063962566726) (lf 5033271307)) (node (lf 11879686285) (lf 9372080975723843518480) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556295) (lf 9372062982216054931510) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324303) (lf 7305550239107557474312) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927837191354310794) (lf 3441009) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 954857689471877148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056095482002) (lf 9372081028500401651824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775308983) (lf 7748380185467472363532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 828750302635278472) (lf 963877532842246168) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 8043600158137004769310) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 115459526115348) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663423) (lf 8560199055398266290190) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664369572614550765582) (lf 1135017070347386952) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 7896026214343152943150) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 15570108449) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 7748542320551616135190) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740957921293) (lf 3342663) (lf 135254024044626) (lf 24740957921293)) (node (lf 131403384938639) (lf 7379454317788934766616) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 9298122885732774887482) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991730552880) (lf 7305586267904576503816) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655849) (lf 954865386053386268) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1044923633363648520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 9076689873965052117004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404369013426366930954) (lf 878294296917508126) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341855) (lf 963886879093735454) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 1157540563022135318) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099733975230) (lf 11140382740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 1144031966183538774) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 9371873826633658515502) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 111061479538738) (lf 1777873) (lf 1777873)) (node (lf 3490073) (lf 115459056353306) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1155205) (lf 3309863) (lf 135251071254566) (lf 1155205)) (node (lf 100617059377319) (lf 6862900443329807499280) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782538) (lf 954875283268796468) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136905372803241) (lf 1098989370558283850) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980976582794) (lf 3359067) (lf 1071967769371164722) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 963886878691082264) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 9372062992111659581512) (lf 5436416017) (lf 5436416017)) (node (lf 204517485223988) (lf 8560181037701221892104) (lf 204517485223988) (lf 204517485223988))) (node (node (lf 1252030385236410391) (lf 3441023) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624059232283) (lf 8855419025868775440412) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 1157509776159227918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306040904549089338) (lf 8781325797102559870990) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 33537051025429) (lf 900827139535339566) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 7600959370658021179432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 1157562553523453978) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1108000964973576212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001391241) (lf 3277107) (lf 9076743931454231822374) (lf 92919001391241)) (node (lf 128104984289447) (lf 9371783738148436525072) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448781) (lf 954875283403014198) (lf 5436448781) (lf 5436448781)) (node (lf 16980222125) (lf 1157560360137310318) (lf 16980222125) (lf 16980222125))) (node (node (lf 9961593105864873598986) (lf 3342691) (lf 9002956974950468698186) (lf 9961593105864873598986)) (node (lf 11363716799950966136852) (lf 954849992890368028) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823505596499) (lf 1144034166347645018) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511223) (lf 9395404812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386017198226) (lf 116557896507408) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094124061) (lf 8043564129339985739806) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1157560353694859278) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 137448483930126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 900827140340645946) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 954873083708637228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 409633) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 115458787917846) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 134153707094086) (lf 9597722763)) (node (lf 1417357) (lf 954848893110288408) (lf 1417357) (lf 1417357)) (node (lf 61028197523471) (lf 9298059835337991585850) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 8781289765007005958152) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 44531361898509) (lf 3539313) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 7600842270470639566876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 134151224172660) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 115458116829196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454280) (lf 1135014318682636312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091053) (lf 954865386187603998) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 141303753916436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 115457138711704186634616894) (lf 8781695092272004923406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031887) (lf 1135019269370642508) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661167575234) (lf 954865387261345838) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 15973228654) (lf 729169) (lf 729169)) (node (lf 3293461) (lf 9076707893861119770646) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9887652997286160605194) (lf 3244363) (lf 137454523727976) (lf 9887652997286160605194)) (node (lf 1071953480082833550) (lf 954862087250018328) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439662223) (lf 9298140900131284402234) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194289) (lf 8559982879317617229832) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 1107974028146950152) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 9076707888363561631756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102814874558611) (lf 918841536971112478) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 8043744273325080887326) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 1157560354231730198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056895) (lf 13556596756) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 1144046259834699888) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 1117009267498352686) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1712289) (lf 141302814277682) (lf 1712289) (lf 1712289)) (node (lf 3277083) (lf 135250265948186) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40134926016521) (lf 3457321) (lf 945847186716246054) (lf 40134926016521)) (node (lf 12215189671) (lf 7379454313390888255504) (lf 12215189671) (lf 12215189671)) (node (lf 120410416455883) (lf 1135023666410520628) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880488) (lf 1044950573076250706) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 17043571204107) (lf 3375457) (lf 1044950569250865202) (lf 17043571204107)) (node (lf 11879653521) (lf 9371909843336049639448) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1135023668021133388) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 9002956938666584981512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421443301523) (lf 684626310546522128) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751533025091610) (lf 9372026939125384740892) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901719) (lf 10805690382) (lf 8120901719) (lf 8120901719)) (node (lf 140204578857179) (lf 91268994875406) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564833) (lf 9150485872852442087464) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 17248337958) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 1108013059601661972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756688309946753156) (lf 3506485) (lf 13288128562) (lf 756688309946753156)) (node (lf 15637815465) (lf 8043681215233716191248) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 9150512902146787754038) (lf 114912724082829) (lf 114912724082829)) (node (lf 16913105068) (lf 76974940848136) (lf 16913105068) (lf 16913105068))) (node (node (lf 96217938911371) (lf 3342697) (lf 9076843030437243453514) (lf 96217938911371)) (node (lf 1499191) (lf 9150296715071022415900) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 9298140915524447191126) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537923153974) (lf 1098955282677137420) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 13745439023113) (lf 1080943082922598416) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 954862087652671518) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 91270269943828) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1044913185855258638) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696870927) (lf 981891933633462330) (lf 34636696870927) (lf 34636696870927)) (node (lf 21743894600) (lf 1135023665873649708) (lf 21743894600) (lf 21743894600)) (node (lf 14967070879) (lf 13288128545) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 135249997512726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624270987) (lf 3260741) (lf 127556905664586) (lf 13624270987)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 954876383183093818) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773255855) (lf 9126969352) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82208726765350394861289480) (lf 3211639) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 855785096552431766) (lf 9371729701549977747484) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 9127075848) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 135249326424076) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437539397643) (lf 878304192388087836) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341807) (lf 9297996769550045495326) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 1157516373765963798) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889951) (lf 891795194289242132) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8191075032088930599054) (lf 1144027563506122787) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973286983) (lf 9371783754641110941742) (lf 5973286983) (lf 5973286983)) (node (lf 1827033) (lf 16509747233) (lf 1827033) (lf 1827033)) (node (lf 3227927) (lf 9224416954439885979670) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112709673787531) (lf 3490125) (lf 135256305746036) (lf 112709673787531)) (node (lf 3288719405) (lf 7600878297068635340824) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 9372080998813587701818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 108860778528776) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 115459056910483) (lf 3309947) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120639513) (lf 954873082634895388) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 725162012774154252) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302006923448) (lf 891790796242714638) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776331) (lf 963877533244899358) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 9371927861033094037534) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 10335035418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105599) (lf 16375513108) (lf 2105599) (lf 2105599))) (node (node (lf 11611218053) (lf 6420151563962208682000) (lf 11611218053) (lf 11611218053)) (node (lf 8560262142083443769480) (lf 9371909855430677545006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990851) (lf 141304022384690) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e0308010a20b43ac4324c4f851e126407245d78efe17c42f585d709aa311a626c28f093219c25c8c33f0e7528ce1a2858d0de21cec4dac8eb0f43241c48245d7a20a1dfc3c28c4d136a2e441468783189e0bf489187750be20ed41d78a330de2175c29386711512233c0ab87a10032207411651058efe4412608c5f5076a0ecc6084a338efe1e14626828d0f06313c17e87810c7218ec89187750bea0ed41d988ed11e21e843d188cf103e19c41168499003228cc608c08b01ed218644e8860936b1e143c0863b0efe1e0c6278c51136a46cc60851238efe26d489191af23671a1430051af8efe1e0c627878118a21e146268607172218ec608c1fd235e3042891d1b30efe17c42f591228fe31e9c3f851b38f0a1e0431d85f10bd613543bf8783189e1e14626860717221e040fe86b0a36300d400851058d1e441462351af8d2237728d6c6051ba546ae0b0870d1b2d46a689388eaa34f0f0442cc5fd10b223dc45651a58bd60ed41d481b4a3470ea41d08215065146863458326a33f014c20c519d80ba06428cdc7850f0218e2445c4b70f27000c44588c90f2546660e88188903320443d5c8f70f551efe40c87bf0799465e28183d8a32b03f48c9c05d0021464630b870095a7464419c833515a54646566834315f1463e3bd851f0b4a176a1ecc3b907b1463625183f8a31745940d2417b8742178c0f1417782f605dc008518980b202528c3c351230b07cc0d851818bb646043ab51838bb644a48c0d15b113d45fe1a881f302f206c28bec3bd0a2124464888913120545ee0f9834b06e20eda52ec0a7014a29720c6c6830c01062e0c6800b031545e62f185e5076d45de34382e2a2eb165c2255173883e11f28b8ca65014629ca8b7c84d072d2d8e26484cb0d1615ea598cb63014e02945984b6396c6028c5f0515da2ba0e5a8b6c6810db545ae1dc8010a2d31e9c4555109842e0b7a3eed1090fb9459e3d088eca2cb176c3fe89071141458e4838824914f1e9445385daa2c3177c23e487f915221fa8afc2ed0d760e5c894915d9096456e4898910a2b3107c2bb515791f21f728aac5370dfd454e0b8915191121fd647087f4a29f12bc07f514d8c361c028a5c1f502aa17c41db5149856e1ffc41ec8ef1079451e3438600829f07d40a751458a62350625184009a7f34fc6a083b6a28736f46dc83b6a2831d94331513f9b36367c1db513d86e20c92895d12b0fb9351e6a28d47076d05560fa815491ff21dc44447f98ff2227447f513b91c21f023adc7770b5e1d6a89cc75d0dc1211e489884687a70ee41e951378eee16cc3ad51298eee1d6a893c9070ff9445e3be866f1c4f0e5c46888d310a137ce00683d89123244c4484ded92262202457c8af0bf91f8646487e09a43097c6904c438bd6178c1da83a102fa15e407d81e0979b17d41da83b3011603ca436c89d10d920de3c787f48f3b1e7440c481390320f3c3dfc79d10dd08565e6820d03f21e143c187810efe17ac2f182150d0e1c8c3928c430cc21b6436d853f062a15dc22684df057e11ac3df82ab222a20d4702878d8f1a219c1e747bf9be644c46f6479991f21efa313c503027508565e687850efe19841d087810efe0ea4893844d225208341d083af05c22f340fc87850f06445c2b6847308d6370c10a8d951a6e01443c5878d10ce0f2c1ed83e10c3a38ca10ac1f90f0a1e043bf82c50c4e1e3441a82ab054e0c5439286830cc6096410a88170f3221b41e784e71c4e0ac46a8462783f21e143c1881310ce084c1e783cb0446139c1ed8c4b0c4e38823cac8370f2a44ce3c98002a22f0e843c0877f0bd6178c1d491170aed312e3c287830c12182c62551298f021dfc1d483a1225237cc88bc68b222d44a66fe8bcd226a44a425785eb0bc614fc8998576a26b1e143bf8660a26711342358ded09ce44c61e7912f896e44b6433912b91f2221a894c7810efe0ea41d0912690ef238443b4bcd8f021dfc1d483a1179a449e1928728a24b0f143c4c8590f121e1e3c38002a1fb07e487e512389ae311a5e6cbcd1b7944868758884a23f0ebc1d482bc8f9f23dc3e7416f809a06540b74c3d8ca2192c61e511183f2444288ec2c509ce445288cc6910552443e88984b4911b227444648b38bfa12d4459910d9192222a5e6d10f221a1a0c34385eb0bc615dc88c820d07420ebc1708dd9041a1e143c085f10bd60ecc1d082750c72107c2698bcca23717f440988f9115d44661628de4a21b1e043bf910ca22f0c943925115896e0aac889c88d113a20e2888c25f0429443e3c0877f0d1644368788724a2170b1487f510991f220d2883c1f9058a43e62fe90f90555310e3c1877f075e0e8436c86db0a0a0b7a5e6cc39179a193462151058be217ac26e5103832a042a880c2a7106a1e344098212a1ff0b0c6bb50fd858a0aaa87dc8b30bf943e645990f7919220da3c7c8e10f1d43d60738057019543ce35d8c08a1db43b420e50f187520e8419250ef8f1e000a876c79110ed21ce43990eb91ee2162874c7830efe140436c50e7842a437686e8812a1cb17f445a87978f321e5c00150e380ae0042870c3cf21bf219c86ec78d0f171e2c00150db915e436647c88668f231e44458c8b10bf9435e28184cea1ab238445850d391f2204a868c1f91b3d433e0fc8214a19b07ec15350cb8bea17c4864c3d107ed) (ReplayFast.packedGroup 6 0x30943fe84bd0ffa005c3bf878500fe2e043d28aa103da27dc2f583b5075206c40ac805902ee21040088c7b120605e41b087a9199220142d581ca90831e043bf8785199e1e0c6668dfd184a1a4419f801713ee1dd402c8177002231ec0bc8cc90b0a1c3439b47fd8f021dfc3c28ccf0f0633346fe8c250d22005c03f8b810f4a2a8417f852700ca27dc3ba83af0742043408785d705c61acc37688eb0f3e1ff46fc8b1f223e016400880fd108137e60f6858d020237e288fc5eb076a0ea40d8511991a6207a6fec77f0f0a27dc88f8cbb0d4618026cac1ed23d535ce28082e29acb1e0c3bf916c91d303e4427c059002120963cf882504991fae1cb8145109e04b647787ea80ff0cac3c2877f13ee0ebc1d0812d00fe0b8c09591b880ff0cac3bf878513ee01fc8dc48418f061e042f885eb10821354358407f8efe1e141d085e3076a04b403f82dd03c205643598783199a1e9455082ff0a4e07b40328781199e1dd40b980fd163e21042c683450d1e068c8d486ec825b1dfc3c1812d0db61a0434488418efe1e142f885eb1ac904b62eb832b0efe1e144fb812d237112f658f858d020237e48e28142844f213c1cb412d8efe1e0c3c28ccd0be2178c1da83a1044e1ae4661812d0a2603f40f0432b876a015c8f142278efe1e143d28aa10be2178c11380f901fa35dc2899206844f178c1da83a1044e07820b9c5eb076a0ea40b981b0844f043403f820d0efe1e0c3c28ccd0f4a2a8417f85270f02333c3ba85eb076a0ea41d08d7303621a3c58f86ed0b1a0d1447488eb0f521e7c4208905059e1cdc1ae921080ff1e143bf89f70f06333400b84bd00fe004407c8227170204ac09685d719861b7c35c8d951b6637f410a91a31c7a0c7463d42278f021dfc3c28ccf075212f400b89f700fe004407c85eb076a06c458f83450f4a2a846b9868f021a1e0c66682ff0a4e07b43ba83b3075e0e84195879f0fd2213447581450de21bb400c86030d66091c1708bad0bae089c8eb432b8f021dfc3c28ccf075212f400b89f700fe004407c85eb076a06c458f83450b1a1e945508d730d1e03ec0f680650eea178c3fe890503461cdc0ae87030af2332203fc7850f021dfc1da83b30742015c02c832b04e605ec6038b810146293403f807d0c8135ce3bf87850be217ac07d8d6589ae32ea25ec0170efe1e143d28aa113ee0ebc1d48d6524020cac0088d73057a1e143c187810efe17c42f183af0742446416f86ab0bae044c66184bd237e144a6b9c7850f061e043bf8c251ae644643564d738f021dfc3c28ccf0f0633343488d72a2331e143bf85f10bc60ebc1d086810d0a0b9c2899118a40f044c661432b8f021dfc3c28ccf0bd6178c1d483a100ae016402d8d1b042a0cac2bd8d3918f61c3466452019aca1dfc3c287a51542178c1da83af074202740f28b81021e0b7c2eb51ff83da051c07291d18fd623bc3e351199986044c2eb47a5a3fa1e9408687850efe27d43c08ccf0f0633343ba811f23fe048c09080fb01f22e0458f8cc30bae1b7c28f86b905e60d9c6ca8e2b1bfa05740ad911918f61bb48d188f5059e21163d388448f4b48048fe810d00ca1e143bf89f7076a0ea41d0801100ae016402d91d102f62c7c5c09207241a175c0948cc30b62482c3c0877f0f0a333c1a2858d03d61dd41d483a103461fec40187a90f4a201448681cb0e6e0d84908c703241f0cac63d520d8f021dfc3c28ccf068a16340f587750bd6178c1b3920d03461fec40187a90f4a201448681cb0e6e16ac381857b199148363bf878507520e84905c15b064a31ea904c9131081481e3bf87850f02333c3c18ccd240b0ebc1d492038d1e1a4415e8c24a40317c41da83af0026055a8ffc5eb076a0ea48fe80f9036147462f583b5075247428fec3b5075e17c40a95165a2ca068a8fdc7850efe17d42f583b507660ea4225842300be01842108cc901e606cc0bd8cab149a2c7c5c080a502ba345a8fcc8a90fdd47de6e183e11ba547d602f8010a3af0d9c1cb4df9868a06925c8c691172135ce6fc8daf075e0e846b982df23ad477e3c287810c752e8e3c2877f174618148ef4ba38f0a1dfc5d18c92a3e747b444f51f18bb647be3f588ef11451e8e3d187c8a3db244c40251eb828e47140d251e98d8620d446fc8f911bd479e1198208854f07ec3c187810efe1a0436c86db0d5a137c15f82ad0966444c15351e5858e175a8f1c05902f547863c1877f075e0e8416f82e10d02143436c510183f244028ecc07d002133a667483e923b1477e3058bac9747181c5d151dd95461ae454f51db8f021dfc3c18cd10f0a333c2fa85f108023264302801d19e134be3c187810efe334435c8cc6838b1e043bf85e307420ed40f28b830f0633443ba85f50be20fdc6978e091ae232640e283df0bb61bc48b388a2a3b30f8c70450ff9bfa43fc6d951d78586175a3e6c7a70f9947560dc8d2ea1b7436c2fe51d38f061e042f885eb0d5a1ac434284d4a3a301640d851cf8bea0ed41d9803b01ed47363c187850c3d472e3c28783046a187a8e4c2c50bad22b645685fca38f147c37851c58ffa241c3f448d18f4623428e1c527146547063c287830c3e00f430e51bf8f061dfc36d4ce999d20f8467851bd81fa00428ddc2570c7546e600b8010a36f0ecc1d78247236b005400848238f4e208a8d7c0f90021)) (q (ReplayFast.packedGroup 6 0xed41d0815d16c2078433387fd1c5e1cdc2a68549120638743d4846d1102318c246845c8ffb153c68581951aa1199e1dc80fb0d0a435a2abcd851bd20c746de41798f021dfc5918b1d15f61c346f4407f8d1e1dfc2f583b507520e8403f81b302f2017c8ef8325109a26d440786250aae086405f8667163a2bec56181671b09199e1d483a1064a21343bf884118f22d840ae8d8f097a1ff22abc3a907420c942f583b5036600c43c2877f04b2199c2ab8a2118c6193468789f71b2128862f583a9076a06cc1d083250aae1e143bf82590cce00c46c281611952193468789f7832a35522abc7850efe096433380310f022c8c5848b1d15f619342ab480f87520e84192805f109a26d404e87810efe03040618219101e2c8c5618b1d15f61c340b38d96936b1e043bf8728909b1e043bf85eb0bc615ec2bb868b0e49203e1d483a1064a21040f587810efe1dd463f8c7916c216341a2873b0b560dac0ae890f039a1e9e3d3880e90831dfc3d28d8482f31e143c081790c75201671386708ffb00c43c1877f18fa181c5ca47a582c2056c5bf46258f0a1e0c30f84bd83fa474a0bcc07f07721e143c085f50be20ecc1d080630c72108489a827902f2472c1ea821d046610020bcc07f0bd60ea41da81b307420ecc19280630f0a1e0431c84230efe1ca4210913504f208648f085d702f2083c6cf4179a3a617d41d983b501e61dfc0fe8179144108663bf84bd15bd05e61d983a1075201fc03187850f0218e4210913504f21dfc21183250e5207f40bc821d23c105e62eb8031051e12640f785eb07520ed40d983b3075e0e8413c821902f2341c25e86251afa065469f46258f021dfc1078d2117562ebc5ca85578e1a38e225ec7810efe302c60191ab17bd071e0b08d9680ff01fc8cd417980621e0c3c0877f16422c8c57d8acb16122b7c179833906ba181c326911680ff17ac030807e82ef36ac71982c51bed05562f5807f8bea112a018c7850efe17ac1da83a900fe00c40da8b1e806300c403f811f8bea17ac225919a81af07ac0a391c5034100c63c2877f19761dfc3c280d7006233242b785f10bd61352018c7850efe047c2d28cc3006204342f885e30b4e32ac1d083b50b562e040f2846d0a2212bc3c08ccf0b1a035c0ac84030ba2027405e8a4d018a301c14181550f52225c2ab87030a7e03f40308193031e0ea41934155806204343c0877f0f0a333c1a2858d03d60ecc1d783a907421f0c3fd80e30342006409f914b1541047e3c0877f0f0a333c08f8c7b0e1a055208fc11f07520e84193415581ae056420187810efe1e1466783450b1a1e0c6668775075e0ea42aa88970f52240c9018736823f14fc018810d0f021dfc3c285f10bc60ed41d783a10e461a1c34582e30a26175c6618113023d035e018810d0f0a1e043bf85e3076a0ebc1d081e11702035c664815d02aa2a8408785d702ee365c8bb872282ef1e043bf8785199e0ea41d087030e1a483a06bc77f0f0a035c65d4155806204348fe40d78efe1e14018810d076a17c41d780d7023f054c55040d78efe1e141d085e3006204341da81e117021e046678783199a1dd42f885eb0a4e0bfc0888cc30972144c2bc86b30e06035c34784d281af0d142c68737136a1bb2018c7850efe1e046678783199a0d14018879f120a16343ba92050e75035602e91ae80631dfc3c281eb00fe1e0c66687750bea17c42f583b507661fa447580311542149c17f8145003203dc65d8a4d003a324c20084dd0d1e180c37840318be20ed41d7815311d601fc3bf87830f0a33343ba85f5076a0ecc0aa8cc30a3e00c452680f70f4a00dc01c8bad0c4a0bf46868d530dde065406b40318efe1e0c3c28ccd02aa330c06a8c2502ee047c17e80311759047e3bf878501aa30940aa8cc311d617c41da83af02ae00541d7877f0f061e14666851f13ee1dd41d487fd002212f415e868f0dd900c61da83af0be2055c00c877f0f061e14666851f11421f143c08ccf0b1a07ac4fb8775007a00c464984970bb6463c07185b1199202745c0811f02f6060400841558efe1e144268781199e0d140f58783199a1dd409381291702175c1798367072e1dfc3c280d5184a201c0f5807f0f0633342fa85f1076a0ecc1d7815702aa05dc526803701e61e94312809d1aa634340ca81c682ef1e143bf828b050e2eb40fe8bc282ab1e143bf8039007a29341458bac81ab213440387e90f021dfc3c28ccf068a07ac03f8783199a1dd42fa83b507660be40bb8aa102f2173c28f85231986324c8fe812702522e042eb8367072e073c04e80f3149a20143c2877f0be20ebc1c5828b01aa2eb40e7803d1702049c0aa48058efe1e143c18ccd02f2148c649851f1986173c3f4817715420be442688070f02333c1a281eb00fe1dd4680812702522e042eb8367072e073c14580d9175a00f466d41798efe1e143c18ccd0fd205dc55082f90f02333c34888eb13ee1dd42f883b5075e1bb4378815702a605e425e80110ffb01fc8fd919a8f4b00dc01c8ba281af228440387810efe1e14667858d03d601fc3c18ccd0eea17d41da83b30d72175c0928b810b62176c0e4809d01ae03cc52644bd8efe1e0c3c28ccd0246048466186b90bad05e60198031174505de17c81eb0a4e04040a1407f8f021dfc3c28ccf0f06333403287a5154207b429382ff1bfa) (q (ReplayFast.packedGroup 6 0xb246b34a258f0a1e0c5c68b8f0c0a2e2a510d11b0425195e3a6865693ef13b41638c3a8f4b1e0c3bf87a4936b38c46b88df70e9a47923d2c7a5136a1adc35a8bce936b1dfc3c187a50bae1ae45ff490583a2033a462c8f9118923c665f8709198122de45b85fc91db1e042eb8c2b0e0e30b2475c7130e1a00d2467c6491456029459c48818c9230020e3c1c7106f19443268030838f1e1410c864917b62b7438981c6903f289452080ad1435203e05280a7166d1fbe5f08c850c96320a3e0cb3114751e3e0dc80b700061e3c3e0469f8d3e18023e5c35503691f2614d80f28f8f16f43b947bf8b86143a3d2cbd121e62ff2329c6530c0e1afa1fec4ad054603d21fdc3fb0bde0ff23cfc49b22e51bb625185910bf119be3be866e8a3f12ac07944bf8f020c3435386fc836b07cc0da4289868a1ce2094c129060a0a22246c52b0b8212742fc432b83d2122405682fd8bb647cc0e742f382ce1c341528ffc85cf1484088814282d7000c41b816a851b0bfc29385db23de050a144c52f02a50716343872483631efc109419f85fa08b20bcc68921d105ce410822c806b00d43c0877f0be217ac26e8cbc82ab22a43e54083851e12640704035806a1e0c3c2815502e6020c0bc819f0362473c30f41b1848a00fa0cfc035238205520bcc03502aa1e043bf817923822a920bcc06502aa006401a86030d1e1e043bf878319a200c43ba81ed05fe149c37888ed11de1f1c0bc8c4f149d05e63c18155006a020c3c2803b0c3d05ce00a8155876a17d42f883af02ae020c0aa83f900fe005c3bf878113f217c42f58cbd09aa03ec2818011065604d20aac0830f021dfc3c18cd10d1e0ed41d785f102ae2a9417f80350c061dd429386f111da23bc4678173239a05541e88cad006212348e980350c061e043bf877503fa2f14144867082ab1dfc3c083b5075e17c40ab8aa50f0605520b9c0830be217d41fc415582aa1a0436c41558f021dfc1d783a102a9020e3c180350f0a187201ac7810efe1e0c66889f900620ed42f885eb075e0ea401a81b1036a01640b98157154a05e464c86051aa633c400e813f149e35c404191ae82f317c40b985f5080105ce1d485eb076a00d40da81b100b21e043bf878313f217c4009801101fa05cc07c8b83136a0bca01ac77f0f021e7c613878319a227e401883b50bea17c41d983af006a055c2008aa51932476c3028ce9149e354c3d28cf100fe03d4010813f00ae2ebc6b880fb0402004201ac77f0f021e7c6138b2303d61a3c3c18cd113f200c43ba85f50be20ebc1d080190a3e0bfc29381790c0a181c64c8baf07ee00d401d807f149e0194147849901ca1f0c3e587c9122622a4469882d11e61fb437681450d6604340cf801106562e0c088810f198e314486582e7042e32b41068c0b014a0dac3268264833f002c0fe809082f31e043bf878319a2147c29382ff00322c8c0f5868f13f21dd41da85e307421e9437888f3197a22a43f78145021a05e4009819f002203f425f81e11b1e332c0ae8b82833f1e043bf832b00b2015c5c191d51b1d05e614687810efe1e0c668851f0a4e0bfc00c8b2303d61a3c3ba86f111e622a43f78145021a1e946a989f90bea17c403f81791a1a0fdc70480fd033e32641ee81c500ba08cc8db428d8f021dfc3c18cd10d1e147c17f85270eea1bc447888d3103e00640188baf051a08b228fc0190f021dfc59181eb0d1e1e0c66880310eea0ed42fa85f1075e2a940a9851f07ee00e401e807f149e2ebc032828f0932181c17e80e50f4a1f2c28188a9198e23cc8e3451f8efe1e043c18cd10a3e00c23d2c7810efe17c42f584d519791e7e15691d282ab0b8c0aa472780b246f228fd1ad193105560aa8c5085e71e043bf878319a217c42f183af0742144c1718cc70bae1ae408a8d76854f140c09a407f80fe477a0aac7810efe34bc3938cc680ff055403f868f07721e0c3c0877f0eea17c42f585e3076a0ebc1d481b50406004407c80fd054e054c4078a5b15462a942c683450e7624143cf88eb1102175c6b282f30a262a7c3d2851f0dd922061dc807f02aa080c00880f901fa27da153c15500fe0ee4101801101fa03e41d783a11ace35bc1538d67057e35948858d5f097a087a407c3a9077201fc0aa8203002203e407e88810bd60ed40da868f00621e0c3c0877f0eea17c42f189f70bae35940898513198e331458a880f0202181c61181fd174d27de3c187810be217ac1d783a105c626d634084d50d5522061d783a11a9634ec6a88881054f175c15382e291030afc1638d651aad21362c683450e760684420c90d100722a4401480f85fe470a3d4c6810c011e963c1877f23b9080e10191d28e4f044c6bb4155a1e205520bdc17b163a2bec0b38ac282f71e945b0815d18f105e66868d8f032a354a0aac5eb00fe0ee43c187810bc605540bc85790d0a1ab435584bf0022080c8ef41798f021dfc341872482ab05543c0877f0d061c9a0aac5eb07520ed40d9877f0bea0ecc1d081790aae31e43d480f302f628dc5b0815d1a2e0294051919b18c6086413c846b02a91ea63bf855718f217ac1d483b5036605e403f85f10bc60ebc1d087a91b2e1ff46c5854b1b1a199c0a981e11ab62a3c5b0810f0222175c6b98c708ffb0ee4236842e8f5302743bf878118fe0d142c68c790d1e0f1c01887750bc6) (ReplayFast.packedGroup 6 0x2d8e1ed8b628acf12a429883f68ab7156c2b385f8999f1a2c2674ccd81d20242665c789078108e611c8cc985a2087a663c2ad219933163a586c2998706240f981a90bf13306164811c8f770f0403d87bb10c532fe17f885499770b248674cada2ae0472655c80d072d2c8e59188e49953436c1e64c998a7e12da649c3e10799321607380429907088c10f4c7f8dca0ac434a4c7b964617f263ccba904660aec10e821f06f20eda637c3cd18db44b42594c63827e046c3f0913298a30b1c5f04c4f8f2e313641c90cc989707440634c33864230ca624c2b90462082261dc2b1219930d625380f498670c8c1db4c2d8e321802613c5a106b206d2612c7630cc1308e1348c0b845e0872603d0eb077d300e1bd81e4980311448704bff827e040a5fec3e307992d8e5b183d497df0afc1104bed89be11341ec4be584de08725f0c2b117bf12cc88990cc97bb11341ea473f8d061cfc3954bdb8cd619925eac0d321de1ee403d4bd188322f3e43983c09797088c12c821c978b22bc5e1c8df0d812ebe1dc818c86570dac1954b91905e1e6a5c4c6e50d29244e1dc891296c7113420c4b23911a12ca52ed0d9079928ce259912107891f7686687dd023523a61dc88e89227005c47449078e961af247cc54d096d23de22883ce91df19b4470c8d1113d236e1b4915e838f14fc0e348d983d6462a469c0611711233e32888ce851b07b414648c98ef228ca460c3bd16c522ee0fc911c909b07ac42648b994ba45c245ac06116450b9e0f682e685131de414448a98ef62e4244ec7832321226e181910890af1e0c8a646f18ef61bc2377c77b0ddd068e0f581a2834307ac0d041a583d606923abc7770ead1d663bb87588ea71ddc3a947558eee1d5206fc1ef01bd1cd63bc873481cb07bc07240e183de0382338c77d0ce1051e0f68146828707b40a1414583da051239bc7790e6d1cee3bc873a8e671de439947398ef21ce2336c77d0cd920c642b88309057215c41548719152226a424c8a910e12036454880c80072124001483b909220ea3f2c8490fc91f6642487d88f7721243dd47b590921ed23f1c89d0fc51f5e44e87d68f6722743d9462f91a618ba441c8d3110521f6469887c905f234c417482791a6209a449c8ef1125210e47788429133241c44c487b920e21ea44bc913112d22ae46488da8fef23243fb47d591921f523dcc8e10f71229647c88ba8f5b23e43d648a391ee2362450c8f7117118be460862e8bfb22d42fe45db9156176a44fc8a50bb5214e45185da90a322842ed47cb913e176a1cbc853072d1e6e428839680071e6c00141c983d207220e5c1e9039507360f481cc81c707bc07142a983f60aa2109c1f9042508460fc8210839f07a40e7408d811a1f2a3cfc5bb0f3d1f1e3bf87c6975b1e0c8aa47c983ee1f2228fc1f70a3d020e0f7808297571df46264ba9802a479a5d3c53123192e8e251917481ef07dc07b40f183ee03c2077c1f701dd03d60fb80f481e707dc07941af83e606ba0d6c1f3035906ce0f981b288570eec21541e583e207920f0c1f103c119fe3c2867e89970ef426544c9877a13221ebc3b907ad0f561dc83d4899b0ef426644cf877a133a213c3bb084d10be1dd842e82af07d40ab415183ea05420a9c1f502a510a61dd8428885b0eec21647018f061c023b9c77f0ee51bfe3c186fe8dfb1e0c37e46fb8f061bea37cc7830df1077e0f881de83c707c40f147718efe1dc23b7c77f0edd1db63bf876c8e931e043a443fd83ee0ff2094c1f502512e6e2ca917e903b23bc40e4855872e176c8b488549097212c1cb4b95872e215c42a4b8f83a203225c6c47907b1241602b80e70129232e07c81d12339231e02e8904890b17f486a88c688ff097c805427d890a178423f427784ee0e7413e46578c52195a416c8cb0c8f244c41641b183f206c2018c64f0c8e00c25c5c1fb22292e261dd842f0306033a3c8c6290e9a1e425c3c1330daa04d20e2c7810efe07125c1c01311d12e063c0877f0ae61a1c3914b4d89da0f3a550c7810efe2f545f78bed17961c245508db494632d340528a308f1f01443c74b398dca1b02591c56f085d2c863c0877f0ada1c8a58fc6c110d6238e46488e291fb232447e4a3b8aae28ea1dac3b50bc60e840f180f903c92c762b98214944b289471b4a4f8f06293a58ac7a51bc929365268de4951f382471984e71c41293e5278a8f171218145c24b09975218145cd4aa39b3e097c6ec4a4d9b9a139c6e14a259c16139c71142ab83f60aaa433c8f910ce0f2a4dac3a1075e0b845158aa3144a26d2476ca4d1a7123ae47688eb0f02175c476870918912bee32a8acb10d12b7e02a879295bb204c86747ef8f0a1dfc3f748f18f021dfc47888eb18e21c1c6374acb91c2231a561d0d310b523ee3a6871691e31e043bf88f118d91e4638b879111f52a960fd90f8949f1e143c18a4e954736d471a8a25154337fc1618d7a953f2a7c5518e0e953f2a8454f4aa39c0a13ac6b44aa189ce13b46b74a2b9456357c87f82c71b452a7e71584e91aed2a3e303860917c9296e09f8a6e949f30145c3860b17c529361d083af05c234cc68d8d371a4a1d348e449b5936a38ca520c0f903a204ea51dc7850f061dfc5ea8bdf17ba2f6c5e486b70c9238da51bc70b0e2200d2512c7850f0628946258c330c0e30d2515d0ff058a)))) (q (q (ReplayFast.packedGroup 6 0x17d488583f70f021dfc4678a3718b21c1462b48cf889a1e940e28e11079621948758691233521c61d788710c523762438c1c51bd10ece3c2877f07660e8413a827308e619820e2c3a9074207145c08324875f1e9488587850f020ecc1d783a9074218e4218911503f6450a42cc6e50d7920de3458b208f4b00d43d283bb0bea17c42f183b3074220dc300827904ea017c23691cb07aa0f642008233002a087c00886d5025e144a41bc0350f4a0eec1d983a10c0209e402f846d07b2130421747a58f0a1dfc23586608eeb21b41e542038eea377438183bb006a17ac2f183b3075e0e848ef874f0d0a1a043d2913504f209d402f842f0af2474c10181fd01aa1fbe171821e8f4b00d41d983a10f4a11ac23682788f4b1e043c28639083e1c0c1d483a10e9e0c9c34086850be2178c2878a4d11e11dd61dd8ddd031a37a23a7c3bb0c011a4621883c08baf23f438b455780a21e5a25ec85907850ed609581e0806b00d43f78215877218020e3c02f01ed06ce3d0885082f3152c25b417791c643ea03fc41f0ae900d603f87850f0218ec31c87ef0f061dfc3ba85f10bd60ea41d081770806111410a80350e061a2c2698179083e11b43948bcd064a05640da8bfb17ea2fdc5fc8ad917e628a42c3874f0b5221c42aa4179806a1a2c10a807f17ce17ac2f884d30f0a1dfc5fd8bf50c922faa01ac2150f021e1431c8177088a01fc5f3863b0fde0ee4878877f0be217ac2f183a907420c9c0e381fd097a07fc5e685d702f2134c3d283b507b21b54286822103ca2a8486881b3180a14fc6ee8557006a1a445e3455780621e1446788b31a550ed61d483a1064e107c2108011234a0ed42ab47a587520e8419385e307ae0f54286841f03ca46942abc18b0aae2f5a2ebc3b90d1a1e941eb83d5098a175a3d2c5f50be21e9411991cb08011e961d483a1064e0ee41d782e1106e107c21083d100221e9407d8e3d145623aa41bc3a907420c9c45a8a3a838f0ea41d08327042a1e043c2863902ee01fc3f790f10bea17c41d791cd043a26d434681c7106d26d610e89b507ae0f5452786d50a1a107c6d58e351bee35c416188ea936b17d42f883af0752071e2008015057a08220d9c5eb07521b5428683d1085e2a8403081b3038d234e1618aa4906f0f5c28189b4843321841e042158f021e1431c8177088a01fc5f387ef042a12f441b85f50be2086411991cb044210041eb86d5223e140c34648378fde05dc3c087850c72111410a84bd0c760ee42fa85f1075e0e84343883704420b8c0ff8233239610041eb83d5025e175a41bc21917cd12f602f846d0196473c1ea421597ce20dc0bb807f0f021fbc878877f239a087425e868b0d0e2a8c58a8b1d042a1ca410c846d11a52c562f585f109a61e0c6d58db31b5e346c372846d194912f610e84bd02ed22060258bd4897b2f9c3c287810c7618e43f783b90432017c23680cb019e10bc6088c43236908661d983af07520e84690913e838f1e1441b81c7110208620bbc7810f0a18e42fa85eb2376112a03fc7850f0218ec31c85f50bd601fc12b844a80ff1a04342868317ce1e043c286390fde11140bb8e2b1c5e1d3403f41778f021e1431c84450d021a0c5f3863b08621fbc8788177097a0f64476c4df146512f65e991e108da23b455184bd149e0f4458a4bd3897a08722ebc421002105de0bb85d7239601fc71a874d1c65175e1d483a1064e1e048f085d7187a2f245e987091bd130f62eb8785154630f423688ec8c4b19142fe4177857e08843128176a23f0ebc1d082e2a23b22943094875a1ba084a433c86710e9445e3da886e9233234448c4c0984660872602c8370f0a1e0c3bf8c050c9230226e1ce1107c238d25f3d0f11bb12f8e02d844508551fbe8858dc30be217d41fb90f11bb247dc3c2877f0fde20dc5f1864917cd44562fe886123ee0f02885c7850f0617d42f8861d0c3e09141fc510987c243fa879d1050795370e879844d23ee370c87fc3cb180e219287cc3e1234d43ce3c28781086218e2878c7850efe198a3a7c28f09320d142c681eb121a235439c873b0cda19c4375874f072d43a632f8772a1b70c1c37f50d78b1e15ea86ac37f03c5432e01e830f02ad3ff6345857101fa1332307c6e50c1d38e606780c91c6f0a5407b4bef84b22fba718c4010bc2144a713c0150415388e22784189c3b139c1e74e0b846a354410f820906020de41714e0587b60f5a6ffc4eb18c537f609d81331bf314bc0ab4dcd857e087a6dec7b921dd36d616282129b470b241094d9f8522081a6cbc57101fa333a6c8c2bf219d363e1d283ab0579363616382aa8e4f0ef43934d8b877a46526c2c1e1019d35f61a78291076d35ee13691409aef1b943094d73858a43326b7c50f026935a629a81529acf0ab41044d65858a357e1098d5b8446355e6638208998313ac6604d5589ce0f326a9c49f07a9354611a821c9a9745743ac4d3f90ee106a69dc309048d34e65f688f89a6f0a8c0654d33848634be15c82089a4b005c8714c5189d6314268bc4df0965343e12283f50c4134362598b6387b6137c1eb455b8a06465c1eb849d07ae333c1f8855a813743bc665887716c5025e04d8005012d342e1bc82789a0f1cac392837d0f8d3406009804499e30c1c37e42e988ca0fb41ea42e585d20e6c1724cdb87c20f02668c2250425) (ReplayFast.packedGroup 6 0x218c3ec810aa357166c0da51a984160c2410351a7802a090410351a5802a090410451a387d20f028cec1fb03f240248c58e7d07b60f548cac3e3207d37a61ea83d9094646524b1c1fb12c63c9c0fc9009231639f412a8de906a6082c1028017044645dc76891658786034c8bd4de9a2ca07ec4b18f2703f2402412a9169208a462c73e844d0c7618fc1fe84a5233640fc1f2845120822f8c76883fb1bd1466e1ea83d9232b14ac2004d4181a6009a4b1c1fb03f240248b2844d074a45fc823825522d2087c111917712c6463c820844f207e35041ec518f80be10ac31d843d0cfd35060fd8255208a463c0fc9009231639f422683a51a8217bc295867f07aa190481f918d886244d26a0c4df03f6411412a81f92012462c22683a5231a22f443683cd207e0f548c88d410c814646254867ea31b09548c6518f90b622948c6c6110cd618ea4b1c1fb03f240248c5821f22ee088c12a9169208a39f4397874706b21d141a983c32092082c42d885f000e1eb445288ab1ee600a4309813f027a1b9434b8fb12096040409b850509f613544b1518b802a08cc8b95181889e41028bfc26f044145ee8a08026a2ef07ec0fc9009046a411411983e91cf945d609f8f72a2e7081c1a78208a2cb07ec0fc9009043e07ec0fc900904aa45a482284d31cfa088c1f4916503f607e4804825522d241142698e7d22da0f2c81f863b0e8a0d4c1e190490416216c00387ad114a3dcc0148613027e04f43728fb1209645c62868136a2db219487583c2a2cb07ec0fc900922d245941105169846a087a8b2c1fb04aa07e480484d31cfa0e948228dab07d245944e1867508020fec29583d8a2cb36ac33f84a91385457e1a3820aa2bb126c2405155806e055a8a6c6db0dc214b4380514b8b8e1dc28a0c7b510c51ef600080b3004e1eac3de513587c60f02874c5c721d144b61f2911f827e00a2865c539219544561f083c2a21f15b4667510b879e43c6674811aa1a314ac37648ff91fe12da71ecc7921b538d62c8844a92a3006c4a84e3386f6172413e848103ca127409883d69c5f17242e586689c5721b43d983cb004e113406880ca9c430a641a4832e9c2308d431148c383f6412422682590bf61b8c31d866b0caa230c45186949c1f07ec6dc4e0983ee07d400a8233007d37de6ec83c49bd3034c4974de5911e12ca6eec4310789376689084b49ba713a48984dc3864e061a6d9c63b0c7a0d4c6d7c59d0e9136ae24f865d052e19fa6bec3e10c220f2c43688bc9ae318fc31d8d67894a19fa695c5fb0f1534862e281de9a3704741e78ce98fca21ba661c529197317041db47b78eba1b6203dc07b004e1eb43db4ca58ada10b264bc3750b7e060c0f04c958c5a154420e46b9a1a643641e686b9042521d60fc82c310e9323602b80e70026233c645c09306aa4612640c05f085931f66788c798d92180262cc6cf19e1315e29686fe988703ec28286890995215e1888856987b040429081429867033406585c502620dec02e81e0982314ec1898156980b0a8c07b4203844a184c101821297ef14ac29c813697eb14ec0a94beb8a1a0f625f3c53b0e012f56339861d0d4e18ea5e9c673179a0e043304bcd8ce619925e3c5910b2e13325e2c09901260a6c07a4ba588922e66339863c806300c46be455b8062156a5c7c03118f12e060188cc296c300c461946ed80621bb2246c031091917e6018917a876f00c42fc432f80620eda196c32d07320cba597c6b918f92cae2188b21889a10aa47ec8fd16f92be60ae8af8963b012c3cb4b1590c2237256cc88d11b92a8e1118208954314fc3fe4a9f8b6e0dbc8c04a8f86de1d62529c7e1022d293e556811114a5293615f84df17c128ee5828b6902b6317251bc0fd0ae20622515caa9165e05845954a2981ce0102512c2230c25288600b8726936b07e4510491980ba2e3a482c50d05c123f663b815b163523c628184ce91d71e6405948cf8026241245fc23b04e921c62a684b490cf015420e4657a2ce214a242c4850cad20de1ed83c282ef05dc2f8480ba1f643dc86647a5886202623c2c05f019d1e0e0fc911b22211e06030856f08591dfe3838b608ea70054200470588a2219c8cf46eb858e2f1235ec6b30ead182603891648beb0054119804489a7005426945f18e9a1af22f5c217040d178e3d1880a89a708cc10343b3877a00d63448600806300d401843afa21e0aa2101c79d117d07161de8600823f088c6b340358f0a1e048dd4031823e1e0c3c0877f0bea17c410187a522160fdc0e28031075e47dc6e98de50dca32543828c96806307142f885f50f4a442c1fb82030d1e17ac2f18031006a38d441b84d30a1e2a3c6434035806a20dc6f443a9923219b201ac031075e071401a87a5076608342f885f522160fdc101868f0f0a1e0c3bf85eb0bc6134c2878c87192232346458a9f0b5e1b9437586450c0e04343a98b99122e085c4218c3106d20b3a018c1c5006a1e941d9910b04061a3c3c287830be217ac6748dc3106e134c0188e091c1e1b9465c860904662e92018c2030f4a442c0e283af0062370c41b844d07c22a3c71083a198da0f3a018c5f10bea0fdc8fb91350d1e17c42f585e31bd220dc269850f0062289464340318bc617c42878031149a32020e2c7a5221647dc0e2913510e107163d283a90742071419383af0be2)) (q (ReplayFast.packedGroup 6 0x884331913b10ee22f4369837d0162467c20e8613209620b41b585ab092610d437486e706622152461c22b04ae18f42188bd0903746446a9867e845707ec328822b22ee19ac1118235208a1d4e30888bd0cab21841e1422b8ca2029c10e8297045619741ea83d9095214ac32a875312491956339822b8ca2029c10e82971c1e07ec82386551cfa251c49280171da23dcc115867b04aa03dc10282ad06a60d4415d881b237e261449789371256248c1f884dd00ea165c499481b84aa19441ed919d11863842115c1fb0ca2029c10e8297128e24947b980171da2180c70786551cfa087c1bc81f922860bac4d0823906020c143118fb1040a0f6c09f89611282250c48f89530c6618d406d8955129608ac2c488a90f42206a492c651043a087c1bc81fb22e624941044947852e36ac8c883d48cab00547a080b7a32219fc2568042814f194405b80a70caa09ac6044655816e194400a82332316265410f40b78ca2029c7078947046a35441358267016e188430f89a10a6e0cbc1fc84a304aa08141a98640816f194405389471aa209640fd8e7d21fe195405b9047207e17ec33589892082113c57d83ca9313017c1dd8651046a07ec5f1842b085e3b4421886350a7e0f04102886310be0ab43ec910d1ee612d48819043116a3fa24a3c1fb1cfa43fc32a80b7208e029c81f894707f6270c227904100be2f8c215843d0cfe301414b80ca928f07ec73e90ff0caa02dc82380a7207e251c4c4864b8776192a4a3c1fb1cfa43fc32a80b7208e029c81f86511c1e09ac1338963128e0cbc12a820507f60d4c4e1918f2301251e32880a704d6258c13381fb208a39f487f8655016e411c81f89471313410422783fb1385251e02f8be308560fec21e89c9131203dc303892f139a006c189894692c71944416821712c5192e02f864b019e0e0c2e582608cab11340fd80b7208e39f4328903f0bf6277c335849f21fe0f2c4348acb0caa09646a88c0b0cfd43fe0fd919493bf07ec73e903f13be0f6c1f291771c57188482249df889a07ec8b6903e932b07ec416820704120944492c301228520b632881fb045e08c48a142618ee2451c3b940b783f639f481f8651014e09bc6a8904507ca08741118643013a0fec4ca80b710b60f041308611117a38ac02f8057208210cc768426183f2124c142866d105a09822f5c473085502de0fd903f0ca2029c1378d51208a0f9410e822321b222941e58611089a2f6a053c651016e383c4928017014e08cc2698c09043e082413689de814f249405b81fb207e029c3288017040e08bc0fd8e7d046a41141f290ff04463c9c2fd85eb0796219487588a10c2219ac8ba90410e0a10c431e5175802e016c34880948bd707ec793844d0bd543fe0fd8f2701ea12848e085eb88a22f8c82040a783f639f479386511c1e093c05385eb011601f407a9045095612841f289c308a210ac82040a783f639f40fd865104a6093c8e2914304da442c7d88221057e0dec16c80a7209611348ba90fea3971eac013517583f645d28e4c4e90965471600b86510462471410451bf87860424845c7d910c5249632880b703f63c9c81f8e0f1da203c473e80ef01a624948df908b043e308c1fd8255239219cc183861ea39307ec32880b72286471e136821ca38b19448e1c301043d46fe0fd903f1e4e3b4432880b71c1e03c40778925046a0fea845c92b0ca2383c103820512a2087c611826d06020cbc1a8892300ea24cc5d3893681df308c07740f1802a08cc2698c091846082413689a5006102de0fd8f27207e19448238457016e422c8df91c10f92134c07851c1895612844e151bf8ca2383c0fd83db07c2411411a8f4107fa1882845c6511c1e07ec2f5904507c2194400b80d103f63c9c8238457079621943d5825709a6081c73e89358446009a2f5c017046a3d0410383fd049e188425580f4816f07ec32880b71cfa134c12b8934816f24d40fd903f21160f8c12c81fb1e4e411c22b80010bf60f2c43288690f5644ec56580b70caa19ac12b80170ca217ac328821f12c606dc00b81fb044600a409e863b237e45d47d851bf8266002c07c8091237b16848c2508b83f63c9c81f904708ae422c82283e522db45b41e5510b85ae0882845cd510ca124d60fd8f27207e411c22b865100023b4449283db079621a489d908b1cfa034c49a80b3093a120c12c85df1aa20ffa845c6510466005401f820909a60c2c845821ca1ff13b4885508b9c1e1944119803106f2087a7a0c233002a354410484d313eb087c1bc89df860200c2492c65103f6249473e80150466010a492c65103f60064069892f07ca411411a8e11182224924d2c015134a2776182821e934b00fc28f85f4933310041eb498f934a263c22a84572109263e84b8451211525e625080f692a3080410e492d87c643fa493c93f12a2263a492c0d3123e24bc0108926814f24b44bc80a7124924b64cc892d015a24d24ccc0a3014e26624d2cf411e72113c79d49a1846a0c1c10f465183f607e4804464b934a192c4d0865113b9192e3258649133126964ef89f50c9a26928ddc37d0edd46de1ea83d921a316e486851b588660f024b8c5c521a9029e05380a512e146be0d98736a35b152c25a4bd1800217ec5e849a78b3e06d24b0c0f70bd212ac0da89a7128e04044b04985803600744c283c300de) (q (ReplayFast.packedGroup 6 0x180c3478e3b0e6e242c48688d1114e1d4433751fb8be617941cf86cd238233c28fbc73716f947ce00e849723df051c8f5c19501c9255600d828b12aa051a8f3c1fd15c547963548b0ca3c707c40f9816702c21c3456051e183ee07c450b828f16b5477e0f881f316ba057457b4af983e207cc57c4b1b83e207cc0fa8a5502ba298258cc083032a050a18bc1f703ce07cc0fa8af316362c645088a59162e0c5c18d877905fe0a3c24c8b9511ae19b25bdcb1902b62dea534c15b0b1a2df2377c1f103e607d4534815b14b1195e3bd82ff0a4e195c37751dd821e0bc465581cea3b707c40f987130e1223f25afc1f103e61c1c57ccaf916bd475e8cc886f0795475612983b6a3a714fc217473f8b221cfa320c3d507b20f6c26f8640a3a31e4c25a4999a31e26628e7c5b90a2147363fa816c99530f8465451c58616470e29a8156a38306343b751bf826217140f04d0181e6340407a51bd861a1aa4380429b853603da8cec051000546660fc8002a32b0b748bf518f87ae12741ec51818d0e1cb28bbc92b0a9e454a8bac42d093610ba8a1c6830e7a1caa898c49f0cfd448689987d521ee042c0b082a89bb3001c0029198999f37641e14cc38b961dba45ac3bb11692f1e24d868b178e1a2c6678cc3099935d61e08407079533fe28083d89313004c871406d80da258e4b18988938708d4310496383ee07cc0248257002e02424b0c00701251e363c6888680db44846ba841f089a270c024853f12c22ffc239806d12c644c40fb81f107620e7c0fa84df09d2139c67f8d13018e04e416e827492c70eec026896301aa36024b1d1211aea11344e1853f226213a46b1406d878e17cc2fb801507f2258c036496183ee07cc4b05121a2422ffc0248a0d1b8144860fb81f31aea107c0248960a1ff0ec41cf8278920b0eb40f8839f03ea04cc48281349c571d743304e23862a0aa24b0c017012501b603689608963124c2584d7597c635d26e1c4eb146536ee1d3839f064d2dae0f881f514ca044c5b54d9f819a347a6bac04903ee07c40648bff97fe3412673c4e709d235d25ffc04b1a3d2f460f881f501f20b740994afd8c5243ea57dc4e905862e2a51cc1f703e20322036c1f703e601b451c806715f928360fb81f108da03224efc3db0081270e4ef8d1f1386372c024856f1b02013468281f703e607c400b8093083e03224efc9c300a236042b78dca939b371c0298d1e9387270c02481f1073e07cc1d38dcb139303f451b8dc2854f07c40fa80fb054d270e6e380551b01265637986ac931334144c2c04f1b8d258e1f18ce08ff706840e591ed0ff5258600b8d0492ab04b411349538b6e0dbc0e6494b868a1cda4a1c795055501b60fb81f300d201b4506494187d20f84673493f8612470a49bc34f06a618fa499c3e9050b1b941e182850c2524be00b8257041524ae2a784b6924f01740e888cb01f224960c385950369248e1fa83d48d3b187c186869d0579247e01f804509561f223ddc4330f75230e1808208905b18ac711466f851e126433747bd87720eec32c849f08f5146617f8527028a474407145158a32177c28a47b18b6a16cc4bf838313dd1ebe051836b039d1ba61dc83bb093a11f2373c3030526085c12346518b960792325c54f0969094e298852907ad093e27e83d884571b8436d84f70e0104a62ee85e90901029e12a8251065d01ee1278253065d00060fd86e7002e3b44115800108661ba4820400183f6005c76881291e4e005473e80d31ee61944053807b043a096400083c110b61eb43cc8025016604fc2268fb107b2465c26f8a33208508ae0fd86e7002a39f403d822b0c951ba6373800502521944053807b043a087c1bc822b086218f4215825108d609e2373c65100f608746cf892482531944053807b043a08ac0fd8267025211342369041124a005c00a8ed11cfa10cc5e8864b87b60fa471546418966124e89083c28253194405383d900f60874133821f06f208ac4928005002e0054094919b01ee187c06489a10d9e04c4171412983f6005473e8651014e0f6403d821f02523dcc00283d50a5608ac25583ed0192249c82281311f6204fc4a0860712a61b3c86d428590c222f203dc1fb092641043289177046639f4118822f0446000414286410492095c12a8ed1228610cc03d826b17a20344110844d06f60332320c1fb0926410432880a722ee08d4119822b0c823b442198bd1089a0f548cd84a30c79190614281fb0926410432880a722ee08cc11a80570c8210c42238bd1089a466a320c01704160ab4053865122ee07ec1198e7d044608ac320809501320d4c06881930b42009c7b991850f62244c3ea8bff1f610a160fd8493208219448bb8285208e08cc117822b1e4e11545e8843108663b4400b8257041619041a9864b238203d2325c017012e46248de449383f619440539177046639f411a82230456124c31e8431087a11141e0919b1da2216c23687ad1a823c9a249c1fb050a411c3288231045e08ac053825704aa450c249846d04d6192a249c1fb1da219448bb82331cfa088c21ad1651e4d107602f846d08550a16115841d050a199220ec65104da258a142c651014e0ee4300917703f608cc73e8235208a08bc111822b1b7636dc00085fb089a11ac23c846520823c9c07a88c31da2034c49f87bd004e096414287af0f66) (ReplayFast.packedGroup 6 0xcdc37785f303ce07cc2fb879b172a45bc1cb882711a2243c8fc91f316ca065c3a8819d03762154534858b033228ec0a3863100322c5c2008603100906ee58c808302b607c45948b6503ee287419b85f7076217340dd866d162e186433f81bf11fa1ce43bf86590cb6203c5b641bf83ee07c458c808302b6287419b81f30c6628ac037824c837702740f88b190106056c4c085e503e617dc1cf864308b22db424183d116ee16bc0bd87710ee61a1c616872a833b079c041833722de065c5ca890f0f3623443d181f703e22c640ad8a1d0bca07cc1cf819d01c217340378071145628ec31b863511fa2c5c39c92050e061dfc3218770832f07dc0f88b190106056c50e833703e6125424c8a3b162e18d4515806f1049020e58c83ad03ee07c40f381f30bee0ec41cf81f5137e2d645468a35032e21f4609836716f61dec2938083228631d40bd836f0b6e06fc63988c90c0619fc32181bb18c236ac5ec87a90506028c3cd91dd105e2b94132820d05c106ee0f38b1903e22d640fb8a3503ea2a341b38b7b0ef6149c609819703e6020c4df914318ea05ec1b781bf18e616dc43e848f014a06741438bb50c6623f42c688a7121a1cea0cec79b10aa1e8c0ce80e0810707d4546836716f6149c3bd8c13032e07dc51a81f116b226fc58c81e703e60e9c2f6808318e606ec0df8c7706de1d240cdcc2d02f5020e0f88b59137e2c642f281f3073e020c1b7836b02f62f6432d8260810707d4546836716f6149c3bd8c1310fa065c0fb8a3503ce07cc2fb83b11192180c33f8083172a066c4878bb500de344404b863111fa2e4e2c6873a810707d4546836716f6149c3bd887d032e07dc51a81f116b22c640f381f3050e0a0c5da8bd9010618d432d88fd18ba05ec2c6873b092a16dc0d948c98ef623243788c7711ea18cc5ca828717690d9e609887d032e07dc51a81f5151a2c642f983ad03ce0d9c63e8cd70e02180c4028c73113a18545c98047003633d263ecb1906ce304c43e819703ee28d40fa8a8d03e22d644df81e703e6450c63a817b0eee31f4639828f037e2e542e9890f18ce1cec3528c7698fb07c40f98b19137e450c63a921702f5304e0fa8a8d05fe0bdc5bd8c1318fa1aa46334c7d83ea2a3417f8b7b05e22b944df85f318f93156345860090fb1a3c2f985ed09ba319a400c65d0901066e0fb8a35010623f40cd8c730c6a317403881c384ae34120cdc58d0ef2065c0fb8a3503ea2a340f88b59137e2c642f983ad03ce07cc0dd849916f61c041b386031756235446b88d102aa2e5490c82f117262b9442b91fb18aa05ec29285b7113d020e0cb81f7146a07d454686330c6e31cc62e80710b16020c40081a503360404609419b875a0e9c15e408383ee28d424c828f0bca17dc3d1887d11a2020c21d866d013a11542018643090231820cbcb19071a0e3c1a0819b067a065c1a28bb5182631dc3198c73038607dc51a849903ea2a342f980e523fe055429388d518ce2dec33886032379070e5da8c1303ee28d40fa81c31519488639d84950365201614784991009487e0f981f714222bcc58c8287051e2b443198b16a43b18c45af48e1893223845d5487b892a01c4428887b087544660f88b1916f233e40ae86a516ad33e658c8b7922861a3c0f881f312be31d40bd8cf90d4a2bba67cc1f103e62abc1b785ab03ee282c58d85f3075a07d457c8b5f0b0a1ccc481890b22b623443ab87590d66190c37f860317562bd430b861522322b125bcd1430d1e2c642f983ad03ee07c40f981f502c2059c504895b14a231d40bd87130b520d8c5bc8ac106721cd4481890b22b623443ab87590d66190c37f860317562af430b861522322a9a5bcc1f103e61a9455b4b1783e207cc58b815b16f128fe0f881f3163217941cf876f02f617cc1d686ff0dde07dc0fa86730c2e1854023921b19f2006c0108a3ea43707c40f98ac902b62ca290bc7a9242d486600d82fb01ca066c5ca52178be60eb437f81f7146a07d454686730c2e18545c99119808e006c67cccf919ee1d346794c758bca0e7c3d4876e96f72c645bd8c7498570a2c00d82fb0f36446411648fd963207c40f988fc96f707c40f98b7a95cb2c640f881f318562d140ae8ae4a42b016c21652138e5630b439652118e561ca434390e8a41f19cc300920b0e3218e2906c44d21d9482e3398662a40f11cc217520383ee07c49015205851e19b2901c00d019123be147849911dd32fe2938cbea4031d3436151fd80b6111421651f7848a081a8f7c6f30c3d23fe47f841a96ff139c1d0477f8efe1c343848b7e8eff1dfc5ac4b1983e207cc0c58d80951f1fc43e691ee851b16dc54741c3803607f45c941bf837e12641478855072e06640ce815523f2020c0dc8142837f0a3c0df41bb851e149c17f8345037606fe0e181c1037a0e5c0aa91f9163106ee1a2858d09320a3c29382ff10aa176c0df81bb0f9a020c0ca828c86cf26fc0f88b5903e60dbc1b3817b23f630aa8f9d1f902aa14948f951eb8be607c417d82f716522d0c3548856a38317cc1d681f1123a243c3ab86b30dfa1a3c35291f69c7717cc2f283ad073e1b2c8e086fc92ab07c44c081f306ba0d8c5a791fb02f51d4617d828b00360e5c4aa815523d519be0f881f302b626048fd817b03ee287424c83370be60eb40f384bf0dfe33c45348b7d0e52))))) (q (q (q (ReplayFast.packedGroup 6 0x20c0ce81bd013a2aec0fb8a1101462b6c0528b07044e05ec3bb81cf038206e4579836103ea29642f983ad03ce066c18b8b7b049a212c8ad87570d660c6c37e43178a4e0bfc3f5422787620e7c32f82788337073c0f9808303e22aec0fb8a11037a028c56d8b19038202740ce8af302c60d840fa8a5912d2383c0f3801b003a2b24580879706ce2dec3bd82ff1096089c8ad91670712066c13dc1f307620e7c3ab87590d6e190c574821704f5073e0f9808303e22aec58c819d15e6058c4b48e0f074e17b40e741bd833a07cc0418af3163207c455d816312d2383c1d385ed037a073e381874918ea05ec38890e4837b07cc0418af303ea29640fb8a11037a006c56481cf066a0ccc8f38ad0839f07d40f9808314b206740fb8a11037a006c564801d16020d9c5bd82ff0ef62bcc58c81f11576383c0b1879706c225a40f383971096089c406915b22ce0e2461681f301062bcc0f88abb06c207d452c8b19075a079c1cf817b230216dc0e791dd021a0c5a1c4c1f503e6020c52c8ac916020d9c5bd82ff0a4e22f457981f115760d844b48b191c1e0e9c2f687490d1e31d4378817b0b6e1d64312861086cf07cc04185f310ae0c6e3528b0c837b06740cb81f301062bcc0f88abb06c207dc50885f3075a079c0718155037a0c6c5bd86fd049a12fc8a18ae319b20ccc1cb431b83e607dc0418a11032e07c455d81f514b20eb41cf8519021a043c18bc2e315d106f60f981f7010628440cb80e30f86456c0aa8af303e22aec1b081f514b22c64359831716f614640878111037a2ba458987570dae05ea18bc19d03e6020c57981f115760d844b481e7049a0c5c1cb833315c606fc0cc431783e6020c4b48b1903e21ddc0cd8cd8849b07d40f9808314b225a417882f715d22b8c8fd8198833b065c0f9808315e62c640f88abb02c60d840fb8a1111fa06742e68589049a0c5c0bd831b0712038c3e1836722b61af21c4c1f503e629640fb8a111c1e00746654367833a09340f9808315e623f419c877903e22aec1b081f514b217cc1d681e70f8a05543d083970e6a0bfc34786fd16f50c6e18b872903e207cc58c819d049a020c5868abb03ee28442f985e50bee17b404e81b9014a35e4583831b09060a9c26a431b810607cc0f88abb03ee28440528b0701462b6c58c831702f60674126819715e6190c32e828d07522c5a18bc1f303e2020c55d81f7142225a42f2839f062e2c1c18d80a315b6197c87487710d0e484a18dc08303e60c5c58388fd033a2c340f88b190b1228ec2e68af306721de40cb8abb06c207d452c81f7142225a40f391dd15d247ec5bd82ff0f360e5c3d1880d01c6073c00c801d02222c0458983d1174d0c5e0f9808311fa067458681f11632162451d85cd15e60ce43bc819715760d840fa8a5903ee28444b481e7014a477457491fb16f60bfc3cd87a31106038c0708019003a01945808ba3174e100c1e3845c849b23f40f881f301062bcc4b48b190bca0e7c38187090e6205ec3b787a91bb506760f9808315e623f419c8779032e07c455d836103ea29640fb8a1112d22c640f3819d0e1205ec0728b07014a16d48ee8cbf15d247ec5bd40e58e0617941cf81f103e62c6447e808315e61c240bd876f0ee2190c4b480e5062e06fe3628600833b07cc0418af306721de40f88abb06c207d452c8969163217cc1d681e70e72240c487915b172a0bc417f82f715d22dec57191fb02f616dc3ab86b323ca1bf20cbc1f301062bcc0f88abb06c207d452c81f7142225a458c85f303ce17642ea84950932123c51d8b17160e18d431888fd15a6039439c890f172a0bec17882ff15922ba45bd86171c79039658c85e503e207cc1cf87030e1205ec32c877081072c6470781f703e2020c377815b143a06740df819707120c6c1af895516f6149c07288fd14d20a24484890b121e04b43d1824d028e2a3c0a28195091e1e3c06f424d9632020c0ad81f103ee2874377819d037e065c1c4831b01ca29a447e8289121a47cc5b2890b11a20d7c59b835d169e006400d8b290dce180c30c8bab162d039658c80830dde056c0ce81bf032e25545bd852703e207cc1b1817b06be2cdc1ae8b4f03ee287419b85e503ce17dc1268b1709320394515863716d201c42c5836711aa055443f88a701c210ec229809d08062db432f848086cf07dc0f88a1d09320ec41cf8671240a181c3218b2904c3085c13a40e5893201bc125882922c6055446680e50ce2006400d86030dce2ca2126c1f103ee28740f986310c662da404b80711a0906fe0fb81f11632020c0ad8a1d03e61df43bc8b1716fa18c43198b69012e01c4669419d83ee07c458c808302b628742f281f3073e0a1c141828f14562cdc58b8633033a196c0ddc7710ee61a1c395419d83ee07c458c808302b628741478b1703e60a1c515863311fa1ca43bf8de6832f07c458c808302b6260419b86ef03ce07cc1d385ed032e173c2e985210a4e14945bb8b7116f62d9471d91eb02f62e548e0870323b61a943a4419783e22c64041815b13021bbc0f9819705e20bfc17b8b4f16f62d0c8fd817b033223f4534872923b60a24486890322b606742d78b770d9e28fc3378b16833b07dc0f88b190106056c50e81e7114e12643ab8b170d6628fa0ccc5f3074e17b425f86a723021d220cbc1f703e22c64041815b143a) (ReplayFast.packedGroup 6 0x7cc0b38a5105fe07dc504877b03ce06645158155037b16142c18ac10c6e2aca0aacb1903e607c4041801b02ce079c06c877b02c207dc50481f514a20bfc0cc8a2b01ba05ec293895b0bca0e7c0aa8ac10c662af4477819d8c8630b43b84199866a0a1c5ca415581b22c64041801b02c207c40fa81f302ce294417f852703ee28243bd81e706721ce45ca890d051e0a1c4538abd1456125431a8ab281bb036458c8083003605840f881f503e6059c52882ff0a4e07dc504877b03ce1c4c2d4836301ba2b042c283390e72243448788a7172a125424c828715662af431a8a2a81bb006c1b180830b521c4c06c8b1902c207c40fa81f302ce294417f81f714121dec2f981e70bee03742c18ab30c6218dc55e8a2b051e0cd44028b950c06181448e8ab10eb21d5c32486b507ee2ad41e88ab881bb2c64041801b02c2059c07183630b521c4c06c81f103ea07cc528852702d21dec70781e701ba2ac43e5915b112e1d643ab86b30d6a2ae40aa84af0aa605ce31590e482ab07c40f98e0f0be6179428783d1156a193c87240e383e607dc0f88a09092a126455986311579037600d8363010616a438980d9163205840f881f503e6059c52882ff0a4e07dc504877b075a079c1cf801d092e1f2c2ed915b0fe21d5c0a286b30d6e04341718aac803703643bd8083163207dc0f881e703e62c6c29382ff02aa1a3c8a180dd02ba161c50b897318ea05ec2d4801b003a125c0e080e3114e0e3c143890d0e7628ac3198af88037020c0f881f3163205548a180dd02ba25cc63a817b0b5207dc50b858701b22c6c293877b03ce006c43d85510a9a46cc716401b81062c6406e815d03e207cc0aa914312e631d40bd85a903ee285c2c380d916360bfc293877b16aa006c071863514560d040378d9502022cf430086a316ad038e0f881f7142e079c5ad91e1093206f200dc1f116a607dc50b85270ef617cc2fb801900362c940ce840081bb2c640418b1b1c1e07dc0f881f314162abc0b280e3003a03742c18cca81bb020c58c81f103e62abc70781f714162c6c07181650f2e007400d81552286257c63a817b06de16ac34780d905fe149c3bd81e701ba05cc47988f5114e2e5424a849915da2bd431a863115a505ce45e82ff0a4e1dec70781e70de2184431288ee81bb07cc0fb8a0b1632020c58d80e3003a2bac00d8ac503e22abc0aa914312be31d40bd836f0b560364293877b03ce0a3c143828301ba2bd45668ad50f96229c30c86332412243457c88a90331038e0f881f3163205548a1895f18ea05ec0418aaf0b5607dc505868f01b22c6c17f85270ef6079c0b9824d15ea038c1c78287159a18d43198aed24422be2071c1f303ce2c6c0fb8a0b03e22abc2d5824d15ea0dbc0718495044e4874576424d851e12640714173963205548a180830a8a379a0aacb19010605540ae81728333020c58c816501b22c6c17f8e0f075a0ec400c82470dce1e5c1068ae51072043c15482ca81c706642ed87cd01c5089e0fb81f31416079c2ea849515da18d43188ad315f22e544878738839f181c5d5419d83e207dc50b81e70c0618640ce41c1803a125c0deca8f0bb506764708b5a832f1b4430040d981062c6406c815d03e205845ae897303ea29840f98197228631d488c817b16be2d5c3548b3d020235620cbcb19010603640b0815d02ab07c42f985ed09ba2d5a06cc0831632065c67c80d902aa05ca0cdc50d07ad05ce0f985f30bda13745774155875a17cc0418cf90e02180c58c81f703e207cc0fa81671412294455382fb0516006c0cd8abd0c2a19cc0238ab119e605cc0f981f703e2282424b81f514a214942f285f702aa212407183eb013a0f1c22b84831569066e0f881f503e62c64041816714a207dc504801b05160bec5d588d7104608b206ccb190106065c1d685f319f21c0430181f103e6036442b819d02ce256c0cd419d9c1e07dc0f881e703e62c6c5058aaf15ea2bac0b285ab0efa12645d5852511aa229c2c1912483370eb42f9808319f21c043018b191c1e07dc0f881e703e607d40b481671412294455e8ab10efa12645d5852511a2000c431819b113e160c1e2419b81062c640f881f30b5216940bd8e3b1571065e0f881f323be059c55f40d9810617cc1d681f301b22bdc67c889c81b3020c58c85f3075a07c40f98167157e2de444e4083963217cc1d681f703e6020c4b48af31422065c145828f15922c5c06c8b7b113a185c072c7a90dfd03660418197163207cc57981f714220a3c58b80d905162b241418adb072607c455d81f514b20e7c29380e5028a0434087889b15d103960418197243e23f40f981f714220a1c5688b1915e60a3c58b8635160a162424a838f072a07c455d81e70fd204b43d088530e7216d40728b06833306e40e080dba3e2051206cc1f303ee28441458ac905062b6c1438ad103ea29641d685f70762006400e80db01b22c0430c82470cfe095c1378cfa832f07c40f98083157607d452c81f714222bcc58c819d037a02740dc80a3014a2b6c583822703360e3419a833315a22b8c0cc8b7b0a4e065c0a2801b03fa2b220cbc1f3010606740de809d03e22aec0fb8a1101462b6c0528b07044e2bcc0cd833315c606645bd8b19066a2b443198b1702f6073c0e0819706c21f9c3f6915b11a209ec33886072435066e0f881f31632)) (q (ReplayFast.packedGroup 6 0x7825bbc3db00892dc607e8fe096db3b1c07e8ee696d303f47bc4b658eba1cb25afcfb101f23fa25adc04d00051e4e0fd879296ab1f3c419451f807e147c0224ad3809a2b4a5a9ca7515da219429f90eb0d2210b25a7c53f08592d0e0268796912f240c44b855496831e640584b3d90720aa259dc2bf22fd2cde2b9842e965301448724ad588622b52590c43116420f2a592c6e30c252c6e110830304392c666568834962f039c0484b1384662f92583c4b50bb6223a582c0f91ecd2c061118db495f314fc5c54af785a6088257ac10d229d2bce437888f101513ee27d848e95db13a48978a7495d704f40844ae99ec603e47b54ae5a1e644d2571c8871716455c0b1c16302392b6e16391e895b30b7410f4ad5889a4422480c83b12012b4e001912115a3223c25a4ab981ce001c005921515723232566c3e307952b262a6805523a10a2e1458042958b17742f4847a9583422c1e2414f829e00fa55ec3e31d392aee1f1916c957316540494ab18a9e2ab631488b2955704fc1f4831b228200a23c6c4e90f1a4722553c2591b212a7e226916c8f131e2418d47b78bfa1edc4594a8f86fe07823c9c7932391217669f885c951b0f8453cc3c3220a29d627483cc829f053c0a98539008529a629484d494c317742f3851094bf024404a859f2309296619791790be6144251fc449076d28ee2dd90d6946b015478e4a2b90c22234514cd0d0785287628183d6942f10bc21585b90b2215e2508c091186a0262506c00707ea0112505c7c51e5526960f981f7012121ee1f0887a91c30d441a788e1074a0d441a780f5012125ce29484dc92b747241f1849292ab444c259494b97360262485c44701da025247ec86f079923ce16c88f184da08823f7c39d075608dc3f748ef87021b6a470c099094e0242221c371065d10fe21f8442849f11a4127423b8476087a338c6e50ce1236e2f481292335235e795862b1e6123562179175197123468668113021123363ae87229193218c1e148c3981e2cec0888a7491531e54154489d913a2d040878a78913b04540898a5e91370dfc0f2488b88ca19d4332487f89e60fc41eb487d92a61e9c47a487b87c6395242bc3c30c161a5242acc8b0129214e1f183c28fcf0f6c3f383d6909b139c63d48498bfa22dc43088b3078a1034001482f87e213e41eb482b8b1e165c216482980aa000a413c46b07b112c61ed84b0904b11ac407c42f236e10aa405c3cf089a3264217480587c245b23f6c3e106811fa62b68ca5178e10ba3f3c4df18f5136e1fa83d689b3136c2f384d88f9b466445b47c58c5a3cda3dec40b081e47423ddc54b0c5a22ca3dbc53f10c2377421647b1863a153c5c5444388860eda3d1c57900351e6e56c86948eff0c742a783ae8ea34344217473588561bbe21784310dd714fc6fb46d7911e192a35ec53f0d7310c421646b788621a961ed8cca8d4707b465f469f83f6202a338c1fb0dd505de31481768cdf1ddc46d431783da0c5a336c1ef1009195e0f78c2a8ca307ec445464f809e1eea324c053180118960f48a9e8c0f01645c0408385de020a302c1ed0cad176e0fd919c8bb308cc4d240ef81de03c670480f08bab0c0c46145d3809634aa2e7c2f71879169e0098a288aff1de442641bd8d4e06f20aac31102a915f62c6894a8aa716b43d8454581f623c228cc055192912fe3439138891f1a1c3db42898b1a0a2222ec311113911661bd91be88a714cc8de443b80be28321f5c5c70f790f461c18cc287530e0c32843959c123d021c9c53710ad0e3e1898be6871b14b462c438b895a30121c4c31317e902362cd808c870f1ae43094367886210aa1a0cd5509ce31b219ac53f09be133a18dc3e907850b2e008804101f20a2e187815284f719cc30f426185760812126c45704be2b72125c57f0bba15f2113c4ed0799073e16e8220837b0d4c18681bb8e92179c380419d8b261d220ccc29104e50556299889c81c7005c12b820681bb3d247ab844f1e9d03661498379042e09ca041c36d0a42044c35d820f028a0b3c90487e6803717940f881f3073e2c64041801b02c2059c06e817b02aa03642e685d10b4e2ad40718ac106721ce448588d1037607cc0fb81f11412190c32c92051579038e0f881f3163203740bd80830036059c0b0895b185a0e9c2f680e282ab07c40f9816102ce256c1d385ed0e06478c071cc750e9103660f881f3163203740bd80d90106006c0b081f502ce294429381f714121dec2f281e7073e05541c3835f1556089c0718ac10e7224344538499091e2af455a865b24221dc2071c0d90ef62c64041801b02c2059c0f881f503e629442938155070e03740bd835d155a0d7c5558227037a20ac1c581f71412079c1d8839f01c6227c468819d1566092c5158633157a23bc0e78198849701cc125419d81c607c40f98631033a2af2113c1f103e6256c1d385ed0b0a2b0455b8c2d0d3e1d220cec1f303ee07c450483b1073e073c3368199954e190c130415583e207cc58c80dd02f60364041801b02c207d40b38a510a4e07dc504895b0ef617941cf815511ae06645158335050e06f42ea85850b062b045598631157a067433641bd921e07c40f381f30bb61ce40718ac0833307cc0fb81f11412079c0cc85db092a12645598635157906660f881f30379055606c8b190106006c0b081f103ea) (q (ReplayFast.packedGroup 6 0x40348f3800718120efc74051e7a3ca18b480c862d000e30241df8e8c974b095c5d251e3855a0ac44978edc877f001c09f869d23ce0efc91e82ad02121f443eb87cf0f5a20e444290cd09660afc26f821f07ae088c8f1523d841208d482f43bf800e013c75382ad02121f543e7885f110a12d4259840d09be38141df4ea7925e082411a8ed8813f001c339809e99eb3a9c67a89f496ab2d5486651e783f6001c09f923d2266088c3ea91e7041148f60fd91330f0e44343d584b316c6447a91dd0710c5241aa91cd05d0c5a41c265fc493021a2e9c65f511ba236403a65fccbf16d148360fd8ac8a3e7419c31490609ec7001c60490309e0f07ec7b14c958fea43dc64a4cbf83f612f465f86290c5a3ddc35b8f7c997f003c8f986008ac3117c23483b7088215842164ae98bb63cda454c89109e11e8e26f920d07b1124e0078cbf01f2124c30086870d0213647f79071063a1e8c65c8bd917563cb402888a88f47092c18e832d20ba15446334493997e066c1ed800f0c021a1c340849319722ba43d18f0721020ac43f383c30fb220ec42f810b055244340b084b49e0f3c1c8ffc5db11912ba607c81fb199e2ba47fa82b10fce0f0c41d885f0552443445584b50e1a1a5a667c0f91ff1124e26c80f90496333c249854f063a0cb463344938926419a667c0f91ff23fb42a58cce997f3edc5d39235197e3f048ff81fb0f6d47fe320862923fd2ba63db86b70c522ba265fc1fb1f8232fc3168bb4a46f166c26a5235801e451a3d1c54f199d124e249887086530e7c2f683a706521e8a86fc0f921bd48ce00389f51f7148c62a69034a45f0ac43bf522d8c523f02915c861063548a67858bb5244f014c00152258a661352911c0fd1f49488616182c7206d487e02881b9242a44ca90ed07d0d0641e290dd0670d06418a645c0510372322c89947b780161eda3f8c7f112392c1e8308aa195420f14218842d083a14fc5838f309543218c42f85db221a3cc455084b4a433221c44790d31076084c08f8d72a42f330465d80a9000548563f0811ca40b43ec47192009d673eec743869da40a422c18d409f93ea08d41d3869d0411019e74287e50fb21ed4003800b027e000c0848105055a064c1048223223e008c1ed806707ae137c51981190862027c5e28eb2a40b001c90250ff93ea43fc6a8475180161d42909cfa701f23f82604ce09181148460298f1ea413014c0278eaca40b04fc555811f021147fe23591fb9fe603e47dd47a78f4e24728f9c6871f0547c6235882507b218041cf83b10bca17cc21d82730a261b4433451eb895e2e9a8f3c2ad0211479600382c30fce1e7441d8d5ea3c70f6c88f51e187d2089418d9141223d477e37986d891a30ac446851d18bb61f9a6c8c24507ea474450646b7801611ac6c883d50d6e10aa8eec00723b7403c6e589f4a3a30e243114c09a316302411984d3043e08241488379127e0cba262c4c50c0127d66a88235041227d41034aa39546084a8e0c93f0061303e36e86d9181e0f628a9c1fb2237446c8a951bf8e4646f61bb877298bb002c412846b18b9458e0038209040e087c10e8c6d127e0de48b151b7858a41ba8c0cfef01f23eda8bcc0531e5945be23c826f0cc92cee59d82aaa2cf0aec10551639be200c28a9c2c30d3e047c10951358d5e1aac1868c56965307e459450e580aa439286fd0df039e44d45f585c921a931b61048c6d043d453e0008e2d21c91e462a8831d0f21439e16190e6971f31245c751399066228c5c4513597d6437c06281cea25f00048ce43178ef60c5a890cfbb08f23c2a454c1fb056222a288cd06901f63ee2884d00f01f63e9a882cfbb01f641aa879cfb501f6417286fc2dd0a1a437c0cd50e9862a0aaa86fc21f219604e2868c8a50c213fee0fc9124989f0b0c6274857906a20e441990d310c2228c42b82129ed73d048364f638586250a7abc3e919953d06158869e9d8f1d0c1974a3f888e28fa560c433158138f631588b69c7704fc0844e2d80aa4102707c3e9223d3646005882508d601b42174d7988ee119c1db4d598a0e34fe23b83d887cf0f9c1e14d2b9e5a318482e4d118ae647f2686cf1f08f2404a67dc43307890b2e165804290bb21741e24cf98002000a679c47507b1336631585fc99af15cc21644858c521212669c001197d1af644786bd2249330e40b8212997f28ac2fe4cb980163182656c0030fcd32660288cca98672e3423c826f22fe2f94619803b07a932560b881150555322e3fb817098fb0fa460a48d194660f1443187d910762342591c4eb058e2c8c59c4c778cc631d61bc827298e706e48a984b498db0afc156869e98c310ec3a84c5d8bee38248cd47e7911e218c51444bd83f61f9c25e4c5989d631ea61ec00b186b21844468c2d878a1af635e84b488b3002c5c6826f22fe11e422c80ce98570b0c8884c13863a416a607c37d2295301620f91b698030b1c9004751883a11b41ea875107b12e8e00090e495bf2b7c5d14bf5860e1c025f3cffb01fa427a5eccf5d01f63de25dacfb501f23fb2582cb051eb92eae7de80fb20d92e9e0ac80fe974713a447c4af582b22bd225ec1fb0979191e3238264973707ac0f68102971704540b84b8187c229d20afc15f05512da65b48f6696fb437c53a482d90f220b2560cac122052c7e58f822696f704f45bb4b798b92) (ReplayFast.packedGroup 6 0x32e682d862d209d32ae82d862920a931b62a790aa88b312bc22c4bab8e7a18e25d3c4eb22352bf64478863116e12d420583c48c83013c762445988b2019c5d590410c8204345d38cb91e4e411c0008fe90fce000c0258ed123fa14fc2b984b5209a443457e494ba3fa111412b894b125d30ce2e1876c9757019c320879519a51906033800b0c8241046dc88248c83019c00086410fce11e49138f2690cf153444788791a72219a5b4c479171a09bc61983d50a56222c200445980ce11643f38b690002410465c8b8fa33a3c9a5b4c06716bd1f1e1ce87c6920318ac7dd47958c56411a38bc62d1f811166033800115922d7a157c6730c4104be480871680cf1164033812f055e08349108cab1ab63b5c027804b20ba32e479647518e7a45ba20bc6ad234a105a157c45900ce04bc83782c523020abc3ca8751220a003c91d8bd9031a43cc5d58cb918763cb45c788348f2b04bc8c0800b1b96209482e805508b2019c83782c5055e07ec0078751247206345d5879518751d4616291071e82440222cc12f201e11640868067197e1d423c8d13918751d460038c09055e1164097923e88b31164097900e88b304bc8ee845916d204bc8348007181204bc005875117b23a0c8f38d2a8ea3001c604812f00ce07ec45b8c6d044641bc8828dcb1d0624cc2ed906d1e5a43fc3a890710f22417222ccb69025e056422c8007181241a40978f2d1d06479e1f491fe96d304bc8c042af825e0abc0868ba716d1440618e906d21fe41c26adc92f01c633061568223220132ae0fd80071ab644ca5ecc62b20d50abe0978bd882830b0c0fd84eb0966221c447915721a6237c41d80031982046c65d82130d8635cc6c681e906c2050405482810eee254c1578caaa3cb3efc07c8ff6a3c70c0c17051bf87061dca249c62d092545be35786ad105648920b3c4eb058e07ec89986510fc243dc08e81671b19454616384eb0f6123ee31488faa2431d14358511b8c524812889c67322dd43fe007818c9d6707ec00580510bb61af25a7cb4f0969382e8a8816e98bb1cf48df91428ddf11b4377841c971f434c8884aa187e60f4a25ec73d0d5d0efe2f285f30a262662097c12f00ce07ec0078007001612f465c8601077e04345508c5d23ca1f9c07f87e51076382c3148eb3058e13ac8668a3309660ab4218910d04160824216913302360a642b9806d027e1a3480c8b8f1d193ace0039017181243fc745869d20e9382e0038dd7202627d46048eb320e531761df80671c16019c09784bd077e04345508c5c9a1b3cdc0c68f3298bb3df43149112960f1c6c31f4aa180ce003c00591f1197e31721dfc12f097a32e42018067001e002c55083bf0c821f9c235879d1076343458385db0c523cd479b82c5031a30ec7994d0da3f618a468680f91fee3c7486ec2c522213d8e86e9110954304bc25e800f000e002c1df86410fce11ac3ec8aa11f4e476c07c818d1fc24054158910302163b240c9844504ae0262550c12f097a32e41df87e70c8211ac033800f000e302487f8f63154218a489085db1e5e3cdc725818d06363ccc88d885ea243474479a4aa180162a827b1c00f23f618a47b180f91fee3fc473a8ff90636063442f8ff5223722ac63f4f6383f63f0407f8f0b0ae647f40018e9b80963b021dfc12f19722c148e88efc825f446c09784bd00ce47940078f7723ce1f9c0c6883b1d360b1c61d90311ec60efc74c4e9b800e40cc60483bf1d35446e25e812f00ce479488d4e0b800e382c7c0511b801e18b488991e70fce063441d911b058e13ac8668a330866478a88dc007202e30241df8e8aa22704340078f6f1f023e0c65f818d1ef62c8c7bf44178a661bfa097c4bd00ce04bc20b87e7222620ec0078601176a419416290fd18760c7490d511383f618ac88987e70c8207ec414912101f247ec23c8f1ca227014c3de91249a1b003c7df8fc1058a063461d8fbc882f3ddc0978067000e2c147c082c5243221c2097c4bd00ce444c3f3812f201a003c300800718122ed40ac90651b8e3a042ed89f51e56417c22c831b23e6217c38188ab18fe486a097c4bd0c561f9c32081fb025e489c686412f897a18ac320844d0fce07ec0038c092236056402a854d01fe12d4444888510ee43ac20b83c3086210cc1ed83d7025e087c11082351b5618f412b8e3f06363b6288dd1fb08f248a407c92271e39444e7bb81fb15922c126add0f71ab621d2705c4eb1c1612ca7b5c2591799382e16192189b2304fc08d4a0d863a192c88990fc8247364426d824502462832249c5fd111a124a65fc0071c151e8e2bb801a8d6f08d4103449391f2153402a87a2813f358c9194067801e027c033911b228e07ec35b923a813f003c249809f197e1ea40338f6a813f32fc88d8067013e001c6048493197243fc91f409f801e317404f860080cf003c88d91470926019c25e864108d647948edd0190c52404a033ccbf001e446c8a38493097a190465c846b08be1f9c0fd8007181243fc033810d0d3a3acc8b1c6291d193dae80782c31ed5446e91e800f223618043439238a23748f482e923d092607ec003911b247a124c65f81fb000e083492091db000e30248348e8320d60fa48b15241800e30240078601013e48fe741869d20d1458e66c91630f66088c88f523d997e124c00784bd0c021a1c8f3d1e523ce)))) (q (q (ReplayFast.packedGroup 6 0x1164055809f16bd1d4639e863e8d2b139c6678734813f1a5400787511166451c1068459015647943f6809e9167116405592130ea21a5422c80ab001e001c3db914723c9211e339861c8ea311640558e0c8d7b21b4590469d800e002c4a5445988b2000434e8ac920811a7622c869d02b2002c00091e70e6a46745ad844d1e4e3b448b6844515720f8c73e469d8d3a1166003800f0d2a12bc0ac80ff0ea2211c8a386bd03f6116456490650fda417a22cc0070ea21af422c904f0a9a22ca3a8c695001e451c3a886bd03f6001c44487b715924032444cac920c91d4622c900b0d7a07ec34a800f209e153457e84b5107622148a390eb20b20f146b984331a551af635e800b0d2a1cd42268007001e12bc0ac80ff108e451c3a88b7f100a41d2423c9f5046a08e41d38209031a0af235ec695001e451c35e800b0e6a11345bf87508d7b002c39a844d0ea207ec80b86bd1d6601348b68f351dbe0f8c12b8445119e3a2a3a8c00f0d2a1d448a3884708b2001c82c8dc113ea414c61e88dd15ea31fc82b47518d2a211c22c800b187a20e444484af20160b146b98c3b055a415c341875091131a5422c8888998b04f409c4af5a1fe1a52423cd39108e2bd42738f7b07c231ba57acaf51989333e22683a0998b001c7b78d4513e92bd669c8847000e1ede27387b6946710bc38f866090fb0e7419248478d2a003c8a38f808bf7223c4318c2c8157211c2fd8cc509d228cc3de80ab10fa003c34a91c9110e43645c09095228e426c2578459021a145457a868f09b232fc80e82e50592310257ac00f031a4262423cad3198902ae66284e915ea043466788472066409c5468a790f1a47243c991f107be221c4478cf522ae237c41d8e1b058e2f840555027998a333c43e9026a06713a48198413082a374a819c1fb21c2104432850278f1a1e4c2098f7690fb47c466240ab858e1b0c36090cd023a0be4055887d0de1333e0fd8cce9c3740cc65f90be999f33142748c7a998b116481f869508b2003c4238d3920b213ac1638be115c7063482b48bb8e4a237c6624889a46a41620b4c4e9058e059c444816902ca2c646c6488989d22b8c25b4847a46a1a523dbc7b70966221c44790d310762a8c6b9431f908e0c7a34ac8890d2a333c34a88bb1f812b4e2748ad291771a5445d8459212213a40008a3318f647c43de909c9177000445d87932392443453c83e119ea1e3434a800721f647c420990352182386c4fa4bb587b61b8c31148bb8d2a22ea4aac1eb12a92a8e15682a5154525560f68104813f001c04f80f91b023fc44fa8fe08f6f139c4aa90fc8d2b1edc34a888900021eec5da47b7a04e222434a800b0e6a113400091e901f21edc31491fb22da0f6c1f083e31fe242cc73a51e991121a540058735089a00043db862923f645b41ed83e107c63ee473690b38ce60914310409f813e3e9a813c6951112383622c8feb01f23eca67ad1c9111e20ec44390d3000e31661618d5e971f0824105823100f52c1616c826b044122ce25a888521d630246e08e7f13ea0c6c8294857809e3b4a386c1e903da045a34ac69500021a748e4888d0bfa47c431690408d3b116481f469580022c1434a84e92392443444388df111e20ec42b8a8d021a1a743869017197e41d242bc2c71b1a1b0c38890fa8e1b256c5468001001e001c38688570f52302467a4857801e1ea480a470da3922214447883b11460ac434b82a90e1a1c2c459469d8d2a472444390d3221a2a3400082c323e243ec3c690cf0c5a113412c91f3179a417a34ac00108b21a5482c82c709d647a462c4695960a1a5442b8459000e402c34e88d1981239fa42bc00f0f521acc22c800710ae139415f900b043e08d48294857a166409c70689f48d2b116400786950f520b0c82b88338562215c61d469585861acc22c800f09ca18163d4905689cb0ac45f088d11876139441c88330fae2184451810b02120f0c34a858b09221812582c889160a34e42748ad30c5a2e3a8ffc7e50f3a485a8f4c70f110e223c46f883b0d861c441554b8fa3e23dda569c00118f51c3e27584b70e2a1c3c8f482aa8d7b002c8cc86bc911322247c1904d171e0004003800b1592419c39a844d22da0f841f190771d1a091410480e3055a2b4c77051f189d2002c5198b2b0f19479e431888f001630b2879c0550a9a1942753c7e102c52e3e44488bb88b2416a444d1e70c5218b4444854f0002002c8209047096a1cd44478473171d222645d831d21e6153c00391f1096a1dfc4448885055a1fd4875816f07860f8475351f1a3ce18a445d8f7d063a001c325877f110a223c15690eb10760aac15f820b041208cc118823504423dec136831b19c2029a8f3c54f155b000445948bb91760c742a78f6f096a1dfc44482ad0fea05bc4978ec8917743cc2a7831d11762ab4000800f096a1dfc44782ad16b61ea48eec92f1dbd46063d48f80955b00040038aad2302192c3bf888f055a0ac4105825716b63ada8c0c54f001612d4564888f20c64674799916f88e61cd2556c54f00022ab4459877f0c5244161588f7c955b153c5569078a2031a0437986aaa1e7153c25a910d0002116488084590a9e12d4886800121e61164005873508e640fc7598f28a20332e487d4d2b855a34aa879ccab21f523268cc88c8a15709140714d3988b23dd2695c92f1da5) (ReplayFast.packedGroup 6 0x63a0fcc1f900963d8a0fdc25f208d058e0258f26828306e40574003800607e435c8003028234e40b1814110ea088c57482ad03f608220b1c003028234e4001814110ea088c0fc8797102e2ba415682c316be058c10cc05f0ddd05060248003013e0eec0a080111a5647847ba41418092027c1dd81410021058e66890cf1c96097c743414180060b0c0b483bb002a005c0b188330281058e72f816307d2334420e8817086208620a0c14123c23a2c3d48e8882c7058c75b40a988da2b7a001c0030f2613a4161816900922bcc3f2879d1076046c08e8213219e433415582f706c20a04054878d18de16d41f181cd045a2074404400382d21c3c00184e502d21c3c00183bb0c09000e0fc846b1642221444790eb00060f140248366911346047bf470f82d20eec387860509cb222416184e51ee91816302888982823dd2387c45905861c3c5d38c4f2222097c40b888910c222340248c2c989f05a462781411df9313e16184e51df92e9e38781f91e622e9c27591ff1bc92e9e16184e51ef91c3e16181f907761c3c5d3911104be205c40a90d31112223487b88af0096433431482ad096613ac8ee83bb0f52252c8404ba79e661ea46868ba71e691c3e16181f91e6241e43d4860120f648748ff888f0e1e22da5c7c08f134d07ee002882508d610bc03681fa97030f8c576432b8b6a0caa337c5af0cdd2d6600b8b8e8ac301842b0466d8efa19b2312c7770c492cde1dd8c549217004c48545d98756176251ac05314692bf60308cd695bf018459b4ac3802632120e0c1ef0381250e0308fe083f710bc215853f086207ec3288ccb09be0f6c1e946058c0a41620b1c04b1df904160828a8d02d204140b181fb15be417a0b4c10503f61ae4082816902c6250c02f83bb20ea451c6ad49438776027c0088017020a058c6278ed88d730f845c08aed10ca21bc29f90eb0006336c02486b88f630ee4871449380b620920b9c20b1982081a082c10502e6483424987b112861c0c8328b2324360852249c7b120ce454424947b1987a1ec24a1c16320bd1ec68e88f2b0f62056419684af04960ee4086809f1ab22c140f0906718f607ec2a7831d199e2d6408a89428f6348343d848bb8bbe15da3d8c7b1117640321a4c349064922ee0b1905f07720b0c45d818d20c522ee4198f768f634034833831d15fa12c476a417382c605cc56187b1062a0c74829905920b613ac1638b2311f2415c443873d0d0622ea0b9c1730bb6223c4388ac295ef1cf4391417383f633d456180550f620c5418e905b1b823ca457b817320a92bde582868704de1d746118af71d8e1c92561c105209d22260fd90e68f63153402a81fb21e643bc64a913282cf3344561831a820b04143d891d1013e11641dd888902ce3cd23d8c105195a0eec82c84eb058e1ec40c6905a995b041482b8cad02c6414a656cb2320b1041608291d1013e0eec22c8889195937361dd87a8995b07ec6564105820a0eec7948ac9228e416a082c09f1562041402680171da5041604f8ab1020a07ec3c48d2a820b058c0fd8015002e3e3c74b8eeb226604fc0ca87d50209356e7978ac920ed33d6805816320a634e40268cf49a732ba443a82ad044608941048d2b802a39fa67ac4b11da522ce0288f1e89630b0c6ad416382c612c40b48cf512b63a2a0b1c4b103f62b7c0b188b3072a256c7404cf5872a058a459c16309620eec1ca8235228e13a44ad88b31d19333e2a7865098c312a429583f882c712c42748c612392256c3c98887111e058c73d4c61896207ec56f84e918c247243c98887111e40340b1d15710760b0c0b14c618776313c274809f23921e4c443888f00a2455c41d816305863b244c48f1e82c7058c1554c4f809a1e4a258c4b109d6313c1dc809f18c211640b390f318f701240268011002e3b52630c1fb09d60b1c90f83b9013e059c444c049009a004400b8eae8963313c8e884b118c207ec4444493a106124c8324c618962313c22c8f34989f313c63084eb21e6413a639c3bb031931860fd8c4f09d60b1c90f809f02ce01347698f29002e2ac2627c4b120b1124e0fd8492896348342584ae983f6313a258c4b115d230f61dc9146980f09145afc01504112cee00489f495d312c44cad04f12970eec8a344b189622654833905b095e056457481fb1642252c4474b2188d612d4259853f09be2bd66f9842e8da3301c44244b1932a1b442588681042a2bd418e864b1592223c7a2883b16752bd618e902105860aac41c888d0c9512c657a84b1063a192c564888f10760aac15f917f1e5512c618e854f0c962b24447883b05560b0c7918479171a0f5426f84b095eb42a43bf82b11f151b461dd87a915ea11ac590821507aa0f6436a86d1043e18643304b21895e0564574831d0c961dfc564888f10760aac1618f2505623bea57acaf5046a2f943bf8ac91e960ac477f4afd809a3c1a57ac31d03f6192c3bf888f055a20ec49782ab05862d6c7654ae980be11b450b8ab8932b265483e899515d20c74325888f10760aac15f916895d30c74325888f10760aac161901295930c742a7805118e52ac61dd91f4932b2ac44ca906709be416c55c8ae90fcd2ae623683d8932b2ac48338ab103f6265463d4ab183f62ac24cac4b3111e07ec65584591297467479b48b39b9a1ec222cc05f18c102ae3408994813f)) (q (ReplayFast.packedGroup 6 0xc9c6dd86e1003614042ba4c8b801617942f680591915349e61e8d198bca17dc321809d09020ee42f98d190c0236ec3458d269b7717940f881f3074e17b41cf8327003615d42bd8dbd098237cc0c34d278a260f6268cc2a7120a33be2f283a70bda0e7c07c87a299b30eb41d383b1073e097c89f4ca983722dae0f88b6b169125860fb81f30016258264cc44f08aa349a645c5771bc9318e0048600944717942f6857b14451e8e19287a2820f17cc2f281f103ea0ee400783bd026604d416e850e800300040834b1d80022c72426c00110992126000884896b700045ad4bff8002446a5a1c00116851f3600087cc8f7700043dd4ba1800243925cfc0011ead2e760008e3c972f000490f4b85800233625bec00119312c9e00090f88aaf00042ab4b0980022df23c4c0010f1120a60008828958f000465447bd80021ef2324c0010c9129be00090ec890b00042424177800205da519c0011bfd026e000809a943f0004631478b80021e2a3c3c0010f0d233600090ee916f000489948b1800222da457c00121f522b600088ac9103000445845fd800217f23e0c001115d1e3e000878e8efb0004870416b800205aa352c00119151a8e1f18cca8c6f1a1c46645ab8002220217fc1f103e60e9c2fb85ed073e095c22582ff083e108400d85b5013e16ac07e8dca8b57006c1d3839f06490bfe3528257049210c40fb81f105fe002c0648d1f000234144408ce085ff0e9c12b85ed0bee112c2f281f103e60e7c17f85ab000a10bc3a786850d060c9c5ff42ff8d46001412b81ff0c6a17b42fb844b05fe07dc0f880c9077617941d8839f0c02087c10e82790cc228cc369876e85ff07dc0f886a3000a032412b81ff0d4a17b42fb844b077618d42f983ad0c020bfc310861f07f21bf436383d885ff0e7c0cc86a504ae18d431b85ed0bee112c2f983ad08021c041ea894105fd1a8e2f685f704ae112c2d5c3bb074e0e7c00887d10846357a17fc3ad0762091c2d582fe8cdb10c466545b583120c922d5c39f0332126468c8d2d044a337224cc1f703e21f0217fc1f703e207cc0fa8b9d14de2c9c5638ba1173e287c5c2877d051e0bfc2c6834509320dac351866d0b5616d4584841f172d332e0008cca97ff061c2bc46a584ae17b42fb844b1c122ffc21886a497ff07dc0f883b1073e01245ff8a39018e11cc13a46a580021a9400a81f703ea0102598c0671be1288e6dd801a8f2f00043cb4a19800244924a0c94119de0f8c70347c196621f0451180ad14311f060fb81f10f81386e2f281f703e217dc06380c904de11ea706c5e503e207cc2f685770aea1c840c34de58be617940f883a70bee0e7c00d8607064936f61d3839f01fa131c6afc3250035061639085f30bca07c40f983a7073e07d410a8325030a28dc5e88d6e8e170004431885f10c220ec45585fd05521c2c34b4b1586362c545c442998532091a6adc3d707aa17042894d598462087a6a9cd0d04420dfc1974d398f9e38ea695cce90799343610f8293044133d61c08220998714ac8644c6d853e03da5afc1fd0d5d2d5602c805b0af523d61bd813703bd1cde2d787090eae244439b48998936208e225859d0c751f4e3e98fff18da42923e9c7d3215e154480047d38a9a152c80147d18776448a2aac85111321552256c05b002106be41188f4825725f40084121843a0b7a040c4ad16bd01f667a8d6103da07ac0f4807d010203e4095812114ce06bc5284107963a330a040c1ed03d60afc6db8081055a43340838d4281032d546e48d0d1b6e01f468187d11bbe07ac0f78ba90416366412487b71b7e0ee400880491a86255403b87b90fa501f66db8d0d19ea35840f3807d05a20b5c119807b040d01f65aa8dc90fa2377c6868cf51ac207ac0f781e9057e36646958121024a1edc6df83b9002205cc03e8081141134ae3e88ddf1b322d546e48d0d19ea35840f681eb03d20afc69587b702e636fc043807d0772294409580109a5707b40f781e913fa00fc1bd91e28fa3343467a8d61057e0b746db8d991a8625543e887d721a620e46af4d0d96aa372400280131a86340c4aa87d50fb2217c1e284330bf63712083c8390fae041a67ac2bf1a861c3466087da96ab0afc5aa8cf51ac22ea400a82091b32088c38687e1102a084a67acb5500020ef40f581ef01f60054008820b0092092467a87271a0636f403b4cf5802a0ef407d801116aa4694105820903da07ac0f781e919ea3434504803714a134361aa8081035933d60f3837b014d2d566db82bf055a350c0f681eb16aa040a66bc5051b2d333e1a881b499831f3c4aa4cad89a22c82221c3010885302e1338c0a992b1cf48a187250b7a163c2bb48c384da442a40cccd1044a2064707489d913a230a642c269046e086a0d7c59b035d31ee8ea8482989f313c81c8fe50aa240aa627cc4f0a9e152c7f14c4fa4623f9a3c9c82b0f2530b61858132984b1454289852b07a92de60638b7901952116422891c974f06d40c74831906224725afc2a301e52c8634284cc95e7433441a90d9044d23561bc8297065d1be629b86f8906711d4612481d8326061a404c4f902ae04ca3f2c6730c7a18e41ab85990e911e4e29488d48e1f0c2c09b44b98b1e12e453446b983fa188220dc04f0866106a30ec4a90c71181618e901889cb0f846ba436787da354c30e422d8b7e) (q (ReplayFast.packedGroup 6 0x4cc526813482bb36042f685f309ae372c0f883a7073e07d40ae83ff0202299c0ad832515150ffe2f685f309ae0e9c1cf83ff0a7e357a1ffc1f3161a12d403683cf99f2223a0aec3a7075a0af42f685f309ae07c40f98ae1167e05740ad83ae877f1e5c41c4329854e07c40f983a7073e37941938061030d0a9e2f28328849b07c40fa8133026a0afc16e84df0a1a369c701801503ee07d401f804104460f6c0d841c399f223f20c2ce03003217cc2fb83f907c606c411182250c46387a083c433143102ce12680b30386061470d81070e0906160c281c3016609341538a23077e02cc01a8de4877f17940f881f30bda003400783bd0aea0622153c5f31c1217dc1ff85ed228e0ef426a8941138d06160e185e50bee11f40c280b3020e1c142da86731c5506161d8839f0bca17dc0e1847b054e09e41268e091aa206142fb83b10cfe17cc1ff8941138a265c4e584990c9a34c20c2c18501650a9e05981f703e20324901805d228e288a0e1c0b30772061630081078d121a1c6f240b38166041c511805d0b69041e513824d016638241d6839f0f46017470d818505c6087c11a83be81b313a42768e288167093405985b501b2041c62a8185849a16d40f881f319de1e8c0c381850311036605985b501b22ebc5138d631b7237846e58ddb18a2351206ccdc11ac6273406c8def1a4637ec22884ed0ef903664e6824d1bc20b1c27689f70f1502ce12683ad073e02cc06c82e3044103660598db903ea07c4005813509be093409982bf1aa2382468f8ce11ba2144c6e082a71bca372c5d78ddb17c23512059c00b03e207d406c80b3026503661e78d62816702cc41a8db9000a0afc06c8d568167070c1d8839f04f20f3c00585f3075a07c40fa879911be02cc7008d6b1c320a9c09981351bca0afc06c84df175e385c37e8b3904f63852059c1c304b236e41e7800b139a0934704824903e207d46e08d1f1ac6338415381351916372c26f8d0501a616ac05984050ca1070e1e78d63001607c40fa813509be09644e6824d1c12347c6e3845111ee21a489d80b319c2034c0e149f79c12436446f86c10dc627dc66e83cd07b60f947088d2c93ef382447b83cd19d60f6c1f28e111c29144e2f985e50bee0f1c1f2847d07fe12621e7c3ad073e04341718db91bc227341268e09058e0f3c26f8d45143e33821e7c24d1c1227341e78dc1058e38242f983ad07620e7c0fa822107b2087c13c865f046a1bfc2898d45027e3382289ca8515061ad454443cf821a17cc2f281f703e217dc1e3847d0a2e0f3c28984511c320b1c2768a308a2717cc08685e5078e145c0fb81f516d632a44fb8cf71b26016468980d31406043c51743cf99ba34d416384ed143e3452126c3cf049a366a1e7c3cf001a002c1d681f1073e07d409982e1170e1802126cd63049a144c1e780050be60eb40fb85f7076207d451c8209048e0fdc0204a39800a07dc0fa82ad03fa00fc51c804915d128e62f985f707fe07d46f58ce51bea35241f2822514b5093612685130bca17dc1cf8a39033211f45e64a39879e003402e8d191445080e372820293932ce440fc8e3115d09361e78513103e002c4e4824d1b352726024881f07620e7c13a85e50bee11ec0f881f51b8e375c6e08d6308a233645398b3302221df2126c1f103ea04cc09a82bf09be375c1268dc0903f07dc0f885e50bee11ec1d8839f04ea367a382c00d0c010f3e0fb81f1103e0f3c0638a39089a096428983ad074e0ec41cf81f50b6a289c6778133026a0afc26f913f15ba37021e7c3cf1b3516d651189c91bc90f3e2898dc103e207cc1d3839f079e1c142da801a8e0b17942f68705144615dc513c3bd18a91c160f881f3030e358c4e483150a7e372c57d8db8879f144c1d883ad073e0e9c40f81f703e2031c38280c9001e18046de8a59000e113412c82df1bca12fc0c682bd0412088c108881710da0f3c6738dca93bf0f2c67c886e903f144c2f285f708fa0e7c0cc87051b8e370468f8a2704ae07dc0f88d0513be10cc40f4a27944e11440f881f301462ad412b8d0500e2277c5b34a2788a2095c0fb8a2703e62b5c682807117d2277e31a86648e0b144c2f283ad03ee07cc1d385f707620e7c0fa847b04ea28e412b8dc71bae44fc6e08d1f1a0a18ac64c825f15ae289c069807119c21c1400a89de8af703ec67745138a2615ea68ccc550f45144e68c8dd7073e349c04e8199077217cc2f281f7074e17dc0fa85131392001430086890d161dbc19386632416006c33584c107ae0f6c200803f044602744e68dd1120b18443cb88bc8a270ee46f291471bca2ebc1cf8d27013a06641dc85f70bda36ec002800b1916144c225920e8a2717942f989050a260f5c04e89cd03ee17dc0fa8401007e088c6ae8da91ada21d46f84da9813a27346d0ccf90fcd35766d08db11b4e36b46ae8b231b5136ee1dc8dbb1663027c5984de58bca0e9c2f6839f064e15d400d4d279bca34646938d1f03ee07c423c80c89a4f07dc0f883b1073e09d4698805d018d1e8e2f283a70bda0e7c3d14d198af634646938de580ba347a6ddc1f103e606247068600939307c40f983a7073e27222bdc39f077217941d385ed064a006c2bd8c550aed349e1d8839f0c8609d40fb81f1018e347a68cc5e50bee190c04e84811a322fac1d683a70bda0e7c16f8d270ee2) (ReplayFast.packedGroup 6 0xd840e6438b87162c0c2c18b0c8717162c2c38c9c811717bc042808b071618ea56bc37503c907862e581e0959f376406a4ab589460ec2559c53b06261bf2557c7790b0a16a438391ae95530f2408984f0950b161439d4a8389fa03ec33385bf026929ce300871b033929761a38373065d296e2a5885c94b30de400d4a558ce61982526c4d71aa928fe2508c6c905745d428184dd08da11a4264882b101d28ee56d8d8c8baf175c4574a2583a204ca511c3e11d1d286e18e8e8c94273f241f48e6e94133e347af8f85020a3da24fbcfa91f5e139c7d649f589ae0f2a4e6c7c121b21f3420483ca88cb11941d849978936025247ac8f503c52616420857c8a43148442845358b760f6206cc135027614d406c496383a204d24a0c18906960c9a24cd1970a8a140c24c882f0b7623dc8c7855d07611e0e314878291ff16841ac918491fb1a1c5b248f7899628ec26748d58772004c0b48245024647641fac3f5008522fe2a58a6e9027204c108484f893a12a4715401b80364702412c01b11a91e4e00d87928887006c221480f803631ea3f4c01b1aa51bb600d8b3a8bef006c5ac45f3803628fa2f6c01b13e9158600d85608bcb006c60245998036203a2adc01b1af1138e00d87e8887f006c21f44938036124a26ec01b104901ee00d807a814f006c05344bb80362f1a25bc01b1c4100c600d80308933006c2ad448d80362d8221dc01b0dd90ede00d848c8763006c1db432f80360cba1d6c8e5117a1b941d686450c1e183411183db043e0f5c15f84df16710eb637288e5117a216435f84df057e0f5c10f83db14490e9e00d846908d60edc2cc86390c7e0a748c8439f8c5a152c47f432980be481a045c08b05350c1665a8cb70e12319a17fc05d03b238e2126c3c503ef43ac45641f38026213a0f8c1d11482057609a80d9860a055a066c379019902ce3cb88391b1901ce887856d001610ba036cce9023901ae4e683d4803707c40ae85e5016601cc47e85f300da14440ac88f7075a17b41cf809f0bee288c26a801b05c6036471482c71881006e0598073013e23f40308007096e34242f685f309aa353c2fb83bb00360bfc21883ad03e60e9c3d48329057a2ec450c806b15c107c605984bb00e501b6059807300c2006c0f881f303ee062420f83d507b602cc00d81f103e601cc030818900da19b20fbc0b300e623f459841f5827e22dc0f3c7d5020505a600a91f680e705a403941c587c2332a0b4cd81009225040268d048167258c039c01b008f10c450c401b849a23dc1d3839f00e62bf40598047009607140f38325003614fc3fa819511ee35240b48d4e83cf2cdc12641c5849a01cc57e8d80808f09340398afd1b0201cc023805f1a3d011e059804d049a01cc0fb81f107620e7c0fa8ca5085611340e28d29087617ac7018cf910de0f2c1ed83e307c233b470f8047117e031a0e2c07313ee23dc0e284e91b810716039842d0a7e02cc026849881673414039805b128101ce0e28997130a093438188f70be6079c2f68a19086610dc21c8cd51b1202cc039875119f213744478ffd1c2612cc25a85b109c61552039ca1303ee07c40f98073156601bc50d407383ee07c40f9807500e628224cbc24d01661d4405981c5009a041c2f985ed09ba01340fb81f31a9a28640ca8997141d07160fb81f3038a34120e0c525038128e62a886a4946318a45d145eb80be17aa517c4eb0931284e0fb81f103e62cb455480711425288e70188fd1b0d25861f191d68feb06e48e688cc86530ac43d48e24849b1fd412683288feb0e9c1cf8327003617940f881f30bda25843fa818709762d54682801b00da14fc6f38dc7086618b442e49f78876347a3fac3a7073e0c9c6dc8a23003601b429f88f703ee07c46f38d81063a1a9468f805f087637040648797089a233441c87f505562e2c3be496192c234141d3839f064e36e400d84c301fa23dc1d681f103e60e9c1d8839f03ea379c6a38d81063a065452a8aaf02222bc203bc7b900ed23f607e88fc939b0f6c66549a5934a01e225dc1f103e6018425d8188934b1ee446648fd83e207cc47e499780e62b3a4a0c017096d23f62b78061031123de0ae8d6290d31a1c36e47a3a1a61f02328c04f0f2d19363d587868bef027c6f845b590d6238c59c457b8f2e205a289c53f0931135e86c87c082bb05746dc44bb8ade15cc19444b784ae269224cc3cf096d0ffe0b787f5119906163cb8c4c82bb06140ae80fb077a07c40fa8135098218020e2c0b3012d06160f8815d01f607d409a818509760712153ca5d106906161d3839f00364684266415d9b9605740c280f90af506160c283ff03e207d40998499026a0afc26f8d3d21e60a9c6a6806d009a47f467e449983e207d409982bf026a137c24c8049054f19443cb853f107243a400d4185830a376a0aec15d078e135c126c09f1b9506160ae83c7054e03e426b81f103ea0a9c07c8133026a1b3c26f82bf17a205741e385131b4e09340c28cec8a2707c40fa80f9026604d426f82bf0d021c1424c42a7854e05741e3851309ae15ee153894b0f45144e639857a82bb372c04f815c89af17cc2f281f103ea35ba0aecdc102ba2ebc194449983e207cc0c38189062a2be20aecd451b9607c40fa815d01f204cc09a82bf09be12cc447883b05560c5400d853f00da19421ffc1f103ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c3188633037619fc432839906620e8c1a683590e02177c28d85330a6e081432180751146306a03ac64300ea2b9c5858b1114ae2bbc176875b06d2044c152891710860b3203ac643130a050c080807510b9050e0f58a91153a2a4c54584910eee16bc2c58363230501d6321810100ea32843f88c3680eb040417b858b00ea06946ca87ff003204b412385cf02860b9c8bf810d03ca2d2a4c2cbbb19362a5c6438c4118ca162c03a82f702020a946ca83e91f0d228e53b8c1715c230346108c1503da162c1b4889b8eee16bc248918290cb18cc0de87490bce1174102485d97662f043f8c75b0fe2050a3adc3690eb506ee1d283ab03751a6642e86990df5217618683110c66081234cc6990c011d5e1b787568fbf0d445c747db930a068a303c52b0a5a211a288c5e10bde1442291c04f10b912f671f8499809e2e8a249c6830979119e6088136887f1a0c57b40b18a1a1a240588c428817458c74342f991462e2211dc257088e1d420a8c10b0326388c0c74119893a12ac06440b184a626648c7919701f612642a288271572093c2ac880e807702d40d78dbf07ae01f405a840b1b9200ec07d81af1b7e04dc01983d9016a01f42058dc9007603ec09d83bd03de07a42268011009203045a0403b835e36fc03e80b503da07bc0f48d61016236641eb83d9043e088401d803d13fa045e2e480c5113502c608c8d1d1b6e02d40d78dbf03da07bc0f482c3022e1f7c3f0913b102a30ac6ea882707b237142268053016104660d78dbf016a0f640d78dbf016a2e346ea846d1b8a18ac08c82c31b6d04660f681e9022e1f8445740b5835e36fc2058dc90a06358426f81ed03d202d466f815102321f8411d80fd0a4508ee0d78dbf0816372427e84f31afe013402880551a0634746e2843f083905460d78dbf081637242818d2d1ac102d60d78dbf081637242818d6109be0be40d78dbf081637242818d61003213f427984df03da07ac0f781e902321f7c3ed913b0f56009401183db044608ec43280b51a3a156c23684671b8a013c02a8d031afe03f42ae81a902a2181c05e89fa816b06bc6df81ef03d2012c02980b51a06371412c8493043a375412f8d9890cb06bc1ea8dbe847706bc5ee8dbe835f21946bf81ed198208ec66f81ef07c600943d9840b1b9217f40d78413089a349a432c1ed198208ec66f81ef07c600943d58865009a01546818dc51a6228062268acc847733042058dc904761134500800701fa348c6bf8d0300aa2f8c6e24a0184761134660840b1b9228546bf8d27081637241de804f00a6280250ac40b1b920ef402680511403340c4c48d1c8477005411d8cc10092102c6e483bd002108ee11d8d9900fa33042058dc903da07bc0f4800701fa03ec6918d7f1ac236dc68180510586347468d80e709be13b45008a151bbe0e240f086de847701f411d8dcf07c20f2c43287cf1a862e6c1568ba89a6307b40f783e3004a1eb442d805b231a10aa696c4df05f307b40f482f8998333046a14d298f26133a693c8b51b892d065a08d1c998333043c34d23881637241de8049009a004407e8d7e9a3f2b3c465834b036922fe31688be998f43dc6634b25826e304436e4475964a1b72232c47508c9182e3168451117d102e6a189550faa217c1e288b7009210c44aa87cf110a1f6445884b5081614fc2168dc48a4700541dc8011009222da17cc78b22ae04620d7c1ed03de009488b8acc833f182c29182f9035e067a68cc50d104d345610f8209043a29641034d1384d6442a684c37106f6061a682c3e113e92c7e7298e471c9a04147244af3858e2bca47fc6e509da0b1c58f4097812e18fc8c488fe87fb0ff407a84a70c79333602b8ccc99fb08fc1034cf785c60e6415e4cef87c2070a676c5ef22c133ae2df8ceb0af2092c02f80c50b2210aa675c5bf21a9339e02580d316832d043c543ff809a0ffa672c1b709be04ea3fec05f0ff933860038cdd8a02178e26781cd89960f648c785bb0b1e094c1d840e181c2178c0e64cdb8bde179c225414385e2044c0a1452183da1482221c3470885182624a860899b316ec24d83b099ab39d47f58ca987ca3fc264cc5370df9322e376860098b3205c41c8c5898f70f3c2594c6d8a9a12d402a83ce98cf0ac489c8d7298a30e641d28272989b01440dc84e922ed30162e488b497d306440c4834b134d2f46372911d0f812f1e219919e975b0b14668471f926e082a2afc55f0e3e0ec425486609727435409d4b8b8c7a18fc3a28b58970f2fdc4cc4a3f818e28fc0674b83a2160b5c1bf813284070fa41014ad783122b5c0c74203858a080a5b5c62d21010236046818e8eeb113c3ba8b8495ab2b7c56a8afc96cf21b443083cb16560f025b2ccdb07820fa474a48a3914622b25b0c04d116d2d365a684ed10d6238c60041e1870607825acc2a106060cba3fdc33702b604443fd4b5583ca078c59dc0f90fa120c63ae8662900f056c0d0457d83ca2e0c0f141cb8396201c3d084d90d1e15f2389c77706661c4c6a54265a25220c413241a38b1a0d140d14b338bde14b41eb848296630e641d282788edf0e043b74b2d80aa013476a47058e0a137257dc371096d2be60278a1895e30d145c941b383d616340d982888c330a8430c91908de318545d6458783d6161c45342f985f21bc256ec6f707612b6e69f83f8839b) (ReplayFast.packedGroup 6 0x1d4043868f07161abc24986810d0a1bfc62b85e70bbe0b340ad81a1037a02f460f8c1714ee305460d8ae10ef20d1439d81ed0922243445385af0b5a308432c8c18817b0a8431a867f01ae036c05e8a9d15362a4452b8a9715262a2c3bb87090b5e12440d940bd854218d40de867f0c86050c1998147193e323c65e8b0f196212443bb83630d7616bc08088d9188a1fec032807103962dcc5248669017a03ca0a3c33305ee1cec481890922b604b441e815519662c2c643870902023e841f4814682ab055458883630e1216bc3ac415586660bdc08085cf0afe0ad4275831d1f31050e0de8aef18d6316c6328c6918a60cf43bb85af0e7612443d0852081b706f432c865b07a246ec06d85750316050c0aa8c5b18ca31a45ab8c5f17ae04443bc832a82ab0ccc0aa883f107a200c484873b16e62c3c080880682ab0ccc17b82b7056604041528ae681af18d432180d70cb20f448dd80db027215d40c58155028604045738b0f156e2bbc1798b0c82872a6c5338a8b15020bcc54c40d78c6a035c52b8143152d035e31a81bd03da07ac0808fa31f3e3e2417380d7197a31ac18e857e81af04040f683190e120c7464783e901ad0c6662d8c651136314a173c2e70632072c635836d17ad07ae588840506c62bba0d0c38b09261abc188832d02b212dc1ad837506ee1a0437f85e718ae1a3c32181eb01760d740ad81bd080a068454e8a91152e226c549438b8d3618021aecc1f182e2cfc60a8c210b1216dc248875683d70c4457d84b706ee1a3c35986ff18ae179c299815b092606f4196815903d608440d08c1b18421aec6064211953a2a5c35d8a8083d72b9c58586bb1621068617b833d020245240d041cb84aa20920adc355125e06d20aacf971f123d940828f6c81b7109c21580610af1021e1508635012619fc1888075071e1bec38081550d66179c2ef852d0c021a1c34486c50d92072c0f5821106aa0cbc1ad8643010e32746508c9f182e16142d4870722520cfc4888738810f0d54197835b0032190c1ae80db02b6021c0da40db81b632c46578cb3152e1de42d481ed2305036e1c58cb7197a2a746238c210b4a1de40f682ed0226036a1c5c5af039244a40f68391122a2a6454d87a10e0e1ce21aec5830b1232d2108c2a10cfe18d42f385df0396190c1c5821106ba12dc1ba835b017610165818b0b1622226c57f435d85ce295c5818b0b16222bfc0f6889a842308441ad84b705cf0b9c1ae8363188d0b9e63583691851084615086350bce177c0e5838b0cfe07ac00c8643080a24bc3e4809d014e09c433480bd070a0cb40ac821081af0cf406b421185ce228c19e849504222a7224ac33d0b5e44a448a891b224e20340d089530202299a202c2a103d6005402041eb848e23c405341cb854218d433f86430af215d40ac85eb00c210ac6d58221048e095c12a80a700321f241ad81b50395035e17b80d6839706f40e581eb16062c2c588815b039107ae0de81eb05cf32c460d8a97068a08420f5c1cb11460cf40f5821185ee040406b41eb953a281454884970391072e0f781eb141d07262d78756837b06f4581858d193d06f62c4858b161d056e2488495147902ee0f481ed14cd024e150867f062201d41dd85ff077a173431a80930d5e0e3c37d8701072621742f385df0a3614b40de80bb0aea15dc0e4812b86421c9205dc00f001a02ec1aa91850bf20b9c19740bb8d660e2c05d800f001200344e389d313ce27a44f1812b09221c1c31240938542173431a83b90cfe0c4403a866b0a66159c0aa86ff0ba21fc42c0858f10ba024c0ad82db014d056e18886ff01761b3c359868f0012190c1c4815b06b623cc1b8824700821ffc0e58777042244a448a891b0f4210144ae896b12ce1cdc4af440595e227b44e789d713e2124428e8586842316a42db8980839726ac4b6810112b1056e18880a681770dec0534093854219fc2e683110a661bfc42e87f10bba0ef400785ff07721b84530809322aa04cc093866906fe02ec03d87c8824f0ee41dd80bd08f9024e1de87f107720c4429986ff0bfe0a8433f85cd10ba1b84530810d09be003c03a858f0c6e18d42b385d1001200341dd82230126029c47982470082049c0c4832d0ec60e1412c8dab02b6313c3e982111026205c4368c93077610148028b431de5056e1de89f1137e25a44f989db13021e9c38485b302b6072a42ec3110ed2029a3ffc3110dfe18dc1de800f07720034188822304ae029c079876904e219a422680bd03120cb41c282db0ffe282239bc33f0e6d1ffe6be8f7a8fe314cc1de84d48f4f26fc1b189f28ec726a44eb897713aa26e417989ac8ba30ef491b45cd8012082a0dec5ff229a1bea00fc01f0042248203ac075001206f4319820a88a71d7c3b186ff075619fa173c37b032106f603a800906a60c340de84530d4e0b9c1c787010a5a18cc0e48206814725bc49480a3130d072628d85df0bce1acc38183bd0bfe0ee41dd82a10cfe0cbc3ae84bf06f20dc41bd86690e5a33b42bb809d02b207242e689ef0b62260a2e6c5d10b9a18942d7897e8393003c004800d13c204ac4f481c912991d5e3bb9182839304443ab87a703911a6626b822686271ddc6a542e7861a1a9c37d42cd8a760c4c37f41bb8622389c12341a59b1e081203ac699228e1a6435981bd0c021a0436386c50d92)) (q (ReplayFast.packedGroup 6 0x1cf431d86830d56124c18683eb03c20ea40e5848d052e34da0e5c49302420e0c341873d0d560c341d487510c7612940c683bb0e7e112c00481e10e5605d466681c985760cba090c6830e7a1aac3a8863b094a06341dc83bd0566003c249830d0392072c090872506fa1b341714121868e0dc44128b5902410726252873d0d0604ec09a853b03921c9421f83470886164433e867703c60ec20e4c30d06fa1b3437890db039219cc3b942b38a5a0acc21f86cb0f7d0ace2c885b90761072e341873d0d5606340f681ca851b003406780c9052a29720f6c3bd0772145429691cf0d9610fa0e5c7510e7a18ec25286830d5607b40e591010ce61bdc62e85910761072e0c6873d0d061aac249830d03960634004820683970ef43a8873d0c76129434182a1057619fc19787650e4a10fc24681ca850f14dc1fb41ed8ea21cf431d84a50d061aac249830d050e177c0f686e10dfd0a1e0c680090e7a18ec34186ab0c2e081a11bc8b9140627f405689fe8423013476041ed8bbe114a0e5c4a5064a07940e583730cd107ae3e3867e83cb16442dd9158822b14ec1c4813b0b7e0ec2037c06f022a044c5328a6314a20794535406f949e07ac2d8811100de29f453f8a870eee122c0d941eb96922d1c5a881e58b5a122c3bc81b283c715ac0e5c87d0cfd072639e8683039215ac2de8725068e44f20e4c30d0bbe10fc8a1837d0ebe110c86d82e10cfa08dc310408983362fac28682dd039e2b6409d861b06fe1b7c32f8088837f0b64169832e8377004c3d8412f825e36320d0c56d084d056e02f84dc82ab1a2426741478a9e382c3254101861635a2079c3e1164e1af42fe40ef80b6005c34e801081cb10cc6fb40db87ca27d206bc05701ce2de205dc3b900ce0042049c2c31031022e276813f07ca43c4113408997d61434434914b0dbd021e251853707f101fe39e863a80eb032454780ca80df2a2408a8a6c803b01d418882a10cfe190c0498087017a177c28d852d0a6614ec29b801d0df61acc03f808b0b5e036c10683d7011203946d5821704da09bc25f80ef03ca02ec06b8a81152a2a44533806f0792045448b889309e1035e06b80f318722d2c618836f09160f240e48fcb0e623f32077c139026e03e40f14089817a036c18886fb00fe022c359853b0a66177c1508089041a190c10b826d04de31141b4806f01ae245c53d884305da0b3c086811503ca29aa06dc2a10375022e18886fb037e02f42998cbd06221bec0df80bd0a7614cc54e83110df601fc05e85330542022c04480bd0a6e14cc0df8c910d66146c2ef85e70c860a846d58ca70b5a03bc65b81bb0c02451c10b8689188e15d45548403112a220c06d40ef89160f242d681ed0ef2161429087cb0f4237b4448873901b6152c27740e586221bec150808998f208840dd407f837e02f4299852d196602f4299852d1962190c05e85e70bbe146c29685330a7614dc54b81ed0eee1d2c35980ef011209640458bbb183601fc13f82f71096456c89487550b6e1c0c3848b6f01ca3192044c1ed0eee190c150808b1776306c6438bf105ee36ac65185b3091644dc3ab891d0b1216345ca8c9b16160a1c52281bb011209bc04040ef86d231e462040e5992e060c6218578803b0a8404980bd0a6e14ec299852d010e0c4403a86f5003a06ea06bc6bb06d20bc4089806f108a0b3a037c6bb0eb50076150867f0bbe124c35780d707ae1a1431f868f0bce190c03782170cd201f403f808b003a2ef454c8cb5183a32dc5f981ed0ef20bdc2d7836d04fe2e54189890f060a2bc42fc8b0c8117022c5df833b183d022e1a1833f1761007604581ed0039022e54e808b1535007634780e5178232f46108bfb0ef22a1417b827f121e2e541ad836b05c600745ba40e58b4a0a8433f86430eee022c5df8c1f17f20bdc1b6827f072e1c4c8fc8c6906e217e41718b0f021a173a045c5a505421a3c33f86430e0e2a14481915b051a1d641ad836d05c62cd400ec10d003901fe6588bbb183632cc54b8bf1195e0d0c0f682f706da09fc2d48707062501f62ef85e700fd0076150837b065e0cc433f86690c7e1a3c28d85df0bce01f4105892f0116112c201841f08e6078c0ac801d03de07b4502401d81ca051c2d7810102aa03bc54c8c89003a291a0aacc8f15360074524407d86f6179c03e815508e6169c22541558032146c2ef879f19da15f40f18403010205640728101028f32f465b8a4b0ef216942c28a850f4232440a1c49710a104063bb85af028603bc5de8a9902022fca0a1c777177e2a6c5fc810185ee0db413f87ea81df161438388971509039660f8c15184230745168497155d01be150867f01ae08846d5826d00de0cba06dc3c90916116a037c33122fe0f5c31f8643041624bc2fa80ef000a001c2258137085e07942bc815901ca050c1a5806f19622a5c58581010afd01be05d814701b62a4452b821114e228141e4806f1ddd050e05d8143153a2a6c5488a9704222a2c54a8709079242d20a1c0db196232cc6328b6f18821c2408782a51f8d036e079814701b62edc6188c91028628f20a3cbb9194e290c61c8143850e19ba079c11102262d2a072cc151836306444e80db8792284a06bc65b2376088205ec31101ad021e0498311017a021c28d80d781ca117205ec3110de21ea41c94087854218d4049867f0622) (q (ReplayFast.packedGroup 6 0x18e423583d50a560eec300858f0a7e056c05e81fd0d621a3468c90711f6e3cb47f79043063a1a92217c42f09ba11ac6f983d509e612a418f442f88d601ae2178427009210c403544a98bc2028c23584a3095210ac33286611be614043b7431f8aca0c7a2b3c441087a0ec2051c1970145157e0fb83c08aa7237c45286e510b218343a5866b0cc1028e23583d5104e14ac56f815b0e0a154c21384a308820ec42008833035a170c3188729050e028a2a9c46b07aa209c29585690abd149600d81988a433cb40018f0a8a3b33f4197450987aa0f642848ab48a37001426e419788d62f3452a86730a36065c3b787050e3218e421e844107aa0fc41d8419788d629541dd8197104d146e23581830b7a2bd2288c00700160cbc47085f689e308bc118832e871b08bc11881c90bed0a261c6830719320f5a0d1c2891082068a277c015040d12de02f85eb065211cc2c888c7019e07742bc44ad8f3612ca24bc2c909da16d464944958c5a22c2249c4eb18f51176867844d08b9122e26f84748913014c22889de88cf137c649445d84b2231a22dc62d1da9114e4b9859b031d107e26f8a40880b309c0c743eb89ce31ea1dac06101fa138a1cbc05308a20f8c4ef439180260daa1c7c54d1bed0e2e03085fa87130ee48be4387806e04ca1b7c05d019d00be01784ab01ed0db622285ea86d70eec256436987d235021b1c6e5103e1afa1aec7430c750d6e8ba842d08820ec21a5c47107610d2621883db16f90d16326802886873c6c02a8f22867f18b45d141df9a42077c2e483d8867b0c3c4ee433b837e087a19cc04b116d0cde3cb8b84865720a4433432580a61e5a18fc55907610c66404813a86270f9411288a5070d0c4633c861e815702ac121823f065d0c16005813685ff1dc4343877285f70dec1da41af9d8a3b4418e8ee0816b06bc05a83d885230a4414a8a5e85ef1bcc8f7862309520fe2179c04f08662e7a178c5e115b50bbe07d882a85db01443fa42e7992a007a05ec67301790b3e29b8b32859b0c0467b42b78c5a296a15ac3e9144507c607c81f08567178417f41ef86e6029a078cb1301e103be1dd80ee8113437c044407d80fa07ba093c5c9024d007630b801c85471a048ef429d81f2258a14bc49d19850a1e00a8c0884cb11e41ea42378d1233820f7c59119b100ee01d8cde835f06bc6df41ed8dba170c36d40ab85761d1405541e3928e08720e5c4e9158d070637086db14c214442e281bd8a5a0ec20d9c37f06f204ca0d6c5c10b8619a20c1c5c10b8619820bac49f0cd1050e2e083b109ee11ea096c52b09560ec2090c9f7024240a42749036824313ac2769022816f0c7c42540a386e63144192408391521f2a037c5c3237900c6683837105c100861b98030803f06342498121069e1a0c39e86ab061a0eec1dc83bd02ea007c03780830042137c051839d0691028e1868683065e110c1bb843f0dc21bfc2f388ba81071cac39285bd0aee179c2f485910dfe18e43ae829d0cfd01be14384a30c390086090817500420dd41a44021803e1a0c39e84930d560c34090817500120d3c12b81fd004218e414e832f088629741ad837700de304416680b700861acc3218081013a27a44d7897d133a26342db820f05020992037c00f0d061cf4355813303da2782010c30d04ae0ef41dd8021087e0ddc05340218b2215dc2f0844a803f124c090834f0d061cf4355830d03960a74197835b0c2a185c33986350dee4404301800d02ea0ef400783b90d1e1c0c07181ad003e1cac3928d070b7a0fac0c187bf237e033c09d8081071227840418021128a27044dd89b712be26e42928779091206ca010c939037a00843bc89e6804307bc01087a10e66273c4d18991136625ac4eb89570a3a0a0c177833703821822010c06f00420ce44e740838aa616c44bd406f8042262c32b8948804307bc28e8142803f04840e586350e7a05d4249834f0d061aac30b80e3035a06f4186829d065e185433d86730dee44041de800f07761a3c381837706ea110c1b9843f010615dc2d185b90b7604ec08a828d1a02007c3998903121247b4096802112fe267c4d8893b00de253a041c3bd001e0ee41dd830d0bba2b14287828d027602041c4801f0e66240c48491ed025a00844bf899f136224ec4f7894f0b6e01be08787ae8043271c28e806f1e1608dc051802105f6051200fc9cf13f2268c4c889b313da255c00f808283971a0c39e84930d560c3409083bb0c722d7c05380e30c42128c22585910e7e0ddc21f4175892604840fe817483070e0401841758d061cf43558493061a04841a781750c72060c0e5800f001a029c07189a706ee0e0c0c341cb87761cf43418725087e0c8c2c8807b0895060e39e86830d56124c1868121069e05d40c187250646029a0c1c639094617bc18680a7061a1d8435c86fe82eb1cf4341829d091a0cbc39587250eca1d9c3b0856302ea17bc33d86fe82eb2b7433f41218d061cf434787030ea218ec252818d07760ef409081830b96072c395873f089615dc032815902ea25943ed89e6839704843a8818d07760ef40c183830b961cf431d81cb0d061aac25283b90566003c0048493061a0d1c197867d0cee0a841518287237e010c366846683071cf43418725087e16442df81830aed072e090873d0d06072c3928c97087d072e090818d001a) (ReplayFast.packedGroup 6 0x33e443188bd050e2e8c31690831017420474683e9234635dc219822301c63b82393d1dd1dbe0ab400b82a90e4e0c747fb409b80a60c9441c809b101318b483b409b813610cc83b8ed9002e24bc39382ad08c63fc2403c6cb0ff718b482646ff9e3e1d5c37f47f1861224dc15e47b98c5a406237ec5fd10c21466281883707ad01e62018079068702041a14079a01202042018079068708d443f9169043a17b411b81230472465c2e785850dfa38cc32e861e824745a411a821d06f21fbc171830704f609e203cc75700f2048c201804f00a63ab478489130685048e67c887900f2048c80c8fa71fc2465c226851882473c7c80c8fa70c5a465c489844d178e3b22040c123010101e6908807920323c7c3f88fe080f303f404087fb00f102061dc80150102004203cc0fd19f222dc466887921ee1ee480c8f1f1cf6405c31682c71b1a061418a82ad125e3b240698433083616ac03c853f0492064c1058005031d17e61ca85f885230e9414842f18bbe0bc2177c2ef232d200624f8800859f177c16745358b7214d2320c0550c8113161de84c4874f0ef48d941278942049a17ec49d074d00c6180803083d307a417e4115837a0452401c6850fa6178c1f6c4f307d91ffe15881848ff71a2407e8cdc8feb18b4315903c81670c7405947f1863a28e237fc6ff20311fae30c81e28fb71f6c3f58bff1fbe3aac50f8fa08fd73f747cf8a1f1d511f6e7ed8ea5143e3e6a3e9c0fd0aba32b23e5c53903e11f262828aeb026d06c615f81b08f8f19d422547bf8c9a383a3d0c5710f423ff20e3c119038d1ef60e38c248f5f3b644c48e84829f004c073814e84c72e4413147a780ce41421f6c4fd07d91e86567859b1a3d1e7e0278ec0881f104c207892c838f07440e3479ba07e06ec76847239dae06ec82846a98d5209ea037c72300de1caa3c9cb5b11611af635e8a748f23012c76a477989d219223bbc01f1d111dd600f90568ee7450c037843e8d531aa400f477189ce070a3b3c055066d1b6603390428a6714cc36c41758eba05d44184763857e04ea1c4c5c1071112fe16d84be8ebf127c23e475b857e3392248c4df1c0a35da173c68305cd020e24880828eb310cc57c47578d16085227fd1cb0f0d068603981a109ea13fc2b3408f81aa023c5674755809633e239fc73508770f8c54f43f387e610ea39dcb2b13bd1ce6446886d09ce202a39bc3e316cd1cce07d84e2827306dc09c4731858a0612389c04d00a23aba388ccf90bf51c3e1e784b48e1301442bd41f9858a07e2383d05100d641aa382c3e50ee91c060248cf889af135c56646ff8c5a1b2a37bc4ed0c911bc61638aa48da719cc31d46d199f221bc3c390eb07c235d45d14179917e17f4226888d02f20f62367c43301351b3686c8acc8d97014c5d145c5889a0f6c2e246c997861f021f6c3b107da15122dec049174511d615f84748b0f16f42c346c38f2e2cf235ed117223d1aee34082148c17014c30546b9a33220b2358c3c30d5f33e443146ab8c563fca34dc4331ff519be3d980288cbf08944da417989be05e232bc3e10ca72734593463184b2088c905827b0e961b8c35f45cf8a06173a2adc433009e07122a2c55b07ad105642487bd143210546fb41cd8a06151407d81cc8c4f0ac43c84625a416065c5e6462389d22f7a30ec13312e204da30dcd39110914ae29592008c2f087410f8259057e12145f68bfe8c2b139c5fe46138446087410f8259057e194a1fac04923310d3e04f8169180e09141a783f5057a137c180870e895b1a0409b86dd027a1b8c084811f0c250fd66378bb5095902e616281850f2e0ab440b8b010411020600a82451246235468783f501720202306c2b1162918260fb88528c0713b41138ce91b2117e611a861f18c238422fbc7110d8517468458e3a8af715ec88845cf8d0a03ec0e686668ab7156c1ea45cb8d1233722e2c84714aa1b8c483428b8a0603ec2644041851601022e1c3e10911037606e85c32176114485845c388ae115485345b5858a0b0c7eb41bd8b7206f2291c54b0a4516ce4a081908b630e7419345af868e0c9a2d6c5ef02a516a649281908ab713cc2ad45a78b8e1db22d1c5c1076111ae2e0846b08f9163624f86628b170c7478e458991ea04d20aac689099a1e4c0aa41978b8e065a1f7c3ef0761161e36c8bf50dc1161628180fb02b90d561aa91aa8b070ddc3b84463863a0aa21a5c4630695067631e863906ae06722c0cf2b04be40322bfc0fb0c4d05760ae813a894f3f5c7e886e51fa902162c88597099100b614f84a7010a00b407b457da07e304c7f5456b802e0daa096c05f00ea04b41ea452b91ca1f8c6c8451b80ea03dc71b839d1b09117e2b3835b08be10aa289c0610ac210aa26ec6850429117e22f831e895316e42e08426852b029c38f84f0838f035402e88c701920a540e3446b89f20ec2217c3a90381108e6c8912b0965079e36884b48147392c0258e3e80d7108c23580a300d6209c2578a1707aa0f6c02481e70cda109a211c06109b9079e26f8512832f1b4c8dd40bd8b2e1352035c46b017a01aa0adc5ed20d102f621780a30a3611ac0ad84dd00b6018421183d5104e16e429585790bd2164c0cb84010c7219dc05e82090a3e0ab409e8f2d1dae3fbc7bc819503ce0ce205ec0a309ba018421788270b7215e42c984230c7e)))) (q (q (ReplayFast.packedGroup 6 0x30ba0e6c3d30aca0fca091c12304be077c34481cd046d077e12f81df0246121403c8237059e3fa403c82cf00d63f847fc8ff70f063fca167c56f00c20bba12fc1df0246121412f8689039a01e40358fa71f76212c7e0425f890a097c03c805100d64134518904684bf01e4028848500d6097c83d8a312105097e12f807901f615ac2428159065a01440ef806b059e214403c806b202640643a691db01f6140c1ec85cf08d2169c2c48c7115662cbc55242cf82b20c740d7901903f241f212fc48502b20cb403c806b03be048c1728fb104ee3e9c7df8fbb1f820b1412f831d1791077e091807903be08dc0cec50301f6067211bc3b11f490676433859f231e465c50e82870f0206720efc12300f205640ef8fb10a06167c8c79197143a0a1c2f68469080214e407d858883bf1214091807900d6077c07d823683bf0564242812300f201ac0ef82379f7621047e041df8a06167c8c79197143a0a1c0cec5ed080211a437f41238136048a0bdc2370d12140403c806b0bda33fc1eb8c0f231e0a1c1678400824704341d8817b1fee1214091817b2096014403c806b0f2e205c80b88451856431a0bdc07900d61214091810d076205ec7f08ff9107a3fca0bdc123021a0ec4242807900d601443cb881702f640240fd8cba82f70b1c42487092031058600a87d0824704341d881611fee01e4091800b042a131426383d7069210b2091c10d050e01e424283b1024615ac25383d713320f64298844d099214fc1764161821a0ec4242807900d60a1c127876d02460674005845f07ae26641ec918f07b6179c167844d02c21a7410a87a3098e19b42164161821a0a1c0ef832d037220ac897878f10c609641108b1b05c60e648c284c105da14fc0bd86b516ba058455f44c1800e002c3488bc488bf06740058079049e13cc22f419d821a0a1c03c806b090a048c26083d71332178c3f585310d0a13242f2819c85db06e435282ed035e339c0ca8a1b1cc1130603c856b09be129c08683b10f4601e40358485050e048c1d384c11fd11e8e0258ec489830b1c0868ff519f2202c3ed44a789be04341438079024620ac22683d52336128c10a84c1084d0ec603c806b01fa01841d84485966e01e21a1ca190223012c764407980f2216207ad1f310b902c67bb82b120c5021618e885080f304440588a2701ea01e47da887d010904460588111144e03d403c809b20ca419c82084a7096220a458e845a81630d0c03c8a27022203d404090671f6a4184058919704be1214832434380f2289c3d1811181ea0d0c41f40f581ea044243fc04b17451e8e82091f305861e8c88890608fe324bc3f880e290bb22c441d885c90fb173c7da40f580f203d41dc91b32082417c831886998ce3dda42ed06318763dda08dd05f2082418c1018e8081eb03d4088c0790136419207ac11b00f2289c80680f500f23ed428180fb232e0f5c8c78cf3050e113420085e70a6214e44608135122606dc0884177a1863d047c941119d02339c76a40f5874e01e41439041184601e40bb84df07b226641eb918f089a14dc29c80f520be418c74090670dca21247f68a211daa034c6738111140d129e4588ba30bb6012c7f68a211da905de24a8fed144205dc82f82c7094d202e4738b38894f418c76a8b3911be174a0bbc2c710b9046e03c811b0a064034143880a82371d5c03c84dd023640bc7d5902d203a40c481a874d058e21a208dc6b300f20a1c40584df02363f4c7ec84a702ed202e40583d8823701e443e8fed1442046c84b9095213242743728176823747cc16385fd17461f8c025811b1d7604fc722487d80a2125484b8a3121391dce6cb85710ee521d6143900c90d318a41b1486781f60f642cf842122d521963ab8f368e133fe4384907c90bb417c4e4906290b301e47954851877e43f21d8c56f0f0222d48ba84690761203e3148f368b3f001c0028503231e28748cb846905de15bc37f831e890b113424243b195ae167c40783b109e61322425c62916511e0e162878290930144059484580a20c74783458b8c52162c46948439932187a420c6290bb622c241fc079201920f6164878290670c74378483180a23caa415cb9717de1e3a409c0ed0081202e8c788131331201e3ce90dc8f8b0c7455246cb936a047c34f433f858a05ca03cc33f00f2289c2018a0b0dfa3c2a03cc757067e1f1403c833f17463c9c2588826867f1d5c19f429984120a64105451983ee0f0a19fc33f00a633e443186cb0c5a1462318c875044608241568ae8867f20ac1dc8035100e0ee4300807900a618c419f90828c63014c57482ad0d0a33e4431832511ca22f440b8da30446082400a86310d9618b4405907684c70ccc17a8262905b04fc1a2482b8d961f96315862d20f91196316908286af48ac2fe4085a32e20bc07d8503077219cc232808517321f9431c835714e60a2a414c81711ca18c61648cbb0c62368a413c04f00a63aba40fd21117451bfe29c858880f31d5c03c4495858e2e5a03cc07901371a2410a40798dfe01e404d84951e4d12464408acb0dca1d340bb8613092112561d38f371e6a18b424a850301f6463c50e828708022fdc15f869f1e660ac477e4495892a20ec7998f0b058e30ec77e48198e9a0d8a409c5df0901146628c8fc081371bfc03c84dd00a6026c406c7fb1745026e19280530136) (ReplayFast.packedGroup 6 0x2d41628093051602cc1728fbb1f6a18ac513811b1f821d3409781df025a3ef2097cfc102ca3e9207ac0b5058a024c14580b305ca04bc0ef817b01ea05ec0ef87e51746013c5108edd1e823ada0bdc1df00f201740bd412f858a289c08d832d039a41848338fed0e9a04ba0e6ca270fca0b144da8ba30446038c32040b58166405c05980b51f4d05ee6cb8ffd02f6137c1f6859b062a28dc6c681b7163102d6163809301660b9451391db016a0efc80a4165865a04be18e8c2e823730cc2d383d8816b404c513901903be3f84196812e812702d40498fb0816f154c42d4093816a01e40498b8d09be01ac05983b92012411482590410592289c3fd89c92366412205ac07901262e3426f806b01660b943ab84dd0236059416182650df201ac05a907f21064194316825a816b11e405a8b8d09be09941ed806b0c86027405b812300d6047416186e50aa630fc41a878b219a104c05841659f6a3ef47df8fb90e2e0b144e441239012417a08ecb6b20c5046e80690151f4e404480b87b90ce102de16191070d9226d42fe869f0f821dec3f190d3023a433c1b0828104c5024e0498fb10126411c049811b016e01e46c5904520960b240918213102220543ce88a111c6059482486e50c1e22c432286be82cb0bf45ce90408247089400a8e7c8237024c7f4825d208238b419b40b7812602cc804409381263eec0498fbf016e024c08d812302c901be3458d970ae23ff44b9874100dd05ee07e8d970ae2114c7fe4165858a3ef43ab817b025b3d047ae412380f2362c17e8fb91f6a2e743ce8bad002a39b208dc09301663e9a05bc0931f4a1d5c12e82ce812702cc0498079202641ec83980b720f2080c7438015023611b4558841d0ffa130c0e6411ba0c212c43ac8eda816f404c16180b705fa41843b987e5049e0bba05bcff3025a418402a84b10d363b6a049c079016e362c059811b202e41d400a8f8101263a2a08dc0b3016e05940918757023605ee1a4807882370b1c03c8d8b002a0bbc22c811a82470b1c3ab8122816f02cc3ab80b7202e3fdc841862905d902de0b280b30eae0b1c09180b702f6097603c846d00be10ac3fe8be3087a159418f851b09e62a820bdc17b20ce20cc7f640b7858e18ac05b87670e9a3fc41b18ff48247048c80c425b9e823e0205bc2c70c56441c4da88af0f821a7c17a87e121a60ccc3868cbb04ba096c3b38d83016d0efe7a08f6e85fb1f4c07e868500f215bc3c082fd0a8a451459043b1847a13ba0b2c07902ca0efc3b9834982f611b445a42ef8f822e8c869804f05de33445108ed885df288471f424f8fa603f434282fc82cb0ee40968165031a05ea096c68500f2017c2368ab909fa04b42ac84d10852167489a41658166093c806905f1fda16d445889b516b6089476a81651d01093e059824f05de1d9c7fb42ef858e2e847f88fe10cbe39d2176c2c30f89093e0598ba300aa19047f081658026454a059c079049e444c0b2904702ca3eec145816501660bbc830907b20f20b1c176804f14423b6a177c28b20c23fcc83d907900aa0b1c176d105030902ce127828b02ca41ec0ef90611fe601545d780b320f9093e03c845900f22da41278165208d093e0b2824f00f22da4830907b1f760b1c3ab87e5077e41e47a08f7c849f01e45b481651f7601e45b481650eae41847f9907d20f61f94419416582ca289c1278fbf05de3f02127c165144e093c03c8fa51f7e3f047dc828b0c523ed44578b850f82238c43088a509220ec47de4165944e0594176904d20960bbe11a861685db059451382ef051605ec07e904d208a412c82088af170a185c3e088e30f66088c452849120921a143e985e305da39f47078f7282cb289c177828b02ca077c510823522d20afc1a483d1a0ca1d6476f434982f6217430b85fd0ca23b820efc0fd100601e20b2ca2705de01e46c5801514420a2c0b280791b16005451082c7051605ec45788b10f8217f434f83bf11c61ed445288c50162077c1a486511db10efe2fe886100f20ec63e988370a890d263a684910c263dfc7078e8883bf077c0278ee085fb0bb42f142ef849e3fa4127807908b2289c7fb8fed02f60b1c378869f055a24bc0d786410d9d0bb627e84f300f20fbc2a2424f85161d5c12782cf82f63ed47d88fbf1f820c743a685510bad0a2e22c8078849f1d5c0bd824f2106419482580550aa2097c1df872684bf106c5ad8878849f1d5c0bd914f02f620cc3b3906683bf419c3678ee0833b10cc5e7841a82f7190c31591f282cb4194745907505e63b7a091c6292022405c40c901480f301e40918165059e3c7403c806b02463cc403c812302ca03ec0ef817b0a06443c2b5819d1e423d0c7588629009a1f320efc079059e03ec2818081105e167c8c78a1d049e0c7c2c4828b238a432c104419d80f2048c0b280fb0a06443c2b587131e6e18a418e8aa5115e0afc3fb857f036e05c429f919705de0a2c210825305fa28720bdc19d00f1059603c812300d63cc40918f27024605941d8817b1e1601e44a58f370b163c7a0b2c16502460ec478e416582ca048c79341658246097c03c806b1e6104be18e86290e061d346c681df025e20e40b2879682f7048c1d88f1d02463c9c091807900d61d5c0bd8f3104bf048c4328f0b063a18a409186f11e6908de3a68a3a83bf0b1c3a68b4507a2)) (q (ReplayFast.packedGroup 6 0x5ba26dc56f09a105c63fb90f702e113463428d291641133e6028ad682e344340b844cd87d21ecc430802700d2468a0b8c31d0a9e24ac155875b02e111ae094846a89971b8c13d44c9813e3cf2262c09f1d25130e0288da0875b28ac1d685fc8983027c7a3449589d612520a3c04b1dad02260448146894f0ef40c6448583a2061a23bd22d1f750bee2149046805b0bec01641f783ee468a074c0e914bd05de2b1848d02ed04ae3a1812a86970d2c68f447183a2097222fc3e30e761a8a17dc26f22fe0ca4239878502fa38bc17d402d805a2ac222dd1a320a5114e3fd904088933a3c771908905e64212214c6292099107e3f291f2865b2b14196441b827e294c45b44138b2215d2170c4e705c10fd60738013007d0fbe6958d9087db210c310402d80be11cc137802d0bd50efe27385f0819718a47fc402d819600b410e439f814e18f21b0c3610af10536168814d02650d8602f85e108e238e21a5c5dd0bce143c0ae4349a25e1b5a019c5390066055a127c0fb049d078e0f182a110350cf60b787f911f50cde29c8134866b06fc27b86de86670cf427c82d1026d0cb62dd8574865716542ba41d983b2231a18fc31d16862cf217ec4ed18010bd61de80fb23e90bbe0298649066a29ba0aac0fd0ade0552176c4ed09290b962ef85c10b92057212fc25f0db90b861f18c6e833f0a040cf42258096089211bc4ed046d01be3b9806e859f0f8428c428b88661ae2047c08f05150b262b784cd099e14a428b85c1116906761f1819c856f0ef43d0428b80be15bc0e88be90f01023e1de856f011e1e02131c4570ef9097e26f8c6e84bb018457e857317d1096e56f8afd089a10c44964253857e107a127c68905ba1414592422581a623ac3c54213858e14aa0f9d16d07860776226886307ea1cd20ecce37123106ee02f834b0ace10aa0cecb670bf9066e1f281c2828f437c0cd850d05ba2e1a08dc04f1d6d03d63168e8c81cb0b1c51940d9809e38fa066c67310462e62031c05d00c5030e01583b91d3e0634751406383a228fa01cc03900c64102060c09f2085018e01c841500f100e601c802b00ce00541dc8011009200ac6d0905c807310541dc802b00ce018c0f98039002a00440248ed724721b3a01cc03900c610541dc802b00ce0054008805d03e601247968ed7228e41bc162800080c7018c20a80c0807300ac03382870772036406681f30072077c76483b9228e1ee4061901881b300ac0338287077203640f980e500723b24808843311da136a072c3b90056019c0f9803901ca077c764901908660ada072c3b90056019c0f990171d923dbc21983c510be22ac5d78c7f2029036614380cd80c63f82061c54b086606745b1839e818300ac7f7403d83362b6416e803d22e1024e02e802b12320f6406481d91849018e031809320810006000811f030902ce18e81468127030404980630166033483180c3187a3ddc9179066819b0ee45d790670f52283483240c380c621a483240c180c621d2059c08120bd024e031802b20b9018e03180930166153404f83c701ca1e6a05bc00b002a039c12b892f119e02442249186816701e4049c063003200ac1dc8093010202cc23c8265171a0f6c26f88f9110e2214875806703760cac8da81650f5e2ebc8a38edd0aa63b7a059c0930a9a018c0158067037602cc31580e51db502ce2a68aac8127018c01583b9078e0204049847904ca2e341ed84df00ce02cc91c872320d2451c5d7843320de41b405b83c0816700ac13283db00ce00ac1e3811b0e45024e031802b17b200ac033805500560f1c367872280c731b403c8c6d00c60ee4015914724722e82031c159002a0ee4015806700220a1c03191b70071018e01c817304ae018a03cc02b208500e6807802b8126140c03c8ab90056030c01c8fec805700ac049850300f20a743e583d6807301e404980fb0772349406187570a062e3401c909d212e3b943148792807301e404980fb0b96140c5c680c30056084c3ab80d90772349450e83db007201e40498503171a1d5c07a8518807347cc2fe80b316863bda015c0c300f2024c07d85cb0a060ee4060802b05163fb403c809301f6172c3ab80390182030c2818b8d0516403482091f320ca02ce16280b3220d00e614583b900f2024c28180fb0b9603040158038818701e404987570a062e3406140398eae1a1433384cb11ee435c1e981dd150615fc0a48039019a0b82015c1d100ba035414e8a41029200ac1708379018d030e3f286fc8183024c28183d707b203ec03c83b9018200448d88033043a031409a40c18126140c1eb83d901f601e406080c3026a00f410e40d98eae024c07d850300f21a1433384cb0a6a435c0e880d88427024c281807907b2084c4178d51018a1612109c09301f6140c03c83d907ae266423b85e704a614e414e88c0813718ac80940938136024a101d065009e3b7a0efc04f1d9107360ca81f482f7485445b41778356063a0b2c45b1dc104be1568ac0825b013c367411b8866157a07ac7f5205e18a481a40b3863a05da049c093051641040598e2d009e3fa45108ed08167024c513828b101a4102049c07901662e3427e809308f2289c05acbcd0ede2952059c0b31f7e02cc05a809305160b0c83d90650c56289c07a81df04b641fa07ad08320f618ac7fb855104be12c476f40b381ea) (q (ReplayFast.packedGroup 6 0x33e45d1831300d61f9c91d4313a0a23dd482d80b307163faa0f9c5130ac2110428440b588da02d20b2c04b009205940f98643101e32ac377923a83e71c1c0f9873500d611b42a941f3a0a23ca48b78caa83d33dd422c8efc82cb17f4042c861078a223402580490862021451584591e5902165a79050804f02145138026810b02140b280f503d212f472241e981ea1264740416583d202140b2860883d3021401381e908a618220f4c609076611940f485cb0f2e25843518839080e43f4833831d1fd907a620f83b308ca0b140f487970f16258440b8313089a433c7b5812283d30ecc23282c507c6103c2e28f770c063ed40b8883518760ef402791b320c5021601381e91dc23b4471f85031d8a06bc1d98edf010a43f4757883900be1cda0f4c02703d239f40f9840b07663a2c1aa856f0f020ca421885851c950d5673a8b4314361ad20f9ce5f17460124025804d1c9639d407e856f011e39b416188d31e821a7c4da83151d120ab4111818f16420d5410241e9804e07a42818fe916b6218c42941e987c607a435885030092013424287370196205c1d983291fee15945d680a31fe107a63e680490339009e013809f03d2009c04f81f3247213ca160c0b90a2d07ce013809f1dae410c741809f000e002c3568fb701f23fbc026845e833f3b443ac9040804f009c0cf81e99dae3a0c1f186c91192103c026905d04b63fba0cfc027033e105474083bb228e3a2c2738695009231ea0cfc3e303e629e4637841522da232426f8fb5089a17140cf85ca82d714fc2188426816b018437c842a814711cc05a4027804e3b5c7bc907120863a0c1f180a31fde06540268b43063a05ac0e188391e0e0aac0db84df0ec63eda051ce8307c6410c7bc86c9247248ec1dd80610e6e028c41c85eb08e610f40ec8fb705860fbc2768c3b0a2e41b20b8d0d921a611745664027804e39f41f186cf03e6114a013c0270de2000c36e8eb71ece3e0c7ae8b61009a05c2013c0270dae03d41f1895b157631bc464859b089a137c2e2819f83e217bc0ec4027804e182471f402789e621fc3048e8d0006018429880270c1239b472581d10a320f7c1ee81e90d1e3734745873909ce0b1440b88e517be1b04867819f1b6907a667184d91d120ac45568f41167e151c2a082c103d114c675b8f830a6218b43148f771efa018400180a31eba1bf623985eb0df310f40ec45319cbe14c42918f76804f0ab4013831f0de21be473e83e303e51be606a86dd83e60f8c74686dd1c7d1bc62e58cf9111e175e25a85d71fda152c7fc431f9dae41c4821831f1fdd1b760598e748b631f5488140d59d6e3d9c18f8f82804f0ab42d886dd2472114c07a83e3004e19b415d82b901aa256c2cd466d8cda10541e1870b20cd009e1f181650b8a282c0c28ae9038610540138fb48dbb0ab403080a30dae410c741923b0e6e17ac2398839087a43340ec82c31f6d1b5e03080a30e6a11342398abb0815028e0518e831e5a051c22f40a38bf61cd48cc844d1576028a2d8c5b109e51a961f086a481ab01740e8892701aa0c9c1b9828d073a25e406344f38d92105427985188b631a7436440d581aa249c2d8832f000a074c2d484431bf91b3e3048e7c8d93182474146bf80c215bc2d98c0516a91ae643d85188d6b20e487e46af890a2e8a2dcc5c517450cae1c28191030e1dac19545878bbe16e42c346918d22029a356c73718b116d62da903e8d4b0f8c742458b8b163ca234ec5fd10c22ab429f83c5086216f421646918d021da43348663093e18cc00e86ac8ce3454c76045f38a1617cc31f466d823a420483690631dba148e219852286d30fa41b49141236917962f2903e8ccf0abc64c827a8cbf01248b5465d9d363c2a328c07b040d192683f921d03f23cca322cfcf217223fc85b41dd87c244540ee916c8c83434442d4589a0ea3cd42c490648c4b027c7db46219da62c74794461784e2076c06345e59e52416476982c50bc9184e0538cfd04e517c63b28719014e18ea2f2c04b00010a8615082468a3b029c28e45e3a2a63eca2f0c05d0b65175e438864b20cd173e3058f2e8b972cb43208fec8b8b209c3c88f2a8b6b410403590468b4f3f044898ff882ef0e8c0bb45358056356a242c59f0a69022607c8484807b00f404441df83be403205dc02b0175023e07c808e82ab01840aa459f80a21e8a1e4c055106100f686f803c80cf00ac033434f8d1e0d3a107c0fb0f9104e65ad857e815f4664568402789be0afc3c387ab119a44ec069859f0792009c012820f027a04e4057459f857e012c3c387ab01a60894673820f036e3314011408580a202122cec6750cba466a116c22d1805032e0658ff28a3721bc473851a8b371c5c7da446588ca41922cac04b1dbd03d607a8e8082f33d6c0bc8f4e8b17012c769458988a234122c2c04b14310a9e27682a71b1915fe43191148af313a4495456b9daa18ac76d4553901e3cc22a8cb3107db20941f6454d99321882095c75d025515163ca90408a6b1c4c78e453180c20672295c2690c4a3212294c6af10a50bbe22882ee84c7012c131451b89ce38742e28d548a2f1ea4837450d9dc218a476d45058e2a3632050c02701420f2a281c3e3116a1e04226843115c914063a4863889fb012c22f44f790a63a02279c3e31d0113be22b8acc89bb101c4ef416f8aa2) (ReplayFast.packedGroup 6 0xa059c02b002a058459d8624804304bc010802702de02cc06a8a27077600540be84851562067c19484c70c01067e065804d0a1905f600a8797102e20e46b2817d076611e483a417d980e0ecc156825881ab009c00a820f0f2e205c41c8d6501aa0eec00a820f116e1f540be894b20de077483a417d980e451c1568ff71f02440c76f40d5802a083c3cb8817107235948cc888f01aa0ab4603817d055a0a2c837819f23b90a2e1dd828b0c96077483b428b9ef20ac43d4906c82fb3fbc0ee8ff081ab22dc3ea86c301aa0c7c0d784b522061c547fc40b3825e008401380151da63fac02686311f6605f47f58ed31eea0eec00a809f01662ac482d91470bc905be0978021004e05bc14587cd004e005424282f5051a0914603917305861a3c25c42c3858601341d38edc85870e9c7fa428d809219c402680f31fe10a2e00a87cd041f1214558809f1dae01347f7416f825e008401380151da63fac02686311f6605bc0bed05105ea0ecc2f2416f825e009c00a809f156218842fe412f804e005401085cb0c62083c0978fb31f6a166c3688901080e3ee2097c20f0042009c097817d077a172c8cc857f18aa05ba132d0650c5641ea0bec0210b96009c107812f2332223c13284cb0516172c60382ad0d860c5420382e702fa041c1a790628517175c91c412f9eea3b4c8278cb91fd610cc3159055080e414c145868b0766416463390570eea1cf4097841685170e3c828420f8042172c3e6416f8b961e5c40b80151072359445b87f7041e0ab45518c071fe23dec76c907702de417a107c8b70faa1e5c41c818501aa0afc10782599fee118c841417d9dae4174145906a8293051c7964021804e00540108b3b00c20f740a483b501fa15bc3c08d8b0d7e11045f48399036a133a0a4c015167601840a4800323321e5c62c85fb1f6d000e32e85210006051a0a4c01516762ac431282c318b205cc430825504a205240378473065205f41b7825904e2433c1978815198e46920a4cddd15f901be04f923a8043009c00a83dd0042119c2e291990f2e205c41c8c591aca0524037857f1f7241d466b812280df0ecc232845d00dd052601085c507ba119c2658027002a0f7401085c50f2e20e440b8d65116e1f5462c824502d2301c221917304a20ab407c851f0d86052418a80a7057a074c34785a9001a0a3444444678b8a3b4c083904e8043009c00a8d8b07ba119c01084d1099607c4132804f20be2a3482e44d189960994027905f20ba0f848b68c6f0786113426f885b118e29048698aa689974664265847920bd132e431886f09ca12f620a90688043009c1ee80151b16119c60382ad0042110c1618ae904ca013c311905c88873ed42cd845d120100860b48251002a09148b98c071b1603e40e889270042110c61682bc88cf3b4c827804f0d350f7601383dd002a2cec2fe91531d822c747858ab11b1618921eec027002a119c1ee87cc88cf119c2e287cc88cf009c458883b002a454c1328467048a301c8b982ad05520c5425c89270c4a008225cc2bd0a320c2c5bb44678bfa2184436915309721f34365804f03e20afc82f8467148112e667d904e851b042409e891e8043017400a8011048a05a46038d3322e6029c0eb85a9064600841bb828d24160cb45628ccf031111e61f088c888bb009c203c245180e1aa41aa43f1817a1d421eec5cb1b1617121c5c06109b50d5600a8245180e45cc15e830d04f50ce61d980ae844b0f945e841fb979a2f4c30983ab04e507ce770804b1e6d07c63cf8fb483d3304442390cb04f5067e8418f8101663fda057c6370eba163c25c853309a902363418c62810b001400384e2804f023473e8085011a39f404680271cfe00ac7418e8d1cbe38fc0598e75015e01ac030840b0bfa1cd458e846d1c9502be74680f50a463a02046c027011a3b4481f819f00d600ac82184591e4e012c0fd8225143202bc226816a811b0234042c02703e200ac0f9806b1296021476b8edb1dbe11643f388071d5d02164a5802b08b20ce40fc8da1009607a479a82c5010907e6383906f03f23cb219cc94b00d61c0c22c8215175e19220f9c02b03e6099676b84151da907ce61e81f304ca013c10187e7107635cc5d780b084cb36840f9c02b0eb241720f8ced31eea1d6482783bb03e2416416281f315c602161588c3b030a021441c41f39da615b41da8feb009a2d0c3988839056243f482b8315228507c63ac8994838f07441dc826508f2071a05eccdb0179059641781f2811b009c0468ed31dc200ac76b81650f763b520b2c02b1dae01ac2868cd2811b009c0468165209a410481f804f0056410c67c854b15a10596046802702ca00ac65c8499209d0596046802702ca33e4447816717461f9c91c4167a0a2416c8d6904e82cb013c2e285cb20ba413c833816520ca0b140b3905f0672137c27583d71f6a0fc40f84339858a12cc44390d311be36d490086c10446132c8304165a0ba0ee451585fd083e1ea413280b107b619b2046c02702ca00ac81f8f7506721e5c40b88390766416416287311b6a43f461d82ad04460c542be90570412081407e80610ade0234590433980560124025804d1e523fac04780fd0ade3ecc19482c319563d04268905682cb0594821904d207e01ac22c8f27067207ec1a4910d044a3fa425a844d00c2474a0b2c1650627))))) (q (q (q (ReplayFast.packedGroup 6 0x7220b8c0af023a02ac07f835481d71a0c39e801f125e038c12b80eb144e18fc2cb82bb057208f426a80030bbe1d9421f8725091a15da057c0b7023a0d54055820d02e202bc0b3c73d125e038c12b81670c760ae415040af823a1a0c00b873d003e095c057833f082a41ba0b8ca270155059e39e80e304ae08ec31d823d0cfd042603d83b104e903ae39e892f01c6095c31d82b90cee091a05bd03f06aa02dc855811d015602dc73e83e3144e410c4ad83411f62412c08480eb208d0426379868309f61d7424782f70db6137c11181b081ff1cf412b86d2816f40fc1aa80ff208a0f842448f27016e039c8218a8d078645b47d88863089a24641e9919881ff41141b78e7c81d7113c55d40ab81d602ac65c85fd064a3ca2075c0ab20b60d5400b811d01d634cc0b880ab197203fc49782bb0a3a0ab402b90510a96027c0b383af110a0c542be87cf03ae207408540ff802e068c2f140eb81560d5402b8171002e047407580ff03ba039c05b892f04ae242c15d8a5f0006075c06480c7065a11ec1b981910bbe003c1fb82ca81ff015c08e820d01fe24bc07182bb057234ec1ce8293053e312c03740ff89623eca075c0ab19720d5408e80cf023a083449780e305760ae469d839d05f210c482981f71cfd02ae1aa80ab01fe079c85581090c5a03ac32b85ce83cf02ac1aa90ab01fe05c41aa8017021218b412b833f07661622084d0770b863cda07fc355015642ac1aa80ab016e03fc20a907081ff18b43dd80eb8cae41a2067c01703ba24bc12b82bb01fe000a055c17106aa0bd412980ab019e03ac1cb8f3681d718b407591791745033e1aa817105ea094c055801707c6033c53c8c6f09be03ac7e0825702e60afc6368a411ff103ae1f1854b235a079c387888708121b32067c057002e047469984b1125e095c7db82bb067e05cc28e906f057e076c34086f30db607b43b48381019e031c075847a81570f7407a8017023a3a34741854b1742027c25a8e750f6e221474584b1125e038c05587cf1cda0ab416d8109027a28921eece8d1c96182c741425385ea094c25e836f87c61b44207865284a703d41b78e8482e340fc1aa83dd2156114c17a904d1cfa410c5d0860b12b63fa48d68f271f62221c86c817104a62ff21eec4530cae411205bc3bd002e362c05b436f8d4a194a0b7c48d02dd0d5600090410002105482182f5874e04720eec2411a5d02861f2886d0f6602820b0c30f04090546029870e82730ac404f83c51bee218c29f87d91076054208ec11d03ba047407781390056410c08e8027002a027c55881611e4e130c7f44139823a04e40ee8f728273047409c81dd81de000209cc11d01de40fc08e83bb1da2009c00a81dd0272410c04f8ab11e4e451c02583eb209504e676883b51fd2020c09c836e83bb077408e82fb05ea0c4e34e904285eb3b4412685fd08622d0c3c08fe883bb40fc17a9043062604740ee835520890bd608e80ef05e90dbe1568c0720890bd61898015209204741d983552096411424b91151f62218c17a8b3b090a33e2189c11d01de009a08ec313125e038c18482bd06a60d1c12b811d20c63ddc82080b1002e0dbc82e83e707ba0fcc19f906487e7107c31f868708621bac39543e78c7e18ec2188673078a37dc82f870b0a7e319c833872b0d0e41921b7d04104ae005c19f820f876641920d1c3bd06dd047608e81a3082a3de20d1c11d0626019449780e304ae0ab418482bd06a60f9c316863f0862068c20a906c83470f1443187d90216217c4558697041e068a1eec257049a10c431f411d87ba0c4c00b811d04ae0ecc19f8f80823b0c4c032892f01c6095c1568309057a0d4c1f3862d0c7e10c41f98a2702390fce1e2886310be1f64455810b0d2e068c02a919887cf0c4c49780e306120af41a88257002e22c467c824d00921e921eec3dd082a410a1eec313005640fc1ee8f2708a245b455d83e11cfa42ac82243dd805640fc189801700ae24bc071825704460c2415e8351069e024473e80d110a60f8c8bd43d39c5a3fa21c7cc3d21450dbe07d8d2486c3019c3d8434f80ae2c5a05bc0b713110c7e1d58d8f05310c4e0008ed12082009c189904506aa151424c43138002009c01c903f2082156c76843119da601347f542f9865e19dc1cf42e799f2218c5b28ccb157a42b2162ced708664172161cff7009a3b7a146c0170ca10a2e11f83110cf2153212cc7612299083e02a8a1883f337e409d417d8dfa0ca42f584b70b2233ac1b0416f83a616a2097c54f1fd903fe02b80e704e203fa074c0e91d3903fe06381d714bd03a630490ac81ab186c8e440b39dd60be477740838b622d82040c373000501be02b801700f603a419740219e920d5c7274003865e01ec1d840018042009c01c806b00560ee400a80011dae3b6c0338ab10022058475780491d8a15ec1a482c51dc230f476f40018042009c01c802b002a01bc001820f0072005406a802b002a0f1c4a580b30102006401d863119f2223c43184b50966169407f8001058a41d46f18ff714320f0c1f38543010503fe05c8f3481ab00e40158ab108da1ff420e80ff0ad20fcc2b384f907a502ce3d38ab103f1000e0158015167602a405980030c6101be0108027007201ac01583b9078e005406a806f0022012418940d5804e008401c802b002a2e8c1078b3b08b2) (ReplayFast.packedGroup 6 0x231c4bc8c4a838f038c1d183ab073603e4013801904e609d40e381d1056e07b451282d50baa002463181e7124d07b607182b703a20e8c07c802700320c2c49382090012318c8a381e78e420d2a0e4c00120150716000900883773b7c8b28f348363165479a4195800240320b9c01718920e34146417187c61374351414180a20502085c04b0e2103c626c851502422782013c001004d028e1d983290aca028a01dc2ad030900c6839862920ed009e013803b00d600c407780f11cfe00c401380ef007603c40168e3f1c96012c085814b0d4a1ac20a5c06b01de03c43a78235055e09ec4d0853719320fe4362846114a9042e0138031007600b407780f11c9638fc02583bb074e1ea47418e8b09ce33e4677851b1d0900ee0138031050e102c6398031021608d401383bb050e102c8a38e87004e00c47458e891d0a2cdc74183ad0075042e0188027050e102c0778b370816009c0188d15000a001c71f8e891d0639f472f82b10bf61f6441d810b22060aa40c98e75062a15cc0c740f58bb20af201dce8b1d0a39fc3f68e82804f00c401d862b050e03d47438e7d1cbe01d4742814b1cfe2ebc61e8e891d1631fc01388dc829718ac74380751d0a289c7418171029501d6645868700e905c672f81710eee3a2439e868306721fb47454171857e189c5f08e8b09d20b74736414b8c563a1c5138e8322fe392c228821f046a3a140a5868716fe3a2a0b6c5d502cf0b5c053414b80a608543688e7e807700ec0184075991608d4341827b1342199a01dc2871d0100c60b3803b1cf605a4035900b00623c7c03a809f2212403c07e83b320123f84176901680eb01d4807806b201600c478f84031b3a190c0a5804900b6250c764912f10c60d2450c83c30e1e18bc21c843707be152444f414b87220444388407580623c7c1dd807508621e047f0855710721804342868b202a4064804846305623dba03ac39100d6402c0188f1f02220714665901107b642ca018c05f0bd60ca4239843102e2403c2b785651ede3f841b68ec9032a01d407d803080eb3f84026807501a22692018c3290ade3f841b68ec9009a3dbc0ca8565006214fc2f5843109ea052c09a81b702da1fcc87583c482e3017c39a4169a01a05a420a900e82d3403451387b882cf39ec809862b201a476c0b4900f00560ed42b6900b1fc247f4764804d02ce05c478f4167a01e15b40b341718ada098c50c84df0862443c005842c82d3027c809862b201a0eec8ed816915623c7c0b8900b08ae0e842739147202d05c6315900d013e1f9c3e88fe1156244bc78f4169a02618ac8068005002617ec76481690eaa3c7a0b4d0130c5640340028735089a004c76491db0bf6027c10c900b0f1a2d6c7d384711fc1059e0238c8082c707cc5d141519fc204147d3414f8bfe0e6c1bc837f070202dc064914d0dc21bd41c4412f87560a4c0a740af8a7e02ba08ec3e922c903fe4298e40819f19cc30381830a1d02e62a5812e8063017c0dd855906b5000601880ef000102ae00b81dd00f6459c0014079813e421a013c02b14563a0a000c001023a00c46398031004e01ac01582fb0625009e000802680ef10fc1bb9142804f01dc013801500620bd481f8ed12096410c273809f18f62ac40b140778062373408e406f80ee233202bc0fd059100c603c8f77023a0d5401880790156005c1b084b10d7602e2018c11d06aa24bc15c8257041a01e402b8169036202ac17a806f0d061cf400f80ff0ea2470c2cb8a6921fe072401884b1026e3d72037c0ab00f20d5412b805702d201bc20f8f7d1eea113c26b8e5e80df01e412b8169023a06c44978017174a2f545cc86d303d22f4c25186a1076e0fe43008ced001e09c49058769070604d4258833f1ec9015e1aa820d00f204740b380ab02a212c406780571eea05c4316806e82e310547cc406f9dfa114403740cf80f2083408e835502ce107c7be8f75089e01be6828f7a80af015c49782b90576038c0678d3b073a0a4c14f806f05f2312c2188f611cba1c5c0fb415181560d5412b801707660cfc03c8f808173005c0b880b91f0102ae7b9807980f24104055835504ae005c19f40ab80f2419405583b90f52047203cc355002e02ac1dc811d031a01e40a884b106c231b40b8870f0a96169a0b8c053146a23a47854151802e0ee408e802b02e20b0203cc11d06aa005c05583b9031a01e404f87b1209a3c9c2a5815082e300ac1b09178815f0c7419e40ab8156413c057820f02e205cc1aa80ab03ce04740d8820f015e24bc15682570d021bcc16d80b704761b6c0f687610b060e0c11e8fed20ce1dfc82e423d85b6016407c832a82e70d5400b8257015e0cfc055817309623f5a0b9c35501c6079c122811d041e02bc12b80ab002e1a0437984b102e63f3c73882bf07c6097a0f3c20f015e05c41aa8017015e095c08e820f015605cc15f81e720be41741f0809f18de0f0c26f885b10c622943ec84ac84771a043b486db0dc21bd435385f282cf03ac0b3420f86aa005c12b80af067e02ac10741e789623ed20b8c0ab06aa005c82e87b720c902de1bc88ee815f4104055c355002e047405580b7015e05c40d8873d003e038c12b823b0c7618fc2cb82450c32289c0c6833f14d213540e485df20b241ec745847b089e0f8c4e241c98ec20a8a0d8c0171a6601ec146820b047e)) (q (ReplayFast.packedGroup 6 0x5b631d816b8e860af2011c11d019e0eec04281a117c610ac2138ed7000a002c02f85692352081c8a385ed0c7a18fc111822f03c61d0c33f832f0bde0b5c2878137027a3cb4024802701a619340114085823a033c037816b000a0214216816d0e9d05ae10385ed0c7a08bc898411d800205bc024816b089a06ac807802b023906ae6d0811c82d700040b780490342403c387816b1431066e013845f201505be399806f02dd05b60f28b06823b009c55d900a819f2cdc0b6805b00be001401380cf02ce17b412a8165023a066c76b90691e5a0fa464191648337017c1dd91470092009c0cd8f2f1e6a0fa46398f3319060a120cdc0270f0e1e2c45b90eb21b2443427781831452414a0c1c789004d04768358049079e00142f680270e0212cc43184df07860c6c1ed83e307ae42c2067c001201e00040b6805f00920eec0678f1f0f1643648a3811d1b42402a08ec027023a115c30a903a823b2b3401340cf80020944013801902da01240058005077601ac8a3878b116e436487b910d0336029c3b280cf05320ab408e8183057e0de486686691402406a0c1c06b027604cc297850f030618d4254411d814e1d943a7837f06ea04743348633084a1ca2067c06b00be002c002806f0ce607ec067866308de31d45c9419b800a17540f38d17060905b639980ef077601bc0b6816f02ce00440ff821e830309e430e839b06fe07e20b7c001201e40247f085fb02fe1cd42ed900b08da3c7a0b3c2d102cd05b612a800702ae05b410f822109e209ac0b7809f0db105be0378485004e027c0b4c45f20a1059646184f1043d055e0008123813e403a085c0010152060204dc09b2019041e908900c80df042c0ab806f01f2048c0b4810704ae029c16b81d3026604f4689821f0446083a083c15700de009c00c810702ca08bc103808d0349059607c832f05ae074c6fe41078216041c07c802700320e940bb8743064218ec31f84a502c905a60858157020e01bc07c80270032230c61180a7091a0cbc0bb87430c7618fc33a816582ca005c225416584160d440b7844a8247042c0ab810700de03e40138019083e230c61180a7065e059400885ed04160ee41de812305760fec26c83e9138d05960ab810b083e230c0378c23065e029c0138165068e0d34102863b0c7e1b4c111866b0862048c1f4864123450596085841f00de055c46180a718460cbc0b28017020e03e40138019030e063c0ea8169073e164444c85750cca1984127876e82d3041c07c810b083e01bc0ab88c3014e308c1978165030e075400b80890b8a063c33586750ce6048c71a863f126e1d1c1028575044600ac0cd8cb882cb005c61381ab0c761f1c31f410b8216041c0ab80f90fa203bc037857315be05a412e917503a207540e981c70906059410a81e30c76309c38e818e838f308c246832f0e8618ec32c87288313117c013410b81f2055c08380ef0312071c015806b08b2154c286810b2475071e077802719563b4c7ba8643005a3ca402587110e0e0e2c0aa814b20ae40fc82c860d20a506260ab810701de009c281817f1dae48ec01684fd1e5905fe39f802682af041c00080270032055c07781c702fd0606013825b201505fe0ab80ef004e00048ed8afd0862096c80580a906863c7a0b7c089142105a600b80f904a209540b780a682af00040b4411d8be2198a083c00100c204740c4870300ba0164024800d00de03e40ac8f6f19f21e1c44787cf02ae451c0bf8a27201e1c3c25989550b4a137c0c0856b04ca041c50c84e11b4a10e421b85548303451c01380190ce618040f4828b0be231dc09b417f831a06220abc00100c20474804802703120124002806f01f2006414c82ad030a1b0c15f831502ae007c8a191c3030204ca0abc299063e0af41239172823b01640308049000a17b408e8223045e055c15f82dd05ae05b4278820b126e0ab415d835306a20d1c31d866b1ace19d40bf8431004e006466d8999004e086435190528433066c82c88b7030a22ac5c4908c8337009c1f2890482ff016403081311c6a062a0abc11d045e00142f6805d00c2012403780f9004e00640ab83050266137c0c081d502fe074c05384f104160d4c31f863b1ace19d4110865b10021ca4091919b033632e20abc11d00b20184002806f01f2009c00c815719b614bc09d81d30529083e013856b11ae034c01187ad0ba504760028d1480df01bc1188cc880df01bc02c80052352092402e80610002047478f41e786160c3c104411da01a3b2401384330b5501be000802700de088c11883090606090c187892f041e079c78f811d1d920da4808411d925e00040138ecd023a40b20f3c06f061224bc118800103cd083e07c8a2480df0004071806f1992079e013801907560e6c07c8ec9041e476c13a8adf04ba079c22681b719ce3c7a107c0270032071e03586fd20163c7c28181110e22403a037c001199201bc0c4c7b9201901be013800101c633241d58019038e079c03781b71e3e06240f6ca27201d06260ef900d004e3b2445b8ce7221a104425a406f804e00641d580e31992071c0f3800103be0e8c0c48193036a16844d391ab0c7218fc7fe824900de19cc807802719f21054431831b205901be0ef802711ae15ac069806e831303e407183a30b5206243908c6303d907ce1808c2c83db08242ea8c2c83cf) (q (ReplayFast.packedGroup 6 0x17c018802700463ca47d9903f1fd63b4c82c81b9058e339c0bd8495089a137c039905080630014072805f00920eec8a380ef004e289c68a822303761dc476b91651e5900a6037803b004600c401680291f6640fc7f5905b1e522b24424905107664162014c06f007600c401680ef008e009c00c80291d8a3c7406985d30f5a062400285ed1a2a335449a402980de00ec018802d077618040778047004e117c0778047004e001468a822301ca00a421a8ed08053008c0148ee1035e3b047578c4d054e3b5c3448ede8053008c01387970f1620e43d681c322ca00a479b8f0b063a044c155403181de011c01180271956032c23b850d0f161e640c4800500be17b42a9803101a60f940a08bcb09fd011e242802d033d00ee037803b008e042c0928cab005a03bc2c541258092009c0778125005a140c0bf923a824b012401180270cba0f8c2818b530291042e1dd8027076a2bf4218914704b6008c7d990591b864142023c0cf209e011c0728a2714f24172023ccb908a6033c072804709da089c16382a710d6238c2fb906681cb0f8c013404788ca0ecc91c895b004d00ee013803b008e32e41f180cf03862c24276923907661192067c0231f69011e01d8a270046009c827905d07c62c247da403b80c20eec03780e5008e042c655879719f220e4431803b0296033c2fd81248077416c0118fb3074e1ea4828803b20b10496218878120a1011e0238afc81cb01841dd802301ca0ed457e8431228e042c7e190871b86423a085c06103110396013842908be16d2037c06f032a0394085800100c2066a085c06f032a0394000900920163f843cb8cf91072223c085800100463e9c80c86050af2363480783b3202d0396000806b23b630f4015900f0046009c8048fa7202e03947b7410b87760004011815118aa403a037c001201a01240008023021640240378d11088a329408ec151201d01be085800100dd042e00091db00d6008c7d3900b023a3f8409281111e3e11cc19488b50a7e042c807412580022f8c22291fd089a1e0429f8dd3201d0476000804d11660db4764410b8002008c0138fa71702402a037c1111d923c7c026810b1fc10146015901e807714145174023804e008c028806f1fda00ec000900d023a413c1f1812507922cb48ca81a320ca0d0482e41258a52009a08ec03b00a2008c000900d00de3fb4015905d0136130c795409ba2262da202dc05b081e009a02dc171004d014602d802b0c5a008c0378027144e3fe40288cb880b710540378fef00aa016c000900e80b7008c91c803b004e01d43c4906880a30154294403b8046014401d80fb013e417201dc06f00461514000809b00b60afc0b381250b96047411a803b04090496011800101360b5c0b3841f002e05cc098411d80a2008c0c1905e80b7008c000809b1ab2008c000809b22d2107c08e805b074a049208ec0230002026c037802700320944053811d04d6060208ec0230002442c04d405b8046000404d802700321fa404240518046107c3158001004601bc04d86ab00aa01445d7868320aa322c368907280a301bc35580230002026c3158f7d00a241e41588ac11db6005c12b813080a31514011c0510092009c011805b00d633e4431800b000a00048ed85ed1a2a00c40f1822304620fa48d18345086204f45c1839e80b701440248005023a17b402d8161086233e4431813480b7009c028805f000a008c02d8553195614341f1916502cb088c68a4161829a095438f4135804e1a8c067411d80a2012401380010a52402a028c0ef023a10b4028802300d614fc03781351fd63b4c7ba857d07fd04d6028811d0bd601bc2428188823b009c028806f0862111408e802d026a0f8c1e0886300023f845ad8ec8826b04740288023004e0064222817d014610c4035806f019e218c1888cf8823b1114218806f090a2862067c45b004d0146011811d195600ac91d806f0196033c2a980510e210476013802300de0474215844d159a21bc0778134823b009c1f1802300de0582067c02300de009c067802b19560f8c08e8161886211141e08863026b032c5ad850c823b008c01380cf005632ac21d842a819f008c91d845902fe32aa042c133027637e41858160804731cc08e80cf077601bc011806b005a230c3a7914701de01d404281350862009c242845f02ca3d347a58f391e92183477f41658b3e28620a6cc2311860cbc1688164826b18fc38d842c810b308c00280492352082c1978047126d008e042811d0046033c09880050e6904c68d4820b0bda363c15e81258e8635c2042c11d019e0214003816c810b0214210843d023a0eec01184af228e03bc067806f004e006426c82e50ace049427c84590dfe0f5a092c02700320b942418135018a35441fd822105a204c409286fb0a7904d60138019029a04d4296852f0bf204cc0b782d7034104d60a68027003204d409d853915660b5c708816f03430694898835d065d05be3738a3e804701bc011816f1fde15b407d84bb034105be011844502de10843998ed7009a047406781ab02db46a410582070bda08bc898816c8357111476b8421089a009c003816908b211a4796856719ce13e40db833707ad05be0118445023a068476b804d02de17b4002859902d305a4013416f804610f40138019233611140d08431004e3b5c026801905cd) (ReplayFast.packedGroup 6 0x1f440248b1f0f123cba06ac0230056334c79e4097846a0072023c047002e016a023c0231e52006c34780090bda011c45787c111c622947978f311e6a124479b401d803a087a023c5ed03c6025c16982d9014e36cc0234097843e08c4686822104f20e0410f822b012e1b1c1c983d6812f3434110827907022cc40f180970dbe0f54283812922ba140204bc1e3050e0884598827907021b7c19a8297080237a42f485008117008c5e88f3480e71fa418c405b804616e200dc0230772451c004868f003600ac14385fd00b628ac01183571ca5016e0158a2b1ea5008611884f1014e0d7200ec21d06f209e412881a4803708d48b48d5105120de40394009812e3ca4011801d1e66006c004823504460a1c01083b3039e016c7298ad31c8d016e0e7805b1e063d4c78a80d505623cfa02dc02300b50086011801b001208d4111828700423d6472c805b87ca036a010c023003a002411a8f3304460a1c0108e5510f62f42010c023003a3ccc0048223044a002411a8f2e803b002411a8223012e0a1c1d3801d055a0aec0a684f111e604dc02d8e551e063d647a98f3f00423c5202dc08b1eaa3964782805b1e31022e3f68e531e023cf40458f12826f3d1c7278eff1e723c3c7a68021827e13ac04d401d8012006c0a083a7046a025c1438021003a39547ac82e11ea500760118287001208d400d8141074e088c43d801d1ca6036e06d844d17b61d4a00ec023001208d4143887b003a293409b414184621ea434885cc826f008c0e58f18803b008c00d8009029a230c1108b2704aa10c45c5401b8046002411a8231012e0a1c136821709e2029c00d820b000e318c0a086850e8a18fc31d84310cea007489091c30b2e29a40108137164e39547a9895b1e290506004823104da006c11a8287012e0fec1118f3302820ecc26c8f2f00523ce47278eff056231f20a0c023014e3ccc45787c1115a22ac45290eb028205443078bd10dca19ac1cf863b08621cbc34982b505622c9c77f401b80460024118826d014e13c411a8223012e0a1c1a982bb0c763ccc335801b0f8222b445290eb0282183c0a8cf4910a639520a0cf4d222a3d6200dc009046209b405384f106a618ec3358235045e088c04b82870766050428884c10036002c2e2809f01963d4a0a0c009040208c413680a709e20d4c31d865b042e0aec11a914d0bfe0394008401b9c961e2c4528f2f07ca1842004d1c7028205443d48009040e082400d821c82a305440a0816104a20cea0b0c205127e0af20a8c14115b20ecc071809704aa45cc1028005000e0ab449b87df068e087c15f8151045a061a0a8c4851e5a22dc0c2910d1e7247247864141a38e05040a88c8b0a5609ec15789a11932029c130832e82a3087c01191c701c6050410e826902a200140038c6302c20e8c12a8261040a29746d989370fbe19d46d5868d0d5e063c45a8e3482c3053419380cd0b52300c2ee85bf174d05468b985d5065d033601186ae812f008c0668215184601ac0158141050e058400b892f01c6054411182211116466c0cb86630cd6025c34687c1037e1b5445288e107ae01241ed861102d9025e0b0892f028203341438c2304ae0ff400b806b02e60aec4618097086205c20bcc0230abd05c60118017005605c452f804902da07dc58f4171802e00ac1dc803b00b202ec264416d804600ac0bc8f5282d308c449f820482c301ac0118eaf025a3caa066c06b046a0ba46a8827b01c6033413689a1014d05460718257125e0a1c13684f1071a24dc6d984471b56466a0a0ca2702823cb20a5c0230f8105060118cd300ea0a1c0118a270d72049414380750041049679481251e5a04c409a83e307c239641ca8f58826b008c28c413180462132092d14712961bb41438f3100460fec13e887b138a113c06e83571ca1042e01188ac820b008c40f40e5804616f2069c0230bf9033e2e287968197008c079408b858e022a05cc4ed058e0fba04dc2c70fb901ce13c867d0c3d01be143824e80b70f9435e402180460082018c023158d00a601182ce804f2e8c011c029004e100c01183bd0056315465c4023804600c402d8029004e18b4838905117b2410c5d78c3d00ea41b48378b69058e45e43ff8f78804700c401480231f6600ac7db405b80520004805802b201e00c620a80268053016c013c06f005200c40158c3d0046009c7da904120ca417416384eb08463dda037c029006200ac61e802308b203bc037904b208601cc2498fb080df00a4018802b01de116461e802300de01ce24281b10cba052457e84311b8501be0158baf187a008c037879710723684837906d058e30ec7bc406f805636847db4031805200c403582fb00d600ac07784590aa601bc01184772476041406580610e2101be025850c806300a4037803108a500ee02c91b8806300ac91c841f0772026c0338da1009246e42e24029807600a47f680311972114c06780e500e60a9c23283b324722bb405c906680e70c748334031944e008c014803b00623fb2023c2090416095427840319f6a4104082905c805300ec0378029004e011c1dd9147004600c47f48fa51fee0b1c1f186031ecd00c6013804700620eec8a380ef00460624161804d042213b41f18ed117fa0a9c1638ea710d5011e01880ef00460c447d9903f1fd60414513816880630eec8a380ef0092)))) (q (q (ReplayFast.packedGroup 6 0x10e01186088083013401340378096009a00cc5d10635004e01181df1745000e0018988801b004c0088003802600641dd83b9077a0a1c000800307360bac12081e7234e07748d283f509b20c342928f1f133a25344c689e50502149c114882123f202040a2400380020ef414383b90776010c00180910a2a04840208f1f001a0ea41bf803704fa172404a403787720eec4ec866901e1003600083bd050e010478f83b900860244090851500063e9c009897f001a276405680a5133e24ec1bc89b1021e253c01b820902022782006c04300820ee41dd801319da003423e86e9102500361dc83bb008233b41de8043012214541438001024225fc0018fa7001e17fc00685bb0b8e27ac04c83711362043c0a9894e80830ee402183bd050e000404881210a2a000c00785ff001a0eec020827107020dfc1b98125013a16ec04c89ea813b0ee402183bd050e000404881210a2a3e9c0738003019a26c4020837f12fe043c4a78271024a0eec2d6847a8083039c00180cd013a0ee402183bd050e000404881210a2a019400c90f5133e037c32180408123000c021800d0122039c05580c703ae0352055c09101ce000c06680430bfe0ee400683bb04e20e040a781250dc2091456283b7158502562c6847c812300041de82871e3e0eec1dc80431f4e0206807900b0ef24032001c04300020ef4143800f0bfe0ee40068013015601ec00180eb012a082c1a880dd05be10bc0c3811d2011010e1de8287001a004c00c810d00860204055828d00f6000c0758095048a082c1988c5106a21bec26c8091133a26f44c989e5006e0d7c13f8317129902060008287008602041dd8107004d02663968191189d020600780e703b6033409d80d70a5e04ca021c00d0086039c0408617012b004c03d8003019e082a040c043024a01041dd83b90086049456280e7013a0004143800f002601940938081019a0e041b9813b02860edc243849b093e2b0c646824502b2025480883e1201502564e5893113a226dc4ba828f0b6e0382040c2870211010e000828707720eec78f8043010209f413b80f1012a266c07980f50c164062040c043077a17fc00683bb0026020407680ab051a01ec00180eb048a082c1a880b70b0e104c04c40ed8bfe0ee41dd82db0ed21b843348663035a1d7a075c01300f6457c00140b78102010c00083bd050e003c00683bb002602dc055807b0006082c1a88128816f17fc16d87690dc20e1433481d3025d02060218001077a0a1c78f800f0bfe00341dd8c510102000c1c0837f05b61b8428580b7032204bc62789db1302029449e838701c502de1de800f001a0eec12585750352061a021c5ff01d61d7405b808100861cb205bc0eb0eba0ee41dd80b702ea19a447e863708fa0d340d684bf000503ae0118001050e3c7c1dc83bb04fa09dc078899b01ea3414855901081030a1c62880808087008c29f83bb050e000478f81070772010c05b827d01e2266c53780f2816f0ee41dd875d02ea19a42dd847c80870eec143800f0bfe004c13b8c510eba000c39280b705b606cc2c9811501da213c021824501d64532094c18f025104be1dc800d0776004c285847d0bd2128424d885481bf0ef41dc8515024224ec4d8828301be0d9432387c2824f0ee400683bb06fe049c06285c90332265c23e4129989e036a020c3b9077609f40738ac5001a004c06385c908f617bc24d849d191a312c0204125850e003400980e721ea03241bf82750522246409740f588fe4092079c581205d03c6078902108aa4092078c45708a240ba06ec3bd077203c206dc3bd09b2278a06bc3bd001e0ee400680c90276170428740d5877a17fc1dc800d01ce035c06380cd03c20702067c351069d0336006837906f6031a04ac3bd201d022e0118cd280fb08d48b483ed1aa1011e4cc8e310a69006e12a80a7036a342410d837f03de16a2004c01b00120e9c799403d91b6466c24085df0b46266200dcf2d0046334c794801b002e00247998f2d004e00f46e685c4807b005c0d882e1050e392a00dc02700920a1c00d822f046a00f412b804708620ff404a404780462c9c797403d804601242e280f31e5d006e02480e30b8a032c2f68f2e80131a3c00482331752462c07180f48013392c011803d00360f8c2fe886d0796113400480ef116a1aba004c0230036011c1f1803d0bfa21b41e5807d00de0f1c00480dd0b72038c111808a80fb008c00d8047007a00241f185fd10da0f2c1e6844d09be0334067807c819b03bc45a80cc819f008c01e80470bfa21b400d82270f8222941e3800901ba263c79a8689019e24bc07182ad044611d434f407d9e223c543828f16808f0024347803d00fa011c725407d846a01bc03e4047803608d4071803d0012011c7988a2701aa008c26b88af019a113422788e3116a3cec78882fd1ea103560118162808f008c01e823501c61a243a785b8807b0a1c00d8009008e00f203ec21d047215448b440478046006c1e38009024a22bc2fe910d11c6218479691c907860f6c43d83e31c2208d47238e5b0dc62b641df8e58807b008c3048e5680371a3c0048f290056006c04b81e3008e03bc01e8005000e166406a863d0c7601f46d7834d06b2063c06640d584a207fc10e8d0b043d00f679480470e9e002400d82870d1e025c015868d007a035401580670176) (q (ReplayFast.packedGroup 6 0x849118624805f00047d340218042027c0058007005e02ec7d9402f9f8a00ac7e14021800247ac88480070bda042c87591eb222a446200fc7ad029500760008039003e019c017801d0776451c010901515fa10c456f8421027204c47b84021800200e400f8c7300cd007e017801d078e007c010803f0dda451c09883d0807300741e381c5004200fc14380c7021604d487583e301fe10cc748401d800200e48048001007200bc00f8021046a1bb403a818d007a2b7c01f846d003900f601e87590116421201ec08b1dc500be000801f007a00e401782351916289c03a80210d06421c00e8ee708b2033c849403d944e410c1e3801f007a1bb46458a2700ea451c0108683007e016411a83c71aa2011c2f69169000a01442f7867b012901461ca80f700b645a415f837904f2076406482e3036e268470883db00a2089c276806c80b7010c7504051808639ca023c39504fa01740629169008a11ec2ef85c105e233c470840458cf604644e1403f803e322c3418059004208d41ca857315be2bf421080870c6a081c1028007127e254452e808c807b000403383b5201d00be000900b0072014200fc02f078e007c0008039201100be00f81c90002007c017806715aa4042017c01f2011008e78f8111004d007e0ac820d007a003c07e80f9228e0084038802f008e007c003809f00b63b5c0118ba909a608cc8c58249057a079c01f804501a20f6c327905c8047008c1f0855b0c89016e03f8b6c808f03f401c8078805f00f407e800702b20a1c5d7802f1a2a1314111809f17ce0e3c49990a0807b01c4010803d074e007e00f810c807b00f40158046807b0a1c01e80770042083403e8092808f00f402d825500ee01640108287008e0cbc039821d03fe197c0134073805e00841bc826b043e00241118e7d1da241041b49044808f0a1c12a8231163601cc68a8047000a17bc2d48117233500f602c848d04620a1c0548215007a087438e86390b3a206a054c021050e083404980978d4a04d2049c0390891016e03b84d300b601f601380210406171403e814b21b207c4352822680ff424c2ad909e80b7134c010820d007201fc31e844903c62da402d407f841a00e4218803d21120ad40bc407780b200848a38687022a0eec03b407d8042232c02e81d10ae602242d48c2704aa03aa00dcccf0036081203bc2550e860c84087405984a208bc0d2402180b2095c00b80e3125e134c08086b7235208bc2468077057a0e640d388e1004202246b3917f05c61a1c095407781c608bc00b82570d6e01fa033d00d082a019c253900e80cf019c01c81ed0262009c0639017081a036c8a340678a7e15c4055900e807301dc61e806700e201dc01c802f201a01f4049844d012e013c21983c510e6027204bc02b082a3b3a049c02b0772024c15983d507b212ac3de407da01a4824013407182122bf2033c07700ce0ee401d406780ee00bc0158122805f00bc033803d987a2ebc1dc803b007a08d403a9169012e0a2402e80a91816187c1b3844b0c6a05dc0b4807c807b0ee401d82871bd2126c01e83a504aa1d0c190863b1ace19640358e350e5100f661e83b900760a1c6f48baf134e00f4030857308b201ac2b08469031e007456b8333045e123201ecde909360ee466d8e35080214d44cc814d159e11aa017cc3d077218045d787f1005e05a431f863d0e86309c38e871b00fa062c0f180f105f100be5d787f1187a094412a80b3007a32fc03a9169012e35442f682bf0512017470883db005e024c06285a9062a0aac32a8838807b2ebc3f88afd007a01c2059c0f900e500f60158255187a0a1c5d7870300ce01cc02385ef007a0afc05e80b3015902f6015811b017a3af47cf8f611f2a10cc6e140bd805602f406187891cd603d473240c3819e3ad205ece691f3a0bcc75f40b380560ac404580c31df20bcc862407195fa0a1c5d780b300e20ac485e80d71d3102ce73180d71f2101c60158255175e1fc426c8afd187a0a1c0338073008e03cc2f385ef036a0a6c01e82cd15c2305c0388a2c807b466c1dc821f044207fc2788dab232635ec01e407384aa0a1c0b3821f046201ca03bd00b00ee042457e904e810f08d44e180870c3d02365f4818f0b92309c31d808d0e52196417f408d86461ca41be8cf480ef100c08380b3003f1a0c645873d003e0e9c1288257017a02345d58c49014e123403b87250ac61d843b281eb0bde1352059c107016635448b48379014e0c1c70883db026902ce083825704aa094408a80c708663bb475c82b1016504560df821f0462045427841078eb2041a08ac68705b20962087c0eb0e5504361f8801e820f041c084c431018d01fe341873d02e601fc39287651acd041e080863f144e3ba4269809f1c86041c06b8eea820f1adc64580050e3a1c6c20241018ea2005c497863f235205aa07acb2309d60b1c5f08e6681e73bd47798ef71dca3b0c5918ef081e30e641bd87e881db215c01340eb8c7e18ec2528e3481d32c140b940e7809a0732070c315031e06440c981b703ea0a9420d4023804603a2059c0230165037e011819c81bb008c17740d780460d5a06ac0230d31033e011812c819b008c1b140c78046093205bc0231e8102b6011869e8157008c55640a5804622ba04ec023083102660118aa4812b33c430f40918056402a040c0231161) (ReplayFast.packedGroup 6 0x45a46a887ef06f2116413c400b80063b5c000900f20ba002c179804f20d2233445b916910ee1f8415f809d17da364200cc08b000f000c003904f20a2029488688711fd600743dd905a800f000c8288007003201847f54019986a034a003c0ef02b2001a009c6ed0f5100461e48a351fd9002e00182c480130afc05b40078622009a001c02b002607240098a270056416c81f80070afa3fac0019053014a43dc23182ad1752035c73f4003800600ac11a916901c60afc0b38ed31eea0aac1028839055a1f5c8814007802600ac81f83bd00763b4c0058015000e00dc004400b8056004c81f8003077a00ec7698b3b0eb2413a003c00500060ef401d8a2703a2004400c801b02ce0b4416b820500ba16bc2ae80070015006e0e88005043601b41358255064e019a00cc00503fe05bc0364013802600cc001806f077a0064010801b004600c4352802d00be023c513817901be10c47438e3f1d1a3a2c72f8e75015e10b2016c0d310c21a9427b91b5222a3b62011c0130066000c00c801b144e0ef401083a716262f948bf826f005a1a9415f806301a602b404c8861016246d40d74019802600cc004820d077a00bc01380490096003c00b85c501963b62009c0330032000c00081950046068c00940238002041200cc00101de00640114031802a00c40074033807241040778ed10066113445a80411fd100ce0008033201100e6000900900660004804844d089e11448238009074e2f948bf826f0766412411a82bf0cd2412c822874b019900ce55d88051cfa0e548224031802a08cc10391730412059c10d8057017e01c200cc3bd004200040098019002a000402f80df1cf500be00d802f008639ea017c3bd002a00a6072800e8037000c8b482bf046a059c02a82048023000c8b482d70bda005c00283950472074415b80590aba004414e803f006614ec7084011805617e402281bc8007000c00880170bda000c01c83bd0022008400480ef00361224014905e8037000c01c82870d490046013805300720124026805b0062032c00d80490022000c01c802f090a3fe47f88ff7005a0e542768ff31cea084c7b3405b80a6013c1de85cb0b8a01d400a8e81008600e2029c0531db200a401c4053800600e41ca80431c7d00e601580391da603bc01c802700560ef4769904f0042014c794405784ce09ac19740398072009c0158049009e004482740398072019401580ed209d00e6015806500720c447ba805702aa416202bc02b005e1acc1638057016e1a1482b40398056000c0178797107200e4030856f050e39fc0aa90591b1a01cc7ba403980561e5c41c802f0afa363482c80318d121d3a001c001077a000c62a90188007016c8098039005e024400187030766405c27680312022028c011405b8122000c01780790e060ecc80b8b4d046e113430288b51fc100e60778003800600ac0e44003800200bc01c80431cf6000c8068f1f00b61a2437b901680b7000c78f805b201900e60008012805f00bc7da807701de00e203bc07700be01ec06f8e6c80f7000400a8c091f4d01e659b9018805f00bc14380771cda0f8c55d8027081205e203bc02b1f65006e0848780800f001c00d4075800e464a039c00701c101c600381f2801b001c006403b800e00ea036c0070109019e00385a880bb001c2f0405b800e037202cc0070b6500fe003815c806b001c1b54021800e349200fc0070f6100660038ab08023001c2714003800e000a007c0070021002e02e8088800f027c00080590032016c005803f001e007c00385ed050e010c742401f803e0f84010868900da088c01a828701a602047448b431c7e44bc0748e4a806b02dc0a582bf21b2229424583cc8043008406a82871d15007e00f82ad0069007e01080070412088c00f4035804204fc01380810fb220ec0af8102801f00fc02c80190016016c01080fd000e003c0338209055a01c4039803501021f6471d407380ce001c10482ad01fa3fdc010800709da2bcc5bd809a80e3001c2f68021200e13b4579809b07b604f409f85f51ced019e00385ed004203f411980671cee401c65480b880cf08cc111802101fa00d400fc01f225900d60338e78801f0164007803480db001c68a403f80b203f401f8f6680ab0ab4056403f80b6016400c800b007e0c7400385ed00420a1c7bd8e5f07ca0a9c1d98f80807f289c7c1400b9ede016402a800b007e2dc2005c0191cf601b400580cb202101b65b88245180e0ab407180831d91015602c801901fa01547f083e31d920084003804d01ce047c416405580322dc412b83e30042001c1038223105a0154077900c80b7009c02c805b00b203f41e9405b81fa3fa402680ef1da100660158f75005600840038019055a402c2f682091752414c1118aab1cfd0066015900b0056001c2f6905300420064468405982ae1b6400385ed00b60a1c8288e8320d201641058209044608c401380d3014213347968ed7160a01ea02cc6d920a20a1c00385ed0d4a41a48218e83055a01641038223004200c405680d3022619ba02dc6d920a241bc02d802100cf13b4018405b800e056a02cc1fd043e296410e4051a2f203a476b40478102052467c403fa01a015401340218002008407d809f201e008407d80c1050e00fc00385ed012d00fe04f802101f61e9a01ecd1302e500e632e80268043))) (q (ReplayFast.packedGroup 3 0x447418f790012035c8344009801245a2008c00300020a1c807400b80060004807828700060004807801120d217b400b804700060004807800b002241a411a916905ae08e46a88057014e0982008c02700060004807800b002241740279179007a3b5a008c003009203bc76b8147009a3cb47f780b50196001a005c0031d06410c7db800b000e0f8c7bc80b920de009c0088dcd20b900460018001201e004c83482f300a1002e0018f790006000480783b91f6e3a0c0058017003e00d401d85ed002241a40b287be8017000c7418fb7027e00048078ed70016006c83483e90296009c0bc87ad00d2009200dc06b0026) (q (ReplayFast.packedGroup 1 0x124007800d0776077a002c3b90052000e0018019002e00540028003026a031c055802707c610c429f80d9085a3a02001c0030002403c821800b20da) (ReplayFast.packedGroup 0 0x8009000a001c00181350d4a0f8c2f68e7a80130a1c0008003004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36224 : (runProg 6 (evenMask 217) (s36224,get4 s36224 0) p36224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h42 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u82 Z2555 82) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36224 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3455,Z7454,(R u1 Z13 1)⟩,⟨(R u82 Z923 82),Z4739,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1870 u98 98),Z5577,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z6570,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z281,Z3680,(R (R Z7686 u21 21) u85 85),Z281⟩,⟨(R u32 Z1206 32),(R Z4995 u42 42),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2027,Z5762,Z2027,Z2027⟩,⟨(R u113 Z2921 113),(R (R Z6821 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z3872,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5152,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨Z3104,(R Z7046 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z659,Z4236,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5309,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,(R (R Z6302 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3514,Z7597,Z161⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4798,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1901,(R Z5637 u42 42),Z1901,Z1901⟩,⟨(R (R Z2677 u114 114) u115 115),Z6632,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z304,Z3759,(R Z7715 u89 89),Z304⟩,⟨(R u96 Z1245 96),Z5053,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z5801 u42 42),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,Z6867,Z2979,Z2979⟩⟩,⟨⟨Z541,Z3976,Z541,Z541⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,(R Z7096 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z694,Z4405,Z694,Z694⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R Z6406 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,(R Z7282 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3572,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z189 u67 67)⟩,⟨(R u82 Z1029 82),Z4868,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u118 Z1958 118),(R Z5687 u42 42),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6720 u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z341,Z3806,Z7807,Z341⟩,⟨Z1371,Z5071,Z1371,Z1371⟩,⟨Z2121,Z5856,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6920 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4057,Z568,Z568⟩,⟨(R u32 Z1533 32),Z5241,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,(R Z6184 u74 74),Z2301,Z2301⟩,⟨(R u118 Z3192 118),(R Z7124 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z739,Z4548,Z739,Z739⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z5493 u42 42),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R (R Z7342 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3639,(R (R Z7663 u21 21) u85 85),(R u65 Z238 65)⟩,⟨(R Z1171 u21 21),Z4926,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z2006,Z5727,Z2006,Z2006⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6753 u74 74) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z377,Z3854,Z377,Z377⟩,⟨(R Z1408 u89 89),(R Z5120 u42 42),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2192,(R (R Z5982 u21 21) u85 85),Z2192,Z2192⟩,⟨(R Z3051 u115 115),(R (R Z6981 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R (R Z6245 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3250,(R Z7182 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z773,(R Z4652 u42 42),Z773,Z773⟩,⟨(R u34 Z1821 34),Z5543,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2474 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3427,(R (R Z7411 u21 21) u85 85),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z4751,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1875,Z5585,Z1875,Z1875⟩,⟨Z2647,Z6580,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3701,(R Z7699 u89 89),Z288⟩,⟨(R u32 Z1216 32),Z5001,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z5769 u42 42),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z6826 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z3876,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1450 96),Z5171,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3109,Z7055,Z3109,Z3109⟩⟩,⟨⟨Z666,Z4273,Z666,Z666⟩,⟨(R u32 Z1628 32),Z5337,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,(R (R Z7246 u74 74) u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3533,Z7603,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1010 u18 18),(R Z4819 u42 42),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1919,(R Z5656 u42 42),Z1919,Z1919⟩,⟨(R u49 Z2692 49),Z6646,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z314,Z3763,Z7773,Z314⟩,⟨(R (R Z1279 u9 9) u57 57),Z5058,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),Z5831,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6872,Z2988,Z2988⟩⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,⟨(R Z1515 u89 89),Z5203,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),Z6142,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R (R Z7109 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z706,Z4436,Z706,Z706⟩,⟨(R u96 Z1651 96),Z5409,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6426,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7323,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3613,(R (R (R Z7640 u21 21) u85 85) u89 89),Z194⟩,⟨Z1095,(R Z4887 u42 42),Z1095,Z1095⟩,⟨(R u118 Z1970 118),Z5700,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,Z6733,Z2795,Z2795⟩⟩,⟨⟨(R Z348 u67 67),Z3823,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1380,Z5083,Z1380,Z1380⟩,⟨Z2131,Z5865,Z2131,Z2131⟩,⟨Z3029,(R (R Z6959 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,⟨(R u96 Z1547 96),Z5250,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,(R (R Z6190 u74 74) u89 89),Z2308,Z2308⟩,⟨Z3207,Z7139,Z3207,Z3207⟩⟩,⟨⟨Z746,Z4573,Z746,Z746⟩,⟨Z1770,Z5521,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7364,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z251,Z3645,(R (R Z7667 u21 21) u85 85),Z251⟩,⟨Z1181,Z4932,Z1181,Z1181⟩,⟨Z2014,(R Z5736 u42 42),Z2014,Z2014⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6761 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨(R Z1412 u89 89),Z5133,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨Z3061,Z7002,Z3061,Z3061⟩⟩,⟨⟨Z638,Z4172,Z638,Z638⟩,⟨(R u32 Z1579 32),Z5280,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6260,Z2335,Z2335⟩,⟨Z3255,(R Z7193 u74 74),Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4672 u42 42),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1834 34),Z5551,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2478 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3498,(R (R Z7572 u21 21) u85 85),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z959 u3 3) u51 51),Z4763,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,Z5597,Z1885,Z1885⟩,⟨(R (R Z2651 u50 50) u51 51),Z6600,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z294,Z3716,(R Z7704 u89 89),Z294⟩,⟨(R u96 Z1229 96),(R Z5014 u42 42),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z5773 u42 42),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R Z6831 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,⟨(R u96 Z1457 96),(R Z5177 u42 42),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨Z3120,Z7060,Z3120,Z3120⟩⟩,⟨⟨Z670,Z4308,Z670,Z670⟩,⟨(R u32 Z1634 32),Z5362,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2376 112),Z6336,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,(R Z7266 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z181,Z3543,Z7609,Z181⟩,⟨(R u82 Z1017 82),Z4843,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1924,(R Z5665 u42 42),Z1924,Z1924⟩,⟨(R u118 Z2774 118),Z6660,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3769,Z7783,(R Z322 u3 3)⟩,⟨Z1317,Z5063,Z1317,Z1317⟩,⟨(R (R (R Z2105 u9 9) u33 33) u42 42),(R Z5841 u42 42),(R (R (R Z2105 u9 9) u33 33) u42 42),(R (R (R Z2105 u9 9) u33 33) u42 42)⟩,⟨(R Z2998 u114 114),(R Z6890 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,⟨Z1519,Z5225,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6154,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3164,(R (R Z7114 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R Z720 u74 74),Z4492,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1655 96),(R Z5436 u42 42),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z6442,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3355,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3617,(R (R Z7653 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z4904,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨Z1990,Z5707,Z1990,Z1990⟩,⟨Z2807,Z6740,Z2807,Z2807⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2168,Z5872,Z2168,Z2168⟩,⟨Z3037,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z613 u74 74),Z4105,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1557 96),Z5256,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z6208 u74 74),Z2315,Z2315⟩,⟨Z3228,Z7150,Z3228,Z3228⟩⟩,⟨⟨Z761,Z4588,Z761,Z761⟩,⟨Z1796,Z5529,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3413,Z7371,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z262,Z3658,(R (R Z7672 u21 21) u85 85),Z262⟩,⟨Z1194,(R Z4959 u42 42),Z1194,Z1194⟩,⟨Z2018,Z5742,Z2018,Z2018⟩,⟨(R Z2866 u54 54),Z6771,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z401,Z3862,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5142,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,Z6008,Z2214,Z2214⟩,⟨Z3078,Z7009,Z3078,Z3078⟩⟩,⟨⟨(R Z644 u9 9),Z4197,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1599 96),(R Z5293 u42 42),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z6272,Z2340,Z2340⟩,⟨Z3261,(R Z7225 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4704,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,(R Z5566 u42 42),Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z6506 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3439,(R (R Z7428 u21 21) u85 85),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,(R (R Z7577 u21 21) u85 85),Z141⟩,⟨(R (R Z983 u67 67) u81 81),Z4774,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1894 u33 33),(R Z5625 u42 42),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2673,Z6622,Z2673,Z2673⟩⟩,⟨⟨Z298,Z3735,(R Z7709 u89 89),Z298⟩,⟨(R u96 Z1238 96),(R Z5037 u42 42),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5788,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2973,Z6860,Z2973,Z2973⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3884,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1479,Z5184,Z1479,Z1479⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3132,Z7066,Z3132,Z3132⟩⟩,⟨⟨Z678,Z4389,Z678,Z678⟩,⟨(R u96 Z1643 96),(R Z5375 u42 42),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R Z7277 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z185,Z3560,Z7617,Z185⟩,⟨Z1024,Z4859,Z1024,Z1024⟩,⟨(R u34 Z1942 34),(R Z5680 u42 42),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6700,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z330,Z3793,Z7801,Z330⟩,⟨(R u82 Z1348 82),Z5067,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2110,(R Z5847 u42 42),Z2110,Z2110⟩,⟨Z3009,(R Z6908 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),(R Z4024 u42 42),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1523 32),Z5231,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6168,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u54 54),(R Z7119 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z735,Z4520,Z735,Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5481 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R (R Z7337 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3632,(R (R Z7658 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨Z1997,Z5716,Z1997,Z1997⟩,⟨Z2821,Z6746,Z2821,Z2821⟩⟩,⟨⟨Z359,Z3842,Z359,Z359⟩,⟨Z1404,(R Z5108 u42 42),Z1404,Z1404⟩,⟨(R (R Z2186 u74 74) u98 98),Z5951,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3046 u115 115),(R (R Z6976 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,⟨(R u96 Z1561 96),Z5263,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,(R Z6230 u74 74),Z2326,Z2326⟩,⟨Z3235,Z7161,Z3235,Z3235⟩⟩,⟨⟨Z765,Z4628,Z765,Z765⟩,⟨(R (R Z1817 u67 67) u115 115),Z5537,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3420,Z7376,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3670,(R (R Z7682 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R Z1198 u85 85),Z4985,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2022,Z5746,Z2022,Z2022⟩,⟨Z2873,Z6791,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),Z5146,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6026,Z2224,Z2224⟩,⟨Z3099,Z7019,Z3099,Z3099⟩⟩,⟨⟨Z651,Z4221,Z651,Z651⟩,⟨(R u96 Z1603 96),Z5303,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u98 98),(R Z5570 u42 42),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2487 112),(R Z6524 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3447,(R (R Z7433 u21 21) u85 85),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3456,Z7460,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u82 Z926 82),Z4743,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨Z2628,Z6574,Z2628,Z2628⟩⟩,⟨⟨Z284,Z3684,(R (R Z7687 u21 21) u85 85),Z284⟩,⟨(R u32 Z1209 32),Z4996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,Z5764,Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R (R Z6822 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3873,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),(R Z5158 u42 42),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,(R (R Z6053 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3105,(R Z7047 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z660,Z4252,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5312,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),(R (R Z6303 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3515,Z7598,(R (R Z162 u2 2) u3 3)⟩,⟨Z989,Z4816,Z989,Z989⟩,⟨Z1906,Z5642,Z1906,Z1906⟩,⟨(R (R Z2678 u114 114) u115 115),Z6640,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z3760,(R Z7716 u89 89),Z308⟩,⟨(R u96 Z1247 96),Z5055,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z5817 u42 42),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z6868,Z2982,Z2982⟩⟩,⟨⟨Z542,Z3977,Z542,Z542⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R Z6126 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),Z7099,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z695,Z4416,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5381,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R Z6408 u89 89),Z2401,Z2401⟩,⟨Z3335,(R Z7292 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3575,(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z190 u67 67)⟩,⟨(R u82 Z1030 82),(R Z4876 u42 42),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1959,(R Z5689 u42 42),Z1959,Z1959⟩,⟨Z2787,Z6722,Z2787,Z2787⟩⟩,⟨⟨Z342,Z3818,Z7816,Z342⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R (R Z3025 u51 51) u57 57),Z6924,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4069,Z588,Z588⟩,⟨(R u32 Z1534 32),Z5242,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2302,Z2302⟩,⟨(R u118 Z3193 118),(R Z7127 u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z740,Z4557,Z740,Z740⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),Z5505,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R Z7344 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3641,(R (R Z7664 u21 21) u85 85),(R Z244 u85 85)⟩,⟨(R Z1172 u21 21),Z4927,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2007,Z5731,Z2007,Z2007⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6756 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z378,Z3855,Z378,Z378⟩,⟨(R Z1409 u89 89),Z5122,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2193,(R (R Z5983 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3052,(R Z6983 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z632,(R Z4161 u42 42),Z632,Z632⟩,⟨(R u32 Z1576 32),Z5269,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R (R Z6246 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3251,(R Z7184 u74 74),Z3251,Z3251⟩⟩,⟨⟨Z774,(R Z4656 u42 42),Z774,Z774⟩,⟨(R u34 Z1822 34),Z5547,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2475 112),(R (R Z6487 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3428,Z7415,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z7569 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z4757,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨Z1879,Z5586,Z1879,Z1879⟩,⟨Z2648,Z6588,Z2648,Z2648⟩⟩,⟨⟨Z289,Z3703,(R Z7701 u89 89),Z289⟩,⟨(R u32 Z1218 32),(R Z5005 u42 42),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z5770 u42 42),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R (R Z6827 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z3877,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1451 96),(R Z5172 u42 42),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,Z6076,Z2234,Z2234⟩,⟨Z3114,(R (R Z7056 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z667,Z4276,Z667,Z667⟩,⟨(R u32 Z1629 32),Z5353,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6320,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,(R Z7257 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z178,Z3534,Z7605,Z178⟩,⟨(R Z1011 u18 18),Z4822,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1920 u117 117),Z5658,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2693 49),Z6648,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z315,Z3764,Z7775,Z315⟩,⟨(R (R Z1280 u9 9) u57 57),Z5059,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z5834,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2993 u114 114),Z6873,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z550,Z3989,Z550,Z550⟩,⟨(R Z1516 u85 85),Z5211,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),Z6144,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),(R (R Z7110 u21 21) u85 85),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨(R u96 Z1652 96),Z5411,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6428,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7324,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3614,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u1 Z195 1)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z4888 u42 42),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1972 u98 98),Z5702,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2796,(R (R Z6736 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z349 u67 67),Z3826,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1381,Z5087,Z1381,Z1381⟩,⟨Z2133,Z5868,Z2133,Z2133⟩,⟨Z3031,Z6962,Z3031,Z3031⟩⟩,⟨⟨Z600,Z4085,Z600,Z600⟩,⟨(R u96 Z1548 96),(R Z5251 u42 42),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R (R Z6192 u74 74) u89 89),Z2312,Z2312⟩,⟨Z3211,Z7142,Z3211,Z3211⟩⟩,⟨⟨Z747,Z4576,Z747,Z747⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5524,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7367,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z255,Z3647,(R (R Z7669 u21 21) u85 85),Z255⟩,⟨Z1191,Z4935,Z1191,Z1191⟩,⟨Z2015,(R Z5737 u42 42),Z2015,Z2015⟩,⟨Z2840,(R Z6762 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2205,Z5998,Z2205,Z2205⟩,⟨Z3067,Z7003,Z3067,Z3067⟩⟩,⟨⟨(R Z639 u9 9),Z4184,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),Z5286,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,Z6262,Z2337,Z2337⟩,⟨Z3256,(R Z7198 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4676,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,(R Z5559 u42 42),Z1843,Z1843⟩,⟨(R u112 Z2479 112),(R Z6498 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,(R (R Z7425 u21 21) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3500,(R (R Z7574 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4769,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1887,Z5603,Z1887,Z1887⟩,⟨(R (R Z2652 u50 50) u51 51),Z6602,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z295,Z3719,(R Z7705 u89 89),Z295⟩,⟨(R u96 Z1232 96),(R Z5022 u42 42),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6832 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5178,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨Z3121,Z7061,Z3121,Z3121⟩⟩,⟨⟨Z671,(R Z4344 u42 42),Z671,Z671⟩,⟨(R u32 Z1636 32),Z5368,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z6342,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,(R Z7271 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z182,Z3553,Z7610,Z182⟩,⟨(R u82 Z1018 82),Z4848,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u34 Z1931 34),Z5668,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2775 118),Z6668,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3771,Z7784,(R Z323 u3 3)⟩,⟨(R Z1329 u18 18),Z5064,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57),(R Z5842 u42 42),(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57)⟩,⟨Z2999,Z6895,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u67 67),Z4013,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),Z5227,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6156,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3179 u54 54),(R (R Z7115 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z721,Z4508,Z721,Z721⟩,⟨(R u96 Z1656 96),(R Z5447 u42 42),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z6444,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,(R (R Z7334 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3618,(R (R Z7654 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R u82 Z1138 82),Z4909,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1992,(R Z5710 u42 42),Z1992,Z1992⟩,⟨(R Z2809 u51 51),Z6741,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨(R Z2183 u98 98),Z5879,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3038,(R (R Z6973 u21 21) u85 85),Z3038,Z3038⟩⟩,⟨⟨(R Z614 u74 74),Z4109,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),Z5258,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,(R Z6212 u74 74),Z2316,Z2316⟩,⟨Z3232,Z7152,Z3232,Z3232⟩⟩,⟨⟨Z762,(R Z4596 u42 42),Z762,Z762⟩,⟨(R Z1812 u115 115),Z5530,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3415,Z7373,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z263,Z3661,(R (R Z7674 u21 21) u85 85),Z263⟩,⟨(R Z1195 u85 85),Z4971,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2019,Z5743,Z2019,Z2019⟩,⟨(R u118 Z2867 118),Z6772,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z403,Z3863,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5143,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6014,Z2217,Z2217⟩,⟨Z3080,Z7010,Z3080,Z3080⟩⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨(R u96 Z1600 96),(R Z5296 u42 42),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z6284,Z2341,Z2341⟩,⟨Z3262,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4708,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,(R Z5567 u42 42),Z1853,Z1853⟩,⟨(R u112 Z2483 112),(R Z6508 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3441,(R (R Z7430 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3509,(R Z7579 u89 89),Z158⟩,⟨(R (R Z984 u81 81) u115 115),Z4775,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1896 u33 33),(R Z5632 u42 42),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2674,Z6626,Z2674,Z2674⟩⟩,⟨⟨Z299,Z3739,(R Z7710 u89 89),Z299⟩,⟨(R u96 Z1241 96),(R Z5040 u42 42),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z5796 u42 42),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2975,Z6861,Z2975,Z2975⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3885,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z5185,Z1482,Z1482⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨Z3137,Z7069,Z3137,Z3137⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R Z7279 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z186,Z3561,Z7628,Z186⟩,⟨Z1025,Z4860,Z1025,Z1025⟩,⟨(R Z1948 u54 54),Z5681,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6710,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z334,Z3794,Z7804,Z334⟩,⟨(R u82 Z1351 82),Z5068,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2112,(R Z5849 u42 42),Z2112,Z2112⟩,⟨Z3018,(R Z6909 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4028,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1530 32),Z5235,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),(R Z6172 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u54 54),(R Z7120 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z736,Z4524,Z736,Z736⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5488 u42 42),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3380,(R (R Z7339 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3633,(R (R Z7659 u21 21) u85 85),(R u65 Z227 65)⟩,⟨Z1155,Z4920,Z1155,Z1155⟩,⟨Z1998,(R Z5718 u42 42),Z1998,Z1998⟩,⟨Z2822,Z6747,Z2822,Z2822⟩⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨Z1405,Z5110,Z1405,Z1405⟩,⟨(R (R Z2187 u74 74) u98 98),Z5956,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3047 u115 115),(R (R Z6978 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨Z1572,Z5264,Z1572,Z1572⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨Z3236,Z7162,Z3236,Z3236⟩⟩,⟨⟨Z767,Z4632,Z767,Z767⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3422,Z7384,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3672,(R (R Z7683 u21 21) u85 85),(R Z270 u2 2)⟩,⟨Z1199,Z4989,Z1199,Z1199⟩,⟨Z2024,Z5749,Z2024,Z2024⟩,⟨(R u118 Z2878 118),(R (R Z6806 u21 21) u85 85),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3869,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z5147,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨Z3100,(R Z7040 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z652,Z4224,Z652,Z652⟩,⟨(R u96 Z1604 96),Z5304,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4733,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1867 u98 98),(R Z5571 u42 42),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2501 49),(R Z6526 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3451,(R Z7438 u89 89),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7462,(R u65 Z20 65)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z4744 u42 42),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1873,Z5581,Z1873,Z1873⟩,⟨Z2645,Z6576,Z2645,Z2645⟩⟩,⟨⟨Z286,Z3697,(R Z7697 u89 89),Z286⟩,⟨(R u32 Z1210 32),Z4999,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,Z5767,Z2029,Z2029⟩,⟨(R u113 Z2927 113),(R (R Z6823 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z3874,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1445 96),Z5160,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,(R (R Z6054 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3107,(R Z7051 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z663,Z4253,Z663,Z663⟩,⟨Z1624,Z5330,Z1624,Z1624⟩,⟨(R u48 Z2351 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7239 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3528,Z7601,(R (R Z163 u2 2) u3 3)⟩,⟨Z999,Z4817,Z999,Z999⟩,⟨Z1912,Z5649,Z1912,Z1912⟩,⟨(R Z2679 u115 115),Z6642,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z309,Z3761,Z7769,Z309⟩,⟨Z1255,Z5056,Z1255,Z1255⟩,⟨(R u112 Z2070 112),(R Z5820 u42 42),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨Z544,Z3981,Z544,Z544⟩,⟨(R (R Z1513 u85 85) u89 89),Z5197,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6128 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),Z7104,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z697,Z4417,Z697,Z697⟩,⟨(R u96 Z1649 96),(R Z5400 u42 42),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6419,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R Z7295 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3579,(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z191 u67 67)⟩,⟨(R u82 Z1031 82),(R Z4883 u42 42),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u118 Z1960 118),(R Z5691 u42 42),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2789,Z6723,Z2789,Z2789⟩⟩,⟨⟨Z346,Z3820,Z7820,Z346⟩,⟨Z1375,Z5077,Z1375,Z1375⟩,⟨Z2125,Z5861,Z2125,Z2125⟩,⟨Z3026,(R (R Z6934 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z590,Z4080,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5247,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2305,Z2305⟩,⟨(R u118 Z3202 118),Z7137,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z742,Z4560,Z742,Z742⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),Z5508,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R Z7346 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z247,Z3642,(R (R Z7665 u21 21) u85 85),Z247⟩,⟨Z1173,Z4929,Z1173,Z1173⟩,⟨Z2009,(R Z5732 u42 42),Z2009,Z2009⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6757 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z379,Z3856,Z379,Z379⟩,⟨(R Z1410 u89 89),Z5127,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2202,(R Z5986 u89 89),Z2202,Z2202⟩,⟨Z3054,(R Z6984 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z633,(R Z4164 u42 42),Z633,Z633⟩,⟨(R u32 Z1577 32),Z5272,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,(R (R Z6248 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3252,(R Z7186 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z775,(R Z4664 u42 42),Z775,Z775⟩,⟨Z1828,Z5548,Z1828,Z1828⟩,⟨(R u112 Z2476 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7570 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z936,Z4758,Z936,Z936⟩,⟨Z1880,(R Z5591 u42 42),Z1880,Z1880⟩,⟨(R (R Z2649 u50 50) u51 51),Z6590,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z290,Z3704,(R Z7702 u89 89),Z290⟩,⟨(R u32 Z1219 32),Z5007,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z5771 u42 42),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2942 u89 89),(R (R Z6828 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨(R u96 Z1452 96),(R Z5173 u42 42),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨Z3115,(R Z7057 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z668,(R Z4288 u42 42),Z668,Z668⟩,⟨(R u32 Z1632 32),Z5359,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),Z6324,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R Z7258 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z179,Z3536,Z7606,Z179⟩,⟨(R Z1015 u18 18),(R Z4831 u42 42),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1922 u117 117),Z5661,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u49 Z2698 49),Z6650,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z320,Z3765,Z7776,Z320⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z5837,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2994 u114 114),Z6888,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z551,Z3993,Z551,Z551⟩,⟨(R (R Z1517 u85 85) u89 89),Z5213,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6146,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),(R (R Z7111 u21 21) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z718 u74 74),Z4480,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1653 96),Z5414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6438,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3615,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u1 Z199 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4900,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨Z2797,(R Z6737 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R Z351 u67 67),Z3827,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨Z2134,Z5870,Z2134,Z2134⟩,⟨Z3032,Z6963,Z3032,Z3032⟩⟩,⟨⟨Z601,(R Z4096 u42 42),Z601,Z601⟩,⟨(R u96 Z1549 96),Z5252,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z6202 u74 74),Z2313,Z2313⟩,⟨Z3222,Z7143,Z3222,Z3222⟩⟩,⟨⟨Z748,Z4577,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5525 u42 42),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7369,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z256,Z3649,(R (R Z7670 u21 21) u85 85),Z256⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨(R Z2864 u54 54),(R (R Z6767 u21 21) u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨(R u32 Z1414 32),Z5139,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨Z3075,Z7006,Z3075,Z3075⟩⟩,⟨⟨(R Z640 u9 9),Z4188,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1581 32),Z5287,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,Z6266,Z2338,Z2338⟩,⟨Z3258,(R Z7200 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4688,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1850,Z5564,Z1850,Z1850⟩,⟨(R u112 Z2480 112),(R Z6500 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3436,(R (R Z7426 u21 21) u85 85),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3503,(R (R Z7575 u21 21) u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z962 u3 3) u51 51),Z4772,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,(R Z5610 u42 42),Z1891,Z1891⟩,⟨Z2671,Z6606,Z2671,Z2671⟩⟩,⟨⟨Z296,Z3721,(R Z7706 u89 89),Z296⟩,⟨(R u96 Z1235 96),(R Z5029 u42 42),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5786,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),Z6849,(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,⟨Z1466,Z5182,Z1466,Z1466⟩,⟨Z2239,(R Z6102 u74 74),Z2239,Z2239⟩,⟨Z3125,Z7062,Z3125,Z3125⟩⟩,⟨⟨Z676,Z4381,Z676,Z676⟩,⟨(R u32 Z1640 32),Z5372,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2378 112),Z6344,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R Z7272 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z183,Z3555,Z7611,Z183⟩,⟨(R u82 Z1019 82),Z4854,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1933,Z5669,Z1933,Z1933⟩,⟨(R u118 Z2776 118),Z6672,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z325 u3 3),Z3773,Z7796,(R Z325 u3 3)⟩,⟨Z1330,Z5065,Z1330,Z1330⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57),(R Z5845 u42 42),(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57),(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57)⟩,⟨Z3005,(R Z6901 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z560 u67 67),Z4017,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),(R Z5228 u42 42),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3180 u54 54),(R (R Z7116 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4512,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1657 96),Z5459,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6448,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,(R (R Z7335 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3619,(R (R Z7656 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u118 (R u82 Z1139 82) 118),Z4910,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z1993,Z5712,Z1993,Z1993⟩,⟨(R Z2810 u51 51),Z6742,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z356,Z3831,Z356,Z356⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨(R (R Z2184 u74 74) u98 98),Z5923,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3041,(R (R Z6974 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z616,Z4113,Z616,Z616⟩,⟨(R u96 Z1559 96),Z5259,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z6220 u74 74),Z2319,Z2319⟩,⟨Z3233,Z7156,Z3233,Z3233⟩⟩,⟨⟨Z763,Z4604,Z763,Z763⟩,⟨(R (R Z1814 u67 67) u115 115),Z5534,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,Z7374,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z267,Z3663,(R (R Z7676 u21 21) u85 85),Z267⟩,⟨(R Z1196 u85 85),Z4979,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2020,Z5744,Z2020,Z2020⟩,⟨(R u118 Z2869 118),(R (R Z6781 u21 21) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z404,Z3864,Z404,Z404⟩,⟨(R u32 Z1424 32),Z5144,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6018,Z2219,Z2219⟩,⟨Z3081,Z7013,Z3081,Z3081⟩⟩,⟨⟨Z648,Z4216,Z648,Z648⟩,⟨(R u96 Z1601 96),(R Z5297 u42 42),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨Z3264,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4717,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1854,(R Z5568 u42 42),Z1854,Z1854⟩,⟨(R u112 Z2484 112),(R Z6510 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3445,(R (R Z7431 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3510,(R Z7580 u89 89),Z159⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4779,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1897 u33 33),(R Z5633 u42 42),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6628,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z300,Z3756,(R Z7711 u89 89),Z300⟩,⟨(R u96 Z1242 96),(R Z5041 u42 42),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z5797 u42 42),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2976,Z6863,Z2976,Z2976⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3886,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1485,Z5186,Z1485,Z1485⟩,⟨(R u48 Z2247 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3138,(R (R Z7070 u21 21) u85 85),Z3138,Z3138⟩⟩,⟨⟨Z680,(R Z4396 u42 42),Z680,Z680⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,(R Z7280 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z7629,Z187⟩,⟨(R u82 Z1027 82),(R Z4861 u42 42),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u118 Z1953 118),Z5683,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6712,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z335,Z3799,Z7805,Z335⟩,⟨(R (R Z1356 u74 74) u89 89),Z5069,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,(R Z5852 u42 42),Z2113,Z2113⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6911 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5236,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,(R Z6174 u74 74),Z2292,Z2292⟩,⟨(R u118 Z3189 118),(R Z7121 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z737,(R Z4528 u42 42),Z737,Z737⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u42 42),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3382,(R (R Z7340 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3635,(R (R Z7660 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1166,Z4923,Z1166,Z1166⟩,⟨Z1999,Z5720,Z1999,Z1999⟩,⟨Z2823,(R Z6748 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z372,Z3848,Z372,Z372⟩,⟨Z1406,Z5111,Z1406,Z1406⟩,⟨(R (R Z2188 u74 74) u98 98),Z5958,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3049 u115 115),(R (R Z6979 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z622,Z4140,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨Z3248,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z768,Z4633,Z768,Z768⟩,⟨(R u34 Z1819 34),Z5539,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2472 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,Z7386,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z276,Z3675,(R (R Z7684 u21 21) u85 85),Z276⟩,⟨(R Z1200 u85 85),Z4992,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2025,Z5751,Z2025,Z2025⟩,⟨(R u118 Z2879 118),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3870,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),Z5148,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6034 u74 74),Z2226,Z2226⟩,⟨Z3101,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z657,(R Z4228 u42 42),Z657,Z657⟩,⟨(R u96 Z1605 96),Z5305,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z6300,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z920 82),Z4734,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1868 u98 98),Z5574,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6528 u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3452,(R Z7443 u89 89),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7477,(R u65 Z21 65)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z4748,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1874,Z5583,Z1874,Z1874⟩,⟨Z2646,Z6578,Z2646,Z2646⟩⟩,⟨⟨Z287,Z3699,(R Z7698 u89 89),Z287⟩,⟨(R u32 Z1215 32),Z5000,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z5768 u42 42),Z2030,Z2030⟩,⟨(R u113 Z2930 113),(R (R Z6825 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z3875,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,⟨(R u96 Z1446 96),Z5167,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R (R Z6056 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3108,(R Z7052 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z665,Z4260,Z665,Z665⟩,⟨(R u32 Z1627 32),Z5336,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6314,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R (R Z7242 u74 74) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3531,Z7602,(R (R Z164 u2 2) u3 3)⟩,⟨Z1008,Z4818,Z1008,Z1008⟩,⟨(R Z1918 u117 117),Z5652,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2680 u114 114),Z6644,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z310,Z3762,Z7770,Z310⟩,⟨(R (R Z1278 u9 9) u57 57),Z5057,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R Z5822 u42 42),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z6871,Z2985,Z2985⟩⟩,⟨⟨Z545,Z3985,Z545,Z545⟩,⟨(R (R Z1514 u85 85) u89 89),Z5198,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3154,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z705,Z4429,Z705,Z705⟩,⟨(R u96 Z1650 96),Z5407,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6422,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R (R Z7320 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3589,(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z192 u67 67)⟩,⟨Z1040,(R Z4884 u42 42),Z1040,Z1040⟩,⟨(R u118 Z1966 118),(R Z5692 u42 42),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2790,Z6732,Z2790,Z2790⟩⟩,⟨⟨(R Z347 u67 67),Z3821,Z7851,(R Z347 u67 67)⟩,⟨Z1376,Z5078,Z1376,Z1376⟩,⟨Z2128,Z5862,Z2128,Z2128⟩,⟨Z3028,(R Z6935 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z591,Z4081,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5248,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2307,Z2307⟩,⟨(R u118 Z3204 118),Z7138,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z745,(R Z4564 u42 42),Z745,Z745⟩,⟨Z1765,Z5520,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R Z7352 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z249,Z3644,(R (R Z7666 u21 21) u85 85),Z249⟩,⟨Z1180,(R Z4930 u42 42),Z1180,Z1180⟩,⟨Z2010,(R Z5733 u42 42),Z2010,Z2010⟩,⟨(R Z2838 u115 115),(R Z6758 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z380,Z3857,Z380,Z380⟩,⟨Z1411,(R Z5131 u42 42),Z1411,Z1411⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3060,(R Z6985 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z634,Z4168,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5277,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z6252 u89 89),Z2333,Z2333⟩,⟨Z3253,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z777,(R Z4668 u42 42),Z777,Z777⟩,⟨(R u34 Z1832 34),Z5550,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u112 Z2477 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3432,Z7422,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z7571 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z941,(R Z4761 u42 42),Z941,Z941⟩,⟨Z1881,Z5592,Z1881,Z1881⟩,⟨(R (R Z2650 u50 50) u51 51),Z6596,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3706,(R Z7703 u89 89),Z291⟩,⟨(R u32 Z1221 32),Z5011,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z5772 u42 42),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z6830 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z518,Z3879,Z518,Z518⟩,⟨(R u96 Z1456 96),(R Z5176 u42 42),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨Z3119,Z7059,Z3119,Z3119⟩⟩,⟨⟨Z669,Z4297,Z669,Z669⟩,⟨(R u32 Z1633 32),Z5360,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),Z6328,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,(R Z7259 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z180,Z3540,Z7608,Z180⟩,⟨(R u82 Z1016 82),Z4841,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1923 u117 117),Z5662,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2705 u21 21) u54 54),Z6652,(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩⟩,⟨⟨(R Z321 u3 3),Z3767,Z7781,(R Z321 u3 3)⟩,⟨Z1313,Z5062,Z1313,Z1313⟩,⟨Z2083,(R Z5838 u42 42),Z2083,Z2083⟩,⟨(R Z2997 u114 114),(R (R Z6889 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z554,Z4009,Z554,Z554⟩,⟨(R (R Z1518 u85 85) u89 89),Z5217,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6148,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z7112 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z719 u74 74),(R Z4488 u42 42),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1654 96),Z5417,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6440,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3353,Z7330,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3616,(R (R Z7652 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u82 Z1133 82),Z4903,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1989,Z5706,Z1989,Z1989⟩,⟨Z2801,Z6739,Z2801,Z2801⟩⟩,⟨⟨(R Z352 u67 67),Z3828,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1385,(R Z5095 u42 42),Z1385,Z1385⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨Z3035,Z6964,Z3035,Z3035⟩⟩,⟨⟨(R Z612 u74 74),Z4100,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1556 96),Z5253,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R Z6206 u74 74),Z2314,Z2314⟩,⟨Z3226,Z7146,Z3226,Z3226⟩⟩,⟨⟨Z749,Z4584,Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5526,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,Z7370,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z261,Z3651,(R (R Z7671 u21 21) u85 85),Z261⟩,⟨Z1193,Z4942,Z1193,Z1193⟩,⟨Z2017,Z5741,Z2017,Z2017⟩,⟨Z2865,Z6770,Z2865,Z2865⟩⟩,⟨⟨Z400,Z3861,Z400,Z400⟩,⟨(R u32 Z1418 32),(R Z5141 u42 42),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2210,Z6006,Z2210,Z2210⟩,⟨Z3077,Z7007,Z3077,Z3077⟩⟩,⟨⟨(R Z643 u9 9),Z4192,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1582 32),(R Z5292 u42 42),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z6268,Z2339,Z2339⟩,⟨Z3260,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4692,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,Z5565,Z1851,Z1851⟩,⟨(R u112 Z2481 112),(R Z6502 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3437,(R (R Z7427 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3505,(R (R Z7576 u21 21) u85 85),(R u82 (R u65 Z67 65) 82)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨(R Z1893 u33 33),(R Z5618 u42 42),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2672,Z6618,Z2672,Z2672⟩⟩,⟨⟨Z297,Z3733,(R Z7708 u89 89),Z297⟩,⟨(R u96 Z1236 96),(R Z5036 u42 42),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5787,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),Z6850,(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3883,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1476,Z5183,Z1476,Z1476⟩,⟨Z2240,Z6112,Z2240,Z2240⟩,⟨(R Z3131 u57 57),Z7064,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z677,Z4384,Z677,Z677⟩,⟨(R u32 Z1642 32),Z5374,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6348,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,(R Z7276 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z184,Z3559,Z7616,Z184⟩,⟨Z1022,Z4858,Z1022,Z1022⟩,⟨(R u34 Z1937 34),(R Z5673 u42 42),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2780 118),Z6696,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3774,Z7800,(R Z326 u3 3)⟩,⟨(R Z1333 u18 18),(R Z5066 u42 42),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5846 u42 42),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R Z562 u67 67),(R Z4021 u42 42),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1522 32),Z5230,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6164,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R (R Z7117 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u96 Z1658 96),(R Z5466 u42 42),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3373,(R (R Z7336 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,(R (R Z7657 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R Z4914 u42 42),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨Z1996,Z5715,Z1996,Z1996⟩,⟨(R Z2813 u51 51),Z6744,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z357,Z3832,Z357,Z357⟩,⟨Z1403,Z5107,Z1403,Z1403⟩,⟨(R Z2185 u74 74),Z5943,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,(R (R Z6975 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z617 u74 74),Z4116,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1560 96),(R Z5261 u42 42),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2320,(R Z6228 u74 74),Z2320,Z2320⟩,⟨Z3234,Z7159,Z3234,Z3234⟩⟩,⟨⟨Z764,Z4616,Z764,Z764⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5535 u42 42),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3418,Z7375,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3665,(R (R Z7677 u21 21) u85 85),(R Z268 u2 2)⟩,⟨(R Z1197 u85 85),(R Z4984 u42 42),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2021,Z5745,Z2021,Z2021⟩,⟨(R u118 Z2870 118),Z6787,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z405,Z3866,Z405,Z405⟩,⟨(R u32 Z1425 32),Z5145,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨Z3092,Z7014,Z3092,Z3092⟩⟩,⟨⟨Z650,Z4220,Z650,Z650⟩,⟨(R u96 Z1602 96),Z5298,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4720,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u98 98),(R Z5569 u42 42),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2485 112),(R Z6512 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3446,(R (R Z7432 u21 21) u85 85),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3512,(R Z7581 u89 89),Z160⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4789,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R Z5636 u42 42),Z1899,Z1899⟩,⟨(R (R Z2676 u114 114) u115 115),Z6630,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z302,Z3758,(R Z7712 u89 89),Z302⟩,⟨(R u96 Z1244 96),Z5046,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z5800 u42 42),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,Z6866,Z2978,Z2978⟩⟩,⟨⟨Z539,Z3973,Z539,Z539⟩,⟨(R Z1490 u21 21),Z5189,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2248 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3143,(R (R Z7095 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨Z689,Z4400,Z689,Z689⟩,⟨(R u96 Z1646 96),Z5379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R Z7281 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3569,(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z188 u67 67)⟩,⟨(R u82 Z1028 82),Z4863,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1954,Z5684,Z1954,Z1954⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6719 u21 21) u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z340,Z3800,Z7806,Z340⟩,⟨Z1360,Z5070,Z1360,Z1360⟩,⟨Z2116,Z5855,Z2116,Z2116⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6914 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4033,Z567,Z567⟩,⟨(R u32 Z1532 32),(R Z5240 u42 42),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R Z6182 u74 74),Z2295,Z2295⟩,⟨Z3190,(R Z7122 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),(R Z5492 u42 42),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42)⟩,⟨(R u112 Z2431 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R (R Z7341 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3637,(R (R Z7661 u21 21) u85 85),(R u65 Z233 65)⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨Z2004,(R Z5725 u42 42),Z2004,Z2004⟩,⟨Z2833,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z374,Z3852,Z374,Z374⟩,⟨(R Z1407 u89 89),Z5114,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2189,(R (R Z5981 u21 21) u85 85),Z2189,Z2189⟩,⟨(R Z3050 u115 115),(R (R Z6980 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z626,Z4148,Z626,Z626⟩,⟨(R u32 Z1574 32),Z5266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨Z3249,(R Z7179 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z772,Z4645,Z772,Z772⟩,⟨(R u34 Z1820 34),Z5541,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2473 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3425,Z7387,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z277,Z3677,(R (R Z7685 u21 21) u85 85),Z277⟩,⟨(R u32 Z1203 32),Z4994,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,Z5752,Z2026,Z2026⟩,⟨Z2891,(R (R Z6820 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3871,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),(R Z5150 u42 42),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z6038,Z2228,Z2228⟩,⟨Z3103,(R Z7044 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z658,Z4232,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5306,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,(R (R Z6301 u21 21) u85 85),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 Z921 82),Z4737,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1869,Z5576,Z1869,Z1869⟩,⟨(R u113 Z2518 113),(R Z6532 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,Z7453,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36224 ok36224)
