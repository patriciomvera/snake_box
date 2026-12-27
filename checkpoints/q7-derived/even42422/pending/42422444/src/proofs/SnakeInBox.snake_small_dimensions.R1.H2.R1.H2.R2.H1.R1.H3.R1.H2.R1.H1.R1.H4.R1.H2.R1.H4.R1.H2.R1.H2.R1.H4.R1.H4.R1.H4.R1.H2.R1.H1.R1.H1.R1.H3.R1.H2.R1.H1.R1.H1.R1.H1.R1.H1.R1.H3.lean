import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29971 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1134999476013858856) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 9371864819434403758126) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 1098956382188945422) (lf 5973401673) (lf 5973401673)) (node (lf 3178789) (lf 1044950569250865188) (lf 3178789) (lf 3178789))) (node (node (lf 96217938927759) (lf 918834390481076278) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001394393243) (lf 1098986069003108385) (lf 138001394393243) (lf 138001394393243)) (node (lf 1621357445551554600) (lf 1071938082556919828) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3318163) (lf 909834881834975274) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 1117009266760155220) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 1125974681820889096) (lf 1614019) (lf 1614019)) (node (lf 139104933028021) (lf 134148203528214) (lf 139104933028021) (lf 139104933028021)) (node (lf 810737552788455440) (lf 1071972167417741382) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 89464347826477860678565896) (lf 7895963151853741735960) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197523471) (lf 909804095509250060) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980599029) (lf 1125984577425555482) (lf 16980599029) (lf 16980599029)) (lf 927831143905607708))) (node (node (node (lf 1122313) (lf 963864889196724268) (lf 1122313) (lf 1122313)) (node (lf 134152768102548) (lf 639588115115261964) (lf 134152768102548) (lf 134152768102548)) (node (lf 12765696388745191374874) (lf 1107963581578133518) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3162419) (lf 115454224187430) (lf 3162419) (lf 3162419))) (node (node (lf 97316510998665) (lf 927843788759089210) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107741) (lf 639585916695986184) (lf 8389107741) (lf 8389107741)) (node (lf 16980517037) (lf 1071938082557018132) (lf 16980517037) (lf 16980517037)) (node (lf 3244399) (lf 1071972167417741354) (lf 3244399) (lf 3244399))) (node (node (lf 120409073901723) (lf 1117024659922944112) (lf 120409073901723) (lf 120409073901723)) (node (lf 5839118407) (lf 945830694041829384) (lf 5839118407) (lf 5839118407)) (node (lf 140204444672215) (lf 115454224252950) (lf 140204444672215) (lf 140204444672215)) (node (lf 1144003925214478352) (lf 9076843030437243453514) (lf 1144003925214478352) (lf 1144003925214478352))) (node (node (lf 11879686285) (lf 7895918118056491204636) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 9076897039547911536652) (lf 5436416017) (lf 5436416017)) (node (lf 140204310388927) (lf 1125984577425653786) (lf 140204310388927) (lf 140204310388927)) (lf 774708756708950046))) (node (node (node (lf 13624254603) (lf 954858789453594670) (lf 13624254603) (lf 13624254603)) (node (lf 16510337207) (lf 81366276644884) (lf 16510337207) (lf 16510337207)) (node (lf 6241820749) (lf 81366679207956) (lf 6241820749) (lf 6241820749)) (node (lf 3506497) (lf 1107993268392067110) (lf 3506497) (lf 3506497))) (node (node (lf 1243039680132481045) (lf 963880284506996808) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228309039) (lf 666607516339306504) (lf 4228309039) (lf 4228309039)) (node (lf 140203773255855) (lf 9076897043945958047764) (lf 140203773255855) (lf 140203773255855)) (node (lf 3449251) (lf 134148203790386) (lf 3449251) (lf 3449251))) (node (node (lf 103364630364300) (lf 5829873768000938803216) (lf 103364630364300) (lf 103364630364300)) (node (lf 15570903176) (lf 9224281838754483224584) (lf 15570903176) (lf 15570903176)) (node (lf 136905775456441) (lf 135247849635862) (lf 136905775456441) (lf 136905775456441)) (lf 878304192119652376)) (node (node (lf 130853696299150) (lf 7600833264370896437278) (lf 130853696299150) (lf 130853696299150)) (node (lf 46734814781461) (lf 1125977980355657742) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 111055640772644) (lf 3547567) (lf 3547567)) (lf 963877533244899358))) (node (node (node (lf 112711552868493) (lf 927840490224205876) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 8657453092) (lf 12416622761) (lf 12416622761)) (node (lf 1144034166482518174) (lf 81366410887188) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3359055) (lf 1071984262045827110) (lf 3359055) (lf 3359055))) (node (node (lf 3691192343) (lf 1135019269370642508) (lf 3691192343) (lf 3691192343)) (node (lf 9371806279240076607646) (lf 1071931485487022088) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846332147) (lf 2818867222) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 1108019656671526962) (lf 3359103) (lf 3359103))) (node (node (lf 160531650773029) (lf 7600761203478323494936) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535388921925) (lf 9076464693983683182604) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204713140411) (lf 1108016358136594454) (lf 140204713140411) (lf 140204713140411)) (lf 1144003925751349272)) (node (node (lf 11879702673) (lf 9371756729744811786280) (lf 11879702673) (lf 11879702673)) (node (lf 1098995421161226388) (lf 78068681326606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3473689) (lf 137447141163044) (lf 3473689) (lf 3473689)) (lf 837761900606865448)))) (node (node (node (node (lf 1597587) (lf 810742501865848876) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 9371864822732938641460) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 909805195020877838) (lf 8120901717) (lf 8120901717)) (node (lf 3326245) (lf 1126015363751493668) (lf 3326245) (lf 3326245))) (node (node (lf 783713206245908618) (lf 954863187500105782) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451571470490) (lf 130849266253857) (lf 137451571470490) (lf 137451571470490)) (node (lf 136904835670185) (lf 81367216242708) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473761) (lf 1098986069003108394) (lf 3473761) (lf 3473761))) (node (node (lf 1270064574955225115) (lf 981902377450422358) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 46734412161093) (lf 945830694041731080) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135043461982863540) (lf 107756703268886) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 900827137522073616) (lf 1071984262045827142) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 127555698294953) (lf 6715425574329711493144) (lf 127555698294953) (lf 127555698294953)) (node (lf 16040714443) (lf 909804095509413900) (lf 16040714443) (lf 16040714443)) (node (lf 69827243729007) (lf 909811792090578970) (lf 69827243729007) (lf 69827243729007)) (lf 963859940924637212))) (node (node (node (lf 40134926082057) (lf 1080958479508570156) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680295) (lf 76970511835148) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569883) (lf 9224281842053018107918) (lf 14698569883) (lf 14698569883)) (node (lf 3309875) (lf 115454224252966) (lf 3309875) (lf 3309875))) (node (node (lf 96766755192968) (lf 981891933633462330) (lf 96766755192968) (lf 96766755192968)) (node (lf 16980091067) (lf 7748272096877392019464) (lf 16980091067) (lf 16980091067)) (node (lf 16913399980) (lf 8560172037099036901396) (lf 16913399980) (lf 16913399980)) (node (lf 3375473) (lf 1071984262045827114) (lf 3375473) (lf 3375473))) (node (node (lf 8043618172539877081226) (lf 1135043456478969976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259987013) (lf 1107960283043086344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144050661371822294) (lf 135247849472022) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 878288798956634136) (lf 9003083080138081812562) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 26941189349415) (lf 9371720694350722990108) (lf 26941189349415) (lf 26941189349415)) (node (lf 1522266157846528083) (lf 8781316789903305113614) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056895) (lf 909811792090808346) (lf 1056895) (lf 1056895)) (lf 878300893987373086))) (node (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 2416189462) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 909808493555531796) (lf 6241755165) (lf 6241755165)) (node (lf 3293509) (lf 130849266253862) (lf 3293509) (lf 3293509))) (node (node (lf 117108257235091) (lf 1135017068199903304) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341871) (lf 9076464691784659927048) (lf 8523341871) (lf 8523341871)) (node (lf 1144046262788145326) (lf 84665214124054) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3187075) (lf 1044946171204288562) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850933027127318) (lf 6420178585559972954128) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 58829979623499) (lf 9076842994153359736840) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905708339384) (lf 1098989367538040854) (lf 136905708339384) (lf 136905708339384)) (lf 927831143637172248)) (node (node (lf 3288719405) (lf 7527055295275178770462) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 7453178238191565750286) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293453) (lf 127550328487972) (lf 3293453) (lf 3293453)) (lf 1116982328389730334))) (node (node (node (lf 918828891648401546) (lf 963869287243235380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622825) (lf 137447141048353) (lf 16711622825) (lf 16711622825)) (node (lf 729121) (lf 81368558370836) (lf 729121) (lf 729121)) (node (lf 3195219) (lf 1126030756914511910) (lf 3195219) (lf 3195219))) (node (node (lf 47832447049751) (lf 963883580894396494) (lf 47832447049751) (lf 47832447049751)) (node (lf 499745) (lf 693629111956094984) (lf 499745) (lf 499745)) (node (lf 16846315731) (lf 111055640756246) (lf 16846315731) (lf 16846315731)) (node (lf 3473791) (lf 1071964470836248644) (lf 3473791) (lf 3473791))) (node (node (lf 3154452519) (lf 9371648634557661675544) (lf 3154452519) (lf 3154452519)) (node (lf 12249052440094493409292) (lf 1044912086343401484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140204578660539) (lf 84665214205978) (lf 140204578660539) (lf 140204578660539)) (lf 878294296783290396)) (node (node (lf 16174686381) (lf 8043699242826365239336) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254295) (lf 945833992576614414) (lf 65426915254295) (lf 65426915254295)) (node (lf 3277083) (lf 1098986069003108388) (lf 3277083) (lf 3277083)) (lf 918826693899681832)))) (node (node (node (node (lf 319497) (lf 900814494413422636) (lf 319497) (lf 319497)) (node (lf 93089501971846011145191444) (lf 7896107283534492270646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 1098956382189010958) (lf 1794139) (lf 1794139)) (node (lf 3506473) (lf 1099009158747635748) (lf 3506473) (lf 3506473))) (node (node (lf 927837191354310794) (lf 981891933365026870) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 5460866824533992112136) (lf 4094124077) (lf 4094124077)) (node (lf 136355079848104) (lf 1071938082556952596) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162467) (lf 127550328717354) (lf 3162467) (lf 3162467))) (node (node (lf 102815008792731) (lf 1135024764781297750) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 1107960283042988040) (lf 117111747322053) (lf 117111747322053)) (node (lf 69827109511255) (lf 127550328487958) (lf 69827109511255) (lf 69827109511255)) (node (lf 927848735286345744) (lf 1099009158747635782) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 1342104577880981547) (lf 7896134288639582126104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130855776895118) (lf 1107962482066505740) (lf 130855776895118) (lf 130855776895118)) (node (lf 14093889002893308969022) (lf 1125984577425588250) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 1080953531236483100))) (node (node (node (lf 110512261243017) (lf 878301994572759086) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 78073982926862) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 9224317870850037137422) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359031) (lf 135247849472038) (lf 3359031) (lf 3359031))) (node (node (lf 14161240211) (lf 1144016570873266234) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 9224011622776840503304) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574799) (lf 1044916484390305812) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506545) (lf 909834881834975282) (lf 3506545) (lf 3506545))) (node (node (lf 85837127663781805736280076) (lf 1144052856904466556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 7748515291257270468616) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 1044942872669356054) (lf 2039929) (lf 2039929)) (node (lf 878296495538143256) (lf 9224480056511715786868) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 61026049810471) (lf 8043699236229295472668) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 78067875889166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3187075) (lf 9224281848650087874586) (lf 3187075) (lf 3187075)) (lf 900809546275553310))) (node (node (node (lf 42334217805837) (lf 819754099167117364) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 4697890838) (lf 8120639541) (lf 8120639541)) (node (lf 2089179) (lf 1098959680723664916) (lf 2089179) (lf 2089179)) (node (lf 3539273) (lf 945866977925742630) (lf 3539273) (lf 3539273))) (node (node (lf 117110136316053) (lf 927853684363739212) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325087) (lf 74769341005832) (lf 12819325087) (lf 12819325087)) (node (lf 13577380161132323012656) (lf 909811792090447894) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342715) (lf 1044950569250865202) (lf 3342715) (lf 3342715))) (node (node (lf 10671579279) (lf 9297870661063897497616) (lf 10671579279) (lf 10671579279)) (node (lf 120410416455883) (lf 639588115719241740) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827377979451) (lf 1098993765584617494) (lf 69827377979451) (lf 69827377979451)) (lf 963859940656201752)) (node (node (lf 3288703017) (lf 7379517371482252951582) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400518164) (lf 78067876003854) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3490065) (lf 137447141097508) (lf 3490065) (lf 3490065)) (lf 774711505823563816))) (node (node (node (lf 25840603766799) (lf 1080962877555081268) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064487963) (lf 130849265991713) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990851) (lf 1071938082556903444) (lf 1990851) (lf 1990851)) (node (lf 3342675) (lf 4698030122) (lf 3342675) (lf 3342675))) (node (node (lf 84628054252200188107210772) (lf 1135020366734786638) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 74769609555976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727597867061) (lf 2818883606) (lf 68727597867061) (lf 68727597867061)) (node (lf 878285499884830736) (lf 9224317900536851087428) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1384489) (lf 6641539518842936737816) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 76969169698828) (lf 13758931085) (lf 13758931085)) (node (lf 1144052310303523002) (lf 1107970178647621658) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 810737553593761820)) (node (node (lf 8855234388183685070992) (lf 9371729710346070769708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426780905495) (lf 1107963581577871374) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 130849266253860) (lf 3490077) (lf 3490077)) (lf 954855490918711336)))) (node (node (node (node (lf 581647) (lf 927836092177694764) (lf 581647) (lf 581647)) (node (lf 134702591025301) (lf 9371864826031473524794) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626072694859) (lf 8781532962685419290638) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260715) (lf 1126035154961088548) (lf 3260715) (lf 3260715))) (node (node (lf 82209907429036952849072136) (lf 1144014371850010678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 639585915353808904) (lf 4094074909) (lf 4094074909)) (node (lf 8255266891) (lf 81368558485524) (lf 8255266891) (lf 8255266891)) (node (lf 3309923) (lf 137447141326890) (lf 3309923) (lf 3309923))) (node (node (lf 102814874558603) (lf 1117012567442522202) (lf 102814874558603) (lf 102814874558603)) (node (lf 116561924366530) (lf 74771488653320) (lf 116561924366530) (lf 116561924366530)) (node (lf 1684415537923154006) (lf 137447141097494) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 981891930814890000) (lf 8781596046065551425610) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 9224281840953506480140) (lf 5436465169) (lf 5436465169)) (node (lf 17114816751) (lf 945840589646479386) (lf 17114816751) (lf 17114816751)) (lf 1135014318951071772))) (node (node (node (lf 109962438312073) (lf 918829992434565166) (lf 109962438312073) (lf 109962438312073)) (node (lf 135252682408119) (lf 78070023462926) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869909) (lf 9224443971639603740686) (lf 6241869909) (lf 6241869909)) (node (lf 3375425) (lf 945863679390810150) (lf 3375425) (lf 3375425))) (node (node (lf 46731190542357) (lf 927851487487967304) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 666607514191822856) (lf 4228341815) (lf 4228341815)) (node (lf 13503521126143666798638) (lf 9224317874148572020756) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3211639) (lf 111055641034802) (lf 3211639) (lf 3211639))) (node (node (lf 103914386186381) (lf 6420151563962208682000) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595131529) (lf 1044909887320539144) (lf 128106595131529) (lf 128106595131529)) (node (lf 113643749955258445145505848) (lf 115454224416790) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 878300893584719896)) (node (node (lf 131403519221903) (lf 6346436652957855711262) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 909805195020648462) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 2818883620) (lf 3416479) (lf 3416479)) (lf 927831144039825438))) (node (node (node (lf 86321394720907) (lf 900818892459933748) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639157) (lf 84664811528218) (lf 12416639157) (lf 12416639157)) (node (lf 1761439) (lf 693635709831168020) (lf 1761439) (lf 1761439)) (node (lf 3293515) (lf 1071972167417741350) (lf 3293515) (lf 3293515))) (node (node (lf 954862087250813074) (lf 963882483530252364) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17114325175) (lf 74771488489480) (lf 17114325175) (lf 17114325175)) (node (lf 16175194289) (lf 1098962979258581014) (lf 16175194289) (lf 16175194289)) (node (lf 3441021) (lf 1071984262045827122) (lf 3441021) (lf 3441021))) (node (node (lf 270365) (lf 6420169582758764707864) (lf 270365) (lf 270365)) (node (lf 927853687049044106) (lf 8781289767206029213708) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13946297033705294348346) (lf 1099005860212703254) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1080953530968047640)) (node (node (lf 7583703081) (lf 7896107270340352737310) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 909805195020763150) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326229) (lf 115454224252964) (lf 3326229) (lf 3326229)) (lf 810740302842593320))) (node (node (node (lf 43433863667727) (lf 1144021519816441908) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949035) (lf 135247849472033) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642313) (lf 882786895388786708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 130849266090026) (lf 3359063) (lf 3359063))) (node (node (lf 10268868744) (lf 963886881576763476) (lf 10268868744) (lf 10268868744)) (node (lf 1548473) (lf 1044909887320260616) (lf 1548473) (lf 1548473)) (node (lf 1675407238955171892) (lf 111055640772630) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 756694357259911184) (lf 1044946171204288582) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 57727112241161) (lf 9297870665461944008728) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 76969169731596) (lf 61028331806735) (lf 61028331806735)) (node (lf 14020102025499227619388) (lf 909811792090546202) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 900809546141335580)) (node (node (lf 168229171789875) (lf 9371864818334892130348) (lf 168229171789875) (lf 168229171789875)) (node (lf 12618104419557713690646) (lf 78070023536654) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3440927) (lf 945866977925742628) (lf 3440927) (lf 3440927)) (lf 981877088682983464))))) (node (node (node (node (node (lf 1335435) (lf 1144006675268616232) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 9371900848231422787630) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 1125977980355821582) (lf 8120901719) (lf 8120901719)) (node (lf 3227941) (lf 1071972167417741348) (lf 3227941) (lf 3227941))) (node (node (lf 113810124972175) (lf 918841538581725238) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001528610971) (lf 1107993268392067105) (lf 138001528610971) (lf 138001528610971)) (node (lf 136905372803273) (lf 1098959680723795988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375457) (lf 945863679390810154) (lf 3375457) (lf 3375457))) (node (node (lf 50029859676187) (lf 1135023665269669972) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663171) (lf 74770146443272) (lf 1663171) (lf 1663171)) (node (lf 136905641074869) (lf 135247849373718) (lf 136905641074869) (lf 136905641074869)) (node (lf 819744752043212816) (lf 1098993765584617542) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 128104984289417) (lf 9371702677753190219800) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322785372643846045710) (lf 945832893065084940) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16980549821) (lf 84665751126042) (lf 16980549821) (lf 16980549821)) (lf 927848736091652124))) (node (node (node (lf 22541666230281) (lf 963877534184423468) (lf 22541666230281) (lf 22541666230281)) (node (lf 134153036538004) (lf 76968028717068) (lf 134153036538004) (lf 134153036538004)) (node (lf 12765696388745191309338) (lf 1125977980356050958) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3195187) (lf 137447141097510) (lf 3195187) (lf 3195187))) (node (node (lf 792713258540826760) (lf 954865386523361338) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685107381) (lf 639585917232857096) (lf 12685107381) (lf 12685107381)) (node (lf 16174915757) (lf 1098959680723894292) (lf 16174915757) (lf 16174915757)) (node (lf 3260783) (lf 1098993765584617514) (lf 3260783) (lf 3260783))) (node (node (lf 6862900449933387776138) (lf 1135039058432458864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 1044909887320375304) (lf 1646665) (lf 1646665)) (node (lf 140204444672183) (lf 127550328553494) (lf 140204444672183) (lf 140204444672183)) (node (lf 734172511369134104) (lf 9224416983027188301898) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 12684992653) (lf 8855148809891132719132) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 666610812726706190) (lf 7583965201) (lf 7583965201)) (node (lf 17114783935) (lf 7453367395972985421850) (lf 17114783935) (lf 17114783935)) (lf 878296495940796446))) (node (node (node (lf 10403045515) (lf 963865988708352046) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 882786895388745748) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 81367216078868) (lf 8389369941) (lf 8389369941)) (node (lf 3522881) (lf 111055641034790) (lf 3522881) (lf 3522881))) (node (node (lf 1243039680132513813) (lf 981894680869027912) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309023) (lf 7748299118475156291592) (lf 4228309023) (lf 4228309023)) (node (lf 139654084813006) (lf 9224470996535902896148) (lf 139654084813006) (lf 139654084813006)) (node (lf 3473785) (lf 135247849635890) (lf 3473785) (lf 3473785))) (node (node (lf 103364630315148) (lf 9371648630159615164432) (lf 103364630315148) (lf 103364630315148)) (node (lf 127556839309448) (lf 9224317867551502254088) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905641238713) (lf 137447141326870) (lf 136905641238713) (lf 136905641238713)) (lf 900809545872900120)) (node (node (lf 1071961176731410574) (lf 7822194193255813709854) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158293) (lf 693632410490978318) (lf 64327135158293) (lf 64327135158293)) (node (lf 3178765) (lf 130849265991716) (lf 3178765) (lf 3178765)) (lf 981874339568369694))) (node (node (node (lf 112711552966797) (lf 927848737702264884) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 107756703219745) (lf 12416622745) (lf 12416622745)) (node (lf 761945) (lf 81366679322644) (lf 761945) (lf 761945)) (node (lf 3408207) (lf 1108013059601661990) (lf 3408207) (lf 3408207))) (node (node (lf 47832447000599) (lf 1144026466477916236) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 1098953083653898248) (lf 516145) (lf 516145)) (node (lf 16443662547) (lf 3355738134) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 1126035154961088562) (lf 3383707) (lf 3383707))) (node (node (lf 160532187643941) (lf 7895909108658213191704) (lf 160532187643941) (lf 160532187643941)) (node (lf 51132458688581) (lf 76968364261388) (lf 51132458688581) (lf 51132458688581)) (node (lf 139105067229403) (lf 1126030756914511894) (lf 139105067229403) (lf 139105067229403)) (lf 734173611149213724)) (node (node (lf 16174686383) (lf 9371765736944066543656) (lf 16174686383) (lf 16174686383)) (node (lf 134154714382484) (lf 882783596853903374) (lf 134154714382484) (lf 134154714382484)) (node (lf 3490073) (lf 107756837699620) (lf 3490073) (lf 3490073)) (lf 878304193193394216)))) (node (node (node (node (lf 106663500726410) (lf 819749701120606252) (lf 106663500726410) (lf 106663500726410)) (node (lf 64324987412501) (lf 9371873829932193398836) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 945833992576712718) (lf 5973385241) (lf 5973385241)) (node (lf 3326247) (lf 1071984262045827108) (lf 3326247) (lf 3326247))) (node (node (lf 927828394321764490) (lf 963870386754863158) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 137451705688218) (lf 945866977925742625) (lf 137451705688218) (lf 137451705688218)) (node (lf 136355549880520) (lf 882786895388819476) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490145) (lf 1126007667169984554) (lf 3490145) (lf 3490145))) (node (node (lf 1270064576834273307) (lf 981902379597906006) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178125984563269) (lf 1044909887320277000) (lf 178125984563269) (lf 178125984563269)) (node (lf 1117027414004367540) (lf 4697964566) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 918823943845543952) (lf 1099005860212703302) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 127555161366664) (lf 7896017195049270280216) (lf 127555161366664) (lf 127555161366664)) (node (lf 13893197967) (lf 1044912086343794700) (lf 13893197967) (lf 13893197967)) (node (lf 115457138711704186634747966) (lf 945840589646413850) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 963877533110681628))) (node (node (node (lf 92919001391241) (lf 1144008874291871788) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239992635415) (lf 1071933684510367756) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846119115) (lf 8560235084195285319694) (lf 16846119115) (lf 16846119115)) (node (lf 3326259) (lf 127550328553510) (lf 3326259) (lf 3326259))) (node (node (lf 96766755176584) (lf 1080966176089964602) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685058221) (lf 8559928836122088685576) (lf 12685058221) (lf 12685058221)) (node (lf 16107798700) (lf 8781532965983954173972) (lf 16107798700) (lf 16107798700)) (node (lf 3441009) (lf 1126030756914511914) (lf 3441009) (lf 3441009))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1125974681821003784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144050661371822262) (lf 137447141163030) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 756694357796782104) (lf 9224444009022999085138) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 26941189349391) (lf 9371729701549977747484) (lf 26941189349391) (lf 26941189349391)) (node (lf 185823237144659) (lf 9002677718788222386190) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056893) (lf 945840589646643226) (lf 1056893) (lf 1056893)) (lf 819744752982736926))) (node (node (node (lf 24740957921293) (lf 1116988376039227438) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639543) (lf 2550407190) (lf 8120639543) (lf 8120639543)) (node (lf 8389369885) (lf 945837291111366676) (lf 8389369885) (lf 8389369885)) (node (lf 3342661) (lf 134148203790374) (lf 3342661) (lf 3342661))) (node (node (lf 117108525670547) (lf 1135017070347386952) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341855) (lf 9224038644374604775432) (lf 8523341855) (lf 8523341855)) (node (lf 139654017433774) (lf 84665750994966) (lf 139654017433774) (lf 139654017433774)) (node (lf 3219847) (lf 1071967769371164722) (lf 3219847) (lf 3219847))) (node (node (lf 10551816850933027127310) (lf 6641539514444890226704) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1486246156383649867) (lf 9003083039456151584776) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905574121656) (lf 1107996566926999574) (lf 136905574121656) (lf 136905574121656)) (lf 927848735823216664)) (node (node (lf 3288719401) (lf 7822203200455068467230) (lf 3288719401) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 7748326143371455447054) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3375377) (lf 130849266024484) (lf 3375377) (lf 3375377)) (lf 1134996726899245086))) (node (node (node (lf 918828892453707914) (lf 963877534721294388) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711622809) (lf 2818883617) (lf 16711622809) (lf 16711622809)) (node (lf 663585) (lf 909808493555646484) (lf 663585) (lf 663585)) (node (lf 3227987) (lf 1108019656671526950) (lf 3227987) (lf 3227987))) (node (node (lf 5838921751) (lf 981897979403911246) (lf 5838921751) (lf 5838921751)) (node (lf 466993) (lf 7231817306008113594376) (lf 466993) (lf 466993)) (node (lf 1126035163149394130) (lf 115454224138262) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3506559) (lf 1098986069003124804) (lf 3506559) (lf 3506559))) (node (node (lf 3691323431) (lf 6198817661073102192664) (lf 3691323431) (lf 3691323431)) (node (lf 13758980293) (lf 1107962482066112524) (lf 13758980293) (lf 13758980293)) (node (lf 1144052860663513306) (lf 84665751076890) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 774708756574732316)) (node (node (lf 11879653521) (lf 9371864816135868874792) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 1044913185855160334) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375389) (lf 111055641034788) (lf 3375389) (lf 3375389)) (lf 918841537642201128)))) (node (node (node (node (lf 581641) (lf 900827139401121836) (lf 581641) (lf 581641)) (node (lf 93091568025198314593337380) (lf 9371864823832450269238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626206978131) (lf 1107963581577969678) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522857) (lf 1108016358136594468) (lf 3522857) (lf 3522857))) (node (node (lf 1187857) (lf 1080963977066709046) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 630578716099051528) (lf 4094124061) (lf 4094124061)) (node (lf 8255299691) (lf 1098959680723828756) (lf 8255299691) (lf 8255299691)) (node (lf 3195235) (lf 130849266253866) (lf 3195235) (lf 3195235))) (node (node (lf 120407194837147) (lf 1135024766928781398) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 1125974681820905480) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 69827109511223) (lf 130849266024470) (lf 69827109511223) (lf 69827109511223)) (node (lf 954870333050617872) (lf 1108016358136594502) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 1342130966160048171) (lf 6198817663272125448220) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465229) (lf 1125976880844423180) (lf 5436465229) (lf 5436465229)) (node (lf 140204578889967) (lf 882790193923768346) (lf 140204578889967) (lf 140204578889967)) (lf 1080971123422527516))) (node (node (node (lf 92369178460297) (lf 837765199141748782) (lf 92369178460297) (lf 92369178460297)) (node (lf 93696104730989123407855654) (lf 78073982959630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 8781695092272004923406) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522871) (lf 137447141163046) (lf 3522871) (lf 3522871))) (node (node (lf 115459056894099) (lf 918844286085726280) (lf 115459056894099) (lf 115459056894099)) (node (lf 16980091053) (lf 666607513118081032) (lf 16980091053) (lf 16980091053)) (node (lf 69826572574767) (lf 1098959680724058132) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539313) (lf 1044942872669356082) (lf 3539313) (lf 3539313))) (node (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99135164195684672269221896) (lf 8560172030501967134728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528440393833) (lf 1098986069003108374) (lf 66528440393833) (lf 66528440393833)) (lf 783715955561054232)) (node (node (lf 61026049810447) (lf 9298077833243826683932) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929206032956583854226) (lf 78068144324622) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3252619) (lf 9224317877447106904090) (lf 3252619) (lf 3252619)) (lf 900827138461597726))) (node (node (node (lf 1206988891270283277) (lf 878301994975412276) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3825541145) (lf 111055640731670) (lf 3825541145) (lf 3825541145)) (node (lf 1794207) (lf 1107966880112623636) (lf 1794207) (lf 1794207)) (node (lf 3162443) (lf 1071967769371164710) (lf 3162443) (lf 3162443))) (node (node (lf 117110136348821) (lf 927853686511222860) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325179) (lf 74769609441288) (lf 17114325179) (lf 17114325179)) (node (lf 111225898279995991730552880) (lf 945840589646282774) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375485) (lf 1071972167417741362) (lf 3375485) (lf 3375485))) (node (node (lf 12819095707) (lf 9371720687753653223440) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455051) (lf 639588116256112652) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727731871803) (lf 1108000964973576214) (lf 68727731871803) (lf 68727731871803)) (lf 963877532842246168)) (node (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 78068144439310) (lf 134704470319301) (lf 134704470319301)) (node (lf 3178773) (lf 107756703334436) (lf 3178773) (lf 3178773)) (lf 878296496611885096))) (node (node (node (lf 43432789811215) (lf 1116991674574110772) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576115755) (lf 4698030113) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990819) (lf 1098959680723779604) (lf 1990819) (lf 1990819)) (node (lf 3391829) (lf 111055640870954) (lf 3391829) (lf 3391829))) (node (node (lf 84628054252200188107210760) (lf 1135020368882270286) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 74770146426888) (lf 1564861) (lf 1564861)) (node (lf 66528305913909) (lf 3355754518) (lf 66528305913909) (lf 66528305913909)) (node (lf 734172510832263184) (lf 8781695121958818873412) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 26940786663461) (lf 6862900447727854010392) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 76970511876108) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072701) (lf 1125984577425539098) (lf 2072701) (lf 2072701)) (lf 819744752848519196)) (node (node (lf 32439284441139) (lf 6862999537914772619308) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419557713788998) (lf 1125977980355788814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3522845) (lf 134148203790372) (lf 3522845) (lf 3522845)) (lf 954870334661230632)))) (node (node (node (node (lf 319511) (lf 927848737165393964) (lf 319511) (lf 319511)) (node (lf 134702859460757) (lf 9298122893429356281928) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033349713947) (lf 945833992576876558) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 3355787302) (lf 3309867) (lf 3309867))) (node (node (lf 82209907429036952849055752) (lf 900822190994817082) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 5682236760618164142088) (lf 8389107765) (lf 8389107765)) (node (lf 8255266859) (lf 909808493555761172) (lf 8255266859) (lf 8255266859)) (node (lf 3342691) (lf 945866977925742634) (lf 3342691) (lf 3342691))) (node (node (lf 120407060603019) (lf 1135026963804553306) (lf 120407060603019) (lf 120407060603019)) (node (lf 47834058006599) (lf 1125974681820938248) (lf 47834058006599) (lf 47834058006599)) (node (lf 1684412239320891446) (lf 107756703334422) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 1080953530431176720) (lf 9076743951245441122378) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 26941055131685) (lf 7379409283991684235292) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 8781596011980690964492) (lf 5436448841) (lf 5436448841)) (node (lf 140204578824383) (lf 1044919782925025306) (lf 140204578824383) (lf 140204578824383)) (lf 1144003926019784732))) (node (node (node (lf 900812294652559497) (lf 918841538044854318) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135252682408119) (lf 1071934784021995534) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869901) (lf 693635708220522516) (lf 6241869901) (lf 6241869901)) (node (lf 3408193) (lf 1044942872669356070) (lf 3408193) (lf 3408193))) (node (node (lf 46732801155093) (lf 954873083104755784) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 666607514460258312) (lf 4228341807) (lf 4228341807)) (node (lf 13503584176538449985582) (lf 9003056024455457079316) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3252619) (lf 115454224416818) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 6862873421732043227152) (lf 103914386137229) (lf 103914386137229)) (node (lf 15570903236) (lf 1071931485487415304) (lf 15570903236) (lf 15570903236)) (node (lf 113643749955257345633878072) (lf 127550328717334) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819744752580083736)) (node (node (lf 131404458745999) (lf 8043537107742221467678) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 1071934784021905422) (lf 51132995625029) (lf 51132995625029)) (node (lf 3449251) (lf 3355754532) (lf 3449251) (lf 3449251)) (lf 954852741804097566))) (node (node (node (lf 95118293049483) (lf 900827139937992756) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639145) (lf 882790193923629082) (lf 12416639145) (lf 12416639145)) (node (lf 2089167) (lf 693635711173345300) (lf 2089167) (lf 2089167)) (node (lf 3342667) (lf 1098993765584617510) (lf 3342667) (lf 3342667))) (node (node (lf 954862087519248530) (lf 981896879892283468) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226783) (lf 909801896485765128) (lf 12819226783) (lf 12819226783)) (node (lf 16175145137) (lf 1107970178647539734) (lf 16175145137) (lf 16175145137)) (node (lf 3473789) (lf 1099005860212703282) (lf 3473789) (lf 3473789))) (node (node (lf 270361) (lf 6862891440528599253016) (lf 270361) (lf 270361)) (node (lf 981896882577490058) (lf 9076437672385918910476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13946306040904549089338) (lf 1108013059601661974) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1116982327987077144)) (node (node (lf 7583703057) (lf 9371720700947792756776) (lf 7583703057) (lf 7583703057)) (node (lf 134154714497220) (lf 945833992576598030) (lf 134154714497220) (lf 134154714497220)) (node (lf 3375385) (lf 127550328553508) (lf 3375385) (lf 3375385)) (lf 878300894658461736))) (node (node (node (lf 87420906365067) (lf 837769597188259894) (lf 87420906365067) (lf 87420906365067)) (node (lf 67623924949019) (lf 107756837699617) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642281) (lf 81368558387220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424599) (lf 134148203626538) (lf 3424599) (lf 3424599))) (node (node (lf 12349284500) (lf 981901277938794580) (lf 12349284500) (lf 12349284500)) (node (lf 1548465) (lf 1071931485487136776) (lf 1548465) (lf 1548465)) (node (lf 139104933028083) (lf 115454224154646) (lf 139104933028083) (lf 139104933028083)) (node (lf 878294295977984016) (lf 1098989367538040902) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 57727112224777) (lf 7527028270378879615000) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 909804095509184524) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792889672658288700) (lf 945840589646381082) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 900827138327379996)) (node (node (lf 168229171806259) (lf 9371873825534146887724) (lf 168229171806259) (lf 168229171806259)) (node (lf 16577650899) (lf 909805195020812302) (lf 16577650899) (lf 16577650899)) (node (lf 3473695) (lf 1044946171204288548) (lf 3473695) (lf 3473695)) (lf 981891932425502760))))) (node (node (node (node (node (lf 1597579) (lf 1144021519011135528) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 7896026217641687826484) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401625) (lf 882783596854001678) (lf 5973401625) (lf 5973401625)) (node (lf 3260709) (lf 1098993765584617508) (lf 3260709) (lf 3260709))) (node (node (lf 113811198713999) (lf 927841589735833654) (lf 113811198713999) (lf 113811198713999)) (node (lf 104466222637210) (lf 111055641034785) (lf 104466222637210) (lf 104466222637210)) (node (lf 136905372803241) (lf 1107966880112754708) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408225) (lf 1044942872669356074) (lf 3408225) (lf 3408225))) (node (node (lf 50031738724379) (lf 1135023667417153620) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 882780298319020040) (lf 1728707) (lf 1728707)) (node (lf 139104664330421) (lf 137447141064726) (lf 139104664330421) (lf 139104664330421)) (node (lf 837759150552727568) (lf 1108000964973576262) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 128105521160329) (lf 7895981166252251250712) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920481182758551566) (lf 1107962482066341900) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139105000128700) (lf 882790193923702810) (lf 139105000128700) (lf 139105000128700)) (lf 954852741669879836))) (node (node (node (lf 40133852274697) (lf 981879287706239020) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 693631310643806220) (lf 1499191) (lf 1499191)) (node (lf 14698569931) (lf 7748542316153569624078) (lf 14698569931) (lf 14698569931)) (node (lf 3227955) (lf 107756703334438) (lf 3227955) (lf 3227955))) (node (node (lf 79724123619464) (lf 963872585778118714) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685107373) (lf 639585918575034376) (lf 12685107373) (lf 12685107373)) (node (lf 16980222125) (lf 1125981278890770452) (lf 16980222125) (lf 16980222125)) (node (lf 3285391) (lf 1108000964973576234) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 1135039060579942512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453701) (lf 1071931485487251464) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905775308983) (lf 130849266090006) (lf 136905775308983) (lf 136905775308983)) (node (lf 878287699444989976) (lf 9224444004624952574026) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 103365905588364) (lf 9150296715071022415900) (lf 103365905588364) (lf 103365905588364)) (node (lf 1728595) (lf 666610812995141646) (lf 1728595) (lf 1728595)) (node (lf 17114718399) (lf 7748515301152875118618) (lf 17114718399) (lf 17114718399)) (lf 783715955963707422))) (node (node (node (lf 13624270987) (lf 981880387217866798) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 945837291111456788) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 882786895388655636) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 115454224416806) (lf 3547567) (lf 3547567))) (node (node (lf 86321931657363) (lf 1080973872671359048) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341879) (lf 8559955857719852957704) (lf 8523341879) (lf 8523341879)) (node (lf 139654084812974) (lf 84664811470870) (lf 139654084812974) (lf 139654084812974)) (node (lf 3506553) (lf 137447141326898) (lf 3506553) (lf 3506553))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8781695088973470040072) (lf 1663051) (lf 1663051)) (node (lf 136905708437736) (lf 945866977925742614) (lf 136905708437736) (lf 136905708437736)) (lf 900827138058944536)) (node (node (lf 130854635823246) (lf 8855211861385427648542) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327403610133) (lf 693632410759413774) (lf 64327403610133) (lf 64327403610133)) (node (lf 3244301) (lf 135247849373732) (lf 3244301) (lf 3244301)) (lf 981891931754414110))) (node (node (node (lf 774704907479523466) (lf 954862087988478004) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622837) (lf 130849265975329) (lf 16711622837) (lf 16711622837)) (node (lf 761889) (lf 81367216193556) (lf 761889) (lf 761889)) (node (lf 3457359) (lf 1099009158747635750) (lf 3457359) (lf 3457359))) (node (node (lf 3691241495) (lf 954876381639639118) (lf 3691241495) (lf 3691241495)) (node (lf 516129) (lf 1107960283042856968) (lf 516129) (lf 516129)) (node (lf 16846348531) (lf 107756703219734) (lf 16846348531) (lf 16846348531)) (node (lf 3408255) (lf 909834881834991684) (lf 3408255) (lf 3408255))) (node (node (lf 160532187676709) (lf 8043483061248158040088) (lf 160532187676709) (lf 160532187676709)) (node (lf 42336231399437) (lf 882782497342144524) (lf 42336231399437) (lf 42336231399437)) (node (lf 139105067032763) (lf 1108019656671526934) (lf 139105067032763) (lf 139105067032763)) (lf 878288799225069596)) (node (node (lf 11879686313) (lf 9371783751342576058408) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 78070023503886) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 945863679390810148) (lf 3522841) (lf 3522841)) (lf 900812295390167080)))) (node (node (node (node (lf 122889) (lf 837764099630121004) (lf 122889) (lf 122889)) (node (lf 33538661720085) (lf 9371927873127721943092) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973286937) (lf 1044913185855258638) (lf 5973286937) (lf 5973286937)) (node (lf 3424553) (lf 1108013059601661988) (lf 3424553) (lf 3424553))) (node (node (lf 927837190414786698) (lf 963877534855512118) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548349) (lf 1098993765584617505) (lf 1548349) (lf 1548349)) (node (lf 136355549880488) (lf 909808493555695636) (lf 136355549880488) (lf 136355549880488)) (node (lf 3514795) (lf 111055641034794) (lf 3514795) (lf 3514795))) (node (node (lf 1270064576834289691) (lf 1080981569252753494) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 178126521434181) (lf 1071931485487153160) (lf 178126521434181) (lf 178126521434181)) (node (lf 1135041812513849524) (lf 111055640805398) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 918841536031588368) (lf 1108013059601662022) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 127555698237576) (lf 7896026202248525037592) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532717199) (lf 1071933684510670860) (lf 131405532717199) (lf 131405532717199)) (node (lf 14093889002893577470014) (lf 1071941381091835930) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 981874339434151964))) (node (node (node (lf 110511187435657) (lf 810743601377476654) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 78067741761550) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698504347) (lf 8781596013080202592270) (lf 14698504347) (lf 14698504347)) (node (lf 3391797) (lf 130849266090022) (lf 3391797) (lf 3391797))) (node (node (lf 10403094675) (lf 1116994973108994106) (lf 10403094675) (lf 10403094675)) (node (lf 12685058205) (lf 8781289765007005958152) (lf 12685058205) (lf 12685058205)) (node (lf 16913105068) (lf 9224254823753788719124) (lf 16913105068) (lf 16913105068)) (node (lf 3457393) (lf 1108019656671526954) (lf 3457393) (lf 3457393))) (node (node (lf 15944730714125) (lf 1144050655733727352) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 882780298453483528) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117028513516011702) (lf 107756837699606) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 878294296514854936) (lf 9003083092232709718120) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 34637770743847) (lf 7822320292945868685340) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823505580115) (lf 693632409685639182) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056889) (lf 1071941381092065306) (lf 1056889) (lf 1056889)) (lf 837759151492251678))) (node (node (node (lf 42333143965709) (lf 1135002774548742190) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 2818842646) (lf 3825639465) (lf 3825639465)) (node (lf 1794263) (lf 1044916484389912596) (lf 1794263) (lf 1794263)) (node (lf 3424585) (lf 135247849635878) (lf 3424585) (lf 3424585))) (node (node (lf 99516339658901) (lf 1144024267454660680) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325111) (lf 693629111150755848) (lf 12819325111) (lf 12819325111)) (node (lf 1974385) (lf 882790193923571734) (lf 1974385) (lf 1974385)) (node (lf 3244411) (lf 1098989367538040882) (lf 3244411) (lf 3244411))) (node (node (lf 10551816850933027094542) (lf 6862900443329807499280) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1486246157188956235) (lf 9076897037348888281096) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2056315) (lf 1126010965704917014) (lf 2056315) (lf 2056315)) (lf 954852741401444376)) (node (node (lf 3288719377) (lf 6715425577628246376478) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 8781343811501069385742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440913) (lf 134148203560996) (lf 3440913) (lf 3440913)) (lf 1135014319085289502))) (node (node (node (lf 918828892453732493) (lf 981883685752750132) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9150418326558640242840) (lf 4697931809) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12987084339227268874272) (lf 945837291111481364) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3277139) (lf 1126035154961088550) (lf 3277139) (lf 3277139))) (node (node (lf 1253401) (lf 1080977171206242382) (lf 1253401) (lf 1253401)) (node (lf 466977) (lf 8559982879317617229832) (lf 466977) (lf 466977)) (node (lf 2007157) (lf 130849265975318) (lf 2007157) (lf 2007157)) (node (lf 3539327) (lf 7748542345840383574084) (lf 3539327) (lf 3539327))) (node (node (lf 3691372583) (lf 6346391613663047041048) (lf 3691372583) (lf 3691372583)) (node (lf 112713566560397) (lf 9224065668171392303116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144052860663513274) (lf 909811792090529818) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 783715955829489692)) (node (node (lf 16174686377) (lf 8043735271623384268840) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1071934784022036494) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391773) (lf 115454224416804) (lf 3391773) (lf 3391773)) (lf 927833893154439208)))) (node (node (node (node (lf 188431) (lf 918828892922937388) (lf 188431) (lf 188431)) (node (lf 93091568025198314593337364) (lf 9371873831031705026614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 882783596988366862) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162411) (lf 1126030756914511908) (lf 3162411) (lf 3162411))) (node (node (lf 82208726765350394861289480) (lf 1116992774085738550) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8389107771) (lf 630578717172793352) (lf 8389107771) (lf 8389107771)) (node (lf 7449960523) (lf 1125981278890704916) (lf 7449960523) (lf 7449960523)) (node (lf 3228003) (lf 134148203790378) (lf 3228003) (lf 3228003))) (node (node (lf 102814874558611) (lf 1144031964036055126) (lf 102814874558611) (lf 102814874558611)) (node (lf 112163609419970) (lf 74770146476040) (lf 112163609419970) (lf 112163609419970)) (node (lf 66528440148023) (lf 134148203560982) (lf 66528440148023) (lf 66528440148023)) (node (lf 963859940119330832) (lf 1126030756914511942) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 1342130966965354539) (lf 6346391615862070296604) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436465225) (lf 9002920912068589207564) (lf 5436465225) (lf 5436465225)) (node (lf 17114816759) (lf 84667093368858) (lf 17114816759) (lf 17114816759)) (lf 1116999920441557020))) (node (node (node (lf 109961364504713) (lf 900815593925050414) (lf 109961364504713) (lf 109961364504713)) (node (lf 93696104730989123407757334) (lf 78073983025166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 9224416950041839468558) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506491) (lf 107756837699622) (lf 3506491) (lf 3506491))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 5682263782215928414216) (lf 16980091037) (lf 16980091037)) (node (lf 62129856700463) (lf 8781596016378737475604) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178869) (lf 1071964470836232242) (lf 3178869) (lf 3178869))) (node (node (lf 86322065875085) (lf 5829855753602429288464) (lf 86322065875085) (lf 86322065875085)) (node (lf 99135754527527676485877768) (lf 9224254817156718952456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 113643749955258445950943288) (lf 1126007667169984534) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878297595049787416)) (node (node (lf 61026049777679) (lf 8043735265026314502172) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 78068681195534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3318163) (lf 8781695098869074690074) (lf 3318163) (lf 3318163)) (lf 918823944785068062))) (node (node (node (lf 1207006484530069517) (lf 837768497676632116) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639529) (lf 135247849332758) (lf 8120639529) (lf 8120639529)) (node (lf 1761487) (lf 1125981278890541076) (lf 1761487) (lf 1761487)) (node (lf 3244363) (lf 1126010965704917030) (lf 3244363) (lf 3244363))) (node (node (lf 810733705035423890) (lf 954875284275494988) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819292335) (lf 74770146312200) (lf 12819292335) (lf 12819292335)) (node (lf 13577380161131920359472) (lf 1044919782924828694) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3391869) (lf 1108000964973576242) (lf 3391869) (lf 3391869))) (node (node (lf 104464276209806) (lf 5829873772398985314328) (lf 104464276209806) (lf 104464276209806)) (node (lf 981897982156300482) (lf 639588117598289932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69827243499579) (lf 1126015363751493654) (lf 69827243499579) (lf 69827243499579)) (lf 981874339165716504)) (node (node (lf 7583703085) (lf 7527109338470707314718) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 78068681310222) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 4698030116) (lf 3277077) (lf 3277077)) (lf 783718705078321192))) (node (node (node (lf 43433863553039) (lf 1135006073083625524) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576115739) (lf 8657616946) (lf 34638576115739) (lf 34638576115739)) (node (lf 16241934498) (lf 1107966880112738324) (lf 16241934498) (lf 16241934498)) (node (lf 3424597) (lf 115454224252970) (lf 3424597) (lf 3424597))) (node (node (lf 84628054252200188107194376) (lf 1144027565989544014) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 882780298319003656) (lf 1564857) (lf 1564857)) (node (lf 68727329169461) (lf 107756703236118) (lf 68727329169461) (lf 68727329169461)) (node (lf 734173610343907344) (lf 9224416979728653418564) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 22542605918217) (lf 7600770210677578252312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 909804095509151756) (lf 1695823) (lf 1695823)) (node (lf 68727732084797) (lf 84665751093274) (lf 68727732084797) (lf 68727732084797)) (lf 878301993364799516)) (node (node (lf 1378133375436881971) (lf 9371765739143089799212) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12617969311018801217558) (lf 78068681359374) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3359007) (lf 135247849635876) (lf 3359007) (lf 3359007)) (lf 963862690173468712)))) (node (node (node (node (lf 581655) (lf 954857689941966892) (lf 581655) (lf 581655)) (node (lf 103366442524820) (lf 8043735291414593568844) (lf 103366442524820) (lf 103366442524820)) (node (lf 67626072694811) (lf 1071934784022298638) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326251) (lf 107756703268902) (lf 3326251) (lf 3326251))) (node (node (lf 79724190736521) (lf 900827140340645946) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 639585916293333000) (lf 4094009373) (lf 4094009373)) (node (lf 7181262891) (lf 945837291111596052) (lf 7181262891) (lf 7181262891)) (node (lf 3309929) (lf 1071967769371164714) (lf 3309929) (lf 3309929))) (node (node (lf 120409073885339) (lf 1144034163059310682) (lf 120409073885339) (lf 120409073885339)) (node (lf 5302198343) (lf 882780298319118344) (lf 5302198343) (lf 5302198343)) (node (lf 1684415537855774774) (lf 4698030102) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 1134996725959720976) (lf 9224317903835385970762) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 33538124898341) (lf 7600770212876601507868) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965261) (lf 9224317869750525509644) (lf 7583965261) (lf 7583965261)) (node (lf 17114816703) (lf 1098962979258777626) (lf 17114816703) (lf 17114816703)) (lf 756694358199435294))) (node (node (node (lf 9597722763) (lf 927837191689322542) (lf 9597722763) (lf 9597722763)) (node (lf 16510288055) (lf 1071934785297694734) (lf 16510288055) (lf 16510288055)) (node (lf 8389369947) (lf 81366276554772) (lf 8389369947) (lf 8389369947)) (node (lf 3440961) (lf 1071964470836232230) (lf 3440961) (lf 3440961))) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 666607514997129224) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735727) (lf 9003083046053221351444) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408249) (lf 127550328717362) (lf 3408249) (lf 3408249))) (node (node (lf 86321998758028) (lf 7600743184681767469072) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490487432) (lf 1098953083654291464) (lf 13490487432) (lf 13490487432)) (node (lf 136905775554793) (lf 130849266253846) (lf 136905775554793) (lf 136905775554793)) (lf 878301993096364056)) (node (node (lf 104465417232526) (lf 7379472335485979164702) (lf 104465417232526) (lf 104465417232526)) (node (lf 51132995624981) (lf 1098956382188781582) (lf 51132995624981) (lf 51132995624981)) (node (lf 3482023) (lf 107756703236132) (lf 3482023) (lf 3482023)) (lf 954870333990141982))) (node (node (node (lf 95118293082253) (lf 918833290969448500) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 909811792090505242) (lf 12416639129) (lf 12416639129)) (node (lf 1695903) (lf 8781343814799604269076) (lf 1695903) (lf 1695903)) (node (lf 3391821) (lf 1108000964973576230) (lf 3391821) (lf 3391821))) (node (node (lf 30238650343447) (lf 981896882039767116) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 945830694041600008) (lf 17114325167) (lf 17114325167)) (node (lf 132507124957360) (lf 1125984577425457174) (lf 132507124957360) (lf 132507124957360)) (node (lf 3506557) (lf 1099009158747635762) (lf 3506557) (lf 3506557))) (node (node (lf 270353) (lf 7379400274593406222360) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 9224011624975863758860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140204713140467) (lf 1126027458379579414) (lf 140204713140467) (lf 140204713140467)) (lf 1134996726496591896)) (node (node (lf 11879702701) (lf 6715398561528040243240) (lf 11879702701) (lf 11879702701)) (node (lf 117112082825364) (lf 1044913185855143950) (lf 117112082825364) (lf 117112082825364)) (node (lf 3408153) (lf 130849266090020) (lf 3408153) (lf 3408153)) (lf 819747502097350696))) (node (node (node (lf 96216999387275) (lf 900819991971561526) (lf 96216999387275) (lf 96216999387275)) (node (lf 67623924883483) (lf 107760797139012) (lf 67623924883483) (lf 67623924883483)) (node (lf 62129453998121) (lf 945837291111497748) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391835) (lf 135247849472042) (lf 3391835) (lf 3391835))) (node (node (lf 12349284488) (lf 981901280086278228) (lf 12349284488) (lf 12349284488)) (node (lf 1515697) (lf 1098953083654012936) (lf 1515697) (lf 1515697)) (node (lf 139104664576213) (lf 127550328455190) (lf 139104664576213) (lf 139104664576213)) (node (lf 774708755769425936) (lf 1107996566926999622) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 57727649128457) (lf 7600815246673852039192) (lf 57727649128457) (lf 57727649128457)) (node (lf 43435743043599) (lf 1107962482066276364) (lf 43435743043599) (lf 43435743043599)) (node (lf 14020102025499227422780) (lf 1071941381091803162) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 918823944650850332)) (node (node (lf 1482805) (lf 9371756733043346669614) (lf 1482805) (lf 1482805)) (node (lf 16510542034) (lf 945833992576647182) (lf 16510542034) (lf 16510542034)) (node (lf 3490079) (lf 1071967769371164708) (lf 3490079) (lf 3490079)) (lf 1080956280485314600))))) (node (node (node (node (node (lf 1335443) (lf 783720904101576748) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 9371765743541136310324) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 78070023602190) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 1108000964973576228) (lf 3309861) (lf 3309861))) (node (node (lf 113811198828687) (lf 927848737836482614) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 111059332055110) (lf 137451705696443) (lf 137451705696443)) (node (lf 132506789159081) (lf 1125981278890672148) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440993) (lf 1071964470836232234) (lf 3440993) (lf 3440993))) (node (node (lf 50031738740763) (lf 1144030864524427348) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 74771488620552) (lf 1613893) (lf 1613893)) (node (lf 1135043461982863572) (lf 3355787286) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 900809545336029200) (lf 1126015363751493702) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 101166882300040) (lf 7600842268271616311320) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322920481182758518798) (lf 882782497476739084) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2089087) (lf 84667093303322) (lf 2089087) (lf 2089087)) (lf 954870333855924252))) (node (node (node (lf 40134926016521) (lf 981891932693938220) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 882782497342234636) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119123) (lf 8781559984283183562766) (lf 16846119123) (lf 16846119123)) (node (lf 3277107) (lf 4698030118) (lf 3277107) (lf 3277107))) (node (node (lf 96766755192972) (lf 981886984287633466) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685107357) (lf 7453124191697502322696) (lf 12685107357) (lf 12685107357)) (node (lf 16913400012) (lf 882786895523250196) (lf 16913400012) (lf 16913400012)) (node (lf 3309935) (lf 1126015363751493674) (lf 3309935) (lf 3309935))) (node (node (lf 8043618171440365453450) (lf 1144046257687216240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166964805) (lf 1098953083654127624) (lf 48933166964805) (lf 48933166964805)) (node (lf 140204310192311) (lf 134148203626518) (lf 140204310192311) (lf 140204310192311)) (node (lf 734173610880778264) (lf 9224416987425234813010) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 666610813532012558) (lf 50033618231379) (lf 50033618231379)) (node (lf 1148555360443678910) (lf 9224254827052323602458) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 810737553727979550))) (node (node (node (lf 13624369291) (lf 981891932828155950) (lf 13624369291) (lf 13624369291)) (node (lf 3825655849) (lf 1098959680723755028) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 81368558256148) (lf 8389369933) (lf 8389369933)) (node (lf 3178821) (lf 127550328717350) (lf 3178821) (lf 3178821))) (node (node (lf 99516071190675) (lf 1117002669690388552) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243487) (lf 9002677715489687502856) (lf 4228243487) (lf 4228243487)) (node (lf 131957436039342) (lf 84664945688598) (lf 131957436039342) (lf 131957436039342)) (node (lf 3539321) (lf 945866977925742642) (lf 3539321) (lf 3539321))) (node (node (lf 17044242358287) (lf 6346391609265000529936) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 9003056017858387312648) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905708437688) (lf 1071967769371164694) (lf 136905708437688) (lf 136905708437688)) (lf 918823944382414872)) (node (node (lf 1450033) (lf 7379481342685233922078) (lf 1450033) (lf 1450033)) (node (lf 64327672045589) (lf 693632412638461966) (lf 64327672045589) (lf 64327672045589)) (node (lf 3260685) (lf 3355787300) (lf 3260685) (lf 3260685)) (lf 1080953531370700830))) (node (node (node (lf 918820095555379338) (lf 954870335466537012) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416524441) (lf 134148203511841) (lf 12416524441) (lf 12416524441)) (node (lf 729169) (lf 882786895388770324) (lf 729169) (lf 729169)) (node (lf 3162451) (lf 1108016358136594470) (lf 3162451) (lf 3162451))) (node (node (lf 5838725143) (lf 954876383787122766) (lf 5838725143) (lf 5838725143)) (node (lf 1056831) (lf 1125974681820774408) (lf 1056831) (lf 1056831)) (node (lf 16577880275) (lf 4697915414) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 1044942872669372484) (lf 3441023) (lf 3441023))) (node (node (lf 30239724216359) (lf 8855139800492854706200) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458500) (lf 76970511745036) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140204578857179) (lf 1126035154961088534) (lf 140204578857179) (lf 140204578857179)) (lf 756694358065217564)) (node (node (lf 11879686289) (lf 7822338313941447966760) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254343) (lf 909805195020779534) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244315) (lf 1044942872669356068) (lf 3244315) (lf 3244315)) (lf 900827139132686376)))) (node (node (node (node (lf 188425) (lf 878304193461829676) (lf 188425) (lf 188425)) (node (lf 64324987297813) (lf 9371783759039157452854) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 1071934784022134798) (lf 8120901657) (lf 8120901657)) (node (lf 3457321) (lf 1126027458379579428) (lf 3457321) (lf 3457321))) (node (node (lf 927837191354318991) (lf 981884785264377910) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 5239505895649074839560) (lf 4094124085) (lf 4094124085)) (node (lf 131957033337000) (lf 945837291111530516) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539297) (lf 115454224416810) (lf 3539297) (lf 3539297))) (node (node (lf 87421711769747) (lf 1117010366271782998) (lf 87421711769747) (lf 87421711769747)) (node (lf 178126521466949) (lf 1098953083654029320) (lf 178126521466949) (lf 178126521466949)) (node (lf 2023543) (lf 115454224187414) (lf 2023543) (lf 2023543)) (node (lf 927831143100301328) (lf 1126027458379579462) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 32438747504683) (lf 7822320290746845429784) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 1098955282677547020) (lf 16040714383) (lf 16040714383)) (node (lf 14093889002893577404478) (lf 1098962979258712090) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 981891931620196380))) (node (node (node (lf 110512261177481) (lf 819750800632234030) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 78073982910478) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119067) (lf 9076743918260092289038) (lf 16846119067) (lf 16846119067)) (node (lf 3424565) (lf 134148203626534) (lf 3424565) (lf 3424565))) (node (node (lf 14161191059) (lf 1135009371618508858) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 9002650693891923230728) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 945837291111759892) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 107756837699634) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 1144052854756982908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 7453367386077380771848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144050111280234678) (lf 945863679390810134) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 774708756306296856) (lf 9076870068527682142312) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 25841409253391) (lf 7822338307344378200092) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823505596499) (lf 78067741671438) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056881) (lf 1125984577425817626) (lf 1056881) (lf 1056881)) (lf 878304192522305566))) (node (node (node (lf 42334217707533) (lf 1144009973803499566) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 107756703195158) (lf 3825639449) (lf 3825639449)) (node (lf 1794255) (lf 1071938082556788756) (lf 1794255) (lf 1794255)) (node (lf 3490121) (lf 137447141326886) (lf 3490121) (lf 3490121))) (node (node (lf 117108525703317) (lf 1144024269602144328) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325103) (lf 74769206788104) (lf 12819325103) (lf 12819325103)) (node (lf 13577380161132323209264) (lf 84667093172246) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3277179) (lf 1126010965704917042) (lf 3277179) (lf 3277179))) (node (node (lf 105014032031887) (lf 7822131135164449013776) (lf 105014032031887) (lf 105014032031887)) (node (lf 1486246157188972619) (lf 639588115450806284) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69827377979483) (lf 1071972167417741334) (lf 69827377979483) (lf 69827377979483)) (lf 954870333587488792)) (node (node (lf 7583703087) (lf 7896017198347805163550) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726246480931749908) (lf 9224065669270903930894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3457297) (lf 135247849406500) (lf 3457297) (lf 3457297)) (lf 1144003926154002462))) (node (node (node (lf 1171471) (lf 981891933230809140) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 8657616934) (lf 1531963) (lf 1531963)) (node (lf 2900074) (lf 1044916484390027284) (lf 2900074) (lf 2900074)) (node (lf 3293523) (lf 107756703334442) (lf 3293523) (lf 3293523))) (node (node (lf 84626873552489231146975240) (lf 1117005968225271886) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 401441) (lf 74769341120520) (lf 401441) (lf 401441)) (node (lf 68727597867093) (lf 135247849357334) (lf 68727597867093) (lf 68727597867093)) (node (lf 734170311808974864) (lf 9224281871739832057924) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 1324087980348211239) (lf 6420178589958019465240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13758980237) (lf 76968364376076) (lf 13758980237) (lf 13758980237)) (node (lf 1135045111048782010) (lf 945840589646364698) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 878297595318222876)) (node (node (lf 16174686353) (lf 9372062974519473537064) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 1098956382188912654) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440925) (lf 127550328717348) (lf 3440925) (lf 3440925)) (lf 927848736896958504)))) (node (node (node (node (lf 319503) (lf 918841537910636588) (lf 319503) (lf 319503)) (node (lf 93091568025198314593222676) (lf 9371927874227233570870) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398212635) (lf 7453367389375915655182) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244331) (lf 1108019656671526948) (lf 3244331) (lf 3244331))) (node (node (lf 82209907429036952849072140) (lf 1135007172595253302) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 9076428662987640897544) (lf 4094074925) (lf 4094074925)) (node (lf 7449960491) (lf 882786895388885012) (lf 7449960491) (lf 7449960491)) (node (lf 3260771) (lf 135247849635882) (lf 3260771) (lf 3260771))) (node (node (lf 120407060603027) (lf 1080983770423492698) (lf 120407060603027) (lf 120407060603027)) (node (lf 116561655931074) (lf 882780298319052808) (lf 116561655931074) (lf 116561655931074)) (node (lf 69826975031351) (lf 135247849406486) (lf 69826975031351) (lf 69826975031351)) (node (lf 981874338628845584) (lf 1108019656671526982) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 1342130966965370923) (lf 6420178592157042720796) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965263) (lf 9076707888363561631756) (lf 7583965263) (lf 7583965263)) (node (lf 140204578889919) (lf 909811792090644506) (lf 140204578889919) (lf 140204578889919)) (lf 1134996726765027356))) (node (node (node (lf 109962438246537) (lf 900827139535339566) (lf 109962438246537) (lf 109962438246537)) (node (lf 12752191671) (lf 882783596853862414) (lf 12752191671) (lf 12752191671)) (node (lf 1126020317460381850) (lf 9003083042754686468110) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 909834881834975270) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 927851485340483656) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 666607514057605128) (lf 1564735) (lf 1564735)) (node (lf 69826438094895) (lf 9002956945263654748180) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309941) (lf 1126007667169984562) (lf 3309941) (lf 3309941))) (node (node (lf 103914386186389) (lf 6346364587667236257808) (lf 103914386186389) (lf 103914386186389)) (node (lf 99135754527527676485861384) (lf 909801896486158344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 113643749955258445950812216) (lf 111055641034774) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 810737553325326360)) (node (node (lf 91277957943850287122169870) (lf 9298113862040845713436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 78070023372814) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 9224443978236673507354) (lf 3350935) (lf 3350935)) (lf 918841536971112478))) (node (node (node (lf 1207006484530167821) (lf 878304193998700596) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639513) (lf 135248588226582) (lf 8120639513) (lf 8120639513)) (node (lf 2089175) (lf 693635709294297108) (lf 2089175) (lf 2089175)) (node (lf 3260747) (lf 1044950569250865190) (lf 3260747) (lf 3260747))) (node (node (lf 954848893111279762) (lf 963882481382768716) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819292319) (lf 882780298318888968) (lf 12819292319) (lf 12819292319)) (node (lf 16175194345) (lf 1071941381091704854) (lf 16175194345) (lf 16175194345)) (node (lf 3416479) (lf 1126015363751493682) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 6346382606463792283672) (lf 270367) (lf 270367)) (node (lf 8043708269824413548682) (lf 7748272099076415275020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13946306041455445753914) (lf 1071984262045827094) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 981891931351760920)) (node (node (lf 3288670225) (lf 7822257243650597011486) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319253) (lf 882783596853886990) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293461) (lf 111055640870948) (lf 3293461) (lf 3293461)) (lf 878297596123529256))) (node (node (node (lf 5301854223) (lf 1144013272338382900) (lf 5301854223) (lf 5301854223)) (node (lf 32439015923739) (lf 115454224252961) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 1125981278890655764) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 127550328553514) (lf 3539285) (lf 3539285))) (node (node (lf 101715094446217) (lf 963886879429279828) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564849) (lf 74771488604168) (lf 1564849) (lf 1564849)) (node (lf 1675405039931916340) (lf 4697931798) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 878288798419763216) (lf 945866977925742662) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 57727112241189) (lf 7895918115857467949080) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806795) (lf 1107962482066243596) (lf 61028331806795) (lf 61028331806795)) (node (lf 14020102025499227619420) (lf 84667093270554) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 837759151358033948)) (node (node (lf 168228903354419) (lf 8043618180232095678508) (lf 168228903354419) (lf 168228903354419)) (node (lf 12618104419557713788950) (lf 882783596853936142) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3408159) (lf 137447141326884) (lf 3408159) (lf 3408159)) (lf 963877533915988008)))) (node (node (node (node (lf 581671) (lf 954870334929666092) (lf 581671) (lf 581671)) (node (lf 134153036562613) (lf 9298113888429124780108) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072629275) (lf 1098956382189174798) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457327) (lf 4697964582) (lf 3457327) (lf 3457327))) (node (node (lf 97316511015049) (lf 918836589504331834) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107757) (lf 639585916427550728) (lf 8389107757) (lf 8389107757)) (node (lf 16980517069) (lf 1044916484390141972) (lf 16980517069) (lf 16980517069)) (node (lf 3211631) (lf 1126010965704917034) (lf 3211631) (lf 3211631))) (node (node (lf 102815008776339) (lf 1144034165206794330) (lf 102815008776339) (lf 102815008776339)) (node (lf 5839069255) (lf 74771488718856) (lf 5839069255) (lf 5839069255)) (node (lf 136905775538359) (lf 111055640870934) (lf 136905775538359) (lf 136905775538359)) (node (lf 1135014318145765392) (lf 8781695125257353756746) (lf 1135014318145765392) (lf 1135014318145765392))) (node (node (lf 24741897609229) (lf 7822131141761518780444) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965257) (lf 9076870017950147264524) (lf 7583965257) (lf 7583965257)) (node (lf 17114783983) (lf 1107970178647736346) (lf 17114783983) (lf 17114783983)) (lf 878294296917508126))) (node (node (node (lf 10403029131) (lf 927848737299611694) (lf 10403029131) (lf 10403029131)) (node (lf 135252682408119) (lf 1098956383061966862) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869853) (lf 81366410772500) (lf 6241869853) (lf 6241869853)) (node (lf 3473729) (lf 1098986069003108390) (lf 3473729) (lf 3473729))) (node (node (lf 1243022086335823893) (lf 963880282359513160) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341883) (lf 7231790284410349322248) (lf 8523341883) (lf 8523341883)) (node (lf 132507191861423) (lf 9076870022348193775636) (lf 132507191861423) (lf 132507191861423)) (node (lf 3424633) (lf 130849266253874) (lf 3424633) (lf 3424633))) (node (node (lf 103364630364308) (lf 7895891089861657165840) (lf 103364630364308) (lf 103364630364308)) (node (lf 127556839309448) (lf 1125974681821167624) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905775554745) (lf 134148203790358) (lf 136905775554745) (lf 136905775554745)) (lf 837759151089598488)) (node (node (lf 130854635831471) (lf 7527046288075924013086) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327135158341) (lf 1107963581577740302) (lf 64327135158341) (lf 64327135158341)) (node (lf 3514795) (lf 4697931812) (lf 3514795) (lf 3514795)) (lf 963859941058854942))) (node (node (node (lf 112710479126669) (lf 918841538447507508) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 3355738145) (lf 16711622839) (lf 16711622839)) (node (lf 2089119) (lf 9002704743684521541652) (lf 2089119) (lf 2089119)) (node (lf 3457357) (lf 1126015363751493670) (lf 3457357) (lf 3457357))) (node (node (lf 47830836387863) (lf 1135019267223158860) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 1044909887320145928) (lf 17114325151) (lf 17114325151)) (node (lf 16577896691) (lf 2550431766) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 1108016358136594482) (lf 3539325) (lf 3539325))) (node (node (lf 29140078370853) (lf 7526974227183351070744) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 666609713080860684) (lf 1679437) (lf 1679437)) (node (lf 140204713140443) (lf 1099009158747635734) (lf 140204713140443) (lf 140204713140443)) (lf 1135014318682636312)) (node (node (lf 11879702697) (lf 9371729708147047514152) (lf 11879702697) (lf 11879702697)) (node (lf 134154714497172) (lf 1071934784022020110) (lf 134154714497172) (lf 134154714497172)) (node (lf 3424537) (lf 135247849472036) (lf 3424537) (lf 3424537)) (lf 878301994170105896))) (node (node (node (lf 113809185431691) (lf 900827140072210486) (lf 113809185431691) (lf 113809185431691)) (node (lf 94905178124558541550600218) (lf 945863679390810145) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500509225) (lf 1044916484390043668) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490139) (lf 107756837699626) (lf 3490139) (lf 3490139))) (node (node (lf 1269787) (lf 1080980469741125716) (lf 1269787) (lf 1269787)) (node (lf 104466222612656) (lf 1107960283042971656) (lf 104466222612656) (lf 104466222612656)) (node (lf 139104933028053) (lf 130849265991702) (lf 139104933028053) (lf 139104933028053)) (node (lf 783715955024183312) (lf 1126010965704917062) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 89464347826477860678582280) (lf 7822176175558769311768) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556239) (lf 76970511974412) (lf 61028197556239) (lf 61028197556239)) (node (lf 14020102025498824769596) (lf 1107970178647638042) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 918841536836894748)) (node (node (lf 31339638579237) (lf 9371765740242601426990) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401685) (lf 1071934784022069262) (lf 5973401685) (lf 5973401685)) (node (lf 3522847) (lf 1126010965704917028) (lf 3522847) (lf 3522847)) (lf 1116985077504344104))))))
set_option maxRecDepth 524288 in
private def p29971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ba236c68908d91a16343846c8d071a1423646418d0611b2178c64105e118fe31f82f0a0a70c047a3414982ae05220a5c157029502660ae8098829b055c0a6435786060d5a817c15d205d400e2d79002a03b0c1480e431586020c521acc30306b10ec618283b0a02312741a64f338b5e3cca189c30106250ece18283b2876b0c141da435586060d521adc30306b53f1618090108d1f0ac47e2463d82fe0bc431e860d8d821832321c2f108da1a3c32146398c720bc2824c2f10c8a190a313c1fb032e186630c86268d9b00f404e80688d2b064c0b481608cdf11bc7ad86990d2a1a0435d866f0d9a41241d74f39813a0222350c46f1e721a820e2c1b50366387a0e0c1c105ee0712365c4930d95180630081609feb0dac19d46cf8d4a1b3a300c46f1fea1802828c41d0d2d413e0cf81948c3b18742ad86370da11a5e34b83aea09b126c7a2504b84563d6a365c58909751a7e365869e8d371a6c23750498a2e156a823c49d1ebd3e9e24e8fa6a08b06bc79d503389323d422f2c0f5066a40cc2f244fd89fa11d2353c1e7014d12e624a84b906961964353504383de02a2269c5af09a5410623280df207205242ffc5f50bb515f621e85ab02ae0a542a98107057a17fc2be503f84ba03ea81ec483090a00da81dc30907360da22e7c46d0b9e05326d0c1070aa607cc6d04333880e0c241995039880a037c07850378412083c64c503589c60c1405783d707650d5e0208356a013402418650338c8a194280cc0b9088a4062818c6b10ba31a342e8502f83b60e8c04b4ff1807e3fc2063c0c7001516fe0ac82a1089616fc80f4ff382b23fca816c6dd0be31a342f84f9d89be11d22ffc6df029617062e085fe93533e7426a495384fa06524a1c9a9128601444a949a9809a013c4d4460f8d5e183a80cc15b203140ae0eb89e2a0530bc4079863d0bbf1b042ef5027815a002a812c63d05e13f7e7ef82f093c7056c07a809b0dc7177c36085cc8c67170431946318dc618c2098c1590206278c098502384ae14dc07a86c58d8a178e34685e2a04301140054fe9815a3fa280fc2a10265407605783b08b9f17d434145bd8b7a173a354c6a90beb1b8c2fa4ffb9ff619d280dc08509890c661808318a03303d42f681328c47188c35cc6cb0d71405e1d58f7303ed18be3178214a02b0c7c1864ffd9ffa0c32809c0d30a0d404619c8314a01f0c3c806cffd02c517be0ac85eea017191c18746918d2211ba7afc46f1ebe0d2a804cffd02c1401e069821c8bdb17b436b85dc8d5b16f435646138b82184a802c0470015400e0ed83a309a91b5636b86d4a0033ffc1874f8d88de3e343484fff8c9618240b24ffd8c0e192634086488c5f18bc7fdc6c10db13fe62e085e49fef0c2c323c46f0c8e3fd636486909fe7112c150812f0b7f17c42df86dd0afd3fc6058800a9fdf010c0944fed850e04a27f5c0b11fd3010c0054fe7841e05927f2c4850a953f8e0f281869fc30bc429c8fdf8b7618f27eec9e30265045608c811500153f0e2368fc307a118b6236862d0b193f6e23685910c5b1b8434145b98b7218b410b4fd9854e3f5e16682fe9fab0b5411b4fd385fa3f4617a81bc9f9f01d4039896e9f9b138423a4fcb86220dca4c3c0ad01a925d64ba8071130d18ee31d82f09e7711bc79d8192862f0c0418b4e099c120bc27e4c22b19093f1e01f806493df1394294468f8b821a3a35fc5a90b5a27ba2ddc5bb0d7d278e23685ed0dae1a124eec9e305922772108c2b904213f1603181409f871a14339c6d70ce51a2e2df868b08d9381e6fa83ed1c0d3efe122851705e21644704c6390dc31b8c3704dff9c12106c6ff4211851e09140f982f11f7e08427e0c6d70c593efe31686d70c753ef6086866b0bcf1aec2f34fbb84f639ba7dcc4890a953ede0f282ab034917be09982170bde3ed6360862e9f67139423a4fb18556087a7d7c2ab03ca0bfa7d6c31106853eae16682849f53099c07e46198d4a18627d3c34b1ea73d4c0ca4fa58c2e19aa7d1c2a11f450d76181835c8b2316a42c84fa38b56112c17881330c763e8636b85ec9f3f16bc2698f9d85e21ab4357863e9f371aec36646798dc619e27ccc6a90cc31b8c33045b58cde13e42da86b68d271a4c2374f97835e065a2dbc5b70c393e5624e834f0cab3d4c0cb460b8b6e182a30bc6bb0ca916ce30b81610b66180a7c9c3bf1ef518262db86089f23125c7a245b1875a199c2d88647094e3e3e1af830e9f1b16c430081649f170efc7c4c3ad1f0f0c3c7c2cf4d0ccd174e36485d29f0708b41f58f769f0307e47b983ac9eff1a0433746978d2e11ba7bec4f51ef711bc1d686978d2e19b6352866c9ef30dac2534f77875e3dd60fd8f738cde1a043144f71845a3d6e2378f5b03f504b609680c29edf08b40fd4f6d8d2e11ba7b5c2091ec23da60b286211ecf1b243004f659ec23d8e7ad846e9ec308240fc45c38d92170a7afcf390ca93d7623781f91eb71a5c7acc6a50c4d3d5e79e81949eab0d7c7a84f419e820d3a7a9c61b0cb31a0432c4f519e820d327a7c4971e693d067a086548ca70d3418786531e9b1b243234f4b807a02740464f49825a015a7a3c03d00153d162378f3b032d3d0e35d86169e8316cc79fc69508dd3cd679a8f3d88de3cee30b8f398d761a5279bc497032d3cd60d881969e670e7c0ec847d09a5) (ReplayFast.packedGroup 6 0x40961299024a32310647a84fe184ae103c7f046bd8d7a14ea812c02303ae409407a518f8d0a19ec1fb507f81ba092483f814c8193032407d4de983624202639d18f18e60f046f4518f877e0f0c6334161833e05824cdc15902ba055c4a0802d1335292e00f801d1495014e0ac815d00a5463615a80cf0285462e01c80a8a313018c0a1518783ce02aa8c2c2ab0439460e159918183ba06928b3d167083a3ef28bfc4e10b0215ba8bec3d5063145ee312866b03f20eb40fe9179876e036a8bbc49708dd45d622a908c8bab0f041d6412d833e04b40b285d50c0945ce89c8635889e0d6a13fc2bd04fe18d40a551718b26130a8b7c3ef1eed41761f6822b20b945b61f6822b1eed3da67b481f8a02314f42844f53a02212747a945eb825e05242fa85eaa04b177c812516b8596052a8b4c2a10af5459e20e83aea2cb076c1d184d28dc7095c20780f30dc602628b1c301067545861b083630d09457e12b8536a16b005c85a515d883a0eb28adc3bf1f0b0eac7c2830ca2b30e341ac4c0998123b2e765837f07023ae2765cecb06fa3afa8abc4f11a4d30266078c0706f630228aac1e1010a029a8a9c3650615454612e8236a29f10641d6514d9d7a0cac759514b889e11541da514986e612aa28fc51f21d5451e22e845f099545160f282a505fd450e89f84dd072207bc8a0c45d011144fe25f81e309b943d624d90f4a27b0ac409f501ba036130a28fc51f08e9429629290a49f7309a47dc513b816e1014078513986d60d6209dc13b01a917b62f680f0a26f0dc418a513589ae44c4899c2dd098544c626b84c6a25f01ac03381e701510a2e26b84aa851309e413e8c5884470a24179828a8443088c17c8220a25b09e482646a18d4212ea35bc4f9075a3dfc35b505fa0be0eb27aec2791eb94036806830c8c5b0b2c316512b8596163a894c2cb0c85449e10590f0a24b1b842c75123823a0a12890c09d00691b0e12b840f0a72134c35686c2a23f09f40cb511d845607da313c2790c4d446e20d83aca2333d640fb5117807e04d4035511583fa444e09a80ad01b544460d98f44a21f01041b68358a21b00944f1510b87d63f7281cc22f207144262db8196a20f082487851058d0e1a4232ac6550695440e32c9010a20318ac7b04fff9ffe0c2a87fc1710332058230ec61d032d43f61df8fdca1f70d947af50f98ffa200c25987d4a1ef213c25888488b6716cc0ca502fa00640c481746478c8e0c3287ac2791eb543ce20c83ae8d2f106434b50f19ec607da877c27909363dc279dc1b11e7543b6020836f06b118060cf86009fef0ca47fb50eb84be1522874c2a70281439e274843301620eca872c25d0471438e048808b03c202aa840c277210143860098b02a1bf0a542bd863b8daa18ea86ec2d10509436e00f8ee6a1b310cc058908ca1af08c45da50d5850a15c2869c0191c69434611781fa9fe30c147f84feb860a3faa867c0111679433615581dd05fd432e008801b15b9301660281bb05fd432611681f6a18f0efc64150c5877e3402780c01f1e01430e00e8cfea183004456c50bf8036391285ec01b1a5942ee704858ea173004455650b79aee02b463d50b5801a2c1a859c3b708220eb2858cfc5160e42be0078cf6a15b0d7c18c50ab9c8a42a600e8cfaa14f15bc228856ca14b097c2a350a3832a18640fc4241911608f612082f50479428613b8f6ea13f104484ec35f2021426e1178f5aa1330f4c18b5097845a2b5284ac48f0916424e1348546a12306142a3508f87a60c62846c4e90769415e05681351f7e035c06d82810506415a845cfa5075914762c3851ca113081c7ac81f8a10f3e941a75027845e409a842c339062d420e00d8ce6a10308b4313507f8bfa0bc283ec22d19c518d62fe8634a0f7004457b50798cca11b283bcdbf20eb007466f5073876e3f72813c20903ed146628d85190b520b14813858ea0e3027401b506f86be0edc18c506d8a6613da7eecfdd08dd41a61409068a0d7082c0fb506985060bfa833c2b502851af635e86d50af541963438620a0c707f40fc506187d60fbc673505f9efe181a82ec3c30416405a82dc3c11f9d41667b481f6a0af098c17f5055807e40ee180800aa0731a4c35c851aa04f1a2c3755023803a33ca80fce352033007467a4fdd9efe0eaa7e7cf8707553efe01f80ad026a049a7d7c1fd02c93e8e20d83ae92eb1ab423646d787b20c62364c2c51f7d179620685e48d8305647ee45ef853217ba35dc5ad204504c621f81308d6b096c7ea46af88164062352cfcf12e91a660ac8fa286670e6c199468d82b640e2344c44120751a060ac901e8cff00fc813464584c23eba29dc5ad0a7514e62d685388a6b16b429a412f82b204ba099c159026516362d4858c8b1f16a42c7458b8b52162a04ac15d012914de2d685368af316ac2bc409b82ba026a04bc15d012d133e2d784ce89ab16bc26a40f582b603d2078c15b01e103be0ad80ee81e7056c079457b8b5615ea2bfc5ab0afd15de2d5857689a316bc26845f38c8a17ca327c68d0cfd18de346864e8bfb1a342fe462b8c6e18aa2ecc6370bb1175e34085d68b931a042e446658d5e199232fc6af0cbd187e357861e8cf71b0433d46758d8219d2326c6c10c9919f636b867c8cbb1b5c32e45e98d4a17a22eac6a50ba9171635d85c48d0f1b2435a446f8d32)) (q (ReplayFast.packedGroup 6 0x143278ecf1d1d3612647534f1d8936127478e52db828e043296cc62b25ad3a7674f84931d391aee20786baa41f483c82852d783f6039408652d5883209e47ca51cd877e473272ac41b1ca94b4e24b849b1ac5351e24b849d1a8d4b4600380091f6546fe1e091bea59f006c68752cd845e4a82965c22b045e397288cd11924894b2600b8c30a58f354c0578c52a58b005c5e052c388b614a28dfc001237d4b0621a83ef06b60d7c82d52bf99b602b46294b0184f22c0295ec00f002a2a7a831d0630a19484e1f7921321a14aee00a8bcea55b0f0495652b98912152295bc591256b05342e0c5c10dd94ace29e850aa563005c5dc52af8a7a14a2956c20b14094aae00b8c24a55309e46c052a785b208da605c01718154a9600d8d44a4e303fc93852a38036399a950ccdb045635fa94fc573253d374613b827b1ba14a7e0fe850ca53b34e40578c46a53733dc00b8bb6980f005c6035299841637ca60fc017183d336666c80ad18a14a5e2d69028a52b33240588d0ea21309dc7ad869b02da4422949c49d0d353cde1e48c8e8cef0be407d462183663cda2f9c5f30ced0c361df8209061a1884333929281c318ac0705293875603ac0fb5291892a0dfc7a0520fa41e1a6a947c49508dd4a3621a835aa5173dfc8bb40e1818203840fb5285a50a3652944c09d00cd4a1e00d8e26a50b02b464c4a05a0b60c3c32585d90c56281281cc01b1c853ef60a38fbc8a6714cc1f790389f7b3ef41d652839906005c5d552818036392a93fc0010c923dfc8dec30f237a0eb20cbc1b3032d49f600d8dbea4f7006c70f527984f63a6293bc1ef03da00da93ac25f0a9549ce69080b11995331667580b1198949969328cfaa4e302d40595249a4921a6a937cc41015a3322931cc3f015a331a904c49d2411186613b92370c323d8261dcc3b015e498a66ac31d0615313662680ad19a949b620d846f1e823dfc1908fa2a4d731240568cd0987730ec07f80b124c5446e1df911aa4d3007467c5267803e41d2932c0af187d498e62580ad19a549862c9857082c305dc0b0525f803a497600f8cf2a4b707ac0535259814e00ca926c3c12499193e32786dca4af082492ac27724a7067c7b44ff99ff21b7a928c01d16c5493e1048207192549361df8c92a497007468052498c124912923c43506b949161038162a48700746834eb788223df2745ce8b1b4e09dc75b5241803e33d291fcf73075d48f604e8032a47702740325239803e340291bc277032948d61948af8a467004c00f801d15a148c66ed81791b753dde0728f768da318ac368522fa36e00da916c0fb006548ae0f082fea45310742498f7a8187000410780c2a44f0efc1e08cb2a44b066436652238ae615aa910c13f00c9487e09a80d6a43b07a40f78068a43711341ae52198152019290bc21f055a035a8eed1dd1852126c5fd52158546087a845c41b211544a60ab9128a4273dcc1d55211892e1a6a907c2770c5603ac0fd520d823a482e153813ea41309dc7b24bc99792309c24b8bfaa40f09dc0fc4bc9892a12745ff4bc788aa0d72502c1f7139b038c0604989940a273406f8988939f2f245e6837b178d262e90389cf01ba262a5dacbb5176609dc5d6520781d2038c4b8520587c60ec2608c1e101512e9e5d38bab040e3042901c64b061d48060b19119a23218120d1c1a303420bfa8ffc5870a552e9e104820f174d0c367b38f4d0d0e058c186847f09ed419683284f8a3fb106c13b8f80a3f7164c29551f988360d328fad1f517d947de00f8c2297fb06c45fe51f5803e30728f9c0f7007147c624e834ea3df2fc400d8bbea193082486451ed80222a928f5c45109850ea67c383a8a3d3004c54f51e7886245d41ae51d1a3a2471c5f251e582c63d9c3108f60a3c72f4400d8baea23b082488e51e180363372845d08b0699477e20c8f7aa3bb126424e8c02a3b70ca432351d9883212647bd51d784f23d928eac27909363d928e9c629082219247c7835aa3a3007c8e551cf84f610747bb51cd841247228e5c01d1761472613d841d1f01471e00d8bb6a38b078c0de51c3803a2eba8e0c0fd01a93e261ac835d06be10447c451bf9ef6402c8dec41106be0d6a061c0c31fce04ac0cc806aa25316a4894507f82b641fa364c5a90d9119ce205867292eb16bc4ba502982b640a24d4c15d13513f860ad8fe0a04b0574812462d82ae18b230ec49b0c3917960ad85e48c7f0ae431f4235848e08d235dc15b0d7546c60ed91b0a357073c8d5517386d645ca89dc24f22753fce2d58ff2a34b103c8d251938746464a8b4c44b22d106361ec83168317063417e818aa16b006485a515f881e457a340c44b0d013f961348fe4a3130ac48c451bb84d6152a8dcc26b01f546de13380faa36b135c24651b385ee0bf411b51b18746025c8189192a35f07740de51ad839e134a31fc28f048a18fa8d5c4b509a546a60ef91a785aa06f2318c2fd05f6087211ac2c9080a038c28b816701e608d431885daa34b095c29c4673817203d41e886730bb940a6207825720511a2e34586dd0afd468e225857ea34313a423a49a983b60e8c4d4519f887a15da4bac3a312ea400a8cec22d10f516d610485b50755466e0cf8f8c9e77125c79d455d89ae11d48cb855d094d466611b852ea32f135c2625195871a0d728c9c1db09a10106020836f06b5) (ReplayFast.packedGroup 6 0x29b4537816302ca13dc12a81d10c79155e1a8841b0aae4a0488d866b0ce2006c2f3862b0c46393a2abc41b0aae0edc00d8e4f04f612642ac45578aae4bf21a8c351207249f466c8fbd1fbb0edc2c093189f7b33647c3c53d09ca16042da81fd1f0e08942ca852a9f0f07dc82c8629033219247c74cd999b2164c18184e51f66000c98783bf261e49f41048f8704de15c42b684110ae61ada7cdc4550a5d3e1e1048f8123a63d8266cd281077e006c7248dbf1c3e082413b84971f021864208819f00822dca1a8c35125f919be00b8c2886a319bc1a88f8719b1155e29e84df04f610748ae91c90cd619c40fe8f9b0c5616d40fd8573044a47fc2ab4f878a7a137c13d8e430456473c0fd83e50c5214b42948f7f0b42457411b83b704b24aca66cc27b1df60efc8ae86710c5607ec1158e4286a309ec20e80ff19b20c0c7ce8223114e000c26b835107120d6266cd31304f610747c3466f8cde3c543378cd89f0f457433586710bce4b6266cc27b083a33641db83bf1e224c0c2ac4cd984f64574338862b03f608ac72446d184f610747de466fa5fa3364337455989be4acc98c81fd0ae607e436885589edf0c0c8104cd984f6124c82583b719b20f9497b84df0a7a4acc296852904b24a9a66cc49320a119be91492fc8c4709ec96b45b589be40421a4c623264616d43118f87069248e41e0866f003e340c1f592e71fb919be00f8cf88b6b48e41a48f870b6a188c3378009000e49ac95f83eb1f9a336487e849d24dd0d263118cf70c4616d491c8d41263e0f047c38d370cde08b41a4862b1a163dbc835849d04de34fc9708f7aa0b716042564f87a33600048628f87078249fc82d862322ee007c67f838d00322ec28cdd0c5078249fc0008f8720b6188c8bb8d3d071a4a6a82dd19b218a02d4337862300020e948de92d11a060fac82d835f251a02ca8dec01f2337188c685510989ae122a862c5b50c46498c31185b5003e4c7a85bc497233516d685b85b50c46497285bc6230b6a34727bac5810951273624e91088b6b27342da90b70c462ef6973926c8b6b42dc2da862319f116d685b85b50c46337a2b3c35d0ace130a2dac66f25d242dc31190c5139a46f41f5862300023dd493f8fcf0c1200641af8359177a08242da8165250f15cc5024bbd9a2a2ef48bb838d1abd46f6311866f250a09dc94392e923794a1e1df8f610c563dd2942c009000e3ecc68b51bd8012001c7d98d64a16f007c4e65063876e418a325c6710c960efc8de50a1859e02424e6c6231a1609dc91c8d41139a34dc24e9310940b066425649cd8c4633dc3118d0b247235043378009000e4284314927f077e3f3469f4623803a4a1c31189cd0036387c24e8e428a3b393472583ef045e484c2708581075609bc334856d0d7214724e6d239216e0f044e68fdd07de37d24e6d0b70782081c4e646238cde28149688623250a19bc0008d9525823b0a502c66f00020e9418390b7016a0f04059843506b60d7c9568a0520b607f41f792d11e2e138497850b7a16e188e00e8622a64b00545f24623a50e48e400d800121a1146e286850703fa14c40fb86230a35434670f8e4d04ee43448b780150c56104420d8be52422390c8ca8e48a5ef0efc7255239a5a219be33792391a0a19bc97b9239803a19bc97e49cd8d223f7487885d3139919be91c866f2647497468e530789f612a28dfc3c1202919be8df930704f2126c91c866f0d364c8431581f9040e33a2990c3c123b146fe3379307093646fa983d307247219bc1e091d91a194c1e9909239000219bc7c391bf0926344c1c69306a643342c91cc01d0036389c00e866f078249ec24d93211fb919be91c866f2646007c9315323803a48e2990c0eb21e948e63379239263f333c0568c46a47319bc85bc01b216d308e00b8c229eeb192c3388001237919be7ba801d0cde341400f8f74a39b006c6a14f758cde350c97e866fa39a19bc92e8f74a39b00747ba466f9eea473400e9239263e126c13d841d0cdd4a7e00e8cf08cdf19bc94f8d02a39b3dd420e931f093600748e6531f9eea4c6e00e930b803e33c291cc01f1ee947367c992389eeb4c3498591cd1eea4c2c98d8ce69eeb4c7c24d8f74a63f10747c9930ea63b006c69f4f759d2a387c68583bf04563dd48ae51cda61610740048007239a4c3c98e849b1f3a3a5c8b79300a63b47349878009000e4c6c67b8f711f3a350298dc41d0012001c8b7801b1f3a393294fc4df253e3dea907ccf7241e387a98cc4df0a7a141a98bc01b1a394a7e1db8f6d1eb21b3c94f81f8a62b006c7265313877e4c3a94fd29f0ab14c467b88cf6a2df08bc8b7530fa50234fa986d2871a390d461a891eaa61709ec13e8e70a613106c74f50158d223f747a69014a60f00645d95305a60a3bfc24e8e98a60b126c24c8e8ca607126c2498e92a603342c24d8d42a5ff007468f52fd8036393a97dc41d1dfd4be600f8d40a5ef007c6a151df8b02129a2eac49323bd0d261e086710c961a6c2ea8349061d4bd60f580a8a5e7135c24752f18b024b72977c25b04714bb624e84951a253e3e7c784aca5d700e401a81eb0311405e11783ef202d4ba600480071f994b9e24e8cf09f0f0f041ac835d06be10447c352e58b0214326f4c4971bd13e1e7c385d4a5c709ec8ae8f731edd4b86208917ea5bf18340bf52dd87ba))) (q (q (ReplayFast.packedGroup 6 0x4dc3cf87a904ba26e401680cf018a055c7ec89c70c9e04a422782e98122029a08cd03f019a055c0ae894b02322544067894f09ea1bdc37a8053026e04d405a82e9022a25244a381e503490ba623282ed05d205740ab8945129a251c0af85c70afd253612e89be823340fc0298137026a09740ae8157023225344a389bf834a26ee17b8236929b05740ab81190dee1bd402981151293057481f8157019a252c02980c514d625340c789490d6a25140af8a49144e010c5164119a07e033c0298137026a031412e8a6b02ae00b43cf87a9137226ec08c864f138d26ee12e802d14d628944dd8129137b0b3411b49bb885e1614216818d06e5193e0ab8119008e0c5c4e583730c9d26e616a922a8f5300b401580cf026a11ac23482ef05da055c0108a4f008e010c8e789b9137a270c4e2847d0f520cdc32886370c261ac40bf8f3b1e651ea6183830906e626fa3cfc1e70349193e4e083091391154e0ab82790aa6297c0af879d0f3e045c4dd411b8c9e15ea08bc11b022e002a029c15d02ae1ea402989d31452293c52c809d227a251a52cc05313a628a409e8a4f82ae03143d18a27146f0ac40f3805d034928a64e987a902b605740ab893512da017404f810893ab0ab48e949d380a61ea40ad815d02ae274c04e8935144e097406280fa93a7274c12e89d4944f05740ab86f50dee002a512c157005a0c4c4e589d714460c243da87b70015288e3de87bb0015275e3d887b30015274e0ab815b14d6369c4b9818f12de0b5403ec14105f208da029c7a914d6056c0ae8157007a014c4eb893500fa25bc0c790e912e5271e4e9818f138d275e3d4825d007a275611b82f30281272e513819f14c527264eb818f139527064e4818f13a9171e36c8fb5042d014e3d4803d02ba055c029894705620502029c7a9007a027c029810985620692029c7a900fe011401e815b02ae25b40168053027a0dcc067831680a7055c3d48045007a26fc2e3810902ae014c4e045c7944a29741b2831514b504265118a5306ca0c545274053803a04240298a28821305640ab85c70bd204241a38a848f5329ac0ab8fd7218e484c0169229019e1ea402c8a59137a270c53f8313137e0c2451b8015149d29fe72f82fb014d296653f819f15011ea68638fd7242600ac91480cd018a055c3d18a590f3e2a343d44a5982ae431c7eb9213245203143d1802b019a0974535800b0f4e1e748d9815f1fb2296452f82770f5d48a67eb915105e604fa3d1c7a10f46002a3d7c7ad0f5e002a909c15d02ae484c6d3894ca427431c0ae8157128e3f5c535818f129246a44a2903f019a2a344a550c79fae0ac4776814100b605740ab86f70dea04fc062800a9faf056c0ae8157126a3bb40ae815702b624d4535896d1b4e25cc0c7896f05aa3bc60f081bc9ddf0a9c1424eed80ba1a9a72fc05f02813696019825b1b49047e08f800a9cb70b5c0aa4e5585ae04440aa4a8d82be29fa540ca21002a288a53fca49145b00545164a4785ae4542522c2d7046d290e5218a7f148a0f245464a43948e290c1e18a80948f0efc1e08a469ca3057c6b64dff85e608da6d2c2b105fe07946d24df98222369e1538faa9b4b079c0194a6b949a006c5354da3858e052a365c2591fad156e36585890ab535ee1eb91c909c611341d8498b828203524c4c98b1311309606880fa97972f2c612841f186135be6b78d7b083610747774d7b9de2107c7764d6f9b4e369420c8da29adb35ec6b98d6f083235b26bdcdff083e10746fc46cf9cd235f420f8e528d471a8c72f8d7b083e3942351c6a3083a10646bc46a39caa36022adc55b0d9e1a8a71fcced1c260fc46f84e399cb638e471f83c318f1396e72d90c718f9396e1e483c11cb5483e044845d011947fe14791f88c6718cc37651f9849a18e28e9c0cd027d473e0f780a6a393138c1d951bd85aa46ae0f182fea337135c88fc4ab094e0acc2c2511b89c60f4c1d850ff914a0c8445050fd8a0e0abc10e50d188e6160428450c58922122c0f68186a0ff0b5c11c506b88b60d72803c5090a0e14b41568259200d418e1118fa5850e0b440924fa39f463e948fc5051800e000c825c135024940e622b8570a04311341d94e2384f6388a808c4d709853f76130826509213e3e1db8f8e9f7b2164430831b10d13e1e94f8e1e9eef048c22981269d0f3a1c0da8e1c9e6f06bc0d98e589cf30efc79b4cd9835e06d473c45ff8bfe052a537c2c320fd19ce222867292eb05744ba49a98b5e26a2316c5a90c5929b618191a08b7f16ac2df49538936254a311c49b223d15661cb91aa8aaf011c946451d808e491a28dc1af17bd13de09a812286a3098c10f430da1fe1b3213ac42d06b903ae00e80ea84e30a94142410d8b0215aa075c271207209d420d830d021a179c312866b03f603ac7d1430d81ce3dda138c01b04e200545f2804521a109c693e8271003609547238e1f061a392c13b84e50b0213dc7248351264913de8bb84971efe1a6c7ad80eb0c56418c1d5435186063ecc001838d08560d72138d2fd0036387c24d920e84ab007412a835104e20fbc11791cf003608bc1f784ed1c9e138428e8581076e146a1a8d281077e095498a921304eb09dc93d4271a62a095600d8dbf04aa155c7ee8f8684ab0d4423b927d08364a041df911b0412199c7c0801b001e3d9c343827504e2) (ReplayFast.packedGroup 6 0x107c13e88a6939325a425649c79cf23a0c1e18c8a938b493474449c398be081c6ce49c183ca26fe15281a49377099c001806b00ce07944dcc02b030d269e4d38207041e3b6a4d3ccbb0412327a4d2cca50412330a4d1c0070006418a4d0c393068e0e124cfc20f04fa21524cec1dd037d266e15281269333469c4224997a6123a9a4cacd890832362a4c9c00700060a8c831433386360cca4c7c01702991af60bb86bc93170bc44bcc5f1025d25ce00f80c4926724cc6c54971902a0c2440e496f8f0a0c243be496d8062061a4b5c04b009a20524b4c4a703d206924b3c287021125960ba87e092c70e4c03d496198a2320c1158ca292bf2c2c5a4822d1645256e0ed809892b302bc1ea87a892af115c2654955833e05924a8c125054e0a1a30ec27d0c39253e15a813e929b25345798afd04162ada4a6c94d164e083c55e494d8412081c563494b968e2be41048b22929313949304947889e0ed24a0c3d30f5124ee17c8261131524de20c8f40926736cc13c8d98916b005c5fc48b3910a221c00547a9a0420ec239ac8b3116a11d2398c2a305fd1ca602291948def01848c346a7808a45ca33ec04302a2438a32ac70302ce1bfa327c40f13c518de0cc905a8c23127432a45c7808a45622a9c19f1f5d14e61ba81a71f2913e62a884f88a3f02dc4c744c984124802235c297225111a60cf8fa688cb0d7c8814423840e44621abc36b0629030601480c0866f0cdc50880df13a10cde07180dd13b10cd624e8192863f0d7c7a942ed81ae07f41db900e85cb049414242b186320cea11fcbe717da0dec5f2421584fa09e46b541c385ea0bcc10e411984c6033407d4117848a07cc10a405b8562016c09f80cb0015032618a83dc818f033c07d40c5818a36a497d8ef6818b0314783841f1b55031620d84191b5d01fe181900480f70d1c21d868300b319f4211405380b20974522805900f6014a03ec31b066901ee16a915080a70564029815700b205744a0802b1326266c063810f00f61b9c0ab815900a600845358059133605744a0802b1326265c235846905de0bb4172807d14960cd203ec25d0ca2184c0bf81b10b224a9c4d3407b82ae0564029802100b201ec4cd815d128200ac4c9846905da16ec03f899d00fa08f44d3850f0a46269423f853880ff05640ab87630eca05744a0825d00fe002c064899f018e0314087c50f0479031e3b18765022d031633a864d0c1a16ec0ac81570ec61d94235846908ca0bbc1768181066e14e41a489a5237202d406380af079a26641048a7680fb16ec029815902ae265c02c815d128200ac4c9807b133601bc12e846b08d20bb417284b7047a143c2c886e90cca0e1c18d89a1018a149429c89a480f701640298a6b08d60bbc0ac815d02ae008403e807b1282266c01591cf1326268c23e810f133a029c8aa81e7132e265408c811f8c1a1aac26a411985de0bb40bf8181035e067c510410f88fa05740ab8159128211ac234810f134e0b6408c85591e66265c25781e10385046616c825d0d6218dc19a831b1342149c11f410f88fa11ac23482ef0962134c3588637063a0cd203ec07d08ba0164029815902ba055c4a0876513361d8c0158993021e045e23b847f0a3e2692087c15900a6055c02c815d128200ac4c980a11336045c010810f02b2055c4c9846b08d20bbc176817f0c2218dc18f8334822f01f402c805302b2055c52384551341043e8d38169132d01f602c8053148e266c03e815902ae014c02c8a47063a2672062c47708fe2694292854880fb28e400a8a5080f7291c02cc05314d6056c0ac815d02ae255449982d700b211644b1845f02aa114c22e896512c201ec03e895700c2257c1ab834714a62a140ad81590e460fb47f88a8a80fb056c029815902ae255402c82d702aa29ac22f845d00f600fc0ae8933014201f40de895880fb056c0ac872302ae2554392818f023e256a03dc15902b625844b4815d1266473c05386a712ce07844ab84b1099228ac0cf8a6480b305640ad805302ae255416b823702b2056c029815d1266055c4aa808112b229ac02c8957031e256c03d87230e4a0be408f8faa80b305640ad815d00a624cc04e805905f2046202cc15902b6014c0ab8a4512a9014e02982d700b20314087807c818b03145228052818b154c062805900a629ac17e825b24b2045c08890e8822f00cc040807b02b604560848115022e002a2a9c05305ae0164158823702330bf40d240c5948e014a02cc05305ae45440298059013a00cc22e86b51e95016602982d7018a028402c82ff0272055202cca6b00a603140508e5500b2017416b815b1cb6043c0848119001606f408a41199fa6045e397818f0e650456398818f0e69042639f87410015031602982d714d6056c0ae8da5006624dc8d48939031e37e449d405382b603140ab815d126a042402e896d0142027402987290e4e29ac08a8973031e469c4b7410982ae056c06287290e4e014c5358119021225b42e38137054e0ad4156897312f225c40c7896f0d6a25ac0af8a41022e154c52f8a69041645fc53345c780a603140ab815b0e521c9c08a8053018a055c0ad811902ba24d43948727014e045c7f780ad028504660ae815702b6031449a8a6b03ce07844b6896f031e25cc029815702b6031439487270229031612e89bb14d6014c81f8119026a)) (q (ReplayFast.packedGroup 6 0x1bdc05580a90092017c62d83fd06823264229845f010205441ae82850ae22a2c4f98c3d016e1abc421883d106a2114412c31b01891abe41286af1586059c6c58cc31885362e115822d18a52b0e3ee802910f91abe55a86af157a2b2456192e3159530f642887d910b220b40148c3c99330da4330854305ea0bf4135825f0a7e02ac05483fd0682001c17c826504d21bdc02f8c5b0006024462f81bf193211442cc906b024a2a2c559886d1f7a0312559c0b71566004461f4c9988e6406c1b8849f25b9316e239800700061cdc395872f02be2be422c8457089a0d740928755050a15c44e94af98e921cec3a883410e860c6c6fa8ce7045e3752330c3690a7e150c276847304d2099412f826b04860be417a881d062a0324286866108b2316c39d87370e861d1c3a687510e920c2418d8af91a5a08ac7574c5b862a316c6b98c9910b135ce6578cc30052006c5834c5b862a3ef464c8c5b168e050c02e801d1949330e3ee80e30fe932ee40c831b1041326643e87e5117e22ec0718b27017632645144661862a0ff4330814300ba1c8c62f83371f7a32943f288bb102202ec0af8a28994b32ec18d87ed194a206265dc7f510423296014815f159d0cde1fe8c5f195e0cda62fccbb111603743df4723862a1cec3a187470e9a1d443a4872706120c6c0748d2c8cc30ff433087230bd61594143472387fa0c546528337195e262465d8c5f0e4532ee06f80e30f5532be6968d3b06622b6219bc3fd066e1f9445f8b2719ce05d456c4ca587fa0c547de8b471236316c51483370fca22fc5938c9982ea2aca330c0070006049414285eb0cc23ef448d8b4718b621f444d8337191707cc6214c5b98be0c6c3f688d118b6239262fc7f511ee235c62dc029061219ca5a3c7790f120c6c3c0491b817602dc3c2466182b60c54001835912362d1c430885d0cc221625a3c0b70e45246e6538caf188e32640758c5a8e470c543bc896f0f0a290465345eb800e000c39d87370e8e1d343a8872702121c8c2208a41058603a414981010bd520761b4854306811e5e43687a70afa2152345c89710ea1d7448d87cb115e1e5c21f82c301ba0a4c08080b70bd50da629f854309da09a4132825f04d6090c01080330072207427f8b4706760c1c18883d307b20ff462f868b06d224443ae880101c6101459380f302ce176c42685f51fa6020403787cb19070b0c0a6436980660be417e829b1916320c3a38749088e0e4c651857f06d2197c36d4ca3809206940a1872f00a21c8a645c2f905fa23a446b8447072615fc36d865f06d201240d28143104201443c44c838042090c17c80e3080a2c9c07985dd0daa15fc223844b0fd21df40b38143107202747e9468b8e76220444b888b110a056c22383930b560a6c202868a98bf11cc003800305f20bd4227845d08b615ac1ad8287025204fc64f8c5f0e7620bc4408773112e222c44787ab088e0a8405b82c701be320a62fc007000604a462f8c8a993f02147e94c8b8e661db44268843108a1e94150844b016e038c1618c83820617aa63cc0a71dda31d602f84ac904b3e1c3518825031e229a639c7dd158e39444474c5f88e615ac61e88010ff21e746d087e0987b059c351891d0eaa08d44844b478072090c3ec8875168e0cea5f3cfcb09592d1e2d5873702b62144010831107a621741fe844710d2038c20280f30bbe2c9c342816707260e744168861227e21c2593ccf71a060fac67d4afd8e56059c3994af99b7a31e41038e24958f202c02e8772951b201c02e876c903b150c13582690072097c132853f103a0ac2545c76b0ee21d9c3c6815f13a5207600380d90072293c01084ed04860be417e8a8d034a050c19d830715160ff456388f71112219440e874d0f0a038c05b815f18792b1e56386730ee61dac3b8878902be29040718c3c958f1cdc39787511482057c63a906118d92a36239850d00660084276824305f20bd4024806100be02747e9849f0b020a1c54687f10e561f643e88767052e1aba546caf9151a1db43b9876b0ee21e443918777039e057c5208ac6951b11144f986af151927ce149829d053227ca57cc8411112219440e88ff0e9a1e1445181cf016e057c563c5af02b60842546c7370e5e29040af85ee95171fc439586730ecd0ba617c8a8b04d2097c13582fd05ea15142c285950a5e127c22a845909860cec1a081bf06e20ba40194a8b89f61514272858484e709cc13b82790b8305242e0858c950f16bc0ec8638950b13cc12885369503033410e4a7f8036294253bc0070006088c167895094d708ac4174a69803e005c6104a678b821642532c631038606fa52ec88b063621f252dc1df037929667c3801b1a2d294e1b8831894a34be46814a4f88e6001c3d44a4b8042009401188590fb22926244818a948f3ff40b24661872a21a4200886d08760d1c5438e430c82198400b8382948302f405d8722947324a448184f310e928b6239822104c643f2515c0070006229c08187ae945331846338ab718de0cc40bc87e4867f0cfc5138a2b15ea2bdc1948a289457289c0bc8dbd066228a6463847b1189289e3fe87ff08f21f92512c007000605440928091024610bc1678a2185520a1a508c8b1096e20ca4e9c007000635b44d18126842b08544e949d998e6379470283c918d9274e6f08dd11ae52746816812e9397) (ReplayFast.packedGroup 6 0xa1c27f856a92bf1be43a3c0250fc90da603d83690a7e150c134825f04d61d1a3aec22f04562c423a3c45d08aa1d1c39d87270ea203a41a1474788aa117462f83430afe0d04561457f8afe2b7a1a1c34312be15fe567817715a10d0e08b834319be05ec67e434382ea0d0a2bec07b06d214fc2a1826904be09ac2be8473000e116c227845d08aa1d8444c83b518be24541a08b27119a00a408d822d15c915f622d8802868705e41168e0c822f48c40ba817b1c5501ee1b4853f0a86001c134826504be09ac17c82fd0afa01ec39d87370e561bbc3a483990afe1d1c3ae872f034a018c1b880d50686045c40ec0270e851d76135807b0afa1d2437783990afe1d1c134872b04ca1cdc12f873b06d214fc2a1847302be1d742868fad0e86009c5808c5a8ebb09a4135807b0e56099439b825f06d214fc2a184ff0eb9045e08b811a8ebb057c57c8707949e0ff237bcc6102f231ba2bfc26b0dde09a439582650e6e097c39d83690a8613b4003800304860be417e82f506be15fc27f80d90e9a328c37b872f00d2057c0a18a4116bd1bde0038003094216043ac8287021207cc15c828f023626a40bd92308aff1bbc0eb815d04860be417e875d0b560a6c22386f70e5e0694024857f0db61b7c2de9049012e0b040378fd30e651bde1af8a0480f7207403d4337911e21b40f988a6822f045c116870715fd045e5778207157101ee2be83690a7e150c134826504be01ec18b83d921320edc27f86f710fa1f943cb811712be0cdc45dc17715e51bde37b8029004a1be237bc473022e0cdc62d8b1516522c7c5908ab507d6442c3fa849b08ae11342b58b2a866f0cdc37b8707040e1f740bb8ac48def007c57b433790a21f644af822d02ee2bfa08bc4731f0e2c0c5888b0715de2ae4584820722163ef424d8457089a15ac589407b8afa0da429f854304d2099412f807b022e1bdc19b87dd0df20094108895f1176081c3838ab891772c741948b1e8e0f081c1168ac88def21443ec87970dee08442108b49161510860bb8b0506522c1a19bc7970dee08441038ac5042f05dc55c421195ee48d457a411786d2150c134826504be21f43f288590f2e045c44d81f302372ad4579411784ca0be417a8285050e16042a680ff10b213b4239850d11920f7414d83a50866230c21e811b084101ee0ad857d06d214fc2a184ed000e09a4132825f04d6090c17c82fd05ea02d406c80d507ae13fc08b879700f621f442c88b711921c1c2d5839903ae084444d8285026a06941fe821684232aec108407b8f2e001c06a80d9016a11cc20686f700f60cdc0a08049117615bc514870511420e648154a299b4a2acc514817715d92ace13d8277163522ee1db8473089a11442298c5f0ada2b9c5728add159a4b8c568433788e604d40d28abd085e15ba03dc00701aa0a1414380ff026a1474088811d0a9a06941b9833700f60ff462f8ca4822f056c3ee87d90fda1f9440086f9081a0e542d5829b004a03d42ee85df1f821a1408b843d0fc2448c3fc4797804600a4383466195ce2b6c56989cb1599085e45d821710b23ef43304217842e21f440888bf0e0e057c0718023159d085e206802901ea17747e086611976057c14b82168cc300a457b8b0702ee17922bec3690a7e150c003826904ca097c13582f905fa0bd42be80d901aa0f6427f83430f2e198245dc7d90fca330c6528cae8f2f0d0c23980ab026a017414290a71579198600380d50e761cdc395800700061d0c37b81f30156042409a82848afb0da42a18473000e000c134826504be09ac17c82f50cc20d0484c857d0e861cec39b872b149e13fc37b81f302120a1414390d90852369a37bcc5b19322ad22bec54306d21984134826504be09ac17c82fd05ea1bdc0d2805d009201846d482870afa13fc527478d8816103445d457d8682426427684a7208601bc2be844d08a6317c3c68ab310b23ef46b9478d8ef22d1c6b9457d88e6001c1da84590d161e5c2be80b70b7d15f63bb878d0afa1d8a6d4c4730b02129c26e84270b3215aa37bc6610a860da41a090990a7e11cc134826504be0be417a8abd0dee0a1486c843321ce13fc6d3c4570ad501ee0ad886110b20e54206886d10ea16ac03d885c8def0bd417c825f04ca09a42a1853f06d219841a09099157a11cc37b843321ce13fc2b74abd850e2af442887d910aa21640148a29156a36940bb8b49845a2d226d2cf8704f22c4a55ecabd0fba1f943f081f31647326458e8b1f06522c8a64cd14d065e0cc47574c5b95e637541978dda957b2af4406887b1136057c0148af316032bfc1168aee957b2af4561802903e620440af9230957b28a40af880b157707cc55acb0302ee2c8a514caf116022bca37bc54306d20d04134826504be0be409f86f70ef21dc43b387730eee1dac01481f302be2bca37bc15b0a860da4330834104d2099412f824313e61bdc05b80b910a21f64430885510b2202443281d1057210341ca84ff10ea16ac22586428def426451486f70fb2215442c8029156a2aec13b8abc8def1bdc3578fd3010232640af87dd0fc2316c3ce4c99901620343d08c5b83e6037461ec10119951bde37b815f10162034408816703e600a458146f78fba1f443f081f3031e3222357c7d502be201a330c3690a7e150c239800304d2099412f826b04860be417e82f50cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x210411a88f68ebb1d7458143858a820ae403d826904ca097c1358033070a2c0c20b88510ebb1d74568438584d609a40198541057211cc003800304be0be417a83850116259c22c845f02a2114c241828506ba0ed42b886610caa221443e888b104a223a32ac75d04622ca21c2c2e904be3f4c32a825f05d23f4c3d8826b04d20b240198477057201ec132824305f20bf41cc838509062814428882f00ea2abc54e8209154528160eb8a0502ce253441a80b5081a03d44f185e10092183c0d286af03010e163d884c7070a21240b388928f6322140b3883c870b1ec4428882f096a0e123d8ca0502ce0e14258884f08ae117c62f8ac90f490b2657e873a85730ba4134825f04d6008415c82c90e761d2437780270e860d04241875912ce3f4c57e87b092cf000c17e82f5011a022c0df845f09851ec67e984c70d0a12d403a8bec85930ae4525802105d201ec12f826b00461e5c381870f06821504241871b0592115c22c8abd09861c8437a8fd309620374342816719fd0b26011870308e6001c001871501c60da428b872108a2117c1da808b164e3f4c0b3868485730bf401080a914960ba4003800304d2097c135824305f20bd43d884cd05921cec3a4839715ba024439381bf02ae12bc26182b90b32259a15cc1d903e60ae4147811708ee3e7a56ec45f15b90b2617e802101521ec42668abd05d207640558a4b00f611cc003800304d2097c12182f905ea056c098845f02a2114c040828506ba0ed42b8858515e60b2434c88eb1212211448e84b50d911a6635181751ad90b260248899105e225c63982c9016e1a62098c4cd157a0ba40ec85af00de012403d8473000e000c134825f04860be417e82f5012206fc25784c30b3211442cf8585050e0d741da8545025211dc5798aff110a222c3d5888f18e60e5c202813095ff056c2d78007000629bc3dc87af072e0ae47cf4af3851e0a6c45747b185fa0084054806f14960ba403d8007000609a412f826b05f20bd43d88545022e0d042878af900522b0c46281f309ba2bcc44d84cb095e23341428081058a164407f8af713ad2be6037800700060be417e82f50e761d640f984dd15e60424257876115ba0a1416285910e4e03fc57bc6eb0bfa45aa3d8c2fd004202a4001826904be09ac17c82f50f621cec3ac8af315ba2bdc0484add88e6001c001845902a2114c040828506ba0ed43aa8afd0ae21a8a3d8c54105fa00840548a4b05d201ec134825f00522b742418ac315f2038c06e88bf08b21ec257cc473000e000c57c8091106a11642298167117e0ed45934af985fa0bd457bc4d7037d2bce00182fd05ea117c0488ae3897a06fa56ec473000e224c55e890d01c60da428b892708a20ed4593817520f9292e01082e904ca097c13582fd0e6e292c014870110b202a41a0847715ba120c4384add90c21cdc42882fd05ea13340ec8397157a21a40718add105a131c0b384b519fd2b7603781bf010212bc3d384d305861aa6354814c957b000c17e82f508ae116426181bf012128163808861000620b4046816700ea2a7a342c73300461bfa2edce6102f6370a20bcb03161e0824577438595f62b8c59242e984d228143f682e900f615141c2826b0e56056c13287d904be1f74001824305fa2af424187fd0b5e0e5c56e87f5198610141b480f30a2e176c2ef88030bea1a14228845f06ba1fe43ce8aed082e0b0c0a44add8ffa1fb439587dd08ae116440184c30f3a12c406e8d2519fe08b41b44abd8e561f7401c87e5129a2af420680b508ae116407a88030f3a2b3c2ed82c501ba462c2fa806f0299281613282690fb201ec12f826b14090ba613282690fb209ac03d825f140a099413487d904be1f7403d800700060be417a82e90b2a114422f8585050e1fe43ce88010fc204a46d042e984d609a456e80390fda150413287d90e56097c3ee807b08e6001c00188030a5e1164226833b0f3a0d743fc80dd15da0d1c3f482e9062220042b580d90fe2153c05d8c5495db352467482091a3d2b7656e8541070a099413487d900f6001c12f826b05fa253455e80d901aa02ac1fd805f06820c541ed4ae384122d2a56ec269070a09943ec807b04be09ac0198abd08b22b3e37c80330fda1cac3ee80030f3a022c06e8ac980e62a6255ec72b19862ace5678ad504122b8a1c2c26504d21f64135872b04be1f7403d8473000e2acc1c287f519860da428b880308a20ed45938abb845a2ad668e83eb1a410e1603d8ab30a8a09a4135825f04ca1f6450287ed0e561f7417e82f508b2115c226879d10061fe406e82c3070a1f9424187fd098612c46b08d25082b08b467f43858b521e743f6802102b6000c191840d004a0e5424786f9208601bc048814d037e17ec2fa85fd095e199432086eb225610541c24ab384d6097c134807b04ca1f6450280210e561f7400182f905fa0bd428785411452148422c834110061e743f282c501ba009437c80a900de02440a681bf0bfa12bc375859094531fb42398007000614bc3fa83410b2a114422f87e5050e0d743fc83b5063604a40624a0588e6116c7cd872b0fba116c22e84551006317c3fa857d8a2e0da66948cef0412359203dc473000e09a412f826b05f20bd429f807b0afa161c1b487dd0e56113c22e84550ff20ed43ce8c5f0fea145c68b8d291aa609cc1d387e10fe2) (ReplayFast.packedGroup 6 0x2a8c0758a9a98ab09e48514b5f883a107c74d4b4b83ba43b40d24b499c7205d44ec4b478492038c07846cb820604ba1e6c57b1ff60f3233cc2cf2289190615186ca87eb190433c83f496570dc47e24b2985e60bec0de4b25828e0fb48b34b21810a304258ec041089e43b258dc209033e416258ac1df1fa2061a589c25904720bcc10f4b118cf61b9a587c33b00712c2e90b80d896070bec17e821e96033ca41048e0295ff138c1eb83b095fb063c6e445ed817211142f6812e95f3164c2624aed8b560af486f4add80f212dc95b46a984ce061a319c55900f20b1c3544387872e12d42ac8f99070d08ce2c686330465046e6c5811b187d2b26253918309552b1e0088b3e957b006c6234ab385520bfa026c04d016e2a422bed165206215f2546c4e307ae4072542c2a12345121e0f6848709b9287620383091f852816241854893e70ad472f49b589fe152a4d8c2bd0295262601680fc92b714442c6482989fe151a412c825105226bc21c89b0905310ec22089b4904b1114224843f143920762048a848d5709ac07e468b84d6151a32ac5170b1913461ce84d08c1f14842a3460d8b5e0afc2588551217515f61d1895a8a3702ec28d454181be03ca28dc3a1049e4432174c4e707f60ed215ccbe91e6e38820c0c1b50362300a098c2a3059e0bfa077c37b03623e5203dc26904ca097c135800708e601ec17480ef089e117422d8455076a14bc2a2813105721cec561848303010ae6239852f0572317c39380e90ea10ae615c851b00461cdc3b0857d0ea1146e39087150afa1c0215ccc9f057205d40b38cef109e145c42142b9964e337c6798d01046b08244344181804211cc29782fd0e762264445889318be008c3818c9f0152406c41784b3164e05d4676413180f6097c077845b08e611542978545000e113c1da826b08ba0ba41348265026200cc01c8339193e120c1ed84c503021cec4478899111620bc449888918be12cc1d38d4e830311cc297823502ce0b24416884f1086317c2be4131826217ac20b898915a104c639d885118be2aca08fc797103a1bba08dc22f1f9103be15c811f05d203bc08d813100f6099413583410afe08ac20b8b070e6e3ef406e84590f4d03be098811f05720ba403d847304d2099412f826b05f20bf401985450a1e146c26684dd095e167c265852f1fa602041fd806f013a06942a0824301de17840ad80dd030117863b0872f0e4e16a41628591052e07440ab8e0881df01bc12180ef0e5e2be40af8ce281df056c07781818f9e1e842d482c5030103be161814d0bf217f42ef86eb01de164405a80bb07be241a2a0c73710ee1e9c162859101ba4ad228dc2f905fa0bd42698541037e029c28d873710c221c441684b502ce33fc06e80e30f4e1164434451b89a606fc28d85e10c1a059c7c381b317c208245f7460d90921abc41e84b100c2213c25385950b0917862f08f871b762f4424b81f32221178623980070006059c3d888490962213c2ca845708a2117c143835d108a0ed40948d6c8a370e146e18ddd045633b21c2c13302ee3cb41048ed8826704cc7324131823e0ae4174807b04d2099412f826b05fa0bd439d8851110a056c0988417006615141c2889309a606fc41784b51cca370c099c2091c5904c6135825f0e76056c442826510a2047c15c82e900f609a412182f905fa0bd409880330a8a0e1444984d3037e20bc09981770a8212d428d8dca8a830bf417a84d3037e11cc0018abd0122117c29744d38b3e130a1c2c50f04860be417e84dd095e167c26588991fa602042d4809d0f560694165880b0303164414b81d11c1104c608f82b905d2006c2bf411f85720ba403d800704d2099412f826b04860bf423b8541070a134c08f8483007202ac2f5873b10a221f44a6840d016a035407a812b0bc22b1c307815f03a2060208fc4d304d6097c1c2854105720ba403d826904ca047c09885eb8caa425c572413185fa0e14135825f04ca09a403d82e905721504269811f015202ac23b824305f21cec4288885112604cc0408130823f425423b8473000e000c12182f905fa0bd419c811f095e131c2618fd308ae114422f859900de02741da835d0b0a0a1c0d283db06e604a406c813f151617ac34589f318be16ac355860d10a2223c4408aed068e2212355c1d903a220a2306caff14de1f1a08fc1bf05921ec40998167109207641cb860d023e0602306c167105a001c357815f034a017454690ed013a035405b8d8b181104ce4288893105e07642ac86b10d6617c4309818102be202c0d2806100922b1c4408299016e112409944d388ee0ae4174807b04d2099412f826b04860bf417a882510a2221420b80390906224c0ec839702fe183435584d30ab212bc0df882e904b0e142a082b905d201ec003826904ca09ac17c82fd05ea1d7401c833909062094502844d157a0ff40538a4f07c603548288e5f00ba12aa525c83d11da12cc47a4a2380060d744758337181128164128473000e000c50281bf098611442cc835d076a0a1c1ed812901b21a8c71c88fa940b20942398007098e28142288235084e4814214858501aa397c2534115800e000c08a4235800e08d2502c003012211cc003835d076a0f6c06c8e3911ca2104511896780f208fa412c473000e116422f845309860ed40df823587b6036471c874d120e)) (q (ReplayFast.packedGroup 6 0x1d3a3c3c5950b321d3e2a482fd09b90ca6182830106060ca23a0c3b9022e014c07681e309ba128425e873980120c042dc89dd13be2c3c06c87350e26178439c817b08411cd618283fc8b730c14004830108e20014181852f08b211344a48129082e0ca66b783290189105e43788a903e622421dcc053022e0c0419d847104262c3c01b826b237627740f784dd135a0bcc2d0852f08aa132c0dd83b9261a0c04194801918090ee660680151a45084e1808b22822f014c180833b01da227442d85b910fe07cc10991bb1fca2c3c3f38117129622ec20b421380a60c0419d80ed10b622742dc887f03e60a3c27f88bd0cbe13b4180833b10b621fc122830508e20c0c3f3849f09421cd4409815f1ba6297c1098dd91bae29841dc8fb522c116e60298301067603b442d889d051e097c875854b136a148c29288bd119e230415f83ff0cbe1f9c3a085b903d2078c0f78813106e00dc0af818f15fa36e40bc8af08b73014c076885b0cbe1f9c1268523119e13b428784dd094212bc40985912372057c37280b50b711d06180833b0fce233c2d487450176409438481ef09ba462c4d681bb0e7b0e3c26547398fee1f8c39687df0176038c64545018602147c10885010e591786180881f0bc21fca32fc1ed0cbd1c4e39c87db005221ac180885301c6108456f469980720c044a6862d1932140439e81f30e8118b61828301117a269c3f345018602326401487e303e61f7a026c0390f0e22f43a788d510ce1fcc3898029009908362d48fda80a7014c076c2af0a01014e4ec807b08e6001c0768549136a036c106805308b22914297405380f6001c2a489b501b6083406c854b09da02d434c862d0676014c432887710b21e9c2d481570d12127c42e462d893e0c62029c07b0a92083415a89b5149e152c19d862d08aa113c1c4849f08e614bc276807b13d6128400380030b0213647ec81290d56014c408878d10061fc43f287d10fd1204648e88db11f6230c3e8c5a90d1118b652784ed0a1e27ac2508473000e000c265849f0b0213648de8359135a14bc167844d025218b43c6891d11b623ec3e188c30f2f16a40ab86888f1b35bc6b6815f12e22042316c8030fe21f943f689e70ff21e743f487e1080e0e4c2aa862c8d33001c06d820d056a11cc00184dd05ee127c2c0921d050e0504094844d233119864168643858e2b72106c2b5000e000c2ca859f08a2117c2d1828709ba127c094921d028103b64ec820d01da01ec2a489b508b61484291845f093e46e4158872281db01ec4f58473000e000c0768549136a116c2908523076216542cf845108be168c26e906b18be0bec0f181ef050e02440198129144628a434c86608bc3057c28f420d93b217842398981041a14bc03d854b136a46cc0038473076214bc0ad80ed13d6128400184dd135a127c2c0858305aa0b3416b83190562132c587878d089e0e3c1c481292316253c54580b90c861f443ec87f10df21fa43f281d30a35190e3cb8216841b03b44c0807b13d6128400380030a4a152c4da84ed08aa11642268a4f178e043424f858306320ac4587820d09ba26b426582cf037604a48c5894f151617bc3cb8217017302dc05c88648bdf03b44af8ace841b127c18c815b0942001c00182f7038e078c0f784d9243a0a1c0489067144604a42f78d6f018a274c35185a913061f6432187f10fd21f94127820c93071e5c2ed87b107022a6a2f0d1b913b2260403d89eb09421cdc397872b02be17840f181ef13ca00cc39582c915de0d0408f45e193b21cdc03d89eb0e5609344c0850f094211cc26e84af130614bc39d84590bc1260e287898293d707b40c449e58a1e12844c149ad8b060bfa4c1c07b237208dc8d987370ec21cbc15b82d505ae13740c485a9052e1ccc39384af0e5607240ab8591049a38224c0c07b0a9125fe6c58c4292bb0e542d4846c8a3f147c1088331065637ba28fcaf51bce05e46de40bd82be2adc05e89ad0176257205ec0bd0a3d085e5628217156d1a261cd84411439146e02784410736146c34489830cba16a4341497d8b5242ea4bdc15b12fa25fc4bd898106120c6c53d49df89fe15124eec26b0a91197e13481888c87277416282c113bd08361cd840708822874106864288db1104203846d0cbe1a224f0c1b1036a2eca2edc9c70bb62c324e3c17502ee2d124e2c9c7138a3a8a4ecc9ed1f6627b423a84df0b0a0be42a549a793b2269c0bb8e3893b731b465b8209193926ae162859087ef2c441fb494382be2762412c2fb0b0917be14389e100da17bc5078a13142e27d450a89ff031e250c1a38b7a8bdf01b42f789eb13b627944ef894303e6063c5bc45ef80da20942f78a1913f228040f9818f02be371a2f7c245128617bc0b38b7116de27ec0f9815f13ed17be4f889ab1406057c05e85ee93f72dd45b7834702be27ea4f0c06d13c228245068a0713fa282c4a18167068e2dd24f6c47509f615124f4c5a9057e44948ff49e793ce10ec22089ec93cf27a421c89e6950716a4162851715063f6a280c2650a02087a6b9c2cb0b19358622b810c99fb0ca43f24ce989c24b9265dc44f08a60242086c4e102190f4e1e991c8995f14b422b852a994b04d406a4ca3a20a41b264fc3c3041e1ada526c01d149931ce21482e8926f126449b4c6f89363d7262dc13105b6048a54dcaa91532) (ReplayFast.packedGroup 6 0x2ec40758be28e1b000c048803923161c2416487490d4a08fa384cc5f0bde047c56a8ae515a62b345708de915a11a96352893d126a01e449c46fb97722eec5d88bb701de2eca34ccc4f188230fc62380ef18910f4622183d11ff615da32fc673021a33a42c084e10ada0a8c254842f0cbd19ce2c084e10a0e33a422885810952099433943cf8b0212a4270850719d209941e7810d0ce745fc16982a30ce50f3e270847500060f3c1f292e9076216042548ce908a215b4151842f050a113c7d5865f059e0b44048852f202219d43408d211a9e343c6698de919f51a061f890be8ceb29a472e465f850a113c3788631859e132a2f8cd411a960df45df43f78a2e0fdc1944463803e34e21e7c58109c2141c6748265079e118c228856d08cf0a8c10e446384ca04348bf82d3054618c417f43cf8b0212a4270850719d2099410d86990cbe33a410d80b520b6160425484e10a0e11341e788f708e90f3e215844d08a610bc227846708c61384276854d080e102c37d85770db21b6c36e86750b7a17c41e7830706e60124340870923a6397c4c28977132224fc03981d3012d1c263c484748df7099450d89111f66281232fcce9043602d432f46f189ba0bdc142465f8b0212a4270850719d2099432f8699821a1674339c78709b60bfa32fc58109c213b42a6844d08ea23dc488865f10410f3633988c11046244c47c829f0886101c1e646738ce6100434c831b1c8a1b1600d8d388d3323cc473865f103519ce45e88cb10260ffc32fc29f08860f32316c58109c218b421784510ada0a8c7d5462d84ca043416c85950471178666e859319ad170e8d2840f0d8a03c22adc20920ca3d82249c4930ab516e664f928720be3f9a2a2c263184914fe5d8801919ed14967a189528a030c1467d830119ea33dc280901506064b9c67c4501860a33ec67b830319f214045de8cc68a030c0c67c92e7060233d467b830319f23cfc23786910d36185c3248f670c5614045b1851b86ca33547af4501860a33ec1808cf5078230fc1db830319f2444c0fe8cf319be07e40b2826f03323efc88b8411213a33c2273c03d09b3027490744bb826a3f1a220c55509750c3e18284e708e9015e2e18f4d00ae0c3c0959178882f05d40bd8c7e879338141058dd8841b311c1068c5287730ee46288d33078235421dcc3b918960f2469743b987860efc62243298a2e26aa109c36f014d08361f58c4a822f0df496a40bd817a045c22184451365045e05e89af0896287a05ec441088e11244db40538ef616fc465404d822e0aa40298301093e03b425083050012001419d865f0b0608342c284ed042600dc03483290d560364833804d017a0ee420b90ea87730ee43ed86fb0fbe1cb43b48245004a19ca20bc117055208342c2853f00a603b418083050b06084c19d8009000a128432f80370d560364181849f00d2419c02680bd080e0ca42918525059a26b40e384d922860ee43ed87eb0fa625ec28d86fa87730c0428f832f08422cca197c02700521bc2194c03706020c142c186ab000a01a401b800906020364833804d017a1ce43a783090422009c38640bd8012036401b885b10261f9c38480bd00461d12109c11705520834109854905ea0a1a109c1ef09ba045c154820d0b0a014c238853f0b3e26b416682cf0a5e1154265420d8b02045c2b2878700a60c0418285830cbe0cec24f80ed094200242a291bb0a96143c58780d905fa097c26e84af0426216c433885f10f2214c5218407073611041064213860a0c0431685e1134e290c20387eb13ce20143ef839b041b0b1410641178d32014c180849f060a160c20b865f094203b42c081171d66379c7428ef504f2203c42b815f0fc5045e34c865f00a60c0419d8213006e07bc2c083b90a9213742cf89ad060a160c08b849f094203b400480050b720b5416b84cb089e04a4194884710de1fec46e882711fa1f1448f81cb052e09341cd8441080e44a2109c3b90a921a6427680530602127c1828583082e197c08b80ed0426140411285230e6a0cbc3a08210865f0c042388303065e2cbc58b849d1eb643d413b8b350e262baa197c30102f60cbc3f987db0fd629ec53e82070d111cd659980131dcd1c4e21785708a03014c180849f060a160c20b865f0b72436c71d43b98d32014c180849f060a160c20b865f022e03b4004826b04be14fc2808b0f01b21cd41dc85b90e26081c654469980a60c0424f83050b06105c32f833b001203b48dd854b161e036412f86990b72219c3ed8b491665160e27f83da882f197c08b805306020cec07684a10e721d3c280854b082e07bc01b851e8a0309ac12f8500882f16042c184dd00a603b408b865f09421d3c1828009000a0c0c2a489ad0b3e105c8de82d70996113c0948d6d11ba0c2447e44178cbe014c076830508e20c0c1dc85b90a5e37ec7008e0f089a106420b474f8e721d3c0af88670612217a3a7c81f0612205a39cc7f306121faa2dcc3b900a603b408b830106761ce428089dd0e82084401b81ef09ba167c2dc474186020cbc1988de28a030c04587851f0a021f6a39cc3b9022e03b4029800908e200143a0878d0fee1ce4094845f08b2451c3a7473980a60ee40768117094211c4228844d0e721d3a408c009000a3dda3fbc30506060ca421b84168f1b11c43c38571089e1134265874f8a5e))) (q (q (ReplayFast.packedGroup 6 0x1604674850704ca08cc155805303d20bfc31682d3021a113c0298ce9046607a427085810a0e099401d82ab05fe18b432082d1065e0bbc18b82d3021a0c4c25184ed08ea087426581a5016a1374024805d263202f422681590ef21e143b687810f361dcc3c4896f072a101c25b8a8282b305642df8903119223c446f895d125d0cbe6748233055613842c0850704ca014c0f482ff0c5a0b4c189848309961372177c4e10b0233a411982ab0a0e099402981e905fe0c4c1778417007618b416984a303121c7c23a832f0349105e6748233055613842c0850704ca014c0f482ff007618b416984a3090a3f340d2871f065f1fa43f687f10fca200c024895c86270b74167856c85df08cc0298ce9055613842c0850704ca07a417f82ef0b36132a177c17109c216042838ce904ca08cc155805309b6128c177800312d200dc0338a81023e0cbc3838007000608cc02984a30626160498c857f082e08444eb887d01ba1d0a108c42104210cbe0b880370e46317c38493190cbd0bbe270803b08e90b7e3898be880a700ec27084750b02129c270850700a600ec98c872d19d208cc32282ef08ee0aac13284ed00060f3410e80b5214e1bdc898832f011a1c3416f88f112461c7444b884d00ea0f3e0b384b517d90cbe030879e85bf153419786db0d5a0b7c387900311d90b7e2a6832f0db61ab436c85df09aa0b7c0ec83ce85bf1e44486871b11fe05641cc82de89ab0aac3478a8120d204440e383cf0eb224343e382530d190f3e1cb84d4865f467c1e78a8511f60cbc3c2464588ee160425382ab04ca1384276864508ea08747db80b500920184031859d0ada1bdc39c85bf0eda1bcc3c087310f211ce647889230e3a2134398c075205d1cb6227845b02190bbe1e6805308ee00ec270858109da153423a87ed0fea20043f887fd072e0b7c1e782ef0db61ab426a438786360e1a38fc15702ba2512386d0a70df70b3411c46f7859e4332344cbb50df5014e2c08ce909c2141c13280530a9119ce54f8aab02ee2a7232fc11f0afd0cbe08e868e80a733a427085810a0e0994119805305560bfc2cb856d021a11341974417803a2ce210bc217082e1bda029c4e10b02014c85342df87fe0b7a2f3c0711865014e02985950bcd05160a283e518be03a439d45e7885e04322bbc79b0eda190c3c043cf888615da16fc5ab0886197a029c3cf046500ee6748233055613842c0850706020b7c01d833b214e014c1f2832f079f0bdc138432f84ca138417f864105a60f3a11dc1e909b9014e029845f0475014e270858119d2141c1198053065d0f4600f8daa865f09948c24053807613842c08ce90a0e08cc16f8009055613b41428fab05a60434029868f01ae0f3429789dc80a702d4197403b89c21604674850704ca08cc15584ed0a9a4c6402984a303d2121424182ff034a18b416982d10c820b3c0869185016a00ec197c44d0bcd00ee05a803b0f7a1f343db87b3080e0c241e8403b807620dc3f388cf10fe145c0b380e91a0500ee0ab80b50076241449887d111c100ee2008157016a01242df867310761dfc3f58883019a0174197816701d200ec56846738b560e6c223865f8d0618ce36a85768bcf1f0446c891311f223040ab85e68c5b13842c090a68bcf16ac34440538b02129c270850706020c0c1198ce904ca197c27085810a0e129c6748265046619cc02983cd05be1a3c23b82ab09da0bdc0d2804900c200cc2f3859d089e114c2b68641059e46e431980b50b7e241449289130e3e0ffc386405385be08cc2c084a70d1e1384283847719d2099427684890c8a07947db804900c20f3401a85e70b3a113c3168453237215b405a82cf00a618cc2df8905124a1c7c203870d888a25d2319c7650f261dbc3c1878b0eea03a431946738ce63f8c247467386020cf216fc4e10b02141c674826504660aac26d84a70ce60c04181865f0012001417b82d305be069403181228ce70c04181858109c215b4141865f83460dca290c0370d55136e2c084e103d241a417f859d0ad908ce11986730477114c086423389c216042838ce904ca08cc4de856d05b2148c11d43cd889a3582119cce909c2160428382650466148426d83cc8a431604270852108a215b422780050122022c0f081308a430014086917f08b60a8c16980912456022a26dc30507fa1134290810c879b160425484e10a0e33a4132865f09b6179c21783cc8cbf1e1c1e7c52f0a910f36119830506020c0c82d835f0b0212a4270850719d20994276854d2632135c24184db0722179c228856d0546087405a83cd079e140400a8712879f11442b6826f08220c0c1e7801b0df50f3e228856d026209bc2088303079e197c8b7822b22da20c40e28f128cbf0c0c1c88c0919b220fa2f3c10d22fe167439843cf83fa1044228856d04de1cb4976834d0cae196c7ac85b703f23e5c6834233a0b61604254835f09c2141c67482650a9a0f3c339856d021a09bc15184110cbe4c6426b84850906136c23a844f062e18b4974821d026241a417f800308a6113421582b701221c3406682330036179c37d473587de08c444545e78bce1cb669b8d4b1f06347a2f3d2ed069a006430b917b1a3908ce1d28f870e26179c1198b2719f2351c7d145e7803235da119d2db028e179c3d587bf0f9e1e748bd82470a2e08ca389cbc317c2) (ReplayFast.packedGroup 6 0x3aec28888950d1635ec8dc4333817e01f492f823d11160afe68e82311c4d07de05a84ed09fe140c067891110d21e24122829b0c5e45a20b9d0d717c1039e1309214817f03cc03e80bf1a52039405f807d066634a444580e71b3e43641c340e780fa03cc05f83331a52039c445814501fe051c60981730ee6040c4478ec307da109c76a417380060a9c0a0828505ea0b3c79c80fc81cf222c0a28473000e15b443d8ec307da3b5486c83b11b3e04043b980cf129d02fe079807d017e039c079807d01ca294205fc17301e601f42a680bf03ee4a841288d171a0609dc45288b111460ffc6b986e70cf6007c1fc425181d208ac45282771f0d07de03e800702e603cc05f8003024607dc45280e914a107de0f98a5101ba03a43a88869019a46e451640bf80fa29fc03e80f304a2001c23981730ae20afc1cf8411000637146bf81230256100c5bb8135190a081c0fb86290bae3dfc05f83af01be340a201cb1b007639aa1cfc00708e60ec472e801f1e090afe13b8273847a21ea128c07d14b1080600c814c82e703cc03e84730a9a05cc100856d066622644458d730dce1bac37686e10b7617f452c887b04e605142a28851051e0b2c2d4815704ee45ac03782510486099c7e990490356128a128c54510a2001c00180fb1052033c44a8123080609446b882090a6d09ce1398d16840305cc079807d01cf153411e888b01ce08f444c8d730dd617f41658d031a2e101c0a680ff00de06bc15f882e82e703cc0ab807d0586080448a80e91a06295c68b8cef044e0e7c21080ff089220ac0cd8467033a0da431c82f110ee17d42f18173035e0532233cd1719de066c52b854d09da1604497829f0c7615e2224cd171a06000c152827105ea0bdc16781a5109e059c0d78803177e3ce40c3442184de24541db8cdb029243642fb85f91aa61b542dd842109da119c27f84491259119e239854d0ad624bc08e91690f35108667784731aca0da47c0855b0822488a1cfcd1708e6001c001856d116207cc13b842110ed08062a68d730dca3e84100839e8893100c29b4201876e0374074822b0ea237142a28869040e0824100811b1cd60f5c1ec80cf259639043c480eb1f9e1124097439f9ae61bac2fe82c3131e340a15fc2cf16520a120b9c2a30a8a0a1417a82cf043a210c39980b50d1903ce03e854d0f7e1f3c11e87ab058a145c32a86e70bbe136c28f81730e4e317c2028249168e03cc6818cef016a05d4103879d0f4e0984233417380fa1f3c15f87bb09b6147c3df854d047a1eac16286550dda145c2d485450f4e05cc115839f1c9905ce11e87ab048a29546818cef0402412468b81a9033605cc3d287a10f3a099c33c439f8f7e08f43d5851704560fb46e284d5040e082408d83d7073d147e3df823d0f56145c0038d291d860fb426a84e1884e423226dc7bf0a9a1f3c03e823d0f560b1432a86ed0a2e0afc3dd85a908e6001c001856d0f5e136c62f87270a8a1e9c147824503e629e47188e7d1bbe41240e3819b02e61e843ce84a10d5200ac3e381db0de9136e00380030f5e08f43d58d291a2e07cc13b87a70843336c282822101a6048a15fc7cf0f7e01f42398007076e0ec421082bf0f860e9c11e84d58f7e1eac28b8ed51cba08ac6a944218f9e1efc03e84730a9a15b43e5842100f61bec3d582c50a2e195437286e70daa177c26a84ed09ea48543d344d58df61eac3e583ff076e11cc1cf850d054645a410e8763016a03345a3872688431f2c1db87bf08e6141c3e484ef0a220e7e7708e6b047a359411587aa857f001c23983b707621efc1ff87cf00fa000c2a685650f5e0afc1cf87c90a22256c37385bb0bbe20743d384210e4e08f462f915f04ae354c1e180f088430abc1318581043d0e7e3e787bf00fa0e7c28b823d0f550e7e07687a7000e000c2b287af08e60edc1d887bf00fa0ccc3d581f31a520e1e76a83ed1d850cce11e807d80fa27bc03d84730a5e08dc166844f0ae101f64f7807b08e614bc03e89bd0ae107fe0ba8bec80fb27bc21080ed08e614bc2878007000615342b284d5056e0bcc17b82d50996024403e87af0f9e1ee43d387a50b1a12dc37486ad03fe1e740e589e91512293451d81af14e107fe03d818908ee12142ac87c680fb132c03d81ff030e062401084770912121419783331ae61b9c37486eb0c9a1ab42fe807d107a22dc476839f235901f61c38843106a10041ca807c870f13842ac88aa8667245447a884f119a249c03c838683ff055c26580ed03fe245445888f510ee200c427828f049a072c03c84db23fe412417885f50ca217444d8814d01fe040406f879b0ec2253c0a086ab019e01240108907012a1c8401689f3119a0ccc47144db945e28cc5188a3d02be3cea0ffc1570b5235cc37586e10bfa136c2518079096e13845ef8bed181e21543f0820102e607fc31c44a3905a1f5425181d903a22124250880689c301e425b89b117fe09dc60744db914221843f6883d039647fa26ac9ef00f611cc8cc44a3906647fc3ea442193de01ec239852f137a15b220bc11d1ddd101e16585c0865f292c87b84b7096a249a177c7b511c620e432188d08557200c483882b128621da119c407080223da108c1d112f90416515810502021f0a0acc5af0b5a248205ec51f017a05ec0ba8e3a817b08445994053800618d41c8403b89c2)) (q (ReplayFast.packedGroup 6 0x87a0fac23d111622943df80070006242409480bf020e040e663822d19b503c63df80b7114a0af40ab807d08e60bd417e82f9048601ec48781030ea207d4434825904c2222c62f852d0fea0804078829305220a543c488211222069402e84a1006612341a14201839607644218ae3121903c620785ad05e2412481485e30d8e00840788343016a11dc11084ed0a7507d6081875100f6243c2d682fd05ea1efc05b88a5057a01f414781f5047a096c28785930fea06fc42181cb1fc211dc23d84dd121907d60fe81030ea201ec48780b7114a01f4239888b18be14b40f980bf0abe24440d5c50922ad040e03d890f016e229403e847304ba098c445852d10d207cc05f855f122214242788d2701e738bc1188ee0817f22943df80070006242409481071b3e332c1188d74816f01f42b08911016e040c0798c5f0ea206ac03d8263017d06ae05b807d0ac2244408180f318be1d44276921510d213c448785950d15040e10080b70f7e01f416985691212040c2b08911087a15340fa890f00f608dc4458c5f05861d441208869053609140d54241800e000c1518a8105c907d610080b70f7e01f416985691212040c2b08911087a1534120888b18be0b0c1258751057e06ac146829b054221a45408788835716ac0ab857b0da61b7c2fa90490296071c03781ab03e90afe2d5815704c6099c43487f5053615ec36986df0bea41240a581cb03a201bc42191af104109062b089110b560b4c0ab823d236608dc12d850f0b2619040df824304ba1fd443488430ea20a6c16381cb1fbe457a100c0b70f7e01f416985691212040c2b08911087a11cc2a68f87040209044878225111646cc11b825b0c82090c12e87f510d214243a8829b1b9a103c35e42259f0e11cc112822b046214b473e42419f0e11cc003800300f608dc4458c5f04561d446c18e7b2372049411ac119019e1432100cf87016e01f42b0891101e6222c11582310b2a39f2079c23d2366148c32080bf921e13c443440b78f7e01f416985691212040c2b08911087a001c23983b504de000c2a680b71a1e341c6708cc9024a02fc27680f2817f24442398d15017e222c11e8523200d02fe1618234816f1efc03e82d30ad224240818561122202fc05b888b09da0802081c0ff02060a14153878884030b0c21e854d046902de03e87bf017e222c05b8561122215a416980070006349c1008869242a0a8c110807b050a243c09284ef01a623da100cd270ad233cc2b0891104de000c278890f00f6151c83585931a8e3cd469240bf8ad224242b08911087a0b4c0ab84730a9a08f48d982370a46164c32081bf0486243c4348509108613c414d82c7057e340205bc2c3044a15a44848561122210f40038473076a0b4c0ab854d017e02dc1138201048221a41b4829b0b260afc10484f519d633b494583aa857f16ac2bd8d5f0dbe06c48248843038e06fa120c473242a088403d826304c202d4296890f0ea21fd467781770b850806488843d09da080443482a3050a03fc11ac1490c6617da100c4ed122216ac0ab847303fa0a6c284857b00f61b4c36f85f5209205340e381a900de07d617f8b29108502de00384730ad20ed42b0826f1a0633ec296859300f633fc24b81f5016e07f4839850c83eb337c6809215046902fe161800708e615a41da8561122209bc1168cdf19f602fc68080f384123d844348629242a3dfc03d83ab09de243a05fc00708e615a41da8cfb12121584488843d04de153427680b7053615ec36985f5040233da05bc1f90c523dfc1d583b7007501f6239800700fa03cc0ab80bf057e02dc48a81f5047a222c116822f0a26243c03d824110d203b42b6856b04de48542088503076233ec91f81f88483245411e888b0a2608bc1168cdf08e6001c2a681fd040e082408d8d0115fe33ec2c0856b1222143420883b707b20ebc67b8cf50cd23dfc1d48f850d7245dc2238325064e14620fac0b7017e0afc03e8f87045a090205bc07d047a02da0cbc8b10a2222b205bc2bf017e065c7c3822d01e601f4239800707f20e7c03d83e70a8e20a4281856d10a20de40fa90d915fe03ec90581450e761dcc05b8c4087cf11cc00383b103ea0de61f583ef1a1507d668783f11d1d065e15f80bf01e601f411e83f9073e10842038581047a0fe41cf84270a2e065c0fe840709da01ec239854d0ad6143444b829b06f207d407d920d028a1cec3b991691ff244ea0fac4ed000e2bfc0fa43798bee1b542bc41f5876e104428b82cb047a15341bc86d30daa1b842c784971ef607d41f483e71a710de611e91690ee6033c0a2898f164d07d605a8517059616a40ab854d0dca17742c781f50d06112c3b980cf0e76093c34641f5889e221434083790299065e28b82cb04de0fe41cf807b08e6001c2a6885103ea485407685030c4a13b444b83b111123d0c22486e50bee163c24b8197029a0fbc3404449888618ca213c23d07f20e7c03d8473000e2264116822f084e21dc90a850307622c9a213ccdf000e081c104811b1a022bfc5934421817e01f411e83f9073e11cc2b68581080f01ec2a343ff87fe081c1048cb287ff4a64634433393b60f2410389da857f02fc19983ff057d100e00f8e2887ff0fc492e42bf866602fc079807d057d0fe6288851511310e7e496851711290afe11e80071a3a0afc1f781451132) (ReplayFast.packedGroup 6 0x194178849f009d0bc65348b7684db01f4239800305ea0bf403d826d04ba098c29682f121b2147c22e845f02a215bc2b4839f037a294433a91470ab60cbc250849f21a215e490c80a9009e2e445ad8b7d07da02fa2bcc00301ee00b4032804f170a2e445d08b6120ba2dda2adca691ccd147e178826d04ce098c12e807b05fa0bd403e84910a3e15e407b845d08be05440de855b228e13722bcc07b04ce124412e82fd05ea11cc296845d08be05441cf81bd228e137419785db1c25147e17890d908e601ec136825d0a5a099c3ee87ff0fea1454149411f823e1be43a3872a84db09b4178c2f90bc201f2136c07d04da160422f856e84db147c2f190d900f60bf417a807d08e609b412c82210a5a15e406983db08ba117c0a883110ade0e7c0de82f114a2451c2e091170942165a2e0c2fd05ea06f417c81a5014e49640278a97173e2df45bb81b10d0915e6003826d044201f406b845f0ad109b62f1807b00fa1704136453b997a3b741038e108a3f01f422f807b0bc6124401c82fd05ea01f4239856f0a5215a42c0823d04da0e7c1108151037a462c22e91470af214ec197811f0a3d15e6250849f0976013c2bc45e3a1b201ec03e825b04c2178c2b78569073e16044c383df0bdf11cc29685ef0c4a1d6c39b874d0e7613cc2e189608c4b189444a8851111213cc05d8cc08c4b038c681897f06d202e43b845ef921e222c47b886909e629044b045e388be01f22acc231016e038c6a08cef1a5215644bf42f18e561f743fa8cc305e1178686e85dd88e6114c22f85708b87290448d874c8b8311cc22f859d8a5208f22cbc32f2545165643488510aff02dc118455b898e11cc296839f065e156a2bccb7700362daa2b7c2f905ea11cc2b6856b02420a120bcc5db0a3e370c0bc8e0a88cf0bec0df404f809e119c40a456988e6044c088857088f723bc23d88ec8acb3c3400f8e6287f30b5c872439f87f20e7c487455b9dbe384c7898cbf0ab3081c7de433f8bb60cfa29dc48b08e614a43ff872b144e0fe46618d5a867f0cfc70543f987f22454289888a8a6f0b5c977444988921ba223fc47f124211f4463447f88f611fc462451f95f6271c58644e188f61b0a251c7ff0df21cac3f487f9081e1382011c0230dc5119e02784670ed5013e027804b0945013e379804f0ef9146638181f30e0913860ae896289b70e444768893115621c40f98c0889ab1ff43ee87e10fb216bc31f44a38e16119e4b580510df9112e37e80250e5d07360f589b88137026c0ed81cd109111263569192888f268421d9078884f45a422589d0884320bc07487a487d32ecc5d881b117750f9e1f387a500ea1bd21f3c07900e61bfa1d7ccf906fa2ec21d4ccff19da05d457043798bde1caa1a1c07b090a27aa195c17717bd0c963ee80e90f390af668b8d03035e2efa149ca7f0461092e19587e484632c9c1188e4d07da3972118c3ef07e2391205bc22d04622ad203ec24b016e01f4001829308b61654228859d0b3241ac14d8091064a1eac442882f00f208fc15e8a7f0e6a0fc460d432585e203a43dc8c09045608bc96583ed1c990bc65938abb14a10af622d82bc857f354c1168d20857b22143d580030b3a166414d882f012201e44f08bba8537000c0df81c103c2022a149c00709c105160a28c5f0e4d092e03e8595047909063d280df0e6506ae0d5817902f62f420fac1af036639820d5cbdd02ea2faa079c1ab01e62f820d5c1af036638b2078c1ab1f0d02fe03781b30382210a05bc7bf00fa03c405f8597046e222c07280b6835733645fa40f38362303a05bc0f100fa02fc2cb82371116164c3df80b7114a0af40798d0719c633cc69281b1108606fc4ce81df03c2078c41087f50e2a24340ce824702ee26a2079c473017e03c403e8597046e14b444580b7114a1efc2a681f310d203b448880f304ee04047c38789044e06aa079c473017e03c403e8597046e14b405b88a5111607cc43480ed12221efc00380030a9a03cc7c38cc9044e06ac09140f3816e229423980bf01e201f42cb82370a5a222c0f9886901da244414a85ab0ade164c3df82bd02ae001c001854d01e6089c0d581230f12178422581b1108606fc53281c7016a262a0d5c157055a087410f82ff01a613b40e388f708862bb2079c411198e33dc67f90d9086a125c67d8cf9075e0dec84340bf81e202dc452807d000e000c2a6823d111603cc48780bf0abe06ac0fa81f310d207dc13b810302460ab410e821f01a600ea0fbcf87045a345a0fac54d016e03cc487807d017e157c99181ab914a244414a823d11161efc23980dd0ea21a2c8dc84ed016a06ac0fb88f70a1a110c08c857b0f121b74080897883571efc11e888b01ba1d444528007000608ac11781f304a235fc4348119024502fe11e888b114a1efc0038003121204a405f824103e903ce11e888b01e202dc45287bf00fa001c00181ab01e6157c4848129017e090608392cc81e714c411e888b114a11cc488824110d214240f984f101e5090648887bf047a222c06e87510a62229423980070006151410088f70a0e048c3c484ef02024b346ce41ab8a6203c405b88a50f7e01f4003800303ea157c12081ab0402048c61e8788835724442988473035621a2120c23d111622943df8007000607cc434820102461e240808102840311cc156821d2026))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe14241854706860c5428783fb0ad60f6c03691b901b60504024813f05be079c27980190d5e36fa09fc003012208ac4f082ef0f4a20f4420884f106a055c4ae406d800602442b58007047e036401c918b045604fc036804f023e2a4a1c2c28505ea0cbc00186f10ade0244239852b070a05040349043000602442b58583047e00ac4c48490847f08fc27980190f4a1ccc06e8cf6847f000c048823f09a1160e1168a7e89a3000c048883d0f721d2406e83e8870b000c048806b239e128c02786248567026c03e845703d2127c19741f580fa000c90d409b800601f490d85e103d2000c048856b01360acc154828505ea48540fa81e6856700646f841f58412006478841e7905a218403c87a68137179c5e640278bc201f41f28473000e000c013809b03ce018402e81f506461154226845703d215c409284a105660a147d591df09860bd41678fb101220cbc054802d01aa0e1418c8a4f017232d4655915b19790e16003800301220d641ef82e90ad6156c8fa825504e308b41178cfe84ab1eac4428079105d07d6013809b00ba0184003831509a209542c181f525d600e4130827101aa43441f1427183ea134401c825525d6096c04d802700ba018418a858300fa11cc22b8a4f0a560ff20fac02701360174030831509a209542c1809d0bc201f42398007000626ec22a844d08ae07a41ac82710ae2049425082b3098e3eac19783850a563c7c7548e611db230cc6da8f2f093a07d4840458380fa001c03d854925d60fec0f480fb0b0603b406d4255804e026c268809d00c20c5402e85e100fa001c001859b091e122c0158455089a115c0f48271024a130c19780ed01aa16041f180b9149e32ac6508c5d189e095465a456b981203c441e44d189a201f4239856b133a0b3c16e844d0ae115ae04d84d1164209c42b5859b894207a22b5c09b00fa115c80d427184e20702268c09b03ce1344054456589e605e43f680790f3913462f0807d08ff000c22a8090889306c45fb43e7954206c454f438588fe289a138c473235e0c4c2cd84a10985026e2f0807d000607a4250809b04e2157c2b291af08aa44d2195cbd303622f42079cc0103622fba078c0f301e109c603e84550bc2000c04581c1094607a4250858b065e303c5ef8bff013611dc01380490332160425290ed186e019c5e482090c3218bc5e681350441026e0f484a10bc201f4001809b03ca062417a8455011646bc25184c723ea115c197409b83d2128403e844909a2026c17a85810a963ec422a85e100fa000c04581c10b160cbc2ed8384813707a415980270bc201f423980070006162c04d8063089a049486a409b89a226740f484a1089215ac01385e1035600cc2c5832f0006012403e847300ce0d64226857104e203fc09a903f0356008431f809b0b9617d4195883d0f7201c46d1432b800602241f3823f065630ca31fc00301121bfc31f870e8137026c1cc83a311d918fe381816707ce08fa2c5c45700f915ae22a807c89a307a425085e1000613442af91af0acb131c22d84c48abf0e3c04544d183d2128403e859b08aa130a25ad12b0b161f2428987aa889307a425080270092178438f86f90ffa076c25a81dd0b02129422487e9095e13448d886ad00de46bc7e991a7059e3ec426a44b58ffa0e8c0ed85e10f3a15343ea8071012e172c37085f5096a15842af87e10ff2041c6d144b5a1f244ac401444983d212842f0879d004e012403e800308921f540e08455011511263fe86f900e246c425a84550fd906ae001808b038205e431f81ab0ce5105e239856b082e15b21c2c48d08aa0e12013c027094a07a603e8473089a369a013c473004e12840f489bf214d056662e8cab194203ac62740278bc201f41f28473000e000c2a684a723be2b241598565034a022417b82fd03ca2c0c22a844d08ae131c2b8832f004e0a1419180ff024a11240ac918d149e0c641d484a387ce1ee4387807110790ea661b8c1922b630b20acc4c700660564852800301120ea425181ff17bd128e1f386a50f7203744424159806605642468179094518fe1f3863b89e620f22f3cc37184e2ffc9048bde8bb70f9c619832b17d90e16430847b070a382a0ffc1ff15591126197879d0df2200c3fe84492255009e0018089006e123c2a585db21f211fc2f384f3105a20d437f80271295179e0d58aaa8bb7123c01b85e708fe176c70545e7891e000c044879d0df21f5451385e68c6b08ac1dc886503e6228a08ac2c9022918ce63189c5249e21922b2c2b30f3d0cfe239852b0996122c197818b067e200c3ee87ff144e144c2b24115822a3e1a317c701205e21c2316cfdd218918965a78b53045a2d6a2e1c0030942127c03440b98b8602e43b844a389461fb22f7c0cf01f1178e16d81be8bc3116403e45dd8fda1afc25145c187fe3b0481b8dd48b2f001c14282a7054603522bcc187031607b4245456f910a20bc25b88988ad3007c5b1451f82ba056c377438784560e1a279c1b503663e1a199c1c1066623bc3a4883d09e602ec29d8c9303662eaa199cc0906660ffc28f853b07860824638451f87020dec5d38bd885e307bc26e40b98b8602e439b426d8a1617ba03ec26d00fa11cc22e845308be17742b582d105520a1408882ff02a208dc29782f1073e16042a342f185e2130c0e0832f0ab50bc600181ef0942) (ReplayFast.packedGroup 6 0x4ac21f0c3e11dae107c76343e18836107476743cf845a108a1e6c01b1a110e1611684c886a30d7c845427f86a209fc5f143519d0e06bc0d98e3c866711440fa432b96ae067c5ed431589060132177c1dd03c248820bdc17b02c50b9e17b8c5a852b0a54306421187c20842172c3910ad5040e96681028587102c2f642c1893246420ffc3b703fd0a861508426817f12bc05f42b3887e1b2a157c4050a810aae165814c852f02b465241f589be4aba0f6c2c50ca900be01792f483d31164297419d8002438a079c20717bd036e0ce90488137421419c84ff0921025e16791c480fb11544ab406d89e601b2013c027079a01f202cc15702b61c9a025c05f0955009e02c858b004e012c03e845503ea132c1a186b501e5016606d858b012e009c02584af0bc201f42a684070136115422681e903ea132c0f682cf037a135c24f818900b20a1204bc2f3012d07fe0ff8a3909de21ca06dc58b0096036c04d40e7859e296a06dc07d08aa039c31880da842308843198c88804f0844013429187660ff2108cb030442012c25785e100fa153422a844d08ae07a404d80e703ea132c076813106a20b3c0de849f0b2e016603780ff00b21ed44718af72255009e02584af004e178403e854d08aa113422b81e90136039c0fa84cb059e078c808849f05fe0a140de804d048603fc03780590422217202cc0590522052c2fd85fd0cca1bac2c788f51342247202cc7b90f8610ec4d0834700b2198a148c15705ce0b2c16188f5125a247444c8393088e0974207876084231ed440a88e30fd2055c14b82cb042107fe27a8a3883eb115422b84c2836f202c0af885081e711cc8fd40db8bc201f4003800301b5039e0f482a90135025e15a8416809707a407982fd05ea06fc025825d04b60be403e845701ce429401385e107ca000c04b81b709561374248832308aa02441ac809b0152029c1428fc500d604d41f18a4f055607d40f3833310821eec03c88e483eb15ac1d481c9174e470c1ff41c990c212dc41641b7837e178403e80070006115404880a700be036e22682e50135025e07982fd05ea06fc025825d04b601f422b80e7214a009c2f08033012e127c246845500060224251832f0356036c5ef8c3704121f6204bc5e101e60bf417a81bf00060224025825b04ba00cc17c807d08ae4294013854d00d21154251844d01360a1407f85dd036e1a1409f81c903fe05d404b90b71f0d06de54e8a8f155a2a8454f8159833e3cea079c04b2366012c07982ff059a026a08ac159196903ce6ff804a81cf01f42398b0304b22c4c320821f0a4e0abc2b640a38f4e2144432873701ba0ee204bc4f3169e06c45a8406d9b9606bc6e1404b80fa11542f0804b05360b3c04d404b804e1784001809100da03fc05180e701e6201c3d2883d105e1bfc0ab82c30732074c0a585fb0bea16f404b804b0eda0454148882d052e091431c8a3f146a08245174115905e1e94399823f01ba067c5d940f3814601b428e85e1004e1534079826f00060244177813e81e7000c048813f039203cc07880ff000e048c0fa81b7055a087c1308291022a0fa4160822b01ba3e1c0c787a0836f21543d381b710110a46156835081cf039c04d427f889230620fac7ab101621ec0dbc291031e09fa073c0030bc20244036851d014603fc137828101ce090c03d81f5036e0d4411f82b305df03cc160c003012203c45e48f648567000c2f08091047e009c40387a5105e0acc42587330b5a0374537819d176508fe5e88bd5027e29ac5d741f584de000c2f0809100da14740518bc903ea2f4c09f8f4483eb039c03d80a300da000c2f08091004e072440387a5105e0acc42586af052e16b41338a6f0e650726078820901e506de00185e10122009c41688610f4e21444048873027e055c16181c90b5a368c2fd85f50c3e18e414f819d10ea06dc2b084b710ed039e051806d01fe000c2f08091004e485483481eb03de036c07380f3027e0824438886110a20f3c3ec413f86562f7a079c0f3186d039e40387a5105e20b43ea884902ae0b0c1228297150e17d40a540db97aa03c4357882c814701b428e80030bc202442b585e104aa128c03680030122001c06d826f03e6048c0f3822116060ab41a8821f026a098492c80a281b7178412a84a300da000c048802701b61e9441982c3050208fc15980e7027e090c122921503cd039e403829703ea039c0f342b3804e201c0e381d103aa41a43ea88492086061426e423f907a14741c0837f1f223a320fac8070946000c048829d052e1db40f3822116060d44054813524b104fe2f087a502ae01f42a6897d08ae213a06dc5e104aa01b428e802709e60b0406d813f0f721e840e481f50f3a059c729837d1c9107d601385e10f42128c03e854d03d641a4121807b04ce09843e4872703ce16b40ad82970c721b8425a84570f9d04fe27985e104aa128c03680030122009c03c8819027e23b40fa906900f608fc054807b11de00bc0158185116e1d2423c80dd1aad08fe3f6848d02ce11ec73041f589e6128c0f58b030fda079c0b3815f1b8504fe82181ef09ba41a403d818509221fb401681670e92037467f40db81b61eb2036c06d0135036e03c88a0813701f4239844d207101b6159809b03ea000c2f08091004e01f4003845703d20cbc2b782a9050a1bc417a82f7242a)) (q (ReplayFast.packedGroup 6 0x45429782131f0e08c4452888b04ee040a109c1150426000c185921b06ba114c03b836107e5045610980030616486c003835d08a61144208835900ee11cc11e91b30a52469c03d83d3099608dc19782f30776128c72f80a706da0cec199811487e7009c001921b06ba1144208835900ee11cc19f81a703822ca47e984c3237a0f4c297839f19b6345c6b3827720990cfe013822309960cfc4f0883d106617841c08bb4867f01dc01382230776358c6898279035e20ca08ac3db043e036405c811485bf01dc0138e691f0e35f47248e5919fe09e4592421380060d6416f8035067e07ac109436198be08ac0a2898c85bf0cfc01380030616001c1ae845308a210441ac8077044611cc0c58b1509964bd425183bb065e1214316857906c245cc876825b1276142416f856f07ba18d21ddc027183a30e46168bbb17fe2fb413c916c867f000c90d835d08a20d642398039077602948218c1123160db424782fd236614bc2a4833e877700e4185811f07e6123c001835d08a610448b984d7077607042518a9a87e7047c01c800306160d742298451082201dc8b983bb1536103c25181c116523f4c26191bd06f2006c32f43bb80ee009c2c58b2d160a2b5c8b68b308617000c212835c84bf085c5628ac119fa2afa10aca5d110901de10a8077034e097c078830b08a2132a185c44f0429097e03b81a7042a065e0018cba8177228c05d885480ef08542268215089e009c111825f114a228419080770646000c0cb835906be109c6ca8e710c46186c324830b06d63aba03bc25f004e088c4508003032e22941f988b10b5208542138473000e226c200831b072a29cc6ca8e711c4e188c30d8f7f07ea0c5c1d888a31d5e114c75d83bb0f5e0b2c03b801b0b9d0fd61db915d084a3aea1f9c45104290f4e2418ff486c3127c245427d90722104184883484bf009c21385e106c209f412f4361804e191210ac361032e085421380270446097c1e988a704fa490a1e9c41d08050d860cb8215084e009c1118d950bc23aec20e88a6842b11cc0038003178e0ed20cbc427004e088c0cb821506c2113c1e943619d7208560cb8473000e452c0138437042a007c1f94197804e065c21b821507e6007c1b04215804e10dc1118d97042a0f844534361884e009c111864d0bc2229a0cbc427004e088c0cb83611d720f4e1e988a7083e36521f9c427004e088c6ba89cb1f0d0f4e01385e086c3065c21380270446097c92189cb25fd097e00f8d74842b109c6cb827d1ce5065e1d28197084e009c111841108a2114c2268a4f076e08546cb8e731d72126c13e88a109f2229210ac3b7032e109c01382230932085448a88a50bc215448ed891104be0d840fa84ff07a608f41cf425f884e39dc13e8d9a842b109c24c83b7032e0854013822308e6001c001825f0a1e14a403d8511136a0cec1b1856d0b560fd43d7889b02ae0c6c20083f30cf64584329456d804e088c45788c906361782288c1f506c2009c111842706c6065c24c84f91ce2389c329835f202212b475f81991e750fd601384f90bc10d8e45088f50aa223c21b0c0270006161480882f305f606fc04882e484bf0edc213802704460f4c1b088a111ea154428b851111e22214477825f10510d862138499032e13e45398e2714ea3d44323801b06c20d8c1fa44f98636191a1e9ca7f1c61065e10a8427004e088c239856d1b263ac47378e251142272c228844d114a3abc1bd831b1d6a226c261833b0906065c2948a7e851308c411e8a7f016e223a10ac427004e088c10a828909f20f4c3268633114d193620c841f1b3118ce10a828909f2109c01382230c66272c322ce1b0c7f007c2f046339aea007c6ca43d3884e11cc003895907a60ed431982210c7e1914436855508ae21da322c633084e009c111820f1cf6272c4e1463f884e009c11188a710aa107c1078d9c89f3109c013822308e6001c6cb8e7304fa229c1f0895907a6326c110863f1d990a2610a8427004e088c2398007086e114422689590f52446c1db822109f20a246cb8e731936267c766463f841e215227cc221004e088c2f085c110a90a26921842709320884013822321fe09f41448d9d041e1a4443b868709f1085601382231b8e085431f88a1089a22941908dd48c7f109c01382231ad6371c4e58dd68c67109c013822318b2272c6444631806a00cc19c81888c4b132c1724427804e109c719461f8a5249d4297435587120d522b9c573094d186613d81f88c1b12bc15c81b517f917ce228844f0995176e212835b0bb600041da45ed9e6e30b22f3cc2d1862162461745e18bc239c493c8d868bc3179c2f0827d1d89179e6ca82791b5d178613d82771d3117760138fcc8bb7113422a8354825f17cc09745cb89d2171e180802708e916f6182859b804e46820f4c45f03d1165e95d8cdc8b173a2c2b6c56d04fa09e46c9456d9f7636121e4c20f0791103e5688b0901d62ba20bec011168503d620785bb0bbe46940be80f48ad71254350456180362d9a2a0c017003e2d52293c0470162479a27bc0271f65137e1df901489a30b3c55944c98fae1f5400544b584ce07321fac31b08020fd223dc043012111e67c7850c88930dbc2e34447807e13da18fc06500ce066418f443f88be11440944427803634aa211c42300364af2211d0b51762004454c44178036) (ReplayFast.packedGroup 6 0x2ee45d6841f178104f6084889b004a1c1208ac147027904167c38077004e045206dc0db020a066c7c3801f1b0d04160828073071207020cdc10501b601cc0cd8251002e04f2128c027044620cc0d784f3071235f20cdc0db00e601dc0138223179e2f0c13c883303620e245e6414784f206bc5e7410581b6009c08285e1003e04f603b802725523e1a082c07301b611cc003914b07a1036e03b80db04ee01cc013822300061154227845d00f2229445381050eee051c1c4835b038220cc0c083a71146033c1ee836d0279060630685ec828f009c111807704ee01cc22788a700f2084c0a389cb083a4aaa0a3c07300f2084c013822300ee09dc22788a7002e30a420d8bca81b701dc039802704463e1c08380db089e0f4c453811584f6005c60140db9f0e036c0398107089e3e1c0138223114e0e240e08833022a10740c08eaa822b1834750410780f201ca06dc0270c7d01e62398007229501ce03b802700e601e406d8115028e374413b827b020e10dc2298a4f0f7204043c089d5019e21841038c94828f045406d8073004e051c0cd843707e623aa0cdcd6900ee293c0cd854510c1066e103820918ae0f5c6c7414780f2009c03b82790b2d045603c80270bc2036c03b8115028e09e45e7837d1b61051e5e2837d1b110456013827704f63a7c1be8c02820f23ac06d807900ee09dc08383f3067e1ee206dc00306ba01e40398027089a109422884530bc2036c19984cb075e0cbc19984cb04ba000c1ae844d08e646cc07e823d09ba14a487680a72079036e03b8027044611cc29781b501b6222c08182510f7d036e03b802707da0fc449982771d49034600380031042202c07487a280f3009c11188a101a2000c1ae80db1066104403b8007084a114422984cb14221ebc03c83ba81b7000c068835d08a211340138223114a001c00180d106ba114c3d7815716522d2c40681c1095e01dc23988b1066616a4165887b0a5e03a428b832903ee340c67786ed0336089c06d40d1804e088c4508473000e000c1fb87af01a2113422888a511620454199887b0a5e03a428b85f0822b03440138451000e000c11183f70f5e228441984cb142201e48fa40d1882e115c03980270446229c003800307ee1ebc23988b1022a0b2c0e08b291fa60ccc257887b084e1b947d0814701f60ecc05a903501a2033c2c288550eee2bcc1594427804e088c453807708e6001c2c785910a9e143c1168513115e1a8c45688290765105e00383f708e60ed40a343f7804e088c450807708e60cfc109845902aa229416b887b03d208ac05b85f0875f01dc013842704ee09e46db433383822ca47e991bd098504560138223114220cc2658a1100f22f346138c3913962ffa039c115004e088c003800306660e9419f8073021222843d783af114e113422888a51162037c20283f71066132c03c868887ef070420184af07ee21ea207cbb31a160df468643af800e000c0138223067e1ebc45083af106601e42078c03178a107c5fd440f804e088c450800700060cfc3d783af08e610441da840f004e088c450800700060cfc3d7883300f211cc1da8457099628444e789cb184d103e450883300f2009c5f981b112ae30e21d7c411000e000c0138223067e1ebc201887b01ba0cdc20783af258a3412207ccd1175a0df466743af804e088c4e5841719f10cde0138d0d1992107c68c407386660cfc08a8077004e01cc0da83af0806103c7c3822b110a1eac0838d89066e2f12207c077004e09dc13c8db1179e3604115833711090ebe03b8027075e09dc13c8db1179e36040d7833710790ebe003847308220ed403b83af04f615545e284570996213c2798d8c875f0cfc0138e9f1806364408387b9066f0df42f041b580ee009c0da827704f634620dac077004e332413c8cdc80e70ccc19f81b5176a0ebc22688eb0f8601cc38b833700f2211219bc1c1066e44cc77843379fa62ca403b80270446078c8de81bd066e070c81a821e875f2ed419983a5022a01dc0138473000e0ed42f08451081e07045948fd3095e130c8de8485002e0eba242c007000623a445988f50e9210141fb440f899610041c0863a8803009c6b182791a2506d6199833f00ee009c2008451089a17842078f8706c246cc8d384cb0482109c0c081b504f62f12213c077004e363413d8eaa84830904421440f86660cfc08a8077004e09dc13c8db1179e36040d7837d06c220f4201d1b3234d1006199833f022a01dc2398007076a23ac3aa87c301ba223c8d98457234e2474265884500f212dc4e7827717fd0cfe239800708a611641da4333822a009c21b8213028e116422f815505ae0b6c265833306160fcc3aa888f1212038c19f43338426009c21b8223000e000c4538109114a21ec41983f301c606bc1f441478426009c21b8223000e000c19988a70f5e0f440a3841f083a4a920a3c401083630c40a38d54880330a40a38d4c87a3009c1118437114e084c8f083d108320fd600d8cd087e7009c1e989951b210f4e5af8027132d0cce013843700ee0c2c199827b1d3e3a9c68c8c030836051c3e143338616084c013843700ee24cc6c88cc91b122f1420c822b11d61f0c447807923662662185c21300ee009c13b827923c1084e013843700ee088c3518f87114e09dc954411580ee009c111847300060d74185921b08a2))) (q (q (ReplayFast.packedGroup 6 0x104c1de8f8080531fd43a88029117d05361288ad1029a0b220d6c473039505365688ad3004603fc08487dd105e222c3d58253035a17fc1574081832e00e422a8375004e11cc001811f029a123c0e4808904a2069c22d8081097e2b545698ae70a5e1044570827909262b920e4c1510045053608f81970046000c0a68151011105360cb803908aa11cc22d8087227e14bc1288109029a2b7a0dac0f50a5d066e01180070006113c22e8128832f00e42114157906a1ccc01286fe829b21f43ee847d11250506561873a821317ac3ae410580ba012a07ac0e5137902060438023000e02047f740e5804e0bd417c82868103009c0438a7680ef099c4b640738ffa200c25887ec80a3072443b402385660144039859f004501ce072802308e614bc22c8027044622c4040883301ca11cc011852f10f60b142878051095e01cc0378077000e000c3d7855f010a16441fd86eb243617f4109822b19050396011850f00a212bc0398077004e088c0038003020a0b8c17580e5115a050422b88b1010220cc2c881bb0dce16ec11b86b504ba09643f0810910aa03d4105915e81cb008c01382230a4603944584141804611cc298852908b6008c02884730a6214a42d0810500e6009c1118003036a08dc048825b097a1f840ec88aa820b009c11181051162117c01382230046041445880510b4208dc0038003004e088c3d78023020a22c429188ad0b5a115c452850f00a212bc039806f00ee090c12e825904b604240cd88550fc2041c1638833098212f445088ab072e1382083c157029a17e42fa85df0c72080c34641058046143c02884af00e601dc013822308e6001c00185870b52020441981bb01ca22b429484590f5e055c16585910dce1b842dd82370486097412c863902122154102915e81cb014403980270446020441981bb032d02062c3805100e6069c39e402380a203948a380e500ee009c1118473000e008c11e887b08b2114c11588a5076a08c2011c02704460394039808711420204382839900de001c001810507f241fc29b810900f61f8445681d700450416013822310f6009c11180e508be22c4239800708b2114c45283b50207145c14940e580ee009c1118473000e0394458845708a2229411e83b510f6160c11840e5804e088c0728273000e000c01382230f5e0b2c02884af00e601bc03b822f0a2e144c15588a5115a17f403d86eb08fe157c042844d06ba109a072c0070006009c11187af05960144257807300de164437585fd055608f4072887a80a3089c0838051004e088c08288a500e601dc2398007028221ec16c88b10a2e07dc22983b5114e040c6b3841d1aa507de0138223020a2294083814110f601cc11382d91162145c450805100ee001c00187af03ee190c9698f4485b3009c001845f0b4e0b740484227820e0414039847300060504297845f0b460a6c048414180e606d40a34107820a11cc08381410397116c2974141804e088c083887b020a2294039845b1162145c1c5807914fe084a08acdc51c2606c46e74107820a06d40828473020e08f40cb92c2820f009c1118105000e000c3d7805100e601bc15b82f305ea0bdc16c82d5029a20cc2fa85fd0dd608f445885a902ae009c239850f2586164425988ab09ba0d0c0fa87e1043e16140e5885515e647e2028c02704460414452807300ee11cc0038003020e08ac43d823d236604540da819b028e09741ba844f128e4b0c11b88a70d560bcc16a8d6d07e620cc04480c5036202741f681a502822e6c78c880d0eee014423441b5847a11cc22f82d70a52065e03d8236828f000c0a38090822b009c1118077020e08ac43d8073000604541ae8453032e051e16a829a822b0e2c0394107804e088c08288a500e6041c239800307160d74212845308a2065c118829b05aa14ba083c02704460414452807308e6001c0018213128e0ed422981970f5e0a6c07482d510f504160398077004e088c0038003020a20cc22a844d08b2115c4508bc70f5e0a6c04588b105ea0bdc16a887b020e12c445584dd022a0374115873f042612d44c480fb05d2124481a8406822b009c111844d114e000c5e38115198e341420f8cf8822b009c1118457116201cc0378007000611643d782ab0bfa1bac2fd86650bf216ec2fb865d08aa0414419829b05ee228408384b11156137423b82d510f616a417982cb02ae11344538077045a089c2c6854f115e161424f84ed113e14d41c98347087622b41c183670b9e120c193889a820f009c11181051066115422c829b05aa21ec17a84571162001c00187af059611344538bc700e601bc03b84270d9e1bac11585fd055504160d3807308b211fa06dc473000e2502039c07308aa041c06d807308ba0e240e082df036a051c1208115020a2f1216fc073020e0e240e0807908ba036c0138223033620cc1f484f305be06bc68942b3804e0acc2f0411580ee009c13b8114856700740da419b800e000c0cd810884a3317c0a28750828f070406d81b5075e13cc120410780e611540838213004e01cc0a3845b01b601dc111847308ba100c1b0852f036a467453f4147820e084c0398455004e088c03980db028e09442278473000e251c18583f30eaa242406f845d0f85094600380030212115422e819b914a037c3d7414780e6113c0138223036a20cc4538337035e) (ReplayFast.packedGroup 6 0x1c001802b0686060c0bc82ff02a644d40e084a305ca034402491130c5e03cc197815785a610fa079c0f3175103460d29148817b014c011800304e901ce3558024809f0dec87d402580a604540a284ff01da01ec011800701b2013c0a18073017a293c012805f00ba0414145834303de00e417f80a902a6051c1fe82510e4602140148559028102160298109042a2b62012c47700a6009c01a85c302f2123c58a81871fc6131c17b81c7050e08e42d383fd010a009205ec98100e703b4003814509fe036408a804f02860c5c029807b004614f4975818b009a134c08281790382055c25281a3017a054c2d18565035601cc068417980a6008c001816782a2022a0abc05309a6062c01181c103e20bfc0a985a30356128c03980d10fa9013e0768007028a13fc06c831700a601ec01180b9009e14f4975818b009a085c512825f0fda1cac3b387f10fb21f943fe811f072a103422282990b5e029402486c0809f03b40a284ff0172001c06c8053022a01ec01180030a9228940278039006a060c05382ff21da054c89a8107824604941378411089a08f41288698809f008c02980ed028a13fc05c8a2500f6152400380d9062e009c08a8003009e061c0f583431fc60bdc7e384ab050e0dcc2168126809f000c24790430942127c033804f020d04560118007000604520a2c023004e001c0018585022b0ad41548f76820f047c5484103859a0a1a068c27f02f2034455683310fc902f618b8007000620d4264827d017901de0ff807710c903a64a8812881a305e45a28ef304963c22041c2f705f60a1a040c02700f30a8c143407783fe28e4278890080e3009c7708f3104f23ab2029c08108aa11cc0e580710206014c22a80270006116c1cf844f08ba01e40cd807b140a29dc262807707e20fbc0a2842101fa00b404481811d1d01de029845b08aa01c41cf807b140a066c22e8027089e29dc262807900ee040c0418893113220bc2598d4f07d634f2041c19b08ba009c2278a7700f2145c4278167046101c603b810300a61154013807100f6281403c844f08ba116c0cd8a77098a294401380030046001c09282a7050e0bdc53b8145084246e408c811520a205244df81b680e3115422e81570336009c001845d0046001c2278125054e0a1c17b80e514ee01c4081847301f6046482880cf0a1626fc041842106d220b2041c07702061154528816701d203446e2815f0f4d01c608180530046009c00380030106113c22e80790336065c447812514ee1eac072802d025620bc0448703020e01c41d38c2e8107020c0cb41a98046009c2398007024204444c980d704d9065e22a845d02af0944528407780a6115403b87dd02ae116c1cf8a5108ba066c12880e5006203f203bc45d00ed05261c3823080ef040c02984550046009c0038003089e116c0cd8125054e0a1c17b807714a20e7c28b8157100501de12880770649040e22a810308b62452081c05308aa222c01384730b0e14bc22781030fea05241cf807b140a11740cd890d14ee210c2628167096633fc1178e2c8293014c22a81030fea113c23985870a5e222c0138003032e05240cd845d01ca29dc3df898910861c54044816700e22fc20cbc9090046009c0038003024e264c4d18869054a0aa4410891102be153c70c4103889e11cc02984550b0e14bc0818157073e05240188fa882af01ec95c4149921211cc2c3852f1116009c0a488a50aaa3b8c736822b1acd052623985870a5e222c162802301fe009c088825114ee1efc68b8d030292210c0d88a668207008c003800300b31174092405380b2066c0ab89c108b611cc22a80810a5e014c13381cd0046009c003800301f6113c22e8079024a29dc1538119019e022414382f70312465c0cb81a902061c0c44787ab105e222403883a70bcd06a611888990f9e213c05b80e90579065e45f87151116245447b8869121220843df83a10466091421c81d308d5055e029805904ce008c07d844f08ba4142083c889018e1dca02cc08100b2116c23984550a5e014c011800700061aac8dc89dd0d1600dc05a848f09da2a340c69277089e11740cd9051024a029c4df80cf07160dcc083814d046202dc43e8899111222043cb87aa829b22fc48a88f70f7e1e5c46b410794a2034453f8f8716ee067c6e2405980a60164041c08301f9016624880530046009c0038003006e113c22e819b024a039415380fb050e033c09a82f7062e029c4df838b071e0dcc26e84aa80a7116c0cd80f500b2020c08381eb030e11540118473000e000c297844f08ba049412882a700a644841c589c1028629441cf83430a8e06348a44053833603d422a845d04a2009c2278a770006008c003812508e614bc083805924b6017c02984c5068604f61cf8a50820f020c02c8027006a061c17b82fb050e066a042c035000e000c042810902ae04f401a81090a3e07cc14781070896063c7c38e751cfa1cd46834107919a22fc46284b30d91021628f882f10fa1cec43d88990e06224c1d0824f05760a3c2598f9e810703940cd4025806a214442c87370e020094084405980b2020607a819a80b311540cb80810106094402c808500de00e401180ff004e06b40a6814100f200a411882c9057e02dc124840514ae350468b8d291ace33bc114827902ea1f943ea879d065a06a42e781072082)) (q (ReplayFast.packedGroup 6 0x37640688dd31f1247646eb40d180f60c5c18c91890a96120c2544099806213b405a804d149e0094110809901760f1c1e183c5079200c4527807b0a8e009443a85ab0e6e00c423980d1089a114429740d18a1e014c430807b0046009c003800301a2116430781290f4e21dc53b80dd0cc10346029886100060d74287815b08e621a429780e3231e167c6a283771a9d02ee428889709ea2222026c07b000e01341ef82e90a8d026627680b5044200c403d8053004611cc0038003214a03d411e82370a460bcc16b82d5024604a404884cb0286013405d83b101321894078910f04820ee4420409980a6132c27680b50442082c3d3886900a21cdc06f8400809b008c21483de80630134018823d08e6116422f852880630134229803080db21a4278807080630134018802308e6054c22f8caf010203ca018c04d0062009423980070a12117c22c8caf076a0e7c07983df03510136018802500a6008c0138473000e000c0268125025229dc07282a701220804143850905a60b3429584cb00e6014c265800301220264078809b01da08b40f3806d09e604ca05dc0bb0e7d00c6011803101a2044c026c44d08a20132083c02715422a3c5518a9d15622a7c555819f02ee126c13c85b281a303440118007000604a422f8106822f0dcc2564107800e008c0688003025211cc08384590a51041e06880f3847a001c0118003025211641cf813d14a103460118031026a04dc029802708e6000c088811d050e29dc17b82d3059a024426581a501a100c60118027130e00ac040899305a6054c226804c8057008c00380031eed0096015802508be114401840ab873e29fc08b4025820e00940798459073e11cc2958a51020e00940798459073e11cc295802b015604f6239800708a60ed400d8117804e3e1c1188e311cda09e445241159a8239341158ec2820f03cc012847308b21672079c0270006001c011802b0156048c15a858500620094239844d085214a4026823d073e046428585ef019e463407d83dd226e00b40bc8fd30be601ca055c027144100c60118027000e000c0928129056a0a1a015c02500a6008c239800700060bcc17a82f7005600c405b80ab034a0134226812909a20b3404884cb01a332bc05384a3047e03448f780ed813205cc11783e881a3014c2b7880b16b2067c5ff404d88e614a411e804c816f008c003800308a20b4c09440ab85ee0bd4179802308e6001c00180ab059a04a4226859c8157014c0118473000e000c657804d089a04a482884d1043a02442658073013203c404d811b045a08bc66f8cff040e014204dc05300060244428856f04aa03ca04cc84f1096144c417407380a6156c0288a7f1c6237141038c84809b11cc6578251027900c60a980228057008c0a982f5004a03ec01880bd004e0bcc2c282f705ea014c0118473000e000c06783d7144a048c092826f09a20b340154031817a009c179858505ee0bd4029802308e6001c001850b149e28b406682e7144a048c092826f0c8200ae1698411089a14b41cf84cb0cea156c52882e522f615bc1128a7f1e8618845f84025800e03b40a284ff009a009435580d8804b01340128027022a051427f8023000e000c015845302a60a1c19e812706320dc40a1402b81da051427f8115004e0094015831500f6014c0118007000600c414382ff087e048c26181430536068c08281f080630134012807b0062152418a805305ee44d40ab807302f20704251832f21722fb2039c04d004a0c540298023015202ac0828a24809b009403d80310a9203b40a284ff022a00ac05e831500a6008c00380030136013406c8033013201cc17b913501a2041405c810680e7008c013800700060a1c17f8073024502660118027000e000c2298153050e0bfc09380738142050a026c07b0a92008423b802b017a293c0298023004e00b40bc804d08b2117c83f815309860a1c17f81c109b6071c172832f099e156c35886b30d5a16542e886130a3205741d1809909aa09340bf822d0f6201d4417404d82f211dc05e807b00a6009c05b837301a22b2417b84c705ca128c14382390b4e136c197857d0a321c02018c0ed028a13fc08a8027004a00ac05e8a4f062a01ec02980230a7a134c1a082b106760d7c2528371006200b40bc81c103e20bfc0a985a309460cbc61c8c2d0582309a018c0530046009c003800301b200cc0a18a25014e0bdc1438f76805701ec0118027000e000c5248489031200c419d82f7056203641b8828702863dda012c115028a13fc076807b00460c5c01280bd005614f4026811703120794255807306e5045e05e8317016e0dcc255879f0a4102de0118073a22646e2015c025028a13fc527831700a6009c08a84ed01da01ec01189dd00e600ac01b848f25e607bc250849f05fe054c0ab8117239e28940a38143016a0ff40a6823103020a4c05b8215113204fc2c48df6830308c471f813f016e29fa09fc1b70fb9045e05e8a4f0046009c024911320e20704172813f0ab6045c5f68bff21de30e208bc05303ce045c10386af192206bc6404117804e37f40368df11c2a380c08b8dca827f0c5c0298051027e13cc427883504fa20e442086af107a16a4531839308d904fe18b8181027e09f45eb4181840e1abc5d281b11745055e01180070006055a015c9dd08ee02f403d80530046) (ReplayFast.packedGroup 6 0x128c5578aa715622a8454e8a9f155214f420c8aab020e05dc18f811d0ff10206018807b01c6013404c802500a6009c24784d30146013401c809900a60bdc16680a903560de2026c09900a200c403d8053004e02041a084830176029429e80e309a6070402682a7050e0bdc16980a9065e128c61b404d806201ec04c921500a2008c4c39283009a02e205dc0530046009c0018151011611ec1678a770536114480d40a58062026403d86fb01020cf42a380db07fa0d042418025004e027c051c0a5050d027e04c805305a60b4416784cb065e03b423040818062026403d802500a6008c2398007000600cc05185490a96038c19d809f01020bdc16982cd059e029c265852f09ba113408281248103009c2398003050e020417d82a7054a1434053831100d5027e018807b01461524071854b017a02640128053004611cc23d809d013e04c44df8be70a19028e018809900a6008c01384830672028c0a8847b013e0b3c53b91eb037d028e0188483017a0264028807b00a6008c01380bb050e0bdc16982d1059a0b3c05384c3065e0b940769051043a026c138855b0a7a0344026853b014503b605e82e500a6008c2398411089a10a41dd852f04a2095420a855a81770094052c2a509510266018807b004a014c0118007000602641ae81290176054c0a8845f01c608dc2a480ed0072120c05240ed8062026405d807b000e008c001812901c615240a88153024e12240c1803505fe04e405340bb80060264029803100f602ec5248343030e3f8c0ef81eb011a014c263800306ba0b9400380230252009c23991b308be0cbc22c80e30ab60ed41388899111e21ec4458215020615541f78f068177001c0118003013204a4029835d006201ec012802702a6054422f845901c608dc0528a052086047c0848899111e21ec10a8555167d029602984c303821894197855b04e2221439d8897113221ec3ee8893105e056c12981cf052902662298031089a01ec029802308e6001c0018123013208dc05284510a5e132c261834303c6281401c82ff017604e433e40a580a6000c04c829b012200c4226802300f608dc12880070246009423980bd08a210a429785470a922944076850d055a087490f80f1062e421424180a5065e128c5dd40f1804a03c2081c053110a20bc43d880b031e103a076c023006201ec11b84730a5e014c14d800301221894128800702460094281859501da111c09b83d901e30dcc4e440ed813608b408d820719bd02660118031089a000c003812300a601ec012847305e60264045847b146e0b5416e852f017a10a42a3854901da03c41ec8c75028503c60128023000e0f74223811681db02f4018807b004a014c0118473000e143410e921f0cfa421408b409988a20bdc226805301320b540e084c3017700c41a1807b08e614bc1288a05231600e408f808481330bdc00180070046048c0128053013231e4251409980a6008c04c842d0c490266011842d05c2014c26582f7056e008c07f8027000e000c04c8bff187209e43d788b1029617f4375810f0b21026602984cb00620094013832f0686137424180392316047c5588aa5154e0dec1b14051806201ec029802308e6001c00184ed013201342a58547017a03441ed80ed052e038c05d812908221134228852f236608dc16a80910996189405384a30c620eec0c3832f00a2120c104811f153902ee2768027017600c403d80990a8e038c026802301da261c09b829700a602f41db800304de04741438a7705ee0b4c166809108c2132c31280a707ca128c1d5823f220219c205dc03100f60264276854701c6013401180ed130e04dc14b80d100a602f40138007000602ec081812914ee0a1c04882f705a603c2081c031013213b403d854701a2013407680bb01c6008c14b8053017a11cc001844d08a214bc8d9823705aa0244078c625014e08242518bda81c7008c23980e281db034c90a802a81a3008c0038c72817700c404c84ed00f6151c011804d130e04dc05d847301a2038e0a980df846e07a2068c8550e6e009443a8023004e001c00181290f4e1134228886910ee037c2a88d548177014c0118027000e000c088811d050e29dc17482d30122079c26580511859026604c84ed006201ec012802301fe009c0038b0b149e088407188750e6e219420580ed197231f46478c9d0aea09e442a80d101de1dc407a80bb049208ac16140ef8442008c0138111054e040c05140d1844221d44328443004603fc18380d1079604bc3b840ed89da0884076886500a6000c1df80f101de322464b913909360c6464d835f232103be2768221149e03b443283bf01e2014c00180ef138a0c6489c835f05823232078c22100f6009c6568c87062e3ee42a587d9210a05d456540efa3aa03b60138c6318ee31bc63240e38062293c03d84ed000e2c2c04c802500a6009c4ed80e301da318c6338c6118ee319418b82790a8e152c05e84830b8231ac269841901de31c2076c4ed004e293c4ed8209134a322464b849b06320d7c05e91911935038e276802713b6014c0018307077e084448180e30412269424d900b06be0d640768c9b083223ea076c41109da3df44ed40e3804e31dc24d8eb7004e31dc029800306ba23ec20c8c6a813313b4018802500a6009c00180b50442013405c8a4f01322194105820f1bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x480a05fc4d7159202fa087c62b002e432461041078d4e3aba082c303020a011407d810702130d2400541078d4e2e1c0ac8e7e820b22d479d819f0a81040e00b8c1481f7031c36240f9802e307207ac01b1a1503ce00b91c681330edc04c40f187b200ea077c3d7007503b619090f281b709bc06d40e789321a6c2db86930d3e06cc310929106fe1102072c4e50b8d038e10483bf1f01036e01d83b71e7e402c7a1835f0c6e0652068c23b094d000e001903a819f000c18740cd80063fa203fc00300fd016e001805a8193000c7b740c7800629b205fc0030ab902f60018f468177000c7f840b980063faa05bc00320a902ae00184fc814f000c33f40a58006414a005c0030015028e0018474813f0c34838409b83fa16d204ccf55063100c60268030812f0b0483791d880ef01dc8424085a212424c9794081845a449a03ec3010bb901ee9799091221101de1db91d880e712641f5869680e30dec036c1b109323d147a085550ad5014e1b2900a80a30c142ee404d803e006c66740319aee0074663402d831e05ba015c59f232d00a600183011f39009e17c91c0804b0fd46bc402380063e72003d22f0069000e0148003000e117c33b8070800f001c018847300a200a400191b90a5a00b402984cb073e03ec1318072800f00a4001802d1fa603ea001c04d005a00a402980f700060704594800708be0b6c8d584c2800f00b40018b29038200a40288031004a014c011847300e214bc23084c30852025c01580cd019e143434580aa800702f40288053006200b40118473000e000c0368027024a1144214852f099601dc11888e91086259c3df407780a211cc0188029000601b40118007004e0494228852f00a6132c21480770d1613b405e802d0c4a02d407f807d1fe6014c3b98763045a08ac2bb4027809a00a4036802b017a03dc05a805100a600c4016802301fe009c23980070242117c0719147076a268c312828d00ee1a2c276807b0462020403e80850a9e10f4150857b0ee61b4c37081ec810b00c40038473076a0a2203ec051005a009444b807d10990206028802d1132213c03ec22d04560af203dc031004a008c07f89110f122454484854f054101de0288053006200b41cf855b14a215bc53f8149044a02fc5f8406d809a00a407b8025004611cc0668137019e1434036811108be038c229868b01e501b603680718046009c0038003016e11447f6406d804a11cc2868031000e0ec4028802900a6008c29784610d1604740554051809a00c40148025004611cc003800304ba014411e80f5046e14a417982d72372048c22380cd019e02f4286861f210a03c2028c07d00510136018802908e601343558080809b00a402685ef01fa0394015404d805203f4239802500521aac283823d00620394131826700da01dc1cf8b4d1c2e01c44b28e6a806300a4011800700061164226812901ca03f4018807b062e0144003802300521164001844d02520394092804d1fb202f4239803703121c1c65791b7207a41444df914880f700a42268459000e008c0018129024a03940634051805200b42268459000e008c001812901ca0134053905101f500c60188029000e008c22c8003089a04a4072812508e6031c14840318646001c011802908b2000c226812901ca04941538a8100a6115c0138a77099601347ec83e5005a009423983fb195e031c07e89890a1a128c8dd833909060cbc1d4402d80a6008c0138007000600b422c844d08f629dc094402d8052014c011803102a205e4016867d0046001c07e80f901ca111a018c029004a008c2398007000600c4028807b005605440948451010a1a2c11a91b8810b014c011847b08e63f542974051805211cc02880818a5a14a403ec25d254d0146018806d047a0e7c028406d8046001c001843e80a300940288031005211cc03e88a5121e01b42a2850711ee13bc038406d921e11cc284806c80fb008c0188029000e000c015815102f2294451b8119025212d42148325029206dc703405180a623c448888c9112e0214494403180a600942398031010201f402880f511e224444648897125214b4042c31b0a2a0452040c0530046000c0a8809080fb013402982cf0bc60a6a028c02302a2009c0298473006203d4296805109960b3c14382a7009a0394098839f0052008c07f8a7701f610a405a8293121e1e2443484f11fe501460298023004e117c2288a7708f500c602980230176054423d82cf053612f407a802900a611cc297901113b900a6012803100f602640148343009a061c0c4848900a244844df84a880a300c403d8029013201340c38189091200d4029834300a2008c003800301ce131c03e844d014e0d7422c845705ca0494828832f054e017c7ec821d1f8a026c138855b01a214f4064853b01dd01f603e803100520d0c04c82cd013d01f604c803100f600a41a18025228a12a2026c027010500a6026803900a60264018807b01021bec2a4848f0052025c821811f02122214381882f00ea0f9c5528aad00fa0852014c099006201ec04086fb009a00e40298023004e054423d8a77089a10a4128808514a200a42bf814081030264018807b00a6008c013847301c6020423d80bb059e29dc14d84bd089a06d2040c03100f6038c06880bd009a00e404c826f00a2014c01180270006020404b9043023e) (ReplayFast.packedGroup 6 0x4ee10d813a80af0d9402b41e39eda09dc84441cb83963bfa0ecc36f0d9905ae182816a83af1a6c7b285b7209e2e52098c13104763de20e9c3710dad05e613c904e82df05bc0bc4027850e0a8c01341cfa15a3d220e6c09d2459072e0098b40808f011c8b941c9883240cc8378f7a836f0dac27485da836b138c4ac41b38606029a0d7c00122e506b61b5908e835703ec83b41a9833e428a0d2c3491c49066e7bd841d0cdd065e896816d21e9065600b91dc832306c4313418f9e4205845cb418d85fa06fa0c5c01b00222b9a0c3c01b1a9902be057800283031614254417982f23a7424b8f248243478c00b812082ff081c30c417989363a720bac017182d05ce13c8f4e82df127424a84991d5501b61bf806c82d7138c0514085831a02120a6c2cf050d052e1b5911e82870bec177414185ea0b9a088c111198904ce056921e82630dac2564127815a111a091c3c30b71048600a8cde81b7067c7b5409b8036007c6738081803e05d400f814b003e03d4040809b003605dc0a38105093a007c182814d033e02e42d982770061020600d808108c5026e00d80810136007c94e409b8136006c0409295024e49c204dc01b02ee051c040804101b6048424e809b045a480410492e91a91048661d82771ee2026a06dc01b02ee051c10392450c0a3d6406d81210162481c0184121810201046a240db828e05dc9228609252502fe08b8ed08103006c00f808102ee05ac09080bf01b6048c24e9249263d048e004926f079e048a06dc9cd250a4ba41c28d148103007c0b58121017e020409880db189904c620d81310266081c748827723fa07e41db862908ca0c62099c1311a2248246ac803b07b232c2098c3491a61038e20d809981323dea05fc01f01c602fc0a381050006010c01889cd01e9038e0a380bf01c60c040828041000602f4021801b0062343413b8b8902c2067c30186051e863d640b740e3820a020405f80411df2006c18080bd1a2204fc5b440db8282127468840bf828e05cc090817902ee02fc06d849d0036007c008924916ca329c0718b2c81b70f3405fc01f024205cc0a380f5093a050c237869b0412196408a8131020a00f40a3849d0d3604540cc846f0cb219240a1820903fa004406d800b08e2038c05f8b3c81c7127434d81150332041404e80e3097604ca06dc49d01b60ffa098c199093a2e3c06dc0db026105e600f81758036020469d4173803e048409f80f482df07ec0b6819082bb12ec916414d817a2d9a0a2c043000504ce20d8030822f05dc30040e3893a3d4434d835f244a045204dc00909ee4b1a040c01f01c6026c01880ad028e048400480f5093a177400d8c470266020469f409b8b7a038c090814701363a3c00492090bba3c0a04dc09b00121774008801b1a1612740a6811681370d24004809b0bba05740a2409b813639fa0b5c01f1a3905a60c291f28293067c1b29000826713dc6a0411f8022047a071c121029204cc09f801f01c604142b0813502c7010c21781510249055e1db91148267007c0994143893a04f2099c12101ea127498b814115790486020811b803e0482027c495009d038e00f80e2822f2c7c9048b3c81c7038c2de86c4822b18242db869481c7051c01880e3022e046c08a849d2412007c0a690ce822b007c180801109ee2c6474a908504120edc08a411b80fa038a08bc0e3028e007c180804100fa3bec0a18e8d045a004458d811a81c7007c0ab8147006204cc04d811701c605769048eea81c7127413b841b01c63dc478b84d722e214e457c4117893a135c01d8581022e129a04dc2770836026c0ae8f4f1dd105760718f4f1e21026e24e82771e9e3dc4789813d0b02026a099c157028e00c40998145828a39fc20d8e9504120efc7c584d70d6e0d7c2b94145883639fc26b803b0b020512099c1331cfe106c74984951f263a52099c4ed08363a4c24a8f7b076e04ca0abc01f00823b940a38041006203ac69b414da10a045c7e2411d802204720a5c0410241052600f80f4828f007c98b4145876e16c20a1c4f71df904f634d813d21e10506103924902d643c209fc19f093a1a6c30085b702d20cd209ec60902d6058a09bd11321663efa099c03b1d2904c68bf909f20b504be0fa844d0219049e004859a824713dc68b4121803634da08fc01b15a5045620d91fd075a3dcc08a411d80362b6a08dcb8916562cda08ccee91f8a2cea08bc3b706a104567388e9521923a5a089c3db01b1010602080fb803e420a020c0fb008210d428e8113003e1b12026c01f1d750106020804c822702c48ba40fb963a007c07d908282230d24672410f815a01fa07dc0fb0aae0dac00f8561020a03ec08780ad0191043e85e80fb0aae0d7c07a819f020e17049139000820f0c0c2ee40fb81f60132082c01f01e5040e6f180eb19cd03ee00f8041210503e621583548083007c02040d1985605845ab40bf8b0211e2020c0f3017e0c0c07c804106de1124051856301a212b207cc3030bba03cc05f80fb263a03d4081817701f2082413b91e481f32dfc0cf8f3b01f2041a081cb8b24ae3af205fcb1d060613dc08280be81f3011432583bf0c123e240b2838d04123afa05fc3030bba028c05f80f9171a3c447498f131d7e08b458d40f9808a135c1c68566817f0c0c2ee80fb01f202fc1af836b0206301c60f83bf021e)) (q (ReplayFast.packedGroup 6 0x20483e406d80da29fc022810502060c14036809b047a0ff41808303003603ac0398d1d1a86339c6968d37045a4c8404c888d041a055c878407386060fac446822d1a3e01cc69540eb860a118a003c301000e48b4244833a80db01b4273810480db01b40bb8b29029a053c01880eb028e09dc0d6414f8382053c0de91af0142077c0ae414f801211c400282d50b420b6c297844d025101b60048005013a040c04d806d036206d40a7808b089e3fba0dac09d037e068c25d810883630b3c233828680db0c140048005060606e40dd806d05fe04e44cd803c82070c141808031028e03ac13b81ad0102007c0818dec835b0c0c1828437044625cc45440eb860600c41828301013603ac967822306060c1421b841b1152066c2f041a990de1fec0af8826833b097412d923c832f00140cb419b808a49b20cbc2d505ae02220cac1911f4e38747ff8db8832337047ff8e36831f005400d8118830f01148854181808a1a420bec0451f1905de040812081d734347398e8101d63a6a0b9c2771c4505be1db803b1c710036009800c82cf0074057412f89d20f8c1d940dd81ba1f02091c3fd1c7208c447c4045808a026c022801b003e4c02022cf87093a011407440f98b2604ba062c01d1c85028e0518e4e808b059c06283490606002c07c804502c903e61a480c9015d031680f80c51f0e03e400e812281f30dac24d80f91c9d059e7c3849b02ce393c2de8e4482cf3e1c062849b02ca1ca400e8cfb086234120b2c0192395052e1b58fc5029501ee19c807a818b3e1c24b80c4811b010c046416182ee0d1404092451ece080c3484159815a002a09fce331c36188c6ba400d801a2f92096c19f02ca04b430383b70b92073a098c197028d048e0d780a501922ec208dc0a50233472c5f24117a1561c4c052c0190149042617e81df039903ee0848e5681d349a472140c18d36176410383c12492030432340d188de192428d40cb9c9600ec72740c5a186392205fc01d1a0502e685a91e917c902be5f280a5802a33da051c01d1a09027e63d81231c95026634d86092016191c1af8323013d021600d813f16cd01b6036843680e30434169917e80db00fc04e838f02cd00f601e923a805700ac73f404d819e3502023c37d06fe3ba2015c01917ed00a609a803f1f4a3efa011c09b004500962cc838f2021008e0118025017245f41af80290062080c015811b083e07da015cf51023500a602280ae804b07d401183d514a604840da908500521a447b68f671eb2007c2b0802502c203d2014c02322fa0dac0ca40259e163af488e8d3a8047008c012836b0d4e011c18c83b7003e0812012c2030402008e07d802306d61a9c36b911f099a009409880d109360464964402580460dac36b8047163a03ec0d68fc50316009400f82791e9e0792012c01f16fe056475f402381f6008c78e80250052032c0158197017e2e0a015cf27022e2e72014c029032e302a014cf07003230c2012c0231e3a03ec012802b00da0f6436b8029210a0d7c0be804d254a09e478081b103221844116837b1e0901b6038806d02e62e6c58081a880e33b4c7638ed700e23aea036cf2b02b22e72015cb2b219500960118f1d0602028c26b802b03f20e3c0ff84c3034e161c2cf845f08a213ac04281d3067206740be80250062187420f83e121023c6a012c04301d1008e012806d01f60c0406580990dae008c1af8181030e126c0b782790d223dc47b3818e813301b401280cb01f60264101816f014a2e6408b8f228133031424e83010132106c09f80cd16d9032e180913714a60dc41a080bd019607c2052c27903ad009603680fb004a0294337849b032e05be76481171701029605280c5093a006461a811716b9029605280c58832127404c40a5893a2e4c08b8f0e804b294c0f683b7014a00940ca819a814b007c52983b723b2308a036c1b702de01b41ec9085023a007c0e48ac680db06dc0b780fb00da007c77d8eb923ae3bfa036c01f01f601b40db816f014a072406240a594a62cac1b8811d007a062c05283b7015a032c8a7803100d619ac0cc8524836f01b407d83010146135c0fc838f0986069c2cf84eb010a1b5c0e9833906be06040e5801f225a3ae20c0c2c1003e031609f8b9280db03ec015816f018a074c03640c5818a01b634d85b7003e01b40c0815902f23afa0c0c06d02b23c52062c01f018900ae18080a309ae00ac1ec81d3210a060422d919716522c548da84fb230212a20c0c4d7226a44c48d78b15036d00ae26b8301014607ac275802b165246040c041318262209426e411986ae0c8c08c817709021a747bf81e68233006c6ae40d186d60c641aa8411076e1a9c58e8f7b01a2005c195406d97262e245aa806d1719031652983b703d60dc418381ed018a0eb47bf917700220462105c2090351034634890451ece0342102ce991a163a3c5fc8e710da2361a101c01f2609080600f8e991d1e072474641f5802e07d20ffc1bb0b4a13120fdc01723ed07e61c7913083ef007c8e641f5803e47b20f8c03d251106de98391b4835b0dac8cd414b82960dac2128354829706dc0d681310b0a052c17d84dc83cf0dac18c83b703cd07b618080a683d70dc48cd41a9893606a20bcc49b02f106a613c81a883d3126c79e817883cf0eb4208835483cb3c446d692571719016621a80590a39) (ReplayFast.packedGroup 6 0x131c00340599f7e0a0c140800b0976016417f821f03de3dd202cc0bb029d00ce09a80ad02c500ae09a80ad02c605da005c0ad00b20bcc0058fbf050600a2005c0590332114c2278127059e002c030808f024203840568135017606640d9841108a6049c137800b06be0164167844f00c2023c019837122260edc015806902e900ae7a98069005500ce01980e8801701642298127059e113c056803f026a02440054059826a00fc0568f77054a0a1c02c81ed026a00fc05680eb017606647bb826f054a0a1c0bb805f06be03a40198411024a117c0d0810d07b6415a02fc0eb026a00fc056800b801644ba019c05f1ea6185c70d917b1c41001e08c8033000d03ae09a80ad02a200140938163004d038e011917301d103860fe817c81bf008402440dd877e01a206cc0ad001700fc00540b599ee081c02480b504de09e472780cb22fe0edc20883ad0cce19c42e980e0816b081c92980b516e6003c0c78199160e0014366834906e238d206ac0430a02056461f40c1833e0352022c0450181034602280d081af01140f140d5808a3d5a069c04518a9031602280e28173011482740b5808a428a029c04500a50286022909a813b011408a4099808a04f204ac045237d022e0228ca2811301147a24087808a476a039c045202901c6022912680df0114299406d808a3fda035c045246d01a6022900a80cf01147b64065808a3cfa031c0450695017e022834c80bb01140c9404b808a3d6a024d24b1c95011e0a586a7017100f6107812c807308244aa4037808a441a01ac0451ec500be022869a8043011426f4005800a02f2005c0050015001e08c83030722011c41f4005800a01b4052400580da046400380211e9606ec002809d011600bc238809901bd00be03683050a020ff411e8231111a0074713822f1c990086003806d071e046a003c06d060a0c042388005060600840178391013a00d40398037028606fc22d81970386115429783dd000e048a01bc303005e0e440108035010e0c041828073013a01b40d58009000a00dc0328139043a113c1ee8129036241a40b781df01d500de181802f072200d40438073001200140d182cf089e04a201ac303072202740029140805f01b40108303005e00d408c402f800a02747a5808b05b604240df402180da0c142388005060600bc07b8039013a0374010837501160b6c0df823705f6077425d845f08b20a1422985710a5e1a8c081402180da14041818021007a0312010c06d005e00e406e809d00de03dc00280490042022c38882db037e08dc0e381df006e221c04a87ef08ee091c96f85cc807b113c022802f00da0c14280803901ba11740d380f708e20174018804b069e1f1432b865b0bd216dc01e812b021609bc02f845b0ae1017e0b9813e807b00f43c7810103460b3c454405d80120014825404b883600747224039860604641c880358382011c41f803380320714724402f80da0c0c010804b0066028404e8119005e00e40b8818908ee00d4023c0471c860dfc724404787020df47294035824200d41818391023202d445c874b008e0d7c1cd830911ce0174431824f0032179202ec0b5000a0124069806b1f6213b42828068808f0024469805f05da035201ac1c106060e4408c83011c6e09fc023883e805f0c0c019809d072201b418281190242028402580b500120c040248021064600bc19d847700ba00d41af805f01aa035c0fe83b707b613b409d85030a0a0bfc24682b7099a018c033900d03a201a476580710ebe24ac3cc815b04a616b414e863c80e30704182829f0b7e1dbc3ca872505721aec80b929680d31e0c2df88f280cf036408c406386060e4408c81210602206c0c88fff008d01760cc805d01aa035c0fe83b7029900d6019809d00da445c1828301022d00ce18080350676012c01a8033090e018c05a806d060a0c04002830300920084244808900ce01a409a81a3094e0f6c2c0843700e1022601980350912060c025848700c60edc0b8832300da0c140048301000a0c0c024835f07b604ec17f8113052e04d425d815303fa05044088199011209bc0c88195024204648048046822702d41828471000a0c0c0108071086e114c2c083130a0202240b34071860a0c0c03886a3122e24643ab871903b60e8c12b864e80c700cc01a80b500da0c14004830108e20c0c02480210266035c585833b0912141c09b80630b0210dc351891712321d5c47e88270e3207541d18112826f0c14181804923be10dc35188dd122e24643ab88fd0e320e740ed811384ae10244f140d99c6e09fc71e80470971012e03980dd01b2012a06ec00509b1036618280090602099409b81128097002406c8039006a05a413082f101aa3bb402540d981b206148b140d980da0c14090800906020c0c019815701ba035406c8eed00be0f6c82d84370d4606a206ec2f500da0c142388259195e0ff411887530a02055406e888c82af0a5c099814f84320f6a0a6ca4721a504de180826904d6150c5874123860a0c04238850b0245040e118890a81d7219c3f9815f103d01ce17a818c806f0c04050833b006d01b60368073020a02662388099033a32ba04cc26904d648f2039c01b14fe0c1411e8463008a0c141fe80731a3a339c1168081111a3d6c8788d431eda09bc13d81fd040e19b40188137041901ce1f58073111a))) (q (q (ReplayFast.packedGroup 6 0x36fc70f80651e862c745b9803b033e01ac6bb401f81e64c3400f803501d1007e00f80351d19007e0028035171237ac04081e91dfd005e0138120801f005c5fc8005023d000600780012619006e04e802e802b04c459f400f8002497a005c0210061000600f801b1b7e008c00d801f0002003c00a811916e600a46bb827702d6002a014c19f060a0334014400f8036007c000800f160e00140c7400f801e000200dc01b0001008e00f927b0001007e00e8001807e000400f800d81d200d4006400180024c2c01f4001807e007c022803d060e00fc1828cdf187e008c006803700622d8c13b80010c2a02e2022c04519be081c01e8307007e48cc011800d000a00c492a8b62807b011466f8cf502d60124904800d007a331a022c01f007f342c67b8ce7010204c46a14023a466007400f800d000a33cc06a8cf516c6081c011860712a9003600691d0804f001483d4009800a0022003c007152900960128e4480030004013403d80020512001c001000500ee000807e806f000405e403580020322002c001000900ae00080b6800f001c55c402386ca192432c9153063a018a006c017014900260bb81fa800300ac00680231c9e00d4000800d004600846bb400180120e9400080ff018a038c0594035801a008c00483491c6900ae006802300120d2471a81af012e03a2004c009003600ac004801d1c4e02c46bb8e1f04ee002406780a11c9900ae01190bf0011008e00e8008801b006c004c00d001234b400693230692339c94e8207013233da006c0092482007c1a4932319e2337c01f80d724c90026004853f020a00260048ce71a3a002467b802b004602cc00680351a6e34e46238d4302c234ec03b90c0805705ac0268d1d19ce34fc11680368013007c01d8a5306e20024919802b03e21b34058805a807715a400f8cdf00560e940b5803f24ca012401e8cf08057011401a8cf919f600ac03e803a8057012402c802a808b00d467c8009019e13dc67d803b812e341201ac1af007600d466680ad188a346c67a8ce5040e010469a8c6f1a1100ee01a803b008a02c40638cdc808b0d246aa8041007d00ee01a803b022100fe66380b119f500ee1a48c3b24e6081c6379294806b00ec01f83491a3a33dc020929d19ce00d46a1403f9a5a00ee00c801f246633d467981190692499466f820719e209dc7b49255033207645b14035806a05fa015c0c50061009e0cf8f670aa6015a012c0251c6a0d2467b800f0056063a012c3711b7e00ec0138e45163a0094074403b807e00342e58d770076391201fce4914a60edc727803f1c8a2c742ea80e8807f393c7248dbf14a60edc1b8804702d645f4074804918f6387c01f90b11c8d00fe107928f2422039c2eb860917ca030c0bd802a804f05ac0248dbf06e245f463d820f14a60edc0678e4d0116391c2de81ea804b009c01d8d77000e009404f84191c9d009e6df837114a60c040e9807d0156393c2568e27004e06640698e1e80772c7406280e88043026c01d804900ba01540068021203100ee04d803b020e00fa01dc05d01360034712803b0606155c1af80dd0bba38ba01dc00d0136389402a805d01be026c074803b076e026c02a805d00a2011471680f9030e38c2022c09b008a2dc40068e25009e0152022c00d00ba0e9404d804500aa00640298be080bb026c02a805d007e149c854405d813616f47144051801a0144293809b004a00fc7128e2b21ce0edc043405180a2015604d8025804a389a028c01f00a2408a029c00521c1014600f800d007e007467a855706be14741a9830300da03ea022c1a51c5100fe012803f008a014c01d83b700e6014c02890a90049014e01280df017642a2022c025001a406201fc02524a203a40068025008a014c01f804880a70094006901900760edc0294045a4ce009201fc20901a205f40cf8e1c804b00946df403386ea015402e809300ea069c01f4025801a38d40128e450162149c873843301d20edc70f803302922dcc0038051025d00ce104802701de0122012c00d1c6a1534012803301d1009670f800d1c6a153401280cb016a0edc63d800700a62dca012c00d1c6a0d2410483bf02922dcc0038c7b004a01145834025800a02ba006c5cb01ca017c0308069001a00947268e451c92387c0388209215e42dc5838b73165601ba038c06900c2009402f85cb1c8a387c02480b501e231ea012c06100be389a006c06100be389c02f806101ca172c03e80491c9a3914037807b160e0094006406f9c8e01bc67b406980c2017c6df4061828e0204011805f18d20394040805f1bea017c03e80811be608b4038405f803e039402f804900760edc0308187017d01862e590a880bf41d407285cb00be38a472e80671eb2409c67d405f82ca039400e805981aa0f0c0c38d02807f023408c4033821e31ec727855706be0f04034402b800a2c1a014c17d004f31ec1038e268017012483b80db16e5001e056803f026a002c25d8007005200ac06c8127024a113c04180a9214200a406c8135015a00ac0038027024d00a6003800b097604d401f80ad0052113c229812700f20bdc0a080d9012202a2014c007015a3efc1518028800f10bc01f8135015a049401580b7000d00ae00584bb052e03640a880a905fa03f2003c02b007e04d40568125001612ec019805920ae07840f780a708ba) (ReplayFast.packedGroup 3 0x19647bf80ed23e1000e0688e250006066c6ba804302c900260048015001e36fc70f819f002238d400b801f06ca389c13b904700ca35dc2e28f430065007e0078022802f002400a800f1c3e03046df40118002003c00b8e1f09da36fc722801118f602d498640118002005c00780110146391436b809706d603a200bc00f1b7e00440518009002a387c024820b26190046007807d0092003c6df8009002a387c0c08f6700724c32007d083002203d40428009803e005c007801f010204c4004818a801f003c00fc0010049004600f8011023900562b08b728023007c013801100820052013c11f003f007c011c0e9261a)) (q (ReplayFast.packedGroup 2 0xe98d80088003000400280210146000c01d80e88007019c336893721e60c8400440018002000a002c001000a000e0018e20800b0034018819b0011000e00680090006000485440038012000c00c8013003a066c08c803116c600ac0028007012a2c12001c0090006003c051819b0015003e20c81790c36) (ReplayFast.packedGroup 1 0xd580050002000c017860b000e0264004815f005a012a004c1ab00020014001809902da07cc0444007800206ac00d8002800b051c000c0010355))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29971 : (runProg 6 (evenMask 217) (s29971,get4 s29971 0) p29971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h82 h83 h85 h89 h99 h111 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29971 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1312,Z5558,Z1312,Z1312⟩,⟨(R u48 Z2247 48),(R Z7115 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3488,(R Z7546 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨Z1502,Z6557,Z1502,Z1502⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7223 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3756,(R Z7644 u85 85),Z3756,Z3756⟩⟩,⟨⟨Z621,Z4662,Z621,Z621⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6805 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2985,(R (R Z7329 u75 75) u83 83),Z2985,Z2985⟩,⟨Z3998,(R Z7778 u99 99),Z3998,Z3998⟩⟩,⟨⟨Z1015,Z4946,Z1015,Z1015⟩,⟨Z1996,(R Z6984 u89 89),Z1996,Z1996⟩,⟨(R u118 Z3189 118),(R Z7422 u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4158⟩⟩,⟨⟨⟨Z141,Z4346,Z141,Z141⟩,⟨(R (R Z1357 u82 82) u89 89),Z6029,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R Z2318 u47 47),(R Z7143 u99 99),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3553,(R (R Z7571 u83 83) u85 85),Z3553,Z3553⟩⟩,⟨⟨Z391,Z4522,Z391,Z391⟩,⟨(R u32 Z1535 32),(R Z6736 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 Z2775 118),(R Z7244 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3821,(R Z7669 u85 85),Z3821,Z3821⟩⟩,⟨⟨Z660,Z4710,Z660,Z660⟩,⟨(R u3 Z1783 3),(R Z6832 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z3031,(R (R Z7346 u75 75) u89 89),Z3031,Z3031⟩,⟨Z4046,Z7806,Z4046,Z4046⟩⟩,⟨⟨(R u118 Z1137 118),Z5067,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2048 48),Z7034,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3255,(R Z7443 u89 89),Z3255,Z3255⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4394,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z6177 u82 82),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z7176 u75 75) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3618,(R Z7595 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4568,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6755 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2833,Z7290,Z2833,Z2833⟩,⟨Z3861,(R (R Z7702 u89 89) u99 99),Z3861,Z3861⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4751,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6862,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z3087,(R (R Z7368 u75 75) u99 99),Z3087,Z3087⟩,Z4080⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5214,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2145,(R Z7067 u75 75),Z2145,Z2145⟩,⟨Z3339,(R (R Z7493 u82 82) u83 83),Z3339,Z3339⟩,Z4232⟩⟩,⟨⟨⟨Z289,Z4438,Z289,Z289⟩,⟨(R u96 Z1450 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u111 Z2453 111),(R (R Z7202 u82 82) u83 83),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3680,(R Z7619 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u3 Z520 3),Z4616,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1624,(R Z6775 u75 75),Z1624,Z1624⟩,⟨(R u113 Z2924 113),(R (R (R Z7308 u75 75) u82 82) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3880,(R Z7730 u89 89),Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4913,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1925,Z6915,Z1925,Z1925⟩,⟨Z3135,(R Z7393 u75 75),Z3135,Z3135⟩,Z4118⟩,⟨⟨(R u96 Z1235 96),Z5351,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2187 u110 110),(R (R Z7096 u83 83) u89 89),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3436,(R (R Z7521 u82 82) u89 89),Z3436,Z3436⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1316,Z5624,Z1316,Z1316⟩,⟨(R u48 Z2254 48),(R Z7120 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3496,(R Z7551 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z347 u67 67),Z4486,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6585 u99 99),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2674,(R (R Z7227 u85 85) u89 89),Z2674,Z2674⟩,⟨Z3761,(R Z7649 u85 85),Z3761,Z3761⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4674,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1723,(R Z6811 u83 83),Z1723,Z1723⟩,⟨(R Z2994 u114 114),(R (R Z7333 u75 75) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4012,(R Z7783 u99 99),Z4012,Z4012⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4979,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u111 Z2017 111),(R Z7001 u99 99),(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨Z3222,(R Z7426 u85 85),Z3222,Z3222⟩,Z4166⟩⟩,⟨⟨⟨Z161,Z4354,Z161,Z161⟩,⟨Z1371,(R Z6065 u99 99),Z1371,Z1371⟩,⟨(R u111 Z2334 111),Z7151,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3560,(R (R Z7581 u83 83) u89 89),Z3560,Z3560⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4536,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1549 96),Z6741,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7251,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3826,(R Z7674 u85 85),Z3826,Z3826⟩⟩,⟨⟨Z670,Z4722,Z670,Z670⟩,⟨Z1821,(R Z6837 u89 89),Z1821,Z1821⟩,⟨(R Z3046 u115 115),(R (R Z7351 u75 75) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4056,Z7827,Z4056,Z4056⟩⟩,⟨⟨Z1149,Z5101,Z1149,Z1149⟩,⟨(R (R Z2105 u9 9) u33 33),Z7049,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7453 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4204⟩⟩,⟨⟨⟨Z247,Z4406,Z247,Z247⟩,⟨(R u32 Z1419 32),(R (R Z6237 u75 75) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2363 48),(R Z7180 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3639,(R (R Z7601 u83 83) u99 99),Z3639,Z3639⟩⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨(R u32 Z1581 32),Z6762,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2838 u115 115),(R (R Z7295 u75 75) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3866,(R Z7706 u89 89),Z3866,Z3866⟩⟩,⟨⟨(R Z747 u47 47),Z4770,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1879,Z6872,Z1879,Z1879⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7374 u75 75),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4090⟩,⟨⟨(R u32 Z1203 32),Z5226,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,Z7074,Z2156,Z2156⟩,⟨Z3378,(R (R Z7506 u82 82) u85 85),Z3378,Z3378⟩,Z4242⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4446,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1457 96),(R Z6397 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2467 48),(R (R Z7206 u82 82) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3699,(R Z7629 u83 83),Z3699,Z3699⟩⟩,⟨⟨Z531,Z4626,Z531,Z531⟩,⟨(R u32 Z1634 32),(R Z6780 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2936 113),(R (R Z7312 u75 75) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3884,(R Z7737 u99 99),Z3884,Z3884⟩⟩,⟨⟨(R u3 Z942 3),Z4920,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1950 u54 54),(R Z6926 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3147,(R (R Z7399 u82 82) u85 85),Z3147,Z3147⟩,Z4128⟩,⟨⟨(R u96 Z1242 96),Z5385,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2199,(R Z7100 u83 83),Z2199,Z2199⟩,⟨Z3446,(R Z7528 u82 82),Z3446,Z3446⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4330,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1328,Z5666,Z1328,Z1328⟩,⟨Z2295,(R Z7125 u89 89),Z2295,Z2295⟩,⟨Z3514,(R Z7561 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R Z352 u67 67),Z4496,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),Z6714,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7234 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3765,(R (R Z7654 u85 85) u99 99),Z3765,Z3765⟩⟩,⟨⟨Z647,Z4686,Z647,Z647⟩,⟨Z1749,(R Z6816 u83 83),Z1749,Z1749⟩,⟨Z3005,(R (R Z7337 u75 75) u85 85),Z3005,Z3005⟩,⟨Z4020,(R Z7791 u99 99),Z4020,Z4020⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5030,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2026 u99 99) u104 104),(R Z7007 u99 99),(R (R Z2026 u99 99) u104 104),(R (R Z2026 u99 99) u104 104)⟩,⟨(R Z3236 u47 47),(R Z7433 u85 85),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4174⟩⟩,⟨⟨⟨Z187,Z4376,Z187,Z187⟩,⟨Z1380,(R Z6119 u83 83),Z1380,Z1380⟩,⟨Z2338,Z7157,Z2338,Z2338⟩,⟨Z3572,(R (R Z7586 u83 83) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z450 65),Z4550,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1559 96),Z6747,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2795,(R Z7259 u99 99),Z2795,Z2795⟩,⟨Z3831,(R Z7689 u89 89),Z3831,Z3831⟩⟩,⟨⟨Z695,Z4732,Z695,Z695⟩,⟨Z1834,Z6841,Z1834,Z1834⟩,⟨Z3052,(R Z7356 u75 75),Z3052,Z3052⟩,⟨Z4064,Z7852,Z4064,Z4064⟩⟩,⟨⟨Z1161,Z5160,Z1161,Z1161⟩,⟨Z2133,(R (R Z7055 u75 75) u83 83),Z2133,Z2133⟩,⟨Z3318,Z7467,Z3318,Z3318⟩,Z4214⟩⟩,⟨⟨⟨Z267,Z4422,Z267,Z267⟩,⟨(R u32 Z1426 32),(R (R Z6257 u75 75) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7185 u75 75),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3660,(R Z7605 u83 83),Z3660,Z3660⟩⟩,⟨⟨Z501,Z4590,Z501,Z501⟩,⟨(R u96 Z1601 96),(R (R Z6766 u75 75) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2864 u54 54),(R Z7299 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3872,(R Z7712 u89 89),Z3872,Z3872⟩⟩,⟨⟨(R u111 Z765 111),Z4782,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1899,(R Z6889 u85 85),Z1899,Z1899⟩,⟨Z3109,(R Z7380 u75 75),Z3109,Z3109⟩,Z4098⟩,⟨⟨(R u32 Z1212 32),Z5248,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2162,(R (R Z7082 u82 82) u83 83),Z2162,Z2162⟩,⟨Z3397,(R (R Z7511 u82 82) u85 85),Z3397,Z3397⟩,Z4254⟩⟩,⟨⟨⟨Z308,Z4454,Z308,Z308⟩,⟨Z1472,(R Z6433 u83 83),Z1472,Z1472⟩,⟨(R u113 Z2518 113),(R Z7211 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3706,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3706,Z3706⟩⟩,⟨⟨Z588,Z4642,Z588,Z588⟩,⟨(R u32 Z1642 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2959,(R (R (R Z7320 u75 75) u83 83) u85 85),Z2959,Z2959⟩,⟨Z3976,Z7753,Z3976,Z3976⟩⟩,⟨⟨Z989,Z4924,Z989,Z989⟩,⟨(R u118 Z1969 118),(R (R Z6960 u83 83) u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z3157 u117 117),(R Z7409 u82 82),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4138⟩,⟨⟨Z1250,Z5430,Z1250,Z1250⟩,⟨Z2209,(R Z7105 u83 83),Z2209,Z2209⟩,⟨Z3456,(R (R Z7535 u82 82) u99 99),Z3456,Z3456⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4338,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨Z2312,Z7133,Z2312,Z2312⟩,⟨Z3522,(R Z7566 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z378,Z4510,Z378,Z378⟩,⟨(R u32 Z1531 32),(R Z6732 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2698 49),(R (R Z7239 u89 89) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3773,(R (R Z7659 u85 85) u99 99),Z3773,Z3773⟩⟩,⟨⟨Z652,Z4700,Z652,Z652⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6820 u85 85) u99 99),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7342 u75 75) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4032,Z7799,Z4032,Z4032⟩⟩,⟨⟨Z1095,Z5060,Z1095,Z1095⟩,⟨(R u48 Z2039 48),Z7015,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u111 Z3251 111),(R Z7437 u89 89),(R u111 Z3251 111),(R u111 Z3251 111)⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4386,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6133 u99 99),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2349 48),Z7169,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3614,(R Z7590 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨(R u32 Z1573 32),(R Z6751 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2810 u51 51),Z7277,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3852,(R (R Z7697 u89 89) u99 99),Z3852,Z3852⟩⟩,⟨⟨Z705,Z4737,Z705,Z705⟩,⟨Z1860,(R Z6850 u99 99),Z1860,Z1860⟩,⟨Z3077,(R (R Z7363 u75 75) u99 99),Z3077,Z3077⟩,Z4072⟩,⟨⟨Z1184,Z5193,Z1184,Z1184⟩,⟨Z2138,(R Z7060 u75 75),Z2138,Z2138⟩,⟨Z3331,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3331,Z3331⟩,Z4222⟩⟩,⟨⟨⟨Z275,Z4430,Z275,Z275⟩,⟨(R u96 Z1440 96),(R Z6293 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7191 u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3668,(R Z7614 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R Z509 u66 66),Z4600,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1605 96),(R (R Z6770 u75 75) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u118 Z2870 118),(R Z7304 u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3876,(R Z7719 u89 89),Z3876,Z3876⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4907,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1920 u117 117),Z6897,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3130 u57 57),(R Z7385 u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4106⟩,⟨⟨(R u32 Z1219 32),Z5271,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2182,(R Z7087 u82 82),Z2182,Z2182⟩,⟨Z3420,(R (R Z7515 u82 82) u89 89),Z3420,Z3420⟩,Z4262⟩⟩,⟨⟨⟨Z320,Z4468,Z320,Z320⟩,⟨Z1484,(R Z6525 u89 89),Z1484,Z1484⟩,⟨Z2645,(R Z7217 u83 83),Z2645,Z2645⟩,⟨Z3716,(R (R Z7639 u85 85) u89 89),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z4652,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1648 96),(R Z6800 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7324 u75 75) u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3986,(R Z7770 u99 99),Z3986,Z3986⟩⟩,⟨⟨Z999,Z4935,Z999,Z999⟩,⟨Z1987,(R (R Z6971 u85 85) u89 89),Z1987,Z1987⟩,⟨(R Z3180 u54 54),(R Z7415 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4150⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5480,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u47 47),(R (R Z7109 u85 85) u99 99),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3463,(R Z7539 u82 82),Z3463,Z3463⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4310,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1313,Z5571,Z1313,Z1313⟩,⟨(R u48 Z2248 48),(R Z7117 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3491,(R Z7548 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z335,Z4480,Z335,Z335⟩,⟨Z1508,Z6561,Z1508,Z1508⟩,⟨Z2671,(R Z7224 u83 83),Z2671,Z2671⟩,⟨Z3758,(R Z7645 u85 85),Z3758,Z3758⟩⟩,⟨⟨Z622,Z4666,Z622,Z622⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6807 u83 83) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2988,(R (R Z7330 u75 75) u83 83),Z2988,Z2988⟩,⟨Z4002,(R Z7779 u99 99),Z4002,Z4002⟩⟩,⟨⟨Z1034,Z4951,Z1034,Z1034⟩,⟨(R Z1999 u47 47),(R Z6985 u89 89),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u118 Z3202 118),(R (R Z7423 u85 85) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4160⟩⟩,⟨⟨⟨Z158,Z4348,Z158,Z158⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z6037 u75 75),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R Z2319 u47 47),(R Z7144 u99 99),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3555,(R (R Z7577 u83 83) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R Z400 u80 80),Z4526,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1546 96),(R Z6737 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u118 Z2776 118),(R Z7245 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3822,(R Z7670 u85 85),Z3822,Z3822⟩⟩,⟨⟨Z665,Z4714,Z665,Z665⟩,⟨Z1818,(R Z6833 u89 89),Z1818,Z1818⟩,⟨Z3032,(R (R Z7347 u75 75) u89 89),Z3032,Z3032⟩,⟨Z4050,Z7807,Z4050,Z4050⟩⟩,⟨⟨(R u118 Z1141 118),Z5069,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2050 48),(R Z7040 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u111 Z3256 111),Z7445,(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4398,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1413,Z6193,Z1413,Z1413⟩,⟨(R u48 Z2360 48),(R (R Z7177 u75 75) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3619,(R (R Z7597 u83 83) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4570,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z6757,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7291,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3862,(R (R Z7703 u89 89) u99 99),Z3862,Z3862⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4767,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6868,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3093,(R (R Z7369 u75 75) u99 99),Z3093,Z3093⟩,Z4082⟩,⟨⟨(R Z1198 u85 85),Z5215,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2146,(R Z7069 u83 83),Z2146,Z2146⟩,⟨Z3372,(R (R Z7497 u82 82) u83 83),Z3372,Z3372⟩,Z4234⟩⟩,⟨⟨⟨Z293,Z4440,Z293,Z293⟩,⟨(R u96 Z1451 96),(R Z6361 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2461 48),(R (R Z7203 u82 82) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3682,(R Z7621 u83 83),Z3682,Z3682⟩⟩,⟨⟨Z522,Z4618,Z522,Z522⟩,⟨(R u32 Z1629 32),(R Z6776 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2927 113),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3881,(R Z7732 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4915,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1929,(R (R Z6919 u75 75) u83 83),Z1929,Z1929⟩,⟨Z3137,(R Z7394 u75 75),Z3137,Z3137⟩,Z4122⟩,⟨⟨(R u96 Z1236 96),Z5362,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7097 u83 83),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3437,(R (R Z7522 u82 82) u99 99),Z3437,Z3437⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4322,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1317,Z5631,Z1317,Z1317⟩,⟨(R u48 Z2255 48),(R Z7121 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3506,(R Z7553 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z348 u67 67),Z4490,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6601,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7228 u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3762,(R Z7651 u85 85),Z3762,Z3762⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4676,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6812 u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2996 u114 114),(R (R (R Z7334 u75 75) u85 85) u99 99),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4014,(R Z7784 u99 99),Z4014,Z4014⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4985,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u111 Z2018 111),(R Z7003 u99 99),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3233,(R Z7427 u85 85),Z3233,Z3233⟩,Z4168⟩⟩,⟨⟨⟨Z184,Z4366,Z184,Z184⟩,⟨Z1374,Z6085,Z1374,Z1374⟩,⟨(R u111 Z2335 111),Z7152,(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3561,(R (R Z7582 u83 83) u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4538,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1556 96),Z6742,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7253,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3828,(R Z7684 u85 85),Z3828,Z3828⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨Z1822,(R Z6838 u89 89),Z1822,Z1822⟩,⟨(R Z3047 u115 115),(R (R Z7352 u75 75) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4058,Z7829,Z4058,Z4058⟩⟩,⟨⟨Z1151,Z5114,Z1151,Z1151⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7050,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7454 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4206⟩⟩,⟨⟨⟨Z261,Z4410,Z261,Z261⟩,⟨(R u32 Z1420 32),(R (R Z6241 u75 75) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2364 48),(R Z7181 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3641,(R (R Z7602 u83 83) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z492,Z4584,Z492,Z492⟩,⟨(R u32 Z1582 32),Z6763,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7296 u75 75) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3868,(R Z7708 u89 89),Z3868,Z3868⟩⟩,⟨⟨(R Z748 u47 47),Z4771,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6878,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7375 u75 75),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4092⟩,⟨⟨(R u32 Z1206 32),Z5228,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2158,Z7075,Z2158,Z2158⟩,⟨Z3392,(R (R Z7508 u82 82) u85 85),Z3392,Z3392⟩,Z4246⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4448,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1458 96),(R (R Z6401 u83 83) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2469 48),(R Z7207 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3701,(R Z7630 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R u3 Z532 3),Z4630,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1636 32),Z6783,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2942 u89 89),(R (R Z7313 u75 75) u82 82),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3885,(R Z7738 u99 99),Z3885,Z3885⟩⟩,⟨⟨(R u3 Z944 3),Z4921,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u118 Z1956 118),(R Z6930 u75 75),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z3152 u117 117),(R (R Z7400 u82 82) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4130⟩,⟨⟨(R u96 Z1244 96),Z5389,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(R Z7101 u83 83),Z2203,Z2203⟩,⟨Z3451,(R (R Z7531 u82 82) u99 99),Z3451,Z3451⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4332,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1329,Z5679,Z1329,Z1329⟩,⟨Z2301,(R Z7126 u89 89),Z2301,Z2301⟩,⟨Z3515,(R Z7562 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R u32 Z1522 32),(R Z6715 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2692 49),(R Z7235 u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3767,(R (R Z7656 u85 85) u99 99),Z3767,Z3767⟩⟩,⟨⟨Z648,Z4688,Z648,Z648⟩,⟨(R Z1759 u114 114),(R Z6817 u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z3006,(R (R Z7339 u75 75) u85 85),Z3006,Z3006⟩,⟨Z4024,(R Z7792 u99 99),Z4024,Z4024⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5057,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2032 48),(R Z7008 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3248,(R Z7434 u89 89),Z3248,Z3248⟩,Z4176⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4378,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1382,(R Z6123 u85 85),Z1382,Z1382⟩,⟨Z2340,Z7159,Z2340,Z2340⟩,⟨Z3579,(R (R Z7587 u83 83) u89 89),Z3579,Z3579⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4554,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1560 96),(R Z6748 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2796,(R Z7262 u99 99),Z2796,Z2796⟩,⟨Z3832,(R Z7691 u89 89),Z3832,Z3832⟩⟩,⟨⟨Z697,Z4733,Z697,Z697⟩,⟨Z1840,Z6842,Z1840,Z1840⟩,⟨Z3054,(R Z7359 u75 75),Z3054,Z3054⟩,Z4066⟩,⟨⟨Z1164,Z5163,Z1164,Z1164⟩,⟨Z2134,(R (R Z7056 u75 75) u85 85),Z2134,Z2134⟩,⟨Z3322,Z7473,Z3322,Z3322⟩,Z4216⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4424,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),(R Z6261 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7186 u75 75),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3661,(R Z7608 u83 83),Z3661,Z3661⟩⟩,⟨⟨Z504,Z4592,Z504,Z504⟩,⟨(R u96 Z1602 96),(R (R Z6767 u75 75) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2865,(R Z7300 u75 75),Z2865,Z2865⟩,⟨Z3873,(R Z7714 u89 89),Z3873,Z3873⟩⟩,⟨⟨(R u111 Z766 111),Z4812,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1901,(R Z6890 u89 89),Z1901,Z1901⟩,⟨Z3115,(R Z7381 u75 75),Z3115,Z3115⟩,Z4100⟩,⟨⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,(R (R Z7083 u82 82) u85 85),Z2170,Z2170⟩,⟨Z3412,(R (R Z7512 u82 82) u89 89),Z3412,Z3412⟩,Z4256⟩⟩,⟨⟨⟨Z309,Z4458,Z309,Z309⟩,⟨Z1477,(R (R Z6497 u89 89) u99 99),Z1477,Z1477⟩,⟨(R u113 Z2519 113),(R Z7212 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3708,(R (R Z7635 u85 85) u89 89),Z3708,Z3708⟩⟩,⟨⟨Z590,Z4644,Z590,Z590⟩,⟨(R u96 Z1643 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2962,(R (R (R Z7321 u75 75) u83 83) u89 89),Z2962,Z2962⟩,⟨Z3978,Z7755,Z3978,Z3978⟩⟩,⟨⟨Z990,Z4926,Z990,Z990⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6962 u83 83) u99 99),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3158,(R Z7410 u82 82),Z3158,Z3158⟩,Z4142⟩,⟨⟨Z1255,Z5432,Z1255,Z1255⟩,⟨(R Z2210 u47 47),(R Z7106 u83 83),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3458,(R (R Z7536 u82 82) u99 99),Z3458,Z3458⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4340,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1352,Z5777,Z1352,Z1352⟩,⟨Z2313,(R Z7138 u99 99),Z2313,Z2313⟩,⟨Z3524,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z379,Z4514,Z379,Z379⟩,⟨(R u32 Z1532 32),Z6733,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2699 49),(R Z7240 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3774,(R Z7660 u85 85),Z3774,Z3774⟩⟩,⟨⟨Z653,Z4702,Z653,Z653⟩,⟨Z1770,(R Z6828 u85 85),Z1770,Z1770⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7343 u75 75) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4034,Z7801,Z4034,Z4034⟩⟩,⟨⟨Z1096,Z5063,Z1096,Z1096⟩,⟨(R u48 Z2041 48),Z7018,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3252,(R Z7438 u89 89),Z3252,Z3252⟩,Z4186⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4388,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6153,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7173 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3615,(R Z7591 u83 83),Z3615,Z3615⟩⟩,⟨⟨Z475,Z4562,Z475,Z475⟩,⟨(R u32 Z1574 32),(R Z6752 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2813 u51 51),Z7280,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3854,(R (R Z7698 u89 89) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z714,Z4740,Z714,Z714⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z6852 u99 99),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z3078,(R (R Z7364 u75 75) u99 99),Z3078,Z3078⟩,Z4074⟩,⟨⟨Z1194,Z5203,Z1194,Z1194⟩,⟨Z2141,(R Z7064 u75 75),Z2141,Z2141⟩,⟨Z3333,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3333,Z3333⟩,Z4226⟩⟩,⟨⟨⟨Z281,Z4432,Z281,Z281⟩,⟨(R u96 Z1444 96),Z6309,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7193 u99 99),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3670,(R Z7615 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R Z510 u66 66),Z4602,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1606 96),(R Z6771 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u118 Z2879 118),(R Z7305 u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3877,(R Z7720 u89 89),Z3877,Z3877⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4910,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1922 u117 117),Z6899,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z3131 u57 57),(R Z7386 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4110⟩,⟨⟨(R u32 Z1221 32),Z5326,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7088 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3432,(R (R Z7516 u82 82) u89 89),Z3432,Z3432⟩,Z4264⟩⟩,⟨⟨⟨Z328,Z4470,Z328,Z328⟩,⟨Z1485,(R Z6533 u99 99),Z1485,Z1485⟩,⟨Z2646,(R (R Z7218 u83 83) u99 99),Z2646,Z2646⟩,⟨Z3719,(R (R Z7640 u85 85) u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z4654,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1649 96),(R Z6802 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2973,(R (R Z7325 u75 75) u83 83),Z2973,Z2973⟩,⟨Z3988,(R Z7773 u99 99),Z3988,Z3988⟩⟩,⟨⟨Z1005,Z4943,Z1005,Z1005⟩,⟨Z1989,(R Z6974 u85 85),Z1989,Z1989⟩,⟨Z3181,(R Z7416 u83 83),Z3181,Z3181⟩,Z4152⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5487,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2227 111),(R Z7110 u85 85),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3464,(R Z7540 u82 82),Z3464,Z3464⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1314,Z5592,Z1314,Z1314⟩,⟨(R u48 Z2249 48),(R Z7118 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3493,(R Z7549 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z336,Z4482,Z336,Z336⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6569 u99 99),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2672,(R Z7225 u83 83),Z2672,Z2672⟩,⟨Z3759,(R Z7646 u85 85),Z3759,Z3759⟩⟩,⟨⟨Z628,Z4668,Z628,Z628⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6808 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2991,(R (R Z7331 u75 75) u83 83),Z2991,Z2991⟩,⟨Z4006,(R Z7780 u99 99),Z4006,Z4006⟩⟩,⟨⟨Z1035,Z4960,Z1035,Z1035⟩,⟨(R Z2001 u47 47),(R Z6990 u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7424 u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4162⟩⟩,⟨⟨⟨Z159,Z4350,Z159,Z159⟩,⟨Z1360,Z6041,Z1360,Z1360⟩,⟨(R u111 Z2332 111),Z7145,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3557,(R (R Z7578 u83 83) u89 89),Z3557,Z3557⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4530,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1547 96),(R Z6739 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u118 Z2780 118),(R Z7247 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3823,(R Z7671 u85 85),Z3823,Z3823⟩⟩,⟨⟨Z666,Z4716,Z666,Z666⟩,⟨Z1819,(R Z6835 u89 89),Z1819,Z1819⟩,⟨Z3035,(R (R Z7349 u75 75) u89 89),Z3035,Z3035⟩,⟨Z4052,Z7814,Z4052,Z4052⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5070,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2083,(R Z7041 u85 85),Z2083,Z2083⟩,⟨(R u111 Z3257 111),Z7446,(R u111 Z3257 111),(R u111 Z3257 111)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4402,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1414 32),Z6205,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2361 48),(R Z7178 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3620,(R (R Z7598 u83 83) u99 99),Z3620,Z3620⟩⟩,⟨⟨Z486,Z4574,Z486,Z486⟩,⟨(R u32 Z1579 32),Z6758,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7293 u75 75) u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3863,(R (R Z7704 u89 89) u99 99),Z3863,Z3863⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨Z1871,Z6870,Z1871,Z1871⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7370 u75 75),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4084⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5218,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2152,(R Z7070 u85 85),Z2152,Z2152⟩,⟨Z3375,(R (R Z7499 u82 82) u83 83),Z3375,Z3375⟩,Z4236⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4442,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6385 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2464 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3684,(R Z7627 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u3 Z529 3),Z4622,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1630 32),(R Z6777 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2930 113),(R (R Z7310 u75 75) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3882,(R Z7733 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4916,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1931,(R Z6922 u75 75),Z1931,Z1931⟩,⟨Z3141,(R Z7395 u75 75),Z3141,Z3141⟩,Z4124⟩,⟨⟨(R u96 Z1238 96),Z5372,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R Z7098 u83 83) u99 99),Z2189,Z2189⟩,⟨Z3439,(R Z7524 u82 82),Z3439,Z3439⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4326,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1324,Z5646,Z1324,Z1324⟩,⟨(R u48 Z2260 48),(R Z7122 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3510,(R Z7555 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R Z349 u67 67),Z4492,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1519,Z6641,Z1519,Z1519⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7230 u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3763,(R (R Z7652 u85 85) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4678,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6814 u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2997 u114 114),(R (R Z7335 u75 75) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4016,(R Z7785 u99 99),Z4016,Z4016⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4996,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2019,(R Z7005 u99 99),Z2019,Z2019⟩,⟨(R Z3234 u47 47),(R Z7430 u85 85),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4170⟩⟩,⟨⟨⟨Z185,Z4370,Z185,Z185⟩,⟨Z1375,(R Z6113 u82 82),Z1375,Z1375⟩,⟨(R u111 Z2336 111),Z7154,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3564,(R (R Z7584 u83 83) u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z437 65),Z4542,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1557 96),Z6744,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7256,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3829,(R Z7685 u85 85),Z3829,Z3829⟩⟩,⟨⟨Z676,Z4726,Z676,Z676⟩,⟨Z1825,(R Z6839 u99 99),Z1825,Z1825⟩,⟨(R Z3049 u115 115),(R (R Z7353 u75 75) u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4060,Z7837,Z4060,Z4060⟩⟩,⟨⟨Z1159,Z5150,Z1159,Z1159⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7053 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7457 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4210⟩⟩,⟨⟨⟨Z262,Z4414,Z262,Z262⟩,⟨(R u32 Z1424 32),(R (R Z6245 u75 75) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7182 u75 75),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3654,(R (R Z7603 u83 83) u99 99),Z3654,Z3654⟩⟩,⟨⟨Z497,Z4586,Z497,Z497⟩,⟨(R u96 Z1599 96),(R Z6764 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2840,(R Z7297 u75 75),Z2840,Z2840⟩,⟨Z3869,(R Z7709 u89 89),Z3869,Z3869⟩⟩,⟨⟨(R Z749 u47 47),Z4773,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6881,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3105,(R Z7376 u75 75),Z3105,Z3105⟩,Z4094⟩,⟨⟨(R u32 Z1209 32),Z5235,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,Z7078,Z2159,Z2159⟩,⟨Z3394,(R (R Z7509 u82 82) u85 85),Z3394,Z3394⟩,Z4248⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4450,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1463,(R (R Z6413 u83 83) u99 99),Z1463,Z1463⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7208 u82 82),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3703,(R Z7632 u83 83),Z3703,Z3703⟩⟩,⟨⟨Z565,Z4634,Z565,Z565⟩,⟨(R u32 Z1637 32),Z6787,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2946,(R (R Z7316 u75 75) u82 82),Z2946,Z2946⟩,⟨Z3886,Z7741,Z3886,Z3886⟩⟩,⟨⟨(R u3 Z953 3),Z4922,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1957,Z6945,Z1957,Z1957⟩,⟨(R Z3153 u117 117),(R Z7403 u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4134⟩,⟨⟨(R u96 Z1245 96),Z5398,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R Z7103 u83 83),Z2204,Z2204⟩,⟨Z3452,(R (R Z7532 u82 82) u99 99),Z3452,Z3452⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4334,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1330,Z5686,Z1330,Z1330⟩,⟨Z2303,(R Z7128 u99 99),Z2303,Z2303⟩,⟨Z3517,(R Z7563 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z374,Z4502,Z374,Z374⟩,⟨(R u32 Z1523 32),(R Z6718 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2693 49),(R Z7237 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3769,(R (R Z7657 u85 85) u99 99),Z3769,Z3769⟩⟩,⟨⟨Z650,Z4690,Z650,Z650⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6818 u85 85) u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z3009,(R (R Z7340 u75 75) u85 85),Z3009,Z3009⟩,⟨Z4026,(R Z7793 u99 99),Z4026,Z4026⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5058,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2035 48),Z7013,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u111 Z3249 111),(R (R Z7435 u89 89) u99 99),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4180⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4382,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1385,(R Z6127 u89 89),Z1385,Z1385⟩,⟨Z2341,Z7162,Z2341,Z2341⟩,⟨Z3595,(R (R Z7588 u83 83) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R u96 Z1561 96),Z6749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2797,Z7274,Z2797,Z2797⟩,⟨Z3842,(R Z7693 u89 89),Z3842,Z3842⟩⟩,⟨⟨Z702,Z4734,Z702,Z702⟩,⟨Z1843,Z6847,Z1843,Z1843⟩,⟨Z3074,(R Z7361 u75 75),Z3074,Z3074⟩,Z4068⟩,⟨⟨Z1167,Z5173,Z1167,Z1167⟩,⟨Z2135,(R (R Z7057 u75 75) u89 89),Z2135,Z2135⟩,⟨Z3326,Z7475,Z3326,Z3326⟩,Z4218⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4426,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),(R Z6285 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7187 u75 75),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3665,(R Z7611 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R Z506 u66 66),Z4596,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1603 96),(R (R Z6768 u75 75) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2866 u54 54),(R Z7301 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3874,(R Z7716 u89 89),Z3874,Z3874⟩⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4904,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R Z1918 u117 117),(R Z6892 u99 99),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3121,(R Z7382 u75 75),Z3121,Z3121⟩,Z4102⟩,⟨⟨(R u32 Z1216 32),Z5259,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2171,(R (R Z7084 u82 82) u89 89),Z2171,Z2171⟩,⟨Z3417,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3417,Z3417⟩,Z4258⟩⟩,⟨⟨⟨Z310,Z4462,Z310,Z310⟩,⟨Z1478,(R (R Z6499 u89 89) u99 99),Z1478,Z1478⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7213 u82 82),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3710,(R (R Z7636 u85 85) u89 89),Z3710,Z3710⟩⟩,⟨⟨Z591,Z4646,Z591,Z591⟩,⟨(R u96 Z1644 96),(R Z6796 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2965,(R (R Z7322 u75 75) u83 83),Z2965,Z2965⟩,⟨Z3982,Z7758,Z3982,Z3982⟩⟩,⟨⟨Z992,Z4929,Z992,Z992⟩,⟨Z1977,(R Z6963 u83 83),Z1977,Z1977⟩,⟨Z3165,(R (R Z7412 u83 83) u89 89),Z3165,Z3165⟩,Z4144⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5453,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2211 u47 47),(R (R Z7107 u85 85) u89 89),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3460,(R (R Z7537 u82 82) u99 99),Z3460,Z3460⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4342,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5797,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2314,(R Z7141 u99 99),Z2314,Z2314⟩,⟨Z3525,(R (R Z7568 u83 83) u85 85),Z3525,Z3525⟩⟩,⟨⟨Z380,Z4516,Z380,Z380⟩,⟨(R u32 Z1533 32),(R Z6734 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2700 49),(R Z7241 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3799,(R Z7663 u85 85),Z3799,Z3799⟩⟩,⟨⟨Z654,Z4706,Z654,Z654⟩,⟨(R u3 Z1772 3),(R Z6829 u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7344 u75 75) u89 89) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4042,Z7802,Z4042,Z4042⟩⟩,⟨⟨Z1100,Z5065,Z1100,Z1100⟩,⟨(R u48 Z2044 48),Z7021,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u111 Z3253 111),(R Z7441 u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4390,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z6155,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z7174 u75 75) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3616,(R Z7593 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R u32 Z1575 32),(R Z6753 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2822,Z7287,Z2822,Z2822⟩,⟨Z3859,(R (R Z7699 u89 89) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4743,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6853 u99 99),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z3080,(R (R Z7366 u75 75) u99 99),Z3080,Z3080⟩,Z4076⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5212,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2143,(R Z7065 u75 75),Z2143,Z2143⟩,⟨Z3335,(R (R Z7491 u82 82) u83 83),Z3335,Z3335⟩,Z4228⟩⟩,⟨⟨⟨Z287,Z4434,Z287,Z287⟩,⟨(R u96 Z1445 96),Z6317,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7198,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3672,(R Z7616 u83 83),Z3672,Z3672⟩⟩,⟨⟨Z518,Z4604,Z518,Z518⟩,⟨(R u96 Z1607 96),(R Z6772 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7306 u75 75),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,⟨Z3878,(R Z7727 u89 89),Z3878,Z3878⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4911,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1923 u117 117),Z6900,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3132,(R Z7387 u75 75),Z3132,Z3132⟩,Z4114⟩,⟨⟨(R u96 Z1229 96),Z5328,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7089 u82 82),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3433,(R (R Z7518 u82 82) u89 89),Z3433,Z3433⟩,Z4266⟩⟩,⟨⟨⟨Z329,Z4474,Z329,Z329⟩,⟨Z1486,(R Z6535 u99 99),Z1486,Z1486⟩,⟨Z2647,(R Z7220 u83 83),Z2647,Z2647⟩,⟨Z3735,(R (R Z7641 u85 85) u89 89),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z4656,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1652 96),(R Z6803 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2978,(R (R Z7326 u75 75) u83 83),Z2978,Z2978⟩,⟨Z3990,(R Z7774 u99 99),Z3990,Z3990⟩⟩,⟨⟨Z1008,Z4944,Z1008,Z1008⟩,⟨Z1990,(R Z6980 u85 85),Z1990,Z1990⟩,⟨(R Z3182 u54 54),(R Z7419 u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4154⟩,⟨⟨Z1307,Z5520,Z1307,Z1307⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z7111 u85 85),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3465,(R Z7542 u82 82),Z3465,Z3465⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1315,Z5597,Z1315,Z1315⟩,⟨(R u48 Z2253 48),(R (R Z7119 u89 89) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3495,(R Z7550 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z346,Z4484,Z346,Z346⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6571 u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2673,(R Z7226 u83 83),Z2673,Z2673⟩,⟨Z3760,(R Z7648 u85 85),Z3760,Z3760⟩⟩,⟨⟨Z634,Z4670,Z634,Z634⟩,⟨Z1712,(R (R Z6809 u83 83) u99 99),Z1712,Z1712⟩,⟨(R Z2993 u114 114),(R (R (R Z7332 u75 75) u85 85) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4010,(R Z7781 u99 99),Z4010,Z4010⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4971,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z2002 u47 47),(R Z6992 u99 99),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3211,(R (R Z7425 u85 85) u99 99),Z3211,Z3211⟩,Z4164⟩⟩,⟨⟨⟨Z160,Z4352,Z160,Z160⟩,⟨Z1362,Z6061,Z1362,Z1362⟩,⟨(R u111 Z2333 111),Z7148,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3559,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3559,Z3559⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4534,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1548 96),Z6740,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7248 u99 99),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3824,(R Z7672 u85 85),Z3824,Z3824⟩⟩,⟨⟨Z669,Z4718,Z669,Z669⟩,⟨Z1820,(R Z6836 u89 89),Z1820,Z1820⟩,⟨Z3044,(R (R Z7350 u75 75) u89 89),Z3044,Z3044⟩,⟨Z4054,Z7822,Z4054,Z4054⟩⟩,⟨⟨Z1148,Z5072,Z1148,Z1148⟩,⟨Z2084,(R Z7042 u89 89),Z2084,Z2084⟩,⟨(R Z3259 u128 128),Z7452,(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4404,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1418 32),Z6221,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2362 48),(R (R Z7179 u75 75) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3632,(R (R Z7599 u83 83) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z488,Z4578,Z488,Z488⟩,⟨(R u32 Z1580 32),Z6761,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7294 u75 75) u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3864,(R Z7705 u89 89),Z3864,Z3864⟩⟩,⟨⟨Z735,Z4769,Z735,Z735⟩,⟨Z1873,Z6871,Z1873,Z1873⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7373 u75 75),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4086⟩,⟨⟨Z1201,Z5225,Z1201,Z1201⟩,⟨Z2155,(R Z7073 u99 99),Z2155,Z2155⟩,⟨Z3376,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3376,Z3376⟩,Z4238⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4444,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1456 96),(R Z6389 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2465 48),(R Z7205 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3697,(R Z7628 u83 83),Z3697,Z3697⟩⟩,⟨⟨(R u3 Z530 3),Z4624,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1631 32),(R Z6778 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2933 113),(R (R (R Z7311 u75 75) u82 82) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3883,(R Z7735 u99 99),Z3883,Z3883⟩⟩,⟨⟨Z941,Z4917,Z941,Z941⟩,⟨(R Z1945 u54 54),(R (R Z6923 u75 75) u99 99),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3143,(R Z7397 u75 75),Z3143,Z3143⟩,Z4126⟩,⟨⟨(R u96 Z1241 96),Z5383,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2197,(R Z7099 u83 83),Z2197,Z2197⟩,⟨Z3445,(R Z7525 u82 82),Z3445,Z3445⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4328,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1327,Z5662,Z1327,Z1327⟩,⟨(R u48 Z2261 48),(R Z7124 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3512,(R Z7556 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R Z351 u67 67),Z4494,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1520 32),Z6713,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7231 u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3764,(R (R Z7653 u85 85) u99 99),Z3764,Z3764⟩⟩,⟨⟨Z645,Z4682,Z645,Z645⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6815 u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2999,(R (R Z7336 u75 75) u85 85),Z2999,Z2999⟩,⟨Z4018,(R Z7786 u99 99),Z4018,Z4018⟩⟩,⟨⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u111 Z2023 111),(R Z7006 u99 99),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z3235 u47 47),(R Z7431 u85 85),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4172⟩⟩,⟨⟨⟨Z186,Z4374,Z186,Z186⟩,⟨Z1376,(R Z6115 u82 82),Z1376,Z1376⟩,⟨(R u111 Z2337 111),Z7156,(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3566,(R (R Z7585 u83 83) u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1558 96),Z6745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2787,(R Z7258 u99 99),Z2787,Z2787⟩,⟨Z3830,(R (R Z7688 u89 89) u99 99),Z3830,Z3830⟩⟩,⟨⟨Z694,Z4730,Z694,Z694⟩,⟨Z1828,Z6840,Z1828,Z1828⟩,⟨(R Z3051 u115 115),(R Z7355 u75 75),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4062,Z7838,Z4062,Z4062⟩⟩,⟨⟨Z1160,Z5158,Z1160,Z1160⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7054 u75 75) u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7460 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4212⟩⟩,⟨⟨⟨Z263,Z4418,Z263,Z263⟩,⟨(R u32 Z1425 32),(R Z6253 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7184 u75 75),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3658,(R (R Z7604 u83 83) u99 99),Z3658,Z3658⟩⟩,⟨⟨Z498,Z4588,Z498,Z498⟩,⟨(R u96 Z1600 96),(R (R Z6765 u75 75) u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2862 u54 54),(R (R Z7298 u75 75) u99 99),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3870,(R Z7711 u89 89),Z3870,Z3870⟩⟩,⟨⟨Z764,Z4777,Z764,Z764⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6888 u83 83),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3108,(R Z7379 u75 75),Z3108,Z3108⟩,Z4096⟩,⟨⟨(R u32 Z1210 32),Z5241,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2161,Z7081,Z2161,Z2161⟩,⟨Z3395,(R (R Z7510 u82 82) u85 85),Z3395,Z3395⟩,Z4250⟩⟩,⟨⟨⟨Z300,Z4452,Z300,Z300⟩,⟨Z1466,(R (R Z6415 u83 83) u99 99),Z1466,Z1466⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7209 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3704,(R (R Z7633 u85 85) u89 89),Z3704,Z3704⟩⟩,⟨⟨Z586,Z4638,Z586,Z586⟩,⟨(R u32 Z1639 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2958,(R (R Z7318 u75 75) u82 82),Z2958,Z2958⟩,⟨Z3974,Z7747,Z3974,Z3974⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4923,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u118 Z1960 118),(R (R Z6946 u82 82) u83 83),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z3156 u117 117),(R Z7404 u82 82),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4136⟩,⟨⟨(R u96 Z1247 96),Z5416,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z7104 u83 83),Z2205,Z2205⟩,⟨Z3454,(R (R Z7533 u82 82) u99 99),Z3454,Z3454⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4336,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1333,Z5701,Z1333,Z1333⟩,⟨Z2304,Z7129,Z2304,Z2304⟩,⟨Z3521,(R Z7564 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z377,Z4506,Z377,Z377⟩,⟨(R u32 Z1530 32),Z6729,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2694 49),(R Z7238 u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3771,(R (R Z7658 u85 85) u99 99),Z3771,Z3771⟩⟩,⟨⟨Z651,Z4696,Z651,Z651⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6819 u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z3018,(R (R Z7341 u75 75) u85 85),Z3018,Z3018⟩,⟨Z4030,(R Z7794 u99 99),Z4030,Z4030⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5059,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2038 48),Z7014,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3250,(R Z7436 u89 89),Z3250,Z3250⟩,Z4182⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4384,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z6129,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R Z2346 u110 110),Z7167,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3613,(R Z7589 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z471,Z4558,Z471,Z471⟩,⟨Z1572,(R Z6750 u82 82),Z1572,Z1572⟩,⟨Z2807,Z7275,Z2807,Z2807⟩,⟨Z3848,(R Z7696 u89 89),Z3848,Z3848⟩⟩,⟨⟨Z703,Z4736,Z703,Z703⟩,⟨Z1844,(R Z6848 u99 99),Z1844,Z1844⟩,⟨Z3075,(R (R Z7362 u75 75) u99 99),Z3075,Z3075⟩,Z4070⟩,⟨⟨Z1172,Z5176,Z1172,Z1172⟩,⟨Z2136,(R (R Z7059 u75 75) u99 99),Z2136,Z2136⟩,⟨Z3328,Z7485,Z3328,Z3328⟩,Z4220⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4428,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),(R Z6287 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7190 u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3666,(R Z7612 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R Z507 u66 66),Z4598,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1604 96),(R Z6769 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u118 Z2867 118),(R Z7303 u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3875,(R Z7717 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4906,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1919,Z6894,Z1919,Z1919⟩,⟨(R Z3128 u57 57),(R Z7384 u75 75),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4104⟩,⟨⟨(R u32 Z1218 32),Z5261,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2172,(R Z7085 u82 82),Z2172,Z2172⟩,⟨Z3418,(R (R Z7514 u82 82) u89 89),Z3418,Z3418⟩,Z4260⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4466,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1483,(R Z6505 u89 89),Z1483,Z1483⟩,⟨Z2628,(R Z7214 u82 82),Z2628,Z2628⟩,⟨Z3715,(R (R Z7637 u85 85) u89 89),Z3715,Z3715⟩⟩,⟨⟨Z605,Z4650,Z605,Z605⟩,⟨(R u96 Z1645 96),(R (R Z6797 u82 82) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7323 u75 75) u83 83) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3984,(R Z7769 u99 99),Z3984,Z3984⟩⟩,⟨⟨Z993,Z4931,Z993,Z993⟩,⟨Z1980,(R Z6969 u83 83),Z1980,Z1980⟩,⟨(R Z3179 u54 54),(R (R Z7414 u83 83) u99 99),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4146⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5459,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u47 47),(R Z7108 u85 85),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3462,(R (R Z7538 u82 82) u99 99),Z3462,Z3462⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4344,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5800,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2315,(R Z7142 u99 99),Z2315,Z2315⟩,⟨Z3540,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3540,Z3540⟩⟩,⟨⟨Z385,Z4518,Z385,Z385⟩,⟨(R u32 Z1534 32),(R Z6735 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 Z2774 118),(R Z7242 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3820,(R Z7666 u85 85),Z3820,Z3820⟩⟩,⟨⟨Z656,Z4708,Z656,Z656⟩,⟨(R u3 Z1774 3),(R (R Z6830 u89 89) u99 99),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z3029,(R (R Z7345 u75 75) u89 89),Z3029,Z3029⟩,⟨Z4044,Z7804,Z4044,Z4044⟩⟩,⟨⟨Z1101,Z5066,Z1101,Z1101⟩,⟨(R u48 Z2047 48),Z7032,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u111 Z3254 111),(R Z7442 u89 89),(R u111 Z3254 111),(R u111 Z3254 111)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4392,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1411 u75 75) u83 83),Z6159,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2352 48),(R (R Z7175 u75 75) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3617,(R Z7594 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4566,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),Z6754,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2823,Z7288,Z2823,Z2823⟩,⟨Z3860,(R (R Z7701 u89 89) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4745,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6855 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z3082,(R (R Z7367 u75 75) u99 99),Z3082,Z3082⟩,Z4078⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5213,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2144,(R Z7066 u75 75),Z2144,Z2144⟩,⟨Z3337,(R (R (R Z7492 u82 82) u83 83) u99 99),Z3337,Z3337⟩,Z4230⟩⟩,⟨⟨⟨Z288,Z4436,Z288,Z288⟩,⟨(R u96 Z1446 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7199,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3675,(R Z7617 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R u96 Z1608 96),(R Z6773 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2921 113),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3879,(R Z7728 u89 89),Z3879,Z3879⟩⟩,⟨⟨Z894,Z4912,Z894,Z894⟩,⟨Z1924,(R Z6903 u82 82),Z1924,Z1924⟩,⟨Z3134,(R Z7392 u75 75),Z3134,Z3134⟩,Z4116⟩,⟨⟨(R u96 Z1232 96),Z5339,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7091 u82 82),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3434,(R (R Z7520 u82 82) u89 89),Z3434,Z3434⟩,Z4268⟩⟩,⟨⟨⟨Z330,Z4476,Z330,Z330⟩,⟨Z1490,Z6541,Z1490,Z1490⟩,⟨Z2648,(R Z7221 u83 83),Z2648,Z2648⟩,⟨Z3739,(R (R Z7643 u85 85) u99 99),Z3739,Z3739⟩⟩,⟨⟨Z618,Z4658,Z618,Z618⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6804 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2984,(R (R Z7328 u75 75) u83 83),Z2984,Z2984⟩,⟨Z3994,(R Z7775 u99 99),Z3994,Z3994⟩⟩,⟨⟨Z1014,Z4945,Z1014,Z1014⟩,⟨Z1993,(R (R Z6983 u89 89) u99 99),Z1993,Z1993⟩,⟨(R Z3184 u54 54),(R Z7421 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4156⟩,⟨⟨Z1309,Z5531,Z1309,Z1309⟩,⟨(R u48 Z2243 48),(R Z7114 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3467,(R Z7545 u82 82),Z3467,Z3467⟩,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29971 ok29971)
