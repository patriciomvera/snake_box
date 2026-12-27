import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27703 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 112161125400592) (lf 2113540) (lf 2113540)) (node (lf 59926403915789) (lf 981871586225405968) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 1044909887320637448) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856721) (lf 111063962566726) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 1134996726765027356) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7600977385056530694184) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 81373390077966) (lf 119311307415701) (lf 119311307415701)) (lf 1056881)) (node (node (lf 32437673631771) (lf 900815593925050414) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9298140900131284402234) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 7453367392674450538516) (lf 8389369933) (lf 8389369933)) (lf 3162411)) (node (node (lf 1319071) (lf 1135017068199903304) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 8707502788712033533960) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355549880520) (lf 11006853156) (lf 136355549880520) (lf 136355549880520)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 734172511369134104) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743847) (lf 7527028270378879615000) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439695047) (lf 666609718852222988) (lf 122609439695047) (lf 122609439695047)) (node (lf 138555109834932) (lf 130857453863016) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 99516339658901) (lf 981874339568369694) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 9371756731943835041836) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 8560036925811680657422) (lf 14967038151) (lf 14967038151)) (lf 3482023)) (node (node (lf 837756402579759250) (lf 918833290969448500) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 81369363652628) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 10067329046) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 98967590576290) (lf 1135020366734786638) (lf 98967590576290) (lf 98967590576290)) (node (lf 128107668906121) (lf 7305586267904576503816) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639378441399271468) (lf 882796790993469478) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309935))) (node (node (node (lf 42333143932933) (lf 954852741401444376) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176731410574) (lf 9371729701549977747484) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 91268860657676) (lf 1712209) (lf 1712209)) (node (lf 2040041) (lf 1044946171204354122) (lf 2040041) (lf 2040041))) (node (node (lf 1252047979033116695) (lf 918826693899681832) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450027) (lf 9371927868729675431980) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885015) (lf 7453367389375915655182) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 121506572230797) (lf 927841589735833654) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 344097) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 84670582964250) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 57727112241161) (lf 1135026965952036954) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 7231871349203642138632) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826572574767) (lf 8781559997477323096102) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 1216014783430656015) (lf 837759151358033948) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686381) (lf 9371927859933582409756) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 129751768203276) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672121417788)) (node (node (lf 84628054252200188107210772) (lf 900827139401121836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 8043699249423435006004) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 90169885884436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359007)) (node (node (lf 105014032031895) (lf 1080966176089964602) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 747687700915863588) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539279)) (node (node (lf 128104447385737) (lf 774704900767711248) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 127552476479496) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913600174) (lf 1062957271447273514) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 89620666875920)))) (node (node (node (node (lf 872488965) (lf 116559171977232) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 981877083783626768) (lf 130304007577765) (lf 130304007577765)) (node (lf 61029271330891) (lf 8781695088973470040072) (lf 61029271330891) (lf 61029271330891)) (node (lf 9445818464107210014928) (lf 130855172161606) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639127) (lf 8043708250025619996712) (lf 12416639127) (lf 12416639127)) (node (lf 14832803989) (lf 693632413443768334) (lf 14832803989) (lf 14832803989)) (lf 3162371)) (node (node (lf 1270046982769180699) (lf 927837191689322542) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228243487) (lf 8043735292514105196622) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 8707773011286746021908) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 1368227) (lf 927853684363739212) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560181053094384680996) (lf 16040960235) (lf 16040960235)) (lf 3211625))) (node (node (node (lf 9740205152083120300036) (lf 774708756306296856) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 7453178237092054122508) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114800311) (lf 909834882371895364) (lf 17114800311) (lf 17114800311))) (node (node (lf 810733705035423890) (lf 1144003926154002462) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639145) (lf 7600896322462261133356) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 882783596853936142) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211529)) (node (node (lf 981886983952621714) (lf 954870335466537012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1056831) (lf 82468875280406) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 90170288537626) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 161631833489447) (lf 981901280086278228) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769480) (lf 84671522357256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639725) (lf 127554489745446) (lf 139104127639725) (lf 139104127639725)) (lf 3441009))) (node (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 7527109337371195686940) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 8781397853597086302220) (lf 5436465169) (lf 5436465169)) (lf 16712016089)) (node (node (lf 118209782161559) (lf 954870334661230632) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466222637210) (lf 9371765740242601426990) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 8781541969884674048014) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 1135007172595253302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 999457) (lf 1613893) (lf 1613893)) (node (lf 1056863) (lf 10335436826) (lf 1056863) (lf 1056863)) (lf 3162443)) (node (node (lf 101716168335525) (lf 1135039058432458864) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 8560036922513145774088) (lf 51132458688581) (lf 51132458688581)) (node (lf 1648386740299874350) (lf 8781695105466144456742) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3441021))) (node (node (node (lf 13825720463) (lf 918823944650850332) (lf 13825720463) (lf 13825720463)) (node (lf 33538661720085) (lf 7895981175048344272936) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 882782498282045452) (lf 6107603027) (lf 6107603027)) (lf 16980353213)) (node (node (lf 101715094462613) (lf 954857689941966892) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427466) (lf 91269397528596) (lf 122060556427466) (lf 122060556427466)) (lf 3490079)) (node (node (lf 122608365592731) (lf 1144016570873266234) (lf 122608365592731) (lf 122608365592731)) (node (lf 179226167328839) (lf 630578720125583368) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908841) (lf 11006197796) (lf 1908841) (lf 1908841)) (lf 3424597)) (node (node (lf 8560081976655523119240) (lf 963856087935844368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 882780299258789896) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 111058862293034) (lf 62129856946281) (lf 62129856946281)) (lf 92369915805712)))) (node (node (node (node (lf 1409392645) (lf 119857706909712) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 918836583665713168) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 639588115719241740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007699) (lf 129755928952906) (lf 1007699) (lf 1007699))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552431766) (lf 6862972516317008347180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106587207) (lf 7453223274187839537166) (lf 48934106587207) (lf 48934106587207)) (lf 3252619)) (node (node (lf 87421711769747) (lf 1080959579020197934) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 88519813513224) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 84672461881366) (lf 16980353237) (lf 16980353237)) (lf 3506477)) (node (node (lf 29139809902597) (lf 1080976071694614604) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 8559955857719852957704) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 909817292870205476) (lf 1941613) (lf 1941613)) (lf 3178861))) (node (node (node (lf 13423018121) (lf 810737553325326360) (lf 13423018121) (lf 13423018121)) (node (lf 131403519221903) (lf 7600815248872875294748) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 7231862344203410636812) (lf 131405532684431) (lf 131405532684431)) (node (lf 17047683254) (lf 8781695121958818873412) (lf 17047683254) (lf 17047683254))) (node (node (lf 954862087519273109) (lf 878297596123529256) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622745) (lf 7600977387255553949740) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 107761669537806) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 85837127537679366701088780) (lf 1080962877555081268) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 90162772344865) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 738675009471676442) (lf 8523603999) (lf 8523603999)) (lf 3195205)) (node (node (lf 95668787273890) (lf 981902377450422358) (lf 95668787273890) (lf 95668787273890)) (node (lf 1486237360290627659) (lf 7231862342004387381256) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104127393965) (lf 7453367402570055188518) (lf 139104127393965) (lf 139104127393965)) (lf 3424627))) (node (node (node (lf 112161730035853) (lf 756694358065217564) (lf 112161730035853) (lf 112161730035853)) (node (lf 7583703085) (lf 7822320292945868685340) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 909804095509184524) (lf 7583965257) (lf 7583965257)) (lf 68727731871803)) (node (node (lf 819742003801809042) (lf 1116985077504344104) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12752216218) (lf 9371765743541136310324) (lf 12752216218) (lf 12752216218)) (node (lf 9150562459341049888920) (lf 1071934784022396942) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 900827140340645946) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459208065542299652) (lf 891820483057057825) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827037) (lf 7453367395972985421850) (lf 1827037) (lf 1827037)) (lf 3293515)) (node (node (lf 128104984289447) (lf 1144052856904466556) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 882780298319052808) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 13288128554) (lf 140203907735759) (lf 140203907735759)) (lf 3359103))) (node (node (node (lf 9346855575561) (lf 954852741669879836) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 8043564134837543878696) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 909804096046317580) (lf 48933972369477) (lf 48933972369477)) (lf 14093889002892771967038)) (node (node (lf 101715094446217) (lf 981891932693938220) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 9371927874227233570870) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 8191210140627843104918) (lf 954873083104755784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570228418) (lf 6051171642093026263048) (lf 117661570228418) (lf 117661570228418)) (node (lf 66527500509225) (lf 90168141103140) (lf 66527500509225) (lf 66527500509225)) (lf 3490135)) (node (node (lf 32438747504683) (lf 774706000279355408) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 891787498513547272) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991730552880) (lf 129750560243754) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 95668450738192)))) (node (node (node (node (lf 4630683653) (lf 138549404860432) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 1144026463994478608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300559) (lf 81373255860236) (lf 114912858300559) (lf 114912858300559)) (node (lf 16711852213) (lf 15838576722) (lf 16711852213) (lf 16711852213))) (node (node (lf 86321931657363) (lf 918841536971112478) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 6862999537914772619308) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897046) (lf 91268994875406) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3326211)) (node (node (lf 120407060603027) (lf 1144009973803499566) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 1062926485121409036) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 111060741341206) (lf 16980353181) (lf 16980353181)) (lf 3424567)) (node (node (lf 99517413531813) (lf 1144026466477916236) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 6124994647185017716744) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 8781695104366632828964) (lf 68726792233005) (lf 68726792233005)) (lf 3342701))) (node (node (node (lf 15944059559941) (lf 900809545872900120) (lf 15944059559941) (lf 15944059559941)) (node (lf 131404458745999) (lf 7527046286976412385308) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 8560027917512914272268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1693423836756508760) (lf 1044943972181098566) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 47832447000599) (lf 878301994170105896) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 8043708252224643252268) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 127552879132686) (lf 5973286937) (lf 5973286937)) (lf 3375377)) (node (node (lf 86322065875085) (lf 1144021519816441908) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548473) (lf 891802890870751265) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 8781397861293667696666) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 26940786663461) (lf 1144031964036055126) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 8560027915313891016712) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135037413930401964) (lf 8707755006783841157158) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 783715955829489692) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 9371864809538799108124) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 107761535320076) (lf 14027448521) (lf 14027448521)) (lf 8255135803)) (node (node (lf 963870386419851410) (lf 810742501865848876) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124061) (lf 9371783757939645825076) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 82473304375316) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 86441664369572614550798358) (lf 954865386523361338) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 954875284611965122) (lf 8187953185) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810641) (lf 891797394118197274) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 97318121808009) (lf 783709901133381648) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 107761266884616) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 15838576682) (lf 140203773485231) (lf 140203773485231)) (lf 3473791))) (node (node (node (lf 82209907429036952849072136) (lf 981874339434151964) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058197) (lf 9371765736944066543656) (lf 12685058197) (lf 12685058197)) (node (lf 12544200349672429731908) (lf 1071933684510769164) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1153061708313116862)) (node (node (lf 7969822190145161576596) (lf 1144008874291871788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 127553281785876) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 270367) (lf 981894680869027912) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 7231763262812585050120) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 11006525476) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 1417261) (lf 900806791724777488) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8560199052099731406856) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107185) (lf 127556503011396) (lf 132507192107185) (lf 132507192107185)) (lf 102265520603152))))) (node (node (node (node (node (lf 1335443) (lf 112163272884240) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1080950779503951888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104534087) (lf 1062924286098554888) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057856689) (lf 13288226886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84672462880915) (lf 1135014318951071772) (lf 84672462880915) (lf 84672462880915)) (node (lf 1396149973103861798) (lf 7822338313941447966760) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14564368533) (lf 675618012249899022) (lf 14564368533) (lf 14564368533)) (lf 2105599)) (node (node (lf 50029859676187) (lf 900827139535339566) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 882786896328556564) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 1319069) (lf 1135017070347386952) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 8781289765007005958152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880488) (lf 7453367401470543560740) (lf 136355549880488) (lf 136355549880488)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 734173610880778264) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 7600815246673852039192) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 6051225687487578062860) (lf 131405532717255) (lf 131405532717255)) (node (lf 16644735156) (lf 15570255976) (lf 16644735156) (lf 16644735156))) (node (node (lf 117108525703317) (lf 981891931754414110) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 6863008545114027376684) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 8781397854696597929998) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 981871590655615122) (lf 918841538447507508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9371806279240076607646) (lf 88520618819604) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 7305793441184017317910) (lf 8523604059) (lf 8523604059)) (lf 3408193)) (node (node (lf 1368103) (lf 1135020368882270286) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 7453160220494521352200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091627) (lf 909818389160345638) (lf 139104396091627) (lf 139104396091627)) (lf 3342703))) (node (node (node (lf 42334217805837) (lf 954870333587488792) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 7527082315773431414812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 7453232280287582666764) (lf 5436465229) (lf 5436465229)) (node (lf 2040025) (lf 1071967769371230282) (lf 2040025) (lf 2040025))) (node (node (lf 100615582834835) (lf 918841537642201128) (lf 100615582834835) (lf 100615582834835)) (node (lf 67623924883483) (lf 7379508373079091216430) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 8707745986390446866446) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 103914386137229) (lf 963870386754863158) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 671777) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 107762474844186) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 57727112224777) (lf 1144034163059310682) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 7305658325498614562824) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856700463) (lf 909818392381833254) (lf 62129856700463) (lf 62129856700463)) (lf 3375485))) (node (node (node (lf 1216014783430770703) (lf 878304192388087836) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686377) (lf 6862963506918730334248) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360118984) (lf 130851279847436) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 14020102025498287898684)) (node (node (lf 84628054252200188107210760) (lf 918828892922937388) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 9371864822732938641460) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 7231862348601457147924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408159)) (node (node (lf 122606218076311) (lf 1116994973108994106) (lf 122606218076311) (lf 122606218076311)) (node (lf 47834058006599) (lf 76974940848136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 3277139)) (node (node (lf 128105521160329) (lf 810733698323546128) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 129751499767816) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788145326) (lf 1071964470836232234) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 107212852920336)))) (node (node (node (node (lf 1409359877) (lf 116561319460880) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 837764092583575568) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556239) (lf 8781713103371979554824) (lf 61028197556239) (lf 61028197556239)) (node (lf 9445818464107209818288) (lf 13288554566) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292327) (lf 9371873823335123632168) (lf 12819292327) (lf 12819292327)) (node (lf 14295802005) (lf 6125057700878335901710) (lf 14295802005) (lf 14295802005)) (lf 3195139)) (node (node (lf 1270064574955225115) (lf 954858789453594670) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341871) (lf 9371900865823608832078) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 909808496777183252) (lf 16980353243) (lf 16980353243)) (lf 3326251)) (node (node (lf 1351717) (lf 954875284275494988) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7231790284410349322248) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 8707755005684329529380) (lf 15906726091) (lf 15906726091)) (lf 3228009))) (node (node (node (lf 9740205152083657170948) (lf 878296495538143256) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 8707556834106585333772) (lf 131405532717199) (lf 131405532717199)) (node (lf 16711868599) (lf 8560199085085080240196) (lf 16711868599) (lf 16711868599))) (node (node (lf 954848893111279762) (lf 774711505823563816) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639129) (lf 7822257251347178405932) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 891790796242894862) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 1286173) (lf 963869287243235380) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 88520753037334) (lf 499745) (lf 499745)) (node (lf 6376054815) (lf 7453223280784909303834) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 161631833538599) (lf 1080980469741125716) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091597) (lf 129753513033766) (lf 139104396091597) (lf 139104396091597)) (lf 3457393))) (node (node (node (lf 11544002701) (lf 1134996726496591896) (lf 11544002701) (lf 11544002701)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9395585036) (lf 5436448841) (lf 5436448841)) (lf 69827377979483)) (node (node (lf 100615985488019) (lf 963862690173468712) (lf 100615985488019) (lf 100615985488019)) (node (lf 12752224443) (lf 8043618181331607306286) (lf 12752224443) (lf 12752224443)) (node (lf 16711885001) (lf 8560199055398266290190) (lf 16711885001) (lf 16711885001)) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 1319034) (lf 46734412161093) (lf 46734412161093)) (node (lf 761889) (lf 129752707727386) (lf 761889) (lf 761889)) (lf 3195211)) (node (node (lf 92919941079177) (lf 1144046257687216240) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 8707610875103090622472) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735787) (lf 8781713119864653971494) (lf 140203907735787) (lf 140203907735787)) (lf 3473789))) (node (node (node (lf 13825851535) (lf 918841536836894748) (lf 13825851535) (lf 13825851535)) (node (lf 1387141674337476644) (lf 8043555127638289121320) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 6107619411) (lf 8707745985290935238668) (lf 6107619411) (lf 6107619411)) (lf 1153060608667254972)) (node (node (lf 119307280507029) (lf 954870334929666092) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107373) (lf 9371783759039157452854) (lf 12685107373) (lf 12685107373)) (node (lf 122060556427418) (lf 747678907507195924) (lf 122060556427418) (lf 122060556427418)) (lf 3522847)) (node (node (lf 105014031999119) (lf 918844286085726280) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 8559919828922833928200) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 891802890870800420) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 8560118005452542083208) (lf 981870486713761808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724033677) (lf 8560172030501967134728) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279995991999184976) (lf 129749620506666) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 107213658325008)))) (node (node (node (node (lf 2483134469) (lf 119859854393360) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 927843783054671888) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 8707502790911056789516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 24831279186) (lf 130855440597066) (lf 24831279186) (lf 24831279186))) (node (node (lf 10182836931263069331460) (lf 837759151492251678) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 8560027918612425900046) (lf 52232641470535) (lf 52232641470535)) (lf 3260675)) (node (node (lf 102815008792731) (lf 1116988376039227438) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 738667307118895116) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 747680007018823702) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 1315075283132653572) (lf 1117004868713644108) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502125705) (lf 666607519828967432) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 1062939679261343780) (lf 68727060930637) (lf 68727060930637)) (lf 3195245))) (node (node (node (lf 13423149193) (lf 819744752580083736) (lf 13423149193) (lf 13423149193)) (node (lf 105015105872015) (lf 8043537106642709839900) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 7305649320498383061004) (lf 131406606491791) (lf 131406606491791)) (node (lf 16644751542) (lf 909835981883523142) (lf 16644751542) (lf 16644751542))) (node (node (lf 1237015) (lf 810740302842593320) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 108861181181966) (lf 8120901717) (lf 8120901717)) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 1135006073083625524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 11006148641) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 91269800181786) (lf 14967070935) (lf 14967070935)) (lf 3227973)) (node (node (lf 100066833784994) (lf 1117010366271782998) (lf 100066833784994) (lf 100066833784994)) (node (lf 181424653697099) (lf 7305649318299359805448) (lf 181424653697099) (lf 181424653697099)) (node (lf 1135039063399416012) (lf 8560172046994641551398) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3252619))) (node (node (node (lf 112161730035853) (lf 878294296783290396) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288670225) (lf 7600977378459460927516) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 76971317215244) (lf 5436416017) (lf 5436416017)) (lf 8523833435)) (node (node (lf 963857191877664914) (lf 1134999476013858856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548349) (lf 7527109350565335220276) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 8781695092272004923406) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 1302559) (lf 918836589504331834) (lf 1302559) (lf 1302559)) (node (lf 1459212463588810756) (lf 107757643005985) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827033) (lf 882790194863439898) (lf 1827033) (lf 1827033)) (lf 3342667)) (node (node (lf 101716168335497) (lf 702645106632753168) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 891787497708011528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735727) (lf 13556596778) (lf 140203907735727) (lf 140203907735727)) (lf 3383707))) (node (node (node (lf 82208726765350394861289480) (lf 954870333855924252) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 9371729708147047514152) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 8560199054298754662412) (lf 51132995625029) (lf 51132995625029)) (lf 17114718431)) (node (node (lf 119307280490633) (lf 1080958479508570156) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 7600977394952135344186) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 108861583835156) (lf 6241869909) (lf 6241869909)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 6124958618387998687240) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 107763145932836) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359067)) (node (node (lf 163830319906859) (lf 783713199668314128) (lf 163830319906859) (lf 163830319906859)) (node (lf 130305886822541) (lf 8560181037701221892104) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279994892218925104) (lf 108864805060676) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 107214061027344)))) (node (node (node (node (lf 4630814725) (lf 138551552344080) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877965025420) (lf 981897974504865808) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967751) (lf 7231790286609372577804) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980287669) (lf 15972810834) (lf 16980287669) (lf 16980287669))) (node (node (lf 99516071190675) (lf 927831144039825438) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 7527082324569524437036) (lf 3825639465) (lf 3825639465)) (node (lf 12617996333166656798742) (lf 7231871352502177021966) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3350935)) (node (node (lf 120409073885339) (lf 837768497676632116) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 738668406630522894) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 10067001366) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522871)) (node (node (lf 810742502202319010) (lf 981897979403911246) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119310502109321) (lf 675614713715015688) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441600868428) (lf 8781713118765142343716) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3211631))) (node (node (node (lf 24740957921293) (lf 900827138058944536) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 8043555121041219354652) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125297806) (lf 8707601870102859120652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693423836756377656) (lf 108859839103046) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 47832447049751) (lf 837761900606865448) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 129751902421006) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 103914386186389) (lf 837769597188259894) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548465) (lf 90165456699425) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 747682208726433818) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 31338833174565) (lf 1080983768276009050) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 8707601867903835865096) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399170220) (lf 8781541983078813581350) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473785))) (node (node (node (lf 43433863553039) (lf 810737553593761820) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 8043708243428550230044) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 108861046964236) (lf 16174948559) (lf 16174948559)) (lf 2072701)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 7600959377255090946100) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 84672327663636) (lf 67626072694811) (lf 67626072694811)) (lf 3440925)) (node (node (lf 86441664369572614550798350) (lf 963872585778118714) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112163609419970) (lf 5460866824533992112136) (lf 112163609419970) (lf 112163609419970)) (node (lf 1777873) (lf 891797396802551834) (lf 1777873) (lf 1777873)) (lf 3490125)) (node (node (lf 128104984289445) (lf 837753097467133968) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 108860778528776) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773255855) (lf 15972810794) (lf 140203773255855) (lf 140203773255855)) (lf 3539327))) (node (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12148056213) (lf 7527109343968265453608) (lf 12148056213) (lf 12148056213)) (node (lf 12544200349672429731860) (lf 8707908114877520871436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1056895)) (node (node (lf 7969822190145161576584) (lf 810743601377476654) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091037) (lf 7822347331036307374138) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 129752305074196) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 270365) (lf 981894683016511560) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 7305550239107557474312) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 127554355527716) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 24741897609229) (lf 918821190502694928) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 8707773004689676255240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 129755526299716) (lf 132507192074449) (lf 132507192074449)) (lf 107214866432016))))) (node (node (node (node (node (lf 1597587) (lf 113260637044752) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 1134993975837704208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556295) (lf 1071931485487513608) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057660081) (lf 127556637229126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8043699242826365239336) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 82472901722126) (lf 14832804037) (lf 14832804037)) (lf 2105597)) (node (node (lf 50031738724379) (lf 918829992434565166) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 8043735291414593568844) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 882786899012911124) (lf 8389369885) (lf 8389369885)) (lf 3244331)) (node (node (lf 1319065) (lf 1144024267454660680) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 6051198663690790535176) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033337000) (lf 8560172045895129923620) (lf 131957033337000) (lf 131957033337000)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 756694357796782104) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 7822176175558769311768) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 693631311247785996) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913170612) (lf 15838691436) (lf 16913170612) (lf 16913170612))) (node (node (lf 117110136316053) (lf 1080953531370700830) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 7600878308063751618604) (lf 8120639513) (lf 8120639513)) (node (lf 14967038103) (lf 747675611656667150) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 981886983952629915) (lf 927840490224205876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 738672804677034006) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 909809596288811030) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 30239724216359) (lf 1144027565989544014) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 8559964864919107715080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 111061815083046) (lf 132507057873069) (lf 132507057873069)) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 963859940656201752) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 7600869292068403839004) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 8560036924712169029644) (lf 5436465225) (lf 5436465225)) (node (lf 2039993) (lf 8781695125257353756746) (lf 2039993) (lf 2039993))) (node (node (lf 100615985504407) (lf 927833893154439208) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104751533025091610) (lf 8043591159733843034158) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 8781532962685419290638) (lf 14564368585) (lf 14564368585)) (lf 3326229)) (node (node (lf 121506572181645) (lf 981884785264377910) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1318994) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 108861986488346) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 89462576903014139050622984) (lf 1144034165206794330) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679437) (lf 7453232278088559411208) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 91267653058598) (lf 69826438094895) (lf 69826438094895)) (lf 3391869))) (node (node (node (lf 113811198828687) (lf 900809546141335580) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080961229026328744) (lf 7527046293573482151976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 50033618231379) (lf 9396240396) (lf 50033618231379) (lf 50033618231379)) (lf 16980484317)) (node (node (lf 84628054252200188107194376) (lf 918841537910636588) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 8043708256622689763380) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 8560027921910960783380) (lf 121510733373595) (lf 121510733373595)) (lf 3440927)) (node (node (lf 105014032031887) (lf 1135009371618508858) (lf 105014032031887) (lf 105014032031887)) (node (lf 179225630408775) (lf 7231754255613330292744) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925283) (lf 7231871364596804927524) (lf 1925283) (lf 1925283)) (lf 3342675)) (node (node (lf 6789194545579406164104) (lf 837755296490422288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629963) (lf 130851011411976) (lf 130306960629963) (lf 130306960629963)) (node (lf 1144045712696787118) (lf 1062958370958917674) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 89620801110032)))) (node (node (node (node (lf 2483101701) (lf 117658683621392) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 1144008871808172048) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 6051171644292049518604) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464106941382832) (lf 13556662346) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292311) (lf 8043735271623384268840) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573102740) (lf 738668407033200654) (lf 990910679573102740) (lf 990910679573102740)) (lf 3219847)) (node (node (lf 1270064576834273307) (lf 963865988708352046) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 9371927890719907987540) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1044916484390404116) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 29140078370853) (lf 981896879892283468) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 7305577260705321746440) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 909817290185850916) (lf 16040943819) (lf 16040943819)) (lf 3309929))) (node (node (node (lf 110512261243017) (lf 783715955561054232) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 6346436651858344083484) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 693631316616495116) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114521783) (lf 909834885056249924) (lf 17114521783) (lf 17114521783))) (node (node (lf 954862087250813074) (lf 878296496611885096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622839) (lf 7896044227642150830124) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 909805195020812302) (lf 5973401685) (lf 5973401685)) (lf 3178765)) (node (node (lf 15944730714125) (lf 981883685752750132) (lf 15944730714125) (lf 15944730714125)) (node (lf 466977) (lf 738675003700289562) (lf 466977) (lf 466977)) (node (lf 8523604047) (lf 738675006787321882) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 100617059377319) (lf 1117009266760155220) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 738665108498317320) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 130853024677926) (lf 139104396091565) (lf 139104396091565)) (lf 3482023))) (node (node (node (lf 13691486349) (lf 1144003925751349272) (lf 13691486349) (lf 13691486349)) (node (lf 3288703017) (lf 8043618171436002656284) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 882782497342308364) (lf 7583965261) (lf 7583965261)) (lf 69827377979451)) (node (node (lf 118208171532435) (lf 981877088682983464) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466222637210) (lf 9371864819434403758126) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 8707773007988211138574) (lf 14564270233) (lf 14564270233)) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 1144021519950659638) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412128261) (lf 1056890) (lf 46734412128261) (lf 46734412128261)) (node (lf 729121) (lf 130852219371546) (lf 729121) (lf 729121)) (lf 3244363)) (node (node (lf 128104447402149) (lf 1135043456478969976) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 8781397851398063046664) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 1071947978967466022) (lf 132507192090831) (lf 132507192090831)) (lf 3506557))) (node (node (node (lf 113261375897743) (lf 927831143905607708) (lf 113261375897743) (lf 113261375897743)) (node (lf 1387141674337476628) (lf 9371720700947792756776) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1522266157846528083) (lf 882782500966400012) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14093889002893577273406)) (node (node (lf 101715094462601) (lf 963864889196724268) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107357) (lf 9371864823832450269238) (lf 12685107357) (lf 12685107357)) (node (lf 120960977551514) (lf 8560036929110215540756) (lf 120960977551514) (lf 120960977551514)) (lf 3178789)) (node (node (lf 122606218043535) (lf 918844288233209928) (lf 122606218043535) (lf 122606218043535)) (node (lf 113263121064130) (lf 8707493781512778776584) (lf 113263121064130) (lf 113263121064130)) (node (lf 66528037642281) (lf 1044925280483098660) (lf 66528037642281) (lf 66528037642281)) (lf 3408215)) (node (node (lf 8560118009301034123400) (lf 1144000075715018768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323533) (lf 8707745983091911983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184944) (lf 8187953194) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 94568939094032)))) (node (node (node (node (lf 4630618117) (lf 131952334995472) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 981886979388424208) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 8781289767206029213708) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582613) (lf 13556990026) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182981059645284720644) (lf 878304192522305566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 7600842279266732589100) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 8707601871202370748430) (lf 47834326425623) (lf 47834326425623)) (lf 3293443)) (node (node (lf 120407194837147) (lf 1135002774548742190) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 882782497342234636) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 10066673686) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 1315079681179164676) (lf 1135019267223158860) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595147913) (lf 5682272789415183171592) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 90168141430820) (lf 68727060930605) (lf 68727060930605)) (lf 3244397))) (node (node (node (lf 109962438312073) (lf 837759151089598488) (lf 109962438312073) (lf 109962438312073)) (node (lf 131404458746023) (lf 6641602571436743295004) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 7453223273088327909388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17047404726) (lf 8560199086184591867974) (lf 17047404726) (lf 17047404726))) (node (node (lf 30238650343447) (lf 878300894658461736) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 7822347323339725979692) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 111060204470286) (lf 5973385241) (lf 5973385241)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 1135014320561684532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 11006910500) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 7453232287984164061210) (lf 14967070927) (lf 14967070927)) (lf 3260741)) (node (node (lf 100067236438178) (lf 1135024764781297750) (lf 100067236438178) (lf 100067236438178)) (node (lf 181425459003467) (lf 7453223270889304653832) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135039063399415980) (lf 8781532975879558823974) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408249))) (node (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 7822338307344378200092) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1071933684510441484) (lf 7583965201) (lf 7583965201)) (lf 8523833403)) (node (node (lf 963870386017198226) (lf 1144006675268616232) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094124085) (lf 7600896326860307644468) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 8781713106670514438158) (lf 52232909905995) (lf 52232909905995)) (lf 3293467)) (node (node (lf 17044242358287) (lf 918841538850160698) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857246212) (lf 111059332120650) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827025) (lf 882790197547794458) (lf 1827025) (lf 1827025)) (lf 3391821)) (node (node (lf 128105521160359) (lf 711652306021711888) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 909801896485928968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507191861423) (lf 671786) (lf 132507191861423) (lf 132507191861423)) (lf 3408255))) (node (node (node (lf 82209907356971112272592904) (lf 963859940924637212) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622741) (lf 7896017203845363302440) (lf 12416622741) (lf 12416622741)) (node (lf 46734814781461) (lf 8707773006888699510796) (lf 46734814781461) (lf 46734814781461)) (lf 17114718399)) (node (node (lf 6789122479188201341064) (lf 1116987276527599660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 7822338323837052616762) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 111060607123476) (lf 6241869901) (lf 6241869901)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 963880282359513160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 639585916695986184) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551554600) (lf 108862657576996) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391835)) (node (node (lf 163831125213227) (lf 810734797835190288) (lf 163831125213227) (lf 163831125213227)) (node (lf 130306960629901) (lf 8707754990291166740488) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192107241) (lf 111063828348996) (lf 132507192107241) (lf 132507192107241)) (lf 98966985670672)))) (node (node (node (node (lf 1122313) (lf 139648916504592) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 7379400274593406222360) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858267791) (lf 7453151215494289850380) (lf 114912858267791) (lf 114912858267791)) (node (lf 16913465556) (lf 999506) (lf 16913465556) (lf 16913465556))) (node (node (lf 117108257235091) (lf 927848736225869854) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 7600869300864496861228) (lf 3825639449) (lf 3825639449)) (node (lf 14564384967) (lf 7305658328797149446158) (lf 14564384967) (lf 14564384967)) (lf 3416479)) (node (node (lf 120407194820755) (lf 900818892459933748) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819226783) (lf 738668412871671822) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 127553416003606) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 94569275629730) (lf 981897981551394894) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595131529) (lf 82472499068936) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441600868396) (lf 1062939680201080868) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3244399))) (node (node (node (lf 42333143965709) (lf 918823944382414872) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731410598) (lf 9371720694350722990108) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125265038) (lf 8781388846397831544844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070709319761976) (lf 8707908146763358076998) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1252030385236410391) (lf 900812295390167080) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624059232299) (lf 9371900847131911159852) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384981) (lf 130851414065166) (lf 14564384981) (lf 14564384981)) (lf 3440913)) (node (node (lf 121506572230805) (lf 900819991971561526) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515697) (lf 1062939679260966945) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 10335109146) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 22542605918217) (lf 1117012565295038554) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 8781388844198808289288) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 909818389697478694) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 43433863667727) (lf 878300893853155356) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 9371873816738053865500) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 111060070252556) (lf 14027432137) (lf 14027432137)) (lf 14020102025499227553884)) (node (node (lf 13745439023113) (lf 837764099630121004) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 7896107282434980642868) (lf 4094074925) (lf 4094074925)) (node (lf 67626072629275) (lf 8707556838504631844884) (lf 67626072629275) (lf 67626072629275)) (lf 3473693)) (node (node (lf 86441664369572614550765582) (lf 981886984287633466) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561655931074) (lf 5682227753418909384712) (lf 116561655931074) (lf 116561655931074)) (node (lf 1777825) (lf 84670583291930) (lf 1777825) (lf 1777825)) (lf 3359055)) (node (node (lf 101716168319113) (lf 711654505045000208) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 111059801817096) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374734) (lf 999466) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 89620398407696))) (node (node (node (lf 10134659219) (lf 1080953531236483100) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163456660) (lf 7600896320263237877800) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544200349672429617172) (lf 8781713105571002810380) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1056893)) (node (node (lf 7969822190145161560200) (lf 819750800632234030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 8043735281518988918842) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 130851816718356) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 270361) (lf 1080973872671359048) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 7453124191697502322696) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 129753378816036) (lf 132506789159081) (lf 132506789159081)) (lf 3440993)) (node (node (lf 59926403964965) (lf 954849988058529808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 8781559980984648679432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 130855037943876) (lf 132507192074417) (lf 132507192074417)) (lf 109962102112272))))) (node (node (node (node (node (lf 13020446866) (lf 113262784528400) (lf 13020446866) (lf 13020446866)) (node (lf 97318390243469) (lf 963862685005709328) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 8707908112678497615880) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789224625) (lf 129755660517446) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15944596496389) (lf 756694358199435294) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639143) (lf 9371864816135868874792) (lf 12416639143) (lf 12416639143)) (node (lf 121510330671253) (lf 84671925010446) (lf 121510330671253) (lf 121510330671253)) (lf 2105585)) (node (node (lf 50031738740763) (lf 918841538044854318) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 8560199058696801173524) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 119310502125765) (lf 6124985639985762959368) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355079848104) (lf 8707745998485074772004) (lf 136355079848104) (lf 136355079848104)) (lf 3178857))) (node (node (node (lf 9740205143287027277828) (lf 878294296514854936) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049810447) (lf 7895963151853741735960) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491851) (lf 84671790792716) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114800343) (lf 15972909166) (lf 17114800343) (lf 17114800343))) (node (node (lf 117110136348821) (lf 1134996726899245086) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9371765739143089799212) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 9529802766) (lf 14430036119) (lf 14430036119)) (lf 3178761)) (node (node (lf 981886983818403986) (lf 954862087988478004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516129) (lf 882787994900373526) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 1044917583902031894) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 161631296618535) (lf 981901277938794580) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262138234951729288) (lf 675614719083724808) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 11140743206) (lf 139104127639757) (lf 139104127639757)) (lf 3408241))) (node (node (node (lf 9887797121271134789636) (lf 981874339165716504) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719405) (lf 8043591149838238384156) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 8707610877302113878028) (lf 7583965263) (lf 7583965263)) (node (lf 16712016089) (lf 8781713156148537688168) (lf 16712016089) (lf 16712016089))) (node (node (lf 118208171548823) (lf 954855490918711336) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 9371756733043346669614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 8560181040999756775438) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 121508719730837) (lf 1080963977066709046) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 2105426) (lf 1663171) (lf 1663171)) (node (lf 778329) (lf 111061009776666) (lf 778329) (lf 778329)) (lf 3424585)) (node (node (lf 97318121824421) (lf 1117024659922944112) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 747672310437429256) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648379043718479918) (lf 8707908129171172032550) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3416479))) (node (node (node (lf 11678236815) (lf 900827138327379996) (lf 11678236815) (lf 11678236815)) (node (lf 1482805) (lf 7600833269868454576168) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7453367388276404027404) (lf 5839167571) (lf 5839167571)) (lf 16980484285)) (node (node (lf 84122774184073) (lf 927836092177694764) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 9371873829932193398836) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 738671710936793108) (lf 122610245001371) (lf 122610245001371)) (lf 3473695)) (node (node (lf 122606218076303) (lf 1135014320964337722) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167279687) (lf 7305541231908302716936) (lf 179226167279687) (lf 179226167279687)) (node (lf 15705063586) (lf 8781397866791225835556) (lf 15705063586) (lf 15705063586)) (lf 3391829)) (node (node (lf 8560118009301034123428) (lf 954848888546885648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 9127804936) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 1062960569982205994) (lf 1974385) (lf 1974385)) (lf 107212987154448)))) (node (node (node (node (lf 4630585349) (lf 117660831105040) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 981883680853491728) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 6124958620587021942796) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818463007429755056) (lf 127556905664586) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46731190509573) (lf 810737553727979550) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282290327) (lf 9371927866530652176424) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 7305649321597894688782) (lf 1761367) (lf 1761367)) (lf 3227907)) (node (node (lf 1270064576834289691) (lf 981880387217866798) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 9127862280) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1062930884108058644) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 24741763391493) (lf 981896882039767116) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614601) (lf 666607517144612872) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723322570) (lf 8707773020082839044132) (lf 130857723322570) (lf 130857723322570)) (lf 3342697))) (node (node (node (lf 11275534473) (lf 878297595049787416) (lf 11275534473) (lf 11275534473)) (node (lf 131403519221927) (lf 7527028272577902870556) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 90169349013516) (lf 122609439662223) (lf 122609439662223)) (node (lf 17047683286) (lf 107760327475268) (lf 17047683286) (lf 17047683286))) (node (node (lf 954862087519248530) (lf 783718705078321192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622761) (lf 8043618180232095678508) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1062927584633110542) (lf 5973401673) (lf 5973401673)) (lf 3244301)) (node (node (lf 85835946946058649289785356) (lf 981891933230809140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 10335821850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 8707601877799440515098) (lf 6375989279) (lf 6375989279)) (lf 3178821)) (node (node (lf 819750800968704162) (lf 1135023665269669972) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 50033081294923) (lf 90169080578056) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057627309) (lf 11141070886) (lf 132507057627309) (lf 132507057627309)) (lf 3506545))) (node (node (node (lf 13691617421) (lf 734173611149213724) (lf 13691617421) (lf 13691617421)) (node (lf 3288702993) (lf 8855274910680699322396) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 891789696731267084) (lf 5436448785) (lf 5436448785)) (lf 8389615675)) (node (node (lf 118209782210711) (lf 1080956280485314600) (lf 118209782210711) (lf 118209782210711)) (node (lf 12617998490) (lf 9371900848231422787630) (lf 12617998490) (lf 12617998490)) (node (lf 16711884953) (lf 8781559984283183562766) (lf 16711884953) (lf 16711884953)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 900822190994817082) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857270853) (lf 2105466) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 10335764506) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260747)) (node (node (lf 97318121824393) (lf 1144052854756982908) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9127149576) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192090799) (lf 13153894442) (lf 132507192090799) (lf 132507192090799)) (lf 3539325))) (node (node (node (lf 113261375897743) (lf 927848736091652124) (lf 113261375897743) (lf 113261375897743)) (node (lf 11363464596172608667668) (lf 6715398561528040243240) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 8707754992490189996044) (lf 1744981) (lf 1744981)) (lf 115457138711704186097745982)) (node (node (lf 119307280507017) (lf 981879287706239020) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091067) (lf 9371873831031705026614) (lf 16980091067) (lf 16980091067)) (node (lf 122060489179290) (lf 9932455956) (lf 122060489179290) (lf 122060489179290)) (lf 3227941)) (node (node (lf 7010483411371519295630) (lf 927851485340483656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117661167575234) (lf 5534662808028219293704) (lf 117661167575234) (lf 117661167575234)) (node (lf 62129453998121) (lf 1071946878649974820) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)) (node (node (lf 8560118009301034107016) (lf 756691601501437968) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629957) (lf 8781532959386884407304) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991998988336) (lf 1071986461069115434) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 107213926793232)))) (node (node (node (node (lf 2483200005) (lf 136350381572112) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877965025444) (lf 981896874993221648) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405666967755) (lf 5682263784414951669772) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980582581) (lf 15570108498) (lf 16980582581) (lf 16980582581))) (node (node (lf 10182981059645553156100) (lf 918823944785068062) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655849) (lf 9371729710346070769708) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 8781388847497343172622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3318163)) (node (node (lf 102814874558611) (lf 1135014320159031342) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 882782501436162060) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 107762206408726) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 1315079681447600132) (lf 1135019269370642508) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107132035269) (lf 6051207670890045292552) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 8707908128071660404772) (lf 62129722466349) (lf 62129722466349)) (lf 3309933))) (node (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 6862963500321660567580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 738667310205927436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 909835984567877702) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 819747502097350696) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 7896134299634698403884) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9530130446) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 85837127663781805736230924) (lf 1144013272338382900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 882795691481792545) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 747682206042079258) (lf 17114587355) (lf 17114587355)) (lf 3293509)) (node (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 181425459019851) (lf 738665111182671880) (lf 181425459019851) (lf 181425459019851)) (node (lf 1080994218401956012) (lf 8560181054193896308774) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 878296495806578716) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 8043699236229295472668) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 76974001569804) (lf 14027448525) (lf 14027448525)) (lf 69827243499579)) (node (node (lf 963870386419859607) (lf 783720904101576748) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124077) (lf 8043618184630142189620) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 1071934784827932686) (lf 67626072694859) (lf 67626072694859)) (lf 3375389)) (node (node (lf 52228882915351) (lf 927843788759089210) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 129749620506657) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 7453376403172240179226) (lf 1810649) (lf 1810649)) (lf 3440973)) (node (node (lf 128104447402121) (lf 774702701744422928) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 1044909887320309768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485263) (lf 15570108458) (lf 140203773485263) (lf 140203773485263)) (lf 3441023))) (node (node (node (lf 82209907429036952849072140) (lf 963877533110681628) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9371756729744811786280) (lf 12685058213) (lf 12685058213)) (node (lf 48933972254741) (lf 1062926485121810444) (lf 48933972254741) (lf 48933972254741)) (lf 17114587327)) (node (node (lf 7969714099905612644488) (lf 1135001675037114412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12684992669) (lf 8043699252721969889338) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 9932783636) (lf 8389369947) (lf 8389369947)) (lf 3162407)) (node (node (lf 1318945) (lf 963880284506996808) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 78074452492296) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843598065704) (lf 111061680865316) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3318163)) (node (node (lf 163831125229611) (lf 837756396002066448) (lf 163831125229611) (lf 163831125229611)) (node (lf 8707854109071898132676) (lf 8781541966586139164680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 13154009156) (lf 132507192107217) (lf 132507192107217)) (lf 107214463729680)))) (node (node (node (node (lf 22541666230281) (lf 139651063988240) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 6346436649659320827928) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 8707529812508821061644) (lf 131405666967695) (lf 131405666967695)) (node (lf 16913465524) (lf 129757942218856) (lf 16913465524) (lf 16913465524))) (node (node (lf 99516339626131) (lf 963859941058854942) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 8043591158634331406380) (lf 8120639541) (lf 8120639541)) (node (lf 14564384919) (lf 7453232281387094294542) (lf 14564384919) (lf 14564384919)) (lf 3449251)) (node (node (lf 120409073901723) (lf 900827139937992756) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 882783596853862414) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 130851950936086) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 98967322140834) (lf 1080977171206242382) (lf 98967322140834) (lf 98967322140834)) (node (lf 128107132035209) (lf 7231799291609604079624) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639371844329504812) (lf 11140415526) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 927831143637172248) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071953480082833550) (lf 8855220867485170778140) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092016033906830) (lf 738667312890281996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070709319761976) (lf 8781695123058330501190) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1252047979033067543) (lf 900827139132686376) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638576050203) (lf 9371909854331165917228) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 9530458126) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 103914386186381) (lf 900827140072210486) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 882796790993436705) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 1062934181702877210) (lf 14967038111) (lf 14967038111)) (lf 3227975)) (node (node (lf 57727112241189) (lf 1135026963804553306) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 91268592222216) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826572574799) (lf 8707773021182350671910) (lf 69826572574799) (lf 69826572574799)) (lf 3187075))) (node (node (node (lf 1215997190170869775) (lf 819744752848519196) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879686313) (lf 8043735265026314502172) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 9395912716) (lf 16174948557) (lf 16174948557)) (lf 14020102025499227422780)) (node (node (lf 84628054144109948558278664) (lf 900814494413422636) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094074909) (lf 7600977391653600460852) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 6125057704176870785044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077)) (node (node (lf 87421577519247) (lf 981891933633462330) (lf 87421577519247) (lf 87421577519247)) (node (lf 116561924366530) (lf 6051162634893771505672) (lf 116561924366530) (lf 116561924366530)) (node (lf 1712289) (lf 1062934182642941978) (lf 1712289) (lf 1712289)) (lf 3457359)) (node (node (lf 128105521160357) (lf 756690501989793808) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849541) (lf 9127477256) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788374702) (lf 909834881834975274) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 107212584452112))) (node (node (node (lf 10403094675) (lf 1116982328255512604) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9371783751342576058408) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 1062926486061547532) (lf 14564368581) (lf 14564368581)) (lf 1056889)) (node (node (lf 1269787) (lf 837765199141748782) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 8855419042361449857082) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 9933111316) (lf 6241820701) (lf 6241820701)) (lf 3424553)) (node (node (lf 270353) (lf 1117002669690388552) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 8559928836122088685576) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835670185) (lf 130852890460196) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 59926403964941) (lf 963857187447488528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 909801899707416584) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 13154336836) (lf 132507191877809) (lf 132507191877809)) (lf 109964249595920))))))
set_option maxRecDepth 524288 in
private def p27703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61407e40f7830a03da07cc18501f106c60c481b0877b0d1c1de43c1868e0f020d9c189036506be0c481ae833b061c0ce419b830e066a0d0c187034105ce0c081728cf31a0c33c466b8d0a19aa784c3431e113b660c28f549dab143476c478585ee3b5237fc7b90dfd1cae197854f0f0a1caa390c721065d1cb6197872d0e553dce0af8068887f10c41b844398102057c0944243887e155421c423f847e0cd41214f71868e159a7b7c01b1ed11a4e34980009e2b3c541b246b78eee1ada3cec79d0e7d1d363a681aa8f3b1ecc3ce4b4f89ba0eda5a3cb4f0c222d1a34ac0010d2a1bea7b6c01303253dae24a8f6986d21cf6000873d0f821a2a7b3c15f00dd3d963a585c90f371f043cd4f639d2606aa580caff0b2a2c027b0c37906a139ce73981f49cfb004402246b582aa018c2aec0011cfa1ad212ac68104aa15bc2f941518aba155c1798150874f1d443d043a5874a156c1d34f5f85f619aa7aec45d0a1215822f8c6810be13d6e12585ee9eb3060c0a84f5785ce1982375c4f70cfa14940bc82db0ca2041c18086eb0cc13d5606482ab1e890fee2a8855507f53d4e25f853b08b215827a8c5890bc93d3e2bc857b00650f5e1a5844b07ad1afe2a786bf02b93d360838f4b8ca2353a7a4c17b05b204140994f4782f60b8c01d813689fb19f427e86629e8b130c07c4f4384423ab237ec6fd03513c7678e83529e83022c27f86d89e7f1ebc360c7830d813cf612b845500ed3cde2828f291e6e198a79dc34507160d6a31fc17d054a12ec07086cf0c7d3ce628282e70cc604cc79bc7cd0dbf1e0c36f46eb8f9e056c352c6a50dd53aae75585f29e6b0b0c0fa49ed9e6a27b40218a0c9e6b00f401f8a3c8db305f436c46cd8f721b32799c07f000d1c96392832e9e6305f4072807b0d9a1ee435e471b8d4a1c6a797c17b0206149453cca7902691ef6152863b01ca1b3e3de87830d9d3cb612585f29e57032475c4f2985ce04da3bcc54f00ee1a843bf46bf8dc21de2350c6a10d7d1e963d286e18fa61b821afc34306bd1b6607286d9026d3c9e0e5819e9e4b16040f3419f830e067a791c0a70c393c862a7863f0d3e1df2784c39d06b5065678481949d8f05ec7634f1f86a23c7678481929e37029c13e46d98db21f1c36547ab8d421eaa78cc081000d3c5e1b38f1586a63c4e397873a9e23095c22a85f29e1f0b843314f0d8f6a1f163e387c49e17006c1aa87390dea065a784c6f30e6f1ddc39b4f079d5e1ed23b1c0010ec61e7c3494f0581ba3c0e000802b0d4e1a22748c0290dee1a9e3df86a68dfb1bf474883669e031a0c2a085609dff0cbc31e869f0e490dc61a283709dfb29e409b4117822e001a388c2d70e211e062a7878108f93be62a78ef90cd93bee2a78eb11df33b3c3bc4ed985e6060c04f811902991c560c1850d1db11a7634e871504dd3bce18b8ef29def0c7c77ac3170c693bce12d81ad04753bc676886708fa31f443e987c29ddf060c176830f06811ede18b87b69c970cf41998e4a9ddb096410d4ed98a6a158274ec223034e393c74e43b98686116429a8ee91db215841dc84c506bd183e34384610c1d3bae343860e9dd3141c284835e9dcf01fc05447238e460cba772c5e90b8d1c2e3858e9106c93b8e11181a69db3116476c85609dc312841d44edf85d20b2a76ec34306b93b46768832e9db7061c0c481e4836b06240da4ed9870e10da3c2c6a50f091ede0d682908d3f1a7c3db4a798a9e1b643e3877a94df29e41858a6e8e1b1f1c3864ed78b1a159a76ac1830a2e01240a747818ef61d9e3e387668d471a8c3c0854e8e2313ec2cb820507ae1c443adc7830eb53b4e1978eb11da31c84767c7d30fa136566ca84d91b213b363e387148da31ecc3684ecb861e0c543184ec984be0bc40cc82149d8f04dc13786db0e2f1ee438b40f5830a03d20b7c18102dd3b1636f832f0d461ca2761c30f05913b061a280069d7f0d0c0034ebd81523af405747078da61e7c3834ebd89923ae275dc3c5076503ee0c284cd01f53ae60c280fa8d671acc3e0874a9d6f018c759873e9d6b1be43a54c6786860d1c6334eb38f661ad2346c3650e7a1a343a583b28ce319ec29686709d6319ec3384eaf8f8e1b62756c6810be23aae19787ab0f5a1c9a3b5c7d30ed51d763e9875c9d531c043c8c7bf0f2139ce73983b49d4f088c752ce7b0e0607ca751c27b03411b263cf86c88e9b1d341b247438eee1d0a750ce7f076d3a7e74c81f68d1f1a3c0004e9d844607da74dc6ed0ded1a6e34d870a9d331c2434bc0010d2b1a5c34a4e97876e39cc0fb4e958d361bf2749c6fd06d23a4634d87449d1f1f04359474d8e861ddc37d47058f661d32348c70503261a4437746f58d361bd2746c34707c60d7a745c1971d131bb43804e5d800239740cb4e878f3e1d8a742c22503e53a0e0968011012d1bb63df86ec8d5b1efc3564e81876a39fe000874d1cfb1ecc3474e7b8df2069a73cc01b032539de3a883b69ceb399c1a84e738e121d463bb87509ce30f2c1da4e6f876e39b61b48e6b9ca61d2a734c3b506aa399e3a4872f8f7e1cba732c01906a9398e13f81aa9cc3065472fc0011cbb1bb43df86889cb704b40234e598aca158c0034e5787960d5272ac70903ed394e3e0873c9ca31ecc3824e4f8e061be63e086f89c9b08940fb4e4b831208ea724c36b0745) (q (ReplayFast.packedGroup 6 0x425e1f9835aa12b17d48489093863e1772848c5f50bc1404e2fa85b683ab075414381b2968f2d1c8094f9b968e3e6a7d7cb471f5d060e5a381829ebb2d1c7ae4f53968e3d4a1dccb4707711c565a387149ddf2d1c7774561968e15821a0cb4706810b461618cda859f0b3c19882d0a11f1bb40c94195803606541a9508d839606ca845c3e31e11422614781b2a10f129c1b8508591a6233c2ca88aa9df314c41868ef8a1073b3c3375081826a3c4483fc6a10db941f631e85f10f561eea83dc2c303ed41e60db81a6a0ef122c76e50759ef6003472f507389ba0b0c74b507183fe3ef2837c0f9006141b600d8350a0d71a7c3945069827201fc057506783ee006c74c506583ee1adc031506387c60efa798c0211e614186203868ca0bf00647d48352a0bb129c1b7505b861a19b282cc1cb006929e60bd82e3008629e282bc6a10dcd41560df81a6a0a7072c0ce505186a21cbc3804f1f80363c7a827ce950f1d401e0db9006a09b16242b34fbd9f7a0eca825c8cf11aa17044575049923216fc4885047868a41160c48566a087032c0b846878d0e3cfc7884e779cee1c22820cecf1d6106a634a81a8a07f1aac3a2503d851e06d281dc7ab0fb140e60e581b0a06f006c1bc8f1ea06b162c1f483bea067162c1df50318f9a198a817c065205140b617b821aa05709743055029863a05ca813c02d056a03f2812c3871db9408e39e8364a0430dcc2c2501f880a0eca80ec4051ed1406e0b2823300dd406674c81f4a02f1abc347501583c20e547f7819d06da09847e44fa183f23e82809c2f104b20d02801d00303e5404674c81f2a01f3fdc131835b08be3baa806c3cf07963162805c4c901f14026130860aa00f099c0cf500582a60302801c1f90339400622d836c9fff07340d84ffd9da219ba7fdc3811f053fe638283b49fef183c131826103393fd600c8fa91cc9077e0ef8ff384e6067a7f8c1ff00893fbe0f083950b093fb61e2835e9f7b3ef43a94feb8d361e8a7f4c00f0d1d3f9e3478fcd0e0a3ca27f2cfe5001e002c6714fe5976200645c2441b88363eea7f1ce5f03253f6e7ed804c9fc30e341b64f0f880e3c3a7efce5103e93c3e78783649fbb00646704fdb85ee085a7ecc46f1faf3ea41aa4f2986e63ca27eac461098a0e8a7e9c1bf16d53f463768f7a9f9f07fc6174fcd9f520d427e5c00b0d253f2622d860a9f8f17a42ba4fc583a206c20c1c123030605042b046b78d6e1c227e1c39d1db93f061b8836f07fe0dcc7dfce7507653ef634d81f29f770e141b64fb987120db27bdc1bd1ef53ede11381f29f6b003434b4fb38ebe153a7d8c38906dd3ebe76e835b097a143c2b04fad9cce0eca7d5c01b001a2f027d4c72f00013e9e00886969f4b088c0f94fa386fa0d9a7cfc1f91f3e3e860db819c9f3f0f142cb835b06e615d27cec1cb033539b62038e6d07653e6e79381cb04ee06c40d9831706813e6606e800b017f02fc7cbc6c90d253e5600586989f27057c0334f91827e012a7c7c2730392067a7c6c4cf01593e2e28c82fb1eb11ed63da87c50cbd08be1178f89838e06c27c3c3f106bd3e1600586969f070f2c00783509f0301c40224f7f83fa3df2794cf2906d939961e584751cc93df60e18f7b801a064a7bcc48f1eef0ffc1b84f399e72064a7bac1b703613d7e35887089eb708dc0d84f49836a06cc10f81b71e913d5e10f81b49eab0ffc1b64f498d2207ca7a0c1f31e7306dc10f81b09e6f0d0c2b3459b8cb6179c2cd4f2f83fe0f3c2d04f2d868a061c78c4f2987fe0eca787c3b31dfb0dcc1e2835a9d8f1a2c72983668fa7061c2b347c780fe04e409347c18bde1eac2a747bf89160d7a3dec17b1df91c4612887108f7305ec79b47b785be3b1a3d9c67f0f791ec627c8f2e8f5b0aa43db479f896a3d023cac17b1e711e263408f5a8c7f19fc31f43d789f60f5a3c3c67d1ead1e0e33f8f0e8eef1a04796477182f63ca231ec67f0c7918e633f8638826b05ec09a413382f604ca097c17b025d04c60bd8130826f05ec09b466d8cf619b2337c67b0cdd01ce0bf807280eb05fc03a463b8cfe18ea03dc17f00f501de0bf80768bdb1a042f645eb8d0217aa2f9c6810be503960be80e481bf05f406f40e182fa0382071c17d01c5197e33e865e8cc719f4331465d8cfa1972330c67d0cc117be34085ee8e3f1e0c3b846e98f061ba234cc71f0d311b1638f86c48d571c7c35546d58eee1b52358c7770d611d7e3d6875e8eb31eb43ac47138f5a1c4a387c7ad0e1d184e3dc86128edf1ee43b747698f721da23a3c7b90e8d1c663dc87188eeb1f1c3ba47558f8e1d5238ec7c70e391dce3e987728da71e7c36946c38f3e1b0a3bfc7b30f291abe3d986ae8efb1f043c446a98f821aa23bdc7bf0f0d184e3d886128a9f1dfc2a747298efa153a393c77b0a9d0cbe394832e8d131c9c19740018d12000234cc69900011a2e345800082b305e40ac415b82f2056a03cc17f00f105760bc815c84ab114412a46858d0a3d7a7a2c1851e893cf61758eec89fb0b8427e4f1182fe3cf2774c4f91e911a1e3408f108d070d0c774414d830605321adc34306b5052e0c1814a8293060c0a4414f8306053a1dfc347077d05d60c0817482e306040b8460d8d0e1832305c6870c151826343860886b30d0c1ac436f868a0dba1b6c34506d90f0e1a383c281fb) (ReplayFast.packedGroup 6 0x45628f8c37b18013c561bd8f14a3df14e403446ab9cbe3dfa015c0dd070245f4355802aa3db003400b8b8aa3d71e8c77251e9802e0df40e190c6a3cf12541b451e5844a40428f1c1f9009d398e10f8e629f533ea48be51e180d601a418e81709ff33fe4399476389b21d8c236473d8e7a47628efc1b3036e3f1a8eec0191e270d4c78991d8a3b70ffc81151d9892a0d9a78bc475092a0de400c8f16a3af03d407c84cd006547562a885570951474e025804f0a2e05328e8c3f50ac13d561b98f54a39f04e40554b8187962e028e6c3cb1fcd472e130804ea3930e5401a51c785e2085a8e2c2b109863ae28e1c1fd1e9147061df91bf8a6a13aa8dec1970ddf16843bf86ee9dab3b5402851bb87da013a8dcc379204546de1bd8fcca36b0a2c8d9c235036946c618f8630a3170c3c1a043dd87ba462a8d7c38f006146b618791aca1930bb40a650b182ea42c2854c3c3227242a2142c285219206ca8d6c311036946ae39c8352a3530aac07c51a7809a0bdc02751a5863a05d28d1c2eb00a5468618f8678a33f084c1058340a33b13641da519b83ae00d28a3c4230786451c1df5199871e0db28cbc22520a946561618e4ca327141c28783c0a3230de41b3518f81b600aa740c4d91d0146362ed8634a3170f9c2b051899eba0f0a8c3c25d04754616095918383f201428c0c3c506e63f32072c4b501c919760bf865c8f8305fc3e04eff82fa3bfa88fc17f223d1bc600886f09df305e477c4a798a0629e2388c44d0e211a2617f86889e4305f479050a385aa428a85fc385217d42d60c390b48f730b9c3dc47b382fa1eca8b8c45722e113be12b84ee8be3092c2f851578026455a895c3e1225544c60c39130a2d701f40034f8180123e02098c50302611e5633e8794a29311548b5511b8a0a446a04ec4c9013907ae2c5914883d307ac19e81e8a123162484850a1855642822d2c2590b4942562c49094a2ff07fc0f947878a0a1e1a3b8c5050ee1453618c914ca2030c8488045cf8572173a84ec5152139409e26690268d0b14643424ea3830e3a8a8bec00f07020d4a8bdc007006201fc0409179856a03e28bbc2f90a2219aa8bac5f50b0545ce1bc906ca2e311641ad516f866a0cf414844ef88aa01dc79f916a89db13bc2a884eca2db096411d4ccb84220672344c2d5052a1a222f8c5c30be1331e6638cd3080a332a365c33d067609f2072c08b01ca11f43b386ca9d5700547eb465d84ae115475544f789ee1972741c42b1d0545ae12b85ee8f83095c22a87c0a2d3162c1f483c0a0ff41fc03d516789ee1944271516583c2067273fce7f0765447e150911ea2c719042c051618c82160a81bc1bf206d3bfe15284bb1dfd457e15284bb0c791ed63da863ca23f007c129911f01c9440e25d9102a2bb1ca43b784989e4319fc15284bb1e41027604e80f8a2b70f8c83183c106d60ee41ad51598e8a0d928abc1fb032543be8a190eea2ab05ec0bf817913b9454e26480fca2a3089c2e3514f8a1a053a8a6c0cf0a7e05c28a5c47f090a15828a4c3e10781451e1b88f5d06d9451614790d48d67102c11486b2a2870dbc22c8370a2833a2c0fa513f85e209f289ec155017944ee17c8259042944e61e08457078544de1c5836ea26b102c750513388de02ba898c21911c544be30e82b30c4944b61f183bc9d0716341e146f183f63a0c0cb86c30de144ae8198535078144a6078802ea24f0e242c2512584023db20c0c181224710940344e9b9d36064a890c6410c3d447e3668724a23b14c4186815aa2370b9c32f51198c82161a88bc6a90d15445615581b2a2270abc15381b2a22308440d0510f8a1a3d6210ec39506d9086610c833b043944362038f68a217096c035510984ae11542f8510780ae0c240ae5105878e0f243945103854a18ea880c54502e943fe26284bd06dd0826107820906810836103820d068143f62c587d2a1cf08cc033831903690dae21283be86bb0d141b590e706b6143c1ae50fb86e218b42f150f98c1e400477550f786da0dc425f83aaa1eb0f3c1da50f38b1a10ac1df46c58d8a1ce2878c1b3062e0a9c5a350ef87560dba659ccb321de102c2078e00a1df384c2038e08a1db0c842a28172996b142c3354cb3997a32cc2028cb4a1d717742f290e984ba3baa873cf530a760d7425e85609ebb14cc7ae50e58bd2167a871c3cd06a1438629f90289f5b3eb41aa50df8a2e3d6286ec5131eb1436e0d082af033943660ee819ea1af118430650d5846e06d2869ce0506f637e2868c19d05e2067a867c4a701a943368068c5ca197150433c46ab8d561ce2864c2b501a1431e06e802aa18b075c0d84f5d897e3d72861c40b076d43061fc85b6a17f0f7c1c38560a17b0c64067853f02e91ace1db86b300c542ee2a185450bc942e61ff806aa16f097c1758340830b06140e5802ea16b3a8c24650b3969618445a250b1859604827e8c1bd034e3f4437b50afa15a116c21a82430a86019a856c45b0baa097430650ab88c2182279dc38b1e763b741b7836d07e2115c25e90a98a761582853c3cb07653c7600d8f1ca14b013c02682f70299428e17f82950e45428606280f8826300f4098509f830e001a819c3e12065427617c85b10cd5426e26782b901f93fc625f84cd01a9173e26780f88b4b16942e7860a9ebf07fc7f88f5f03e54266079839b0061))) (q (q (ReplayFast.packedGroup 6 0x61485590078c222f9a39ac6111b5d06160c29038876303740159007012900ae00c802a8217026c00280030e8e042c39a83b10ace16348c0c6111c4d1a96758815d0d4a1f6a889c6111d0f34840408d4e876343c400c83b099b718446ee473582161d1c04d873519b5390e320862286d70604212918906d5336e00280030c22159c2c68ddd19b608947134cdb9bae03fc595c0b301062c4613d8b111d451cd600c8e430e6905060a0804c8e6b184471383b18c2241e46ee410b8136042c5958cdb003234641e5927b1cca1ccc38283cb08ea1cd474383b109ae3482595c10b01362cac878c6111d4b33fc03e8d209657006423a92790cb5042e04d810b165639063088dd799fe01fc6a74b2b9fea196e3088e148b3b498c1c9925e82171d1c04d859d01fe02cc3088e151c4e13648e68e71002a1d3c3a98ddd18ca1b4c34d921b021647fa2d0c015244916769298b2b079639c43a587490df21e4413d8ea30b3a067c0fc81b70b42069c32d82250c3e19046eb4b2b9ba62c8e13d8ea3044a2c460cf81f9036e3a923c9c22503e63e840d34747813615ce3088d80813715cc7208b111af2026c3a3923e813735e43c98b110ae602cc70b809b23be003c7218da71ffe409c19b833f030209023a3c747204e2c8c03e8b2aa02b0e540eb803296231e4c72085731af248cc0598e1701362c4480a8e1a96232d14721800f162140565ef800f2489026e0f083950136444c8e4409b83c2067c04d91c89fdf089474cce9920f539062b990f11af2390400c8e1b1c87108c2c691809c8300647208e43000a000c2b38fef1c1a42ac5ef4e438b22390c80a8c0521570f2c8554e41a39a3902878c5731af216f42c8927d1c2e43c46d3527d9af2006492252778c820684939c62322ef45dc30f5245a0f237528efcb11204e2f1a8a3c3dd0ac213941de51138b9e161a878c1cd204e06742af900922c142ae0078fe6a05319043174fef843a17347f74aff87962bfa813cfff039a067c878819c968f444c5a34f9b8c6618bc92283709f3310c411b90fb21a93ca693b9273210d3936813903d24ee421c2a19028968b16348a34b03800a000c2b34aff9e520d422b9c793000a000c2b3858d1c362bfc2f48d792456375470e8cf7058609ec751819f03f206dc2b981f495ff1e4c00280030ace163470d87931af217a400180050ace006404285690b222d146ea8aff01fe48bc83c8da71f1e3e6c5ef83811f323e1424787a106e20ffc2129151196d2bfe70e8dd50b1a352404182cf0586421c82e83ff084a0eec8558e4d15fe369c329902721da2c0a3c9d1df1c1a35e41e58cf72456375470e84dd058639cc0fc8ea28b3b17a413d8ea3033e07e40db859f0f261e5c3be87511e523f1a2b9c7030e021df43c885730b3a18dc32d861ea3bf49f47065079844a479434581f90df241e40ce505388161ad281ccf8f1f353e667c28f990f1a09fc8ef4f9ba0a640e412c8f9a9c9b08947268feb0b8d49f61e580191fcd49ee2538fc0a4f313641e58e68a4ef421c8138065207949d623a917d1f2a1ce22edc31f0bb6432a939d2732079409e14784a7204e4172939c28f094e41742109029204f06cc81380d6a4e3003c8e8c3811f99395634b82271ca93aa6754859e87db0fb48e85269a4d24842937c1fd03e546061b69181077d44a670c81fd1ef53d0662f847783f60f3423b86f30e123d02217d0e7225210bc8cf822d0096050c1a0525fa2f201341c7925e885f01ac033842f02e149b606e81c31e051ad611386b4a4d70e048635269879611da933c3c520d94996217841d0ac1498e250842f06e1065e0cb92618de611de39b87511e5241b21bfc37f08ee0d4a92fc1410ac145ee8bd8032a4bb0cd410b4f7789b23fa43b18705091e3ddc1db525b894210b62168370a253074c8944f7983fa483a1d8c3b11ef211b292cc69520a9495e3088e0aa43710fc21884a123c1042e0aa8fa52436042a92ac2272021494e05980ff0105494633c8630a49f1b4c0874393893a0e4c1b7524d862e08ea925c22703ed49260fe801b00021a3c3768e51241d491e31992458636432a1c8c391248712741b74fe38382069a738c4d91ce1336e7f18cdaa483101c7504d199a3202046a34fe380fe01f46884e6f880e47da689c1bf1fc533ae2038e6e8eaf0f1402747479a2601f4675438387061d1c3ab523f9a4e01f4686523d8d9e038a91dc37923b1457e34f915ea4731da423d52378d621bca909c015242548d60ff8046a467346c03e8cf6a463004c0fd8e5ca45f346c0408d48a45b150c0b8522b99ee01fc6a45229837e455a671c0130022338a74dc1bf1d364152913c28f1e9148961e88fd6a0bf11d482f51dd88ea4772911c2611dd53d067a09156a4430f447b0521f802e340a90ec4c900613ade75b8364a43704ac90cc1f900953f7600d8fdca42f190c31752158cb646f2909c3791f991aae00686aaa28307f48a0521183fa1bcc384920f9e8239e2906c6970e123e92905c495081e3da2904c21f2079481e31b857699b733640408cdaa3870a3c8e15205803211d47eb520386f22ee26b1cd7b0382358a900c02f1e3f0dcc0db8f1ea3ff184465f51fd86f61cf2789c37b08ea3c4a8fdc37b06c947e61be9022a3ef13647505179806245e401951f58aa2156421a51f3a3ae00ba8acc69906f6) (ReplayFast.packedGroup 6 0x34ee6ca84dd09b6363269ccdbf1b620f446214d379b9a34e426e8dc09a6b34d46e28d3709ba36f269acd3b09b6135c69a4d3b9b8634ea815c45b0baa40aa944c68309d548b6033922d00d54a0616a9280a50f151433c52858a32053a38dc71b0fb54a0e289814ca5030a6c390527f8142053293cc31704ba0d0204ac0dd00160252933c507097a14cc2b052538c3a0bd413e5245932a44c42ca8990a47f3e34311523b879a0ed2910c1450a3547962c3858104c63b6a8f1d1391e020f0a78dc61f0c3a18cc17982a71e35477e16782cb0626048a6cfc1891b3d477615782b30b0d40061c690010b0147460908539024d378e1f1835a9b43378c1148da0a333244446b85951229460e0c48006a257088c1148ddaa1f309ec0cf50ab88b242aa863c01524413c4e00c8f1281cb13fc07247c18d021f0232ec6810cb93be633d8ef899c7002c86347b98cfa1ee22f8c01519c5111e22385f0a1e3162c895506f8272048282ac06309a60aec0a98128a0a7139c1e1502184c643e2804c25f05f2086a7e0c37324cd00ae23a802a8847108c1b84f7b88c24022735c1d70365399e10f83ff212138de72f8f7a872b07840cf4337843a0e5419b436b884a0daa581c1890f3b0d1c00345e7884a0dc2236c5e708d91d962fa85808b4b3b943ce836488db394c37c83652042069a0f1ce6b2339065e2d286111d0e2c0c2d286111bae11d400c8d4f00fe065c70580b31e2e3c4c7118be723ba0dcc32091630b0e098c0f18e371cce385424a86991ed23f5c3b283af08d92d2e0e681b2965712f4319477b833e06840e4820c817b05e40be80bc8dfb161c131860a8b4b1bf430890f1003211d43bd8d810b4a36bc92981851c463ea45f345a58c221dec6c086fd21e2006466d800500061a6483c87392302169471285671cca163470a477b8dfa43c423a80190c223f0466d86990d2e3f5c39c86f3078a0d4c1b983791c4619042c381b722ae39e48f18c648dfb336c30880ff0166020c7e084951696414c00a801b001e31942b98be704f63a8c86c819f1e4e08340db81e11b5e388c59583792476089437e873b1c4e09fc3bd86750aee18dc31850538c223f0424a8cdb0d2e1cf47b486fb06e60de41bd83ff1c462f9c3208587036e075c6d781a7043e088c03591fe9f8318440cb8e0a9f37005434c4f778c82187273dc5590c19399e2c5858d0c1538de2ad906e9bd310148fb45a989b237a22afc4db1c6d065e0cb8cda885f102c8fb437f9cf61a2a0cbc6110136000c002856724fa399c059927906fe375c07f80831f36389c21781971b5e47947f381f9078a0f340278c64885f184400a801b18ca15cc1088ea2832f184400180050ace2d2c04d92791c4e03fc93e9053197e498c0cb846f091243fc7bb92650ac246645f34197a4c6000c00285671696026c93e85a91b02065c632842f1c460e4472183ed2305065e1e681fb032e3f047a482670c56188a217cb4b016610bc2af8be69f37026c2cec6111c49157e1c091d1038648fc1e2878d2306477a1bfc09b0c22000c002856724f2006423a927f1c4e0dfc6d79079044a00043458d810e5e1be41a99055034e0dcc71181b722310dfe3088003000a159c5a58019010a026c93c927d06920dfc711839103aa19042af874724a609f47cd913f25020bcc250924518c90dfe3088003000a159c5a68b4b013649e47138e67016602140418475003249f47d48be7030a0e4c6c0928118ca16741bf91fea5030d241e681fb032e3f047a482670c56188c30f8665091949fe04d8e249ccf444c07f90f1010a020c87884750032444c308809b000a000c2b3927d210e41741ff837324f6399c1a9527d9c4a162c70a527b89b20eda93cc5891c4949ae283848c9dab45a41f482111daa4442912c58b2449497e3208f9aa4a736045a59026a49f17d42c25021836e4082924c01924d5491e1118cd0a313189430f91932311179e2f385c6a48b0fb4028437f8d32102c113868f1fce1ce43d185c91d660f241e3837f1df2018a0cbc1fb079a065a2d2c005000641322afd0271ffe07342af819d0b4a458291fc00f0d2d05560aa810e8b5309ec75185a90c49489620a84210ac20f9427283c08b3b498c1c983ed0b39477e9038622a307099c04f91831cb9393603e80811c99370e26c8dc2a313131c24646c5854e187a04dd1c90136462400d81fd0d8a000c00285670b1a477c3089215a3ca386a8efd1890d8a026c00d81fd000600142b3858d23ca389a8e6c6111ba946268c491c999b637528c4c09b231218449248da6a31336bc924809a8d8b46243628e0ca31318443628e14a2fb1cd46d350f7844a49ba81cc2c31ce53f2629e86789e530a3c0414aff8e721d4c57f47478c82390c30f851109191b161e5809b00363f9a0c0c1810d250dae1b6836b06e11ad60aa924f0d250ec6923862e867f099c90a43378c82458c2c382631f91060636480c08137026c3a3410b8a26013204dc09b2072042c1d8873501fe00140018349030a159c2c68181231243dc1ff8337010a3ca404143378c2243c46ee861117ce389c8ff800f0d6906060028003204e3ffc19b833f03023b5c12043b18e6a061472084750c222f9c7438b4b204e388c1d886c522f90ec600c83b0a313109487bc36d21ee42ae2ac855508ba13ac1de50398136042c3a3865b0e6a)) (q (ReplayFast.packedGroup 6 0x12fc724434d8c1a4134775432d858634a2195c4bd0a221582137c52d0cf6095c2df8ed283970ac405080f882870a5413640cb8a52193433687d10cbd02f60518f4480bf017c6ab855f1c65017e02f8e3b09ba356202fc4d909ae356a024c05f0556050c18c80c50522017c0a180c5055605fc0bd8049063213f43f18007013a279c05e91d700fe45340b889e90a7227ac2328b42817b012402f8143018a0aac0bf817b063213f406587e3000e02744f3827f035a072c035854302e201fc08e8ed913d627a42328b2916422cec00b80bc845708ac38987d91d6105be1b18412819701240659154828705fc024817902f62772065c05f055601240bd817f0632031427e817502de154c85087e31e65017e024817d02f605fc4e9404980920c640a1805f04de032c088817102de15442a1814f06720a4401781ad00d509be02f817d02fe1f7c3ee800682ef052c04cc26f069a001a02fc049063205dc15580c50522026417b8341039e017a04cc04906320aac0628099052205fc19587ef23050cae02481430a9a0c6415580c501320a447ce817709fa2d040bf832b05f60d048c181cf1d820d0c3fb87eb00660cb40c6837316262ce459d8b25002a1cf2195cb41028601242a683190556031404c82911f3a0524195854a8a9b02840a890a08a970c6415580c5251d0cae1a38563068616d42dc851708be0fe20a4c32b167a07ec58c414380920c640a482ab018a050c27ec1890521050e0248149013203141558319168205dc0bf814302e2044c09f8139000e1fec1a091d704be096c3f781f10fe5050e024814901320314155831902ee05fc2a985390a8614fc8d481390142028c0a1816f0682001c035880b2216203c40987f704b2068423287eb163e1fba04cc0c50632026408890a10aa605c20a4c049063205f40bf81490fbe00bc3ee8007019604440b885430f5a01aa1a6c82903e220b2137c82b03e220ba0a5c835106e001a0a4c04906322d040be817702fe3c3401789d71de627640f88e2f13b501260be8049252d051e17b8214822f097c10a405f84b24a42024c4fd00923b64155805f02fe05e408b89f3028e0bec1798625099203e40bc817f0fce1f9478c4147862e05e40bf89ff02ee3d6486f910f24f20d04289851913f62804501825913fa28142c98b56822f012476c8b4102fe05e40a4814713f200b408b41479eb2144c86f837306b2051a0a4c2f705da27c40f889f6828f05e40bf89ff1eb2144c94589fc822f0aac8eb80c304dd012602f82ab0092051c5a0817f02f21f943f38f19022e475c4fb87ad03e227ca0a3c17f02f227c2024c05f1db20aac0bf8179009227ec3f287e713fe3c6407c84cd099227e41ac89fd06962c9c5a9849506de2d4202fc17f02f2017c0a3929909fa019c4f8821f04b20bdc1a6414782fa05fc0bc81f9028e275417980a124fe052428b804e828f07e40be817f02f2051c02789d504de145c15580c3013202742e7814d05f618820a3d299028e052c27ec09904df05fc0bc84fc828f4a642a5814704dd152e2ab9299055605fc0bc80f9018613f63f287e7000d0cb658a81fb166d0cae0fe81ff162509be2a6854b065a0cac0bf81790292053c04280a10146145c28c89f513fa27ec502859909fa1f2438b876904de11f40c6834b13de00b44fc46c791262254003434d855605dc0bc814d0682155c18b80f9111a222c8c5410986b6123202fd29902fe05e41a6805f1db205240a589ff05da0bec289850d13ee28144fe8a0108ca19445ac405f869a05fc0bc8ec313e24a641558b4104fe039c05080a300be3bcc4f981f113ee0bb4777814f0e22145c4fd405f82f205fc4fa89f102fa05ec4f7819b031a2cb458d8b25227a1b1c75986d100be07c4084434d82fe05e43f387e52532453c0bf8179069a27ec28b8ec313e21f9c94c82ab1682474c8648331067627dc0f889f31de608ec8169182869b05fc0bc834d1c5227da58fc18d16751c460bf817913fa0f1401681cf13f20d641a58b1f04462cfa1a6cec3006e05fc0bc89f125320aac5a0817704fe07c44f98ef313de4a5407380a10146050c4fa819b13fa49e40c68a03164a1c441a680bca52b05e40bf89f103e227cc77989ef05563b6494d82f313ea066c94a529b82f205fc4ff83c513e205dc93c814d1406144c28685190b2e27f45008b578b7611945ab4ec3a5320aac0bf817905ee1f943f38ec32536155c0a2918b01f14a6e0bf81790fce1f940a6914f8132001a761c17f02f205248a7814f010a0284500851913ea281494d8ec313ed4a6e2a5832d0656194432f87c90e2e09b294cc17d252f05fc0bc89d4a52b06345994f0d805e0aa479547838f063c3431e52938d0a1892948c1b105214a3e8c18290a51b19e4317528b82fe05e428b850d13f628041a5846516a5462e0618006a05b030c8eb4f9785ea18727c4c5190c4907660ec819c9e570bdc1a0825f005d3aa612f902c9c5f044c714c2ed1d8502f67cb80bc9b9b0e2c83b4d9585e63d623c4c2ab1b291c3e1558f2a8407094438787ab040608943c44dc58612056a6e1c2a7231536fe11281a69b7b08b47c44db19d5207ca6cac4c31e5536361cb85849aab141c29b8560814b029407c4d2d9a5a354e6a984d909b638b26a9ce2f09ba38a2696cd551aa6135c6a84d2b9a7634c469684d71a55) (ReplayFast.packedGroup 6 0x21b4035885f00b6069465246d990a21f8443e818906e6008c2b780330b0a2f2438781a510bd17c60c382610b5e471a164c2c90be2145c28488788be3061c17880870c3a0acc13e83ab028a0132164c18705e2021c30e82b304fa021409582c9137e142402683ab8aca061c2f88218859304ac01c82f10aa2000c0c387b90ee2164436e8219238e1a84026833504b209842848811121e26ec78882cb00aa015c0938173114100e6178855109e215940c380371d92086410a8591066a091412c82610cca16cc28b850907de0f9412a8039137626fc408890f05ce115433187cb0f5617bc2de85c10cf2270a01cc2f1006e3b240c382190b22085419a824504b2098433285650b66145c28483ef07ca095404386cb000602ac04281f904ce00e43ca88d3135e24541648949034a0eac165812689ef189c4da443b8a3e119425692390e510eae0c48d348593245440c8003031245bc06480c5136a019c09188a708ca015c644403981fe041416487f9007234ea12ac5590aae154443c888110a21f8442c887d1bc2115427b87cb0d421eac2f782550eee16f42e188650ad221b41d5843b003a015403c40878aca061c2878511010e00dc378821905e217c62d982610429021e2f885070a26144428785652326099c0c38d510b72122430c81f9227e0bc41998293055e0ac4153808710f22204410887f1bc2264c27b408789e2212c79d89cd0cfe1b6404382cb1292234c4df817b09e2000c0c48187024e259469d8d2b1a6a0b6417f813503723b1279dc4f105ce1ee433180870f921f3434f86df026a34ec88189bc9a77061c72e8d3a9097000c423884b05ce198c3e686df026a03fc08282c9029517c6289850f030e16442f88787809a086236cc4f109761e1c46989bf000606240c382cb024e25946958d3505b206f436c47878aa213c400182e70ee21b6436d86df0d9a1f34070878701660b2c09381711e02251405a88a09e0306240c386511a5634d40de88ba9bc3194416588609b0f06242ea823c9aa3144c287804d18c131b62ac855116791bc6378851310aa143c4718c29807a1fb22f8c5130de2215428788e30aca0144283919304ce000c0c384890c323c0461485f107a20f3c6808d831bbe04b48a08d510576049a614cc5d11de0f2c63484d718d91ed60c387b503f6379c1e68de08f6b361c1e68d8e8de31594288850f0b72144c0288507232611bc1338003091230a43da82e9024e1bc479d8995137e2594021810518553cee0c38c61008626344a98f2b9a5619446f8c1fb1be11bc60018127030e21e444088611a5619446878df118fe1bc46af47b59852186424485110a2613c40c3827d05621ed4440887f10420b9433189938f921a7c88147b5830e122413e82af18521b2c30c85650a22143c2dc851300a2141c2ac84f105c63cac6308043131a264c3da88c10ad215b477589909e572654783c04318c130a624486cb0c323c042b285110a1e16e428980510ab213c40c38f0d05c63cac4ca89cd0086165c4e48eeb0ad230a4174827d06660a4c15882c9109603fc25d81351e0e18f2614c5070a2226fc28789950a2615948c98003024e25946968105079630a2795c50f0a22144c78682e309121b2c30c85650b72014428391930ab213c400181870b3216544c6899313223bac2b487b505d2049c4a98d2b0ca204141008c2c8f6b061c13e833305260ac441e84bb0f6a194416589528d97061c3654f0d910216644344f018ab2154459e835f0a2a1872779c25700f103d615880f49db30dc48a185350ac13b4e0af80d29d87048c17682ca83a701f407380d2839f073c0e983409d27146417d814c9d17115c73bc39706b5392629d835b08ae2c9a71dc6650c491a4634881f48c7f088c83240998132052c31f8962813338ec04c81f10c7e23d271dc82d0c7e244a719ce93034d25b64b5896d0acd2d1e8598b46890342cc240432ba1660caa717d0b324f11fde85987f69c5342cc8f14dc3a16642a26aad0b31aa9356e85992669ab342cc6e14713a1661c4a6abd0b31e551dee859877a87db42cc1f64b59a166409a5abd0b324492d4e8599146968b42cc93243dda1660f725a1d0b316892cfe859919e967b42cc8a54b3ba166456a106d0b3041908268598208967342cc7ae435da1660d7259bd0b3216d2cb68598f3a965342cc85f4b27a1663eba592d0b31ea50ee685983b8964342cc7804561a16615821a0d0b30681030e1c283d906b50276735919b01860aac04e4b1f82ce01a258dc0d3055603f258cd2371f012c560c4904c9627101c1d94a2b892a4072502c405169d280e3a8901e812703747e586c3012528062c58f7093ff06dc75349fd817606aa35ac4dd0d6927ee1e68e7e93f33a2c7d249f78446235a4fac1fb03e515762ae806093af0ffc4eb49f3811228aa4f8d117005127be205927a93d700240fd901893d30f841ad49e783123cda4eec00d037a39824edc3cf044641c24ecc3c51ce5275e1b9902293ab0d144e9c5890fa5225673b81f2911b397c7be483784463a6a41ac225080a3ef2417c0eb1057120c05547f789023e1c81285608903120424385608fe714647ac47ef856e1f9e12f81ec8fc70ad47a247d1898e3e32389c55f036a0c741a04711879a39a22afc1b304b606d22a6c1cf045a06c2052c4c90149152e1af83a28827)))) (q (q (q (ReplayFast.packedGroup 6 0xba48ef42ff91de215400182bb020a194409384691ab9051609e803905fe238c42a8c29028913966fd83cd1c21051601c810705fe04f40a288dd010e238c2b285b900a2146c1af8c611896145c27290cc8a2f3194209c2c3184d0bfe0a285650072041c2dc813d00a2021c28d835f05fe22044ca89650086318425984e508fa104c1618c4a8967061c25981fd189a0f2c62844b398620f2c61a447d830e11f461142ff828a159401c81070b7204f402882ff12a612cc32784f689670bfc09e88690072014425982c9100112ce0c384b318950bfe2cc8087020e04f401c80510aca16e428d814506be13dc17f8f0710c10bfe63087b509ca0bfc1618dd88a1b061c4a989990c9a13dc209820103fe35c227bc18718c237c46ce42c7826a0b1c0ff81fb1b3905162b28039020e16e409e8051010e146c1af82cf09ca051427b88691e1a1ed463044f7828a0ba41658311062a041c043813d0a360b3c08f80ff030e1874159827d010a13c417181330dae1b8427b850d139e229c48a911d00ae2062286c5990f2913de4cc8897120a447402b8800828b0ba41658335020e021c09e82cf01fe061c30e82b304fa02142b280390b72156447188f710aa1e542c988f30c823baa09ec107010e1874159803909e2061c17985170a1a09f4042813d028a02841678565078216e41af85f112ba23744a984f705fe1ed463a84dd18fd17c62b285b906be17c447b87290de117c62b285b907820d7c0c385f10de21b643da8f2b131917c616d88ef105223a432884b50cbe1f243b485f08e5315941e08187132a26fc3da82011a551bc62b283c118c2104c3788995137e34b41e58c5c8de31664328898c8db315941e0818704021664695898c89ef25942cc8952896707f46174413830e30fc0fe8c5685ff061c23e8d2e8407061c6af8d3103fa35020cac56509a60f0c2a88679085617440b989610ff2224c22a803b0f61041e28585650a2a0f0404380030a320bd401c826709e2061c30b866505fe09f404280ab0826080c08381230626049a083c33500a20d7c0c48187059e34ac69a8d2d0db211f40ca88610e52041c432884f09ee0c6418e885110be069442c419585c604144a9896312b2010c259834b032a04da36cc8e310aa23a447a88dd06961b62101c4f1010e00e417a850b0a2a146430b866505fe061c13e8085000602ac20980510aca0f041af818906820b2c0938d2b1a6a34b4378872904061dc6471834b11d11ca6438834b10d11bc604380030a1614541af84f100720bd428c86170cca0bfc0c3827d010a02ac209856507820b2c0938d2d031234d4695834100a2099c2a886f110aa218423e8107109e05c4387c0c5018e18ca378c20311d223d446e86d989663ba40cac1950db5080e101810508fb11f410081fb1a7d11f661581fd184906563b4869f08fa06542f8c46908f5080e171895312c6256402184b3026e1b6c36e869f08fa22ec131825b0ff2258447f844f0b2e080a23ec2a3037e18f2209c8ef137a269c4c6887905c612cc021817b026e1b6c36e86df0d3e1da43d5847d069625e4209867f05fa0cd427b88cd049a0a8c19744f7805a3b6a209c189030e0d0431d82a3119a00b4131825b102207a44dd890f089e15a42cb877685ff01442b283c106be000c1998293055e0ac415382750596049c17f88ef108e269c4c688790116010c60e8c1f0796306a17fc0510312061c6958d350826215443f88511042217c430867f049a06fc17f82d71dfd104e0c48d35030e34ac01784130fda200440487dd0fd20b8c02181bd0f3d104e1af8d2d031234d40c38d2b0592095420989591082231c082801f16b9104e0458475104a06f45b442c9807600f44714255983a308426e8c168073061c01c85150a3219943c3403985e2021c0c3861d056609f416484d3007248841d5403985e2155c2a881870072471c1f68214807309540bd85f1010e061c178861d056609f4001851701560f141648085007207e413385590aae15442788565066a091412c825f0db20fb47c383e70de21ca420980331d7241743b889af13921c3c3408455086a10ec27b85de8ee31dc436e86df0d421f3488d8651059622ec4b0894f08aa008c03d472990321dc436f87cd2236194416587f88827021c01c818705e21874159827d010a0b242f8825504b2097c36c85510aae0fb437883e7048a0cd40bd8517078a000c26981f908261dc436e86df0d421f3488d86510596258409384551e0201ea209c0871f0e099c2ac84f1135e27243408455087626d4209870f922a27242b281870bc22684035805b0b86325c662801b23791bc67c3817b09e215943dc89af1392206448a868108aa10ec4da870f0de217844d0806b00b6170c66a470f91a620644e4898100661614011856f180d1b6612f825902f613c40c382190b220fbc3dc89af13922064469868108aa10ec4da86d90de226040198585004615bc5b546f18ab2104e8b084128db3245440c89c90aca17844d0806b00b6170c60a42558be2145c16484d305e2155c2a881870db216441f683ef07ca3b2410a8335048a096412a46d98a2e17c443e88810cfa021c438818705e21874159827d000602ac16480850aae13c410c91c71f0e0cd412c825f0fc2378442c885102fe115421d88750db221948b088590fc215640c484130c56) (ReplayFast.packedGroup 6 0x33c20dcc1fd079606e44ca898d0e6619447ef41bb891233fa0dcc01b1cad021e04391c8828b00e471d40878072021c2898f88827b1c2436a810c81bf061c1758214810f021c09e80df007215642a885650c4a2cf48c9850f0b66013463081fb09ca44c2043c08704c604f406f80390312061c0dd8087027a037c01c857b0c3d04f6043803909e2216c0a2813d11020aec2b4857b0afa21fc43284b703710aee0438145027a00e41318189030e06ee0f382b70c3d06e614f87828297143c31241458072216c09e888105c221f404384f10312061c312850f10d20514226833106760ce40f38569029606242f587770b7a08f442c4145807204f444086250a0e0b040a2413d8072000c2b2850b0a2214541e08879015e21c41af86650cd20b040938d2d027a11d470c40878072000c0c48565010e142c28a83c101be216c4288879031a0a6c42a82f90582049c4308d3505aa06fc0ca813510fa19743f0413585f2061c2d68261042d037e09a850b01be00e40018511015e142c09385110a2a159428583c10cca04f40488e251a960b0c4ac413d99ba342468784dd05a2257209ac5110a2a0d7c01c8003015e159428583c1124e24b409a8127123604146968d4908ea199466e41358a16037e17782c0810f00e427880030aca037c08191930a1e141c09e82bb010e24cc42d88b3124224b417381b9037a0b3c16080ff02460bac0a985b900a223640fd8c75026a0ebc36e863f0d4201cc3fa4087827a040c283850f0aca037c04381b9037606fc0c682e50b7223dc42a88e311de05ec1f382ff06760b021f3c8ef11ee23e43258e2485ff0b8433e855909e20c5417f85bd07ce23cc2e985d111ae239c11182210a42110c1d7872d0ec210421f3c5bd05c217b40a5c14b0f4d0bfe0c4860b047a23cc46b844d044a3d0a043c087057e0b9617582c18006477a15fc5650b7201446304087806e07ec04388aa827b040c28380df0006049c09e88d310a222ec15988cc827b000c28381270aca143c01c813d0b72014415f818d11ee215446e82b311dd0afe46c82a183f6318209ec50f0a0e06e40dd813d0006049c2b29193054222044b289bf020a351c6a784d71a910a860018507024e143c278814502f60b9c15042b3820a3d2a150c67d037e06ec0dc81890cc61f0c3e587cf0eba1eac3968221032a25744a988ff026e45b412c85bd00aa17b44b08d8712ae1484101c443075e10420cac2bf0582353a0a2c0030a0e049c2b2919310c221e43288e151a9e136470e413d807213c417e8331075600dc0a2867d027a19f4278817b05ce1c8c0a5c7c50cc505160018127007213c4499888112ca26fc16f817b020a2cbc7628134827b216c430887905c2194433087cf16921cb209bc189020f096411e40df800606242b280df0206143c2838d331b56049c09185b905d60c4c16541038072189206fc0df007206242b286252326143c2838da71b4a136443c812d009a310206fc18919d200e40018489015d021e17583aa80730bfc0a28509027a00e404381070206194406f4103827a051428482ff0a36040c01c410785fe00e4047c08f1bb9040e430803b0ff1037e43c803b1021023e0c381fb1b01021e01c8003027a0514284851b024e0bfc0838187110225944df8105010e273c32b8d4103f634c2043c107010e26bc0a28509137e000c09e851b024e259444081051a9211944da86270c3900e6001813d028a142428d8127020e021c30e8039110226bc4b289bf020a352404784650cae26d431389ce807304f40a285090a36021c06f803912b2269c0828651011d037e001813d028a142428d812705fe155c2a8818710c221e4328808f092e0fb41f38d2b01be16a46f640df83fa3892047c003027a0514284851b024e0bfc2ab855104060fb4616403985fe0b940a28509020e021c30e84f1011e00e406f86510c9a22844e18301020204d431386290dae26c44a286e10a5602ec0ac40df820e021c30e808f00720bfc172813d028a142428d84f112ba224c3258525020625a409a86d70c4e18a43b5895b1276119405d84ad093100e60478003027a0514284851b024e0bfc08380870ab2154401c80850f7216442ca81370ca219344dd80df138504de001813d028a142428d8127020e021c2ac855112ba2584325896901bf43b41908f770cf243a42e8806a8073023c17f8003027a0514284851b024e041c043861d056600e42a884f1030e1b2c13e833102e202cc0ca804b05ca000c0c48187026e1b6c06f86cd003a0794209814b1176022c25a82a101c104de00181370826022c0a540df80061b6c36684130296022c25a80de832b1544001813d028a142428d8127030e041c043861d056609f4198817105fe0b9401c84f1018e012c0ca813508fa1b7c2c89030832b061c08380870c3a0acc13e8331011e0bfc172867d000604f40a285090a36049c209895d12b6192c26e84db095a25a40ca8c708827104c625408f85fe0b9433e8003027a0514284851b024e041c043861d007213c488d87c30f921f343e2876b0ee61da436f8135026e0214047808b08f2257402584978a2e315a23cc17b00060414081814b0d8e173c06380b312b6147c23284ad0e4e125c26f847908020dd481142ff828a142409e81070072021c47b82ff11d1146e001851a85ff000c17f88dd0a37)) (q (ReplayFast.packedGroup 6 0x188a672c6330c620c547e443df87be0f642108b292486158266fc3850ac1337619983390595329622c806899133b748b1845f167931fe1b7836d1d16307a638c0e701a131b61768f58804f445c0134c57a40e18ca627c1cd21f131360078c33a00e2f7a617d0e70abe0d02616c345213d169620785a4985700640078b889853034424f80fc97d330a45f4800b1a0530a600c800f171d309e7b290c2984b1d0c3a88f0e91030dc47dd8880849b093416e832e82b701dc82b815a8f8b093c28287c498470ba46ac4c1f8a762c9a595c4c716550d5e1ab90a4813b0d0c1ce8fc3013a460a60ec3f31e11305e198833b04752fc67d88fb9071214ec5ca4bb58252048c17690de8e173edc207870a976745a481a853507d227a48b8835f098a1a0c2b04ba784b60794199823a913f068486d825b113d2e9684e862497470ad40f64b978c8a0a243194b9586b63b7422b8480970f3fc48774b5d873e00c24a2c123128a049a5a3c3cb20c12cbe8638b6894bf3d841a8838117e1156629a84370ab213a252ac1f11ad9250e1908942907b03140ba42d98a4619ec0bd82d910791f167a3803b20fd1b8e131857b069905660ac86e30f8a446a0b7c44502dd20f632b8ffc8d4b14c402e85c50d491c6e15a81e4888f111c02e8309107919b6336871b050527362d9913b0b6d1e9688e87a5221126be3088d4e9333001409083471a56257c451887b020234a24c9c03d01122d6a3c0d1091e7e24ca35fc2630afa435a31ec4b106961e0214fc29f0c7919262948efa860319242b0415b8602056a27fc4ff0d7e29542798a568d7f13d427d8a5e89ff13fc28184f9160911260bc844900b21afa4acc4650a3e457235fc52f0d7d252615c84cf1d7125161898174928715140b8494188ba158249dc2ed234505be293816e92671154779491b9266246c6f28201189d24ce6c58c3303fe35aa48dc1fd03f631ba391c08d08a60a74798470d814603f2102c18d0e461c3410248d388ae1c52453c1e903da097c751489f85d20c441a0478ba1f606d23bfc5e91f8e167c3bf878a912706c40d9819f033a0c5c5a341eba06607ac1dc89e8912307fc797865103e922067468d5b225921fe20282251d2d21f6007801516bd21e626584590ac11dde36c87770fb921d64268829104619ec183867105ba09340bc8ed090e3159433985dc90db24244cf85c1134921962b283c31966266a0bbc00302ed218600180d10a7e035242fc941034a2422292c5251065213e2508370909734d40de8d2a907b1e940ae48219b92070c6b348198aca17ec2f040b58fd200bc4628825116e000c068888700d202d402c8b6e8ff3231401c8561000615941b8863511960ea429b8545117a0b2c1e188cd06c604a402f47cf88b21f2e3f487a7804222f23cfc8c1119e1fa42b2804f115616dc01f859716d91e1e0c48187174a2e5c0df8b988f07358c0de81c31b511dde01188388ed7337c0e08ce48a1b238c28689948ed306fc5da4761875e459a325c1870c951cce5ec837917b51ca60df8bc106f22f0a378c1bf170d1b7e5d992031761192e3258bae8db7231445e836311951b6600f80250ff91b5e5d38ba317360aec5ca464f8c9e197c32546d585aa050a363c4b5097225c2325c1890c95198632f8bd917b60de45f0465fa1a619761be83811be5193e0c38baf1aea0df46bd464b977e06fc5f0463f915e063446b460b801a3a6a05cc0b9128602d444f45f1800603441b6835b106620e441e8841108a20fc411834b06c602ec69140b9816e02e444845a990ca21d41b1886c8ad7023404488708a4b20940d2882c8a23215442d885110f206340a242e385b20b8c16f8a9889bf06343db44b7830e028413e449780060b3c1888ec288fb461c2ee447983f6004c80844138afe07a2196c223044a13ba17fc187031207a401c82b501de079c2b0825f08ae013a172c091011a2082168c1870562494a160c45d08be1602159c8cf11a215ac45e414b84be3b6a081c2ef059500e6160856502061444287814b056616e401c8187090a35a46be814b0566159408191930a1e00e40c381ff11c60f441e78d828583040c287814b0566144c0288039030e30ba159c1030a26141c172414b8aca040c8c985130a0e00e40018187024e052c4ae81bb837635a20a2c003030e0aca081c0030206142c2b2851507820d7c28c8039030e051433482ff058208640938d2b10f22634477895d008612cc20984f68377061c0dd42b39a560b0409341bb865a061c6c041b9830e1e1a0a5c003030e049c69540878ba2432a01cc0870b2200e40018565030e06ec0a581b90a2a142c288851905fe0f0405782191ba633d40fe82d08297052c0dd80870b2200e42b281870566142c17f83c10432374c0fe88d8856700e449080870b22061c49985930b3224c446c8261042e0bdc17582b30a0e1892159c91b10b624cc001892d024e0aca0ddc0870b22052c0dd83e7189607f4898900d089b12141af43e78b2208041e791308377052c17f81ba8577137415d42ff8a3201320a5c0390a2a052a168c8e9012221520dcc039029606e40ddc1bb00990aee161895c837700e42898624837306e404280870b2200e42ac85510aca189459e91891ba637d462e81fd07a244c20dcc0390c4a021c2b2846f2326143c28381bb091233bc67a81b918da) (ReplayFast.packedGroup 6 0xc3c18c854b0bca00bc3638535084e04a474985110116071445588b3118e1fa446588c1117a093c18241c58312061c36c84fe828b036c0c381890c8a057409a803900061594260862b0c2a158428e853b094214fc29985cb1b8616ac333854b005e051430686711ea20c440948e930a2202d436c84ff011702240458926816b036c3e580b4828b16ac0be8135000606240c38335048a09742fc91cb059601bc7c588650252290402f81451a6a19ec0e288b305b2231c46088bd053a09a20e2c189030e1b640bd885f081e2dda039c0530072071426785cf0ac2129403941c580a6061c0c4864502ba04d44188829104a0634123825d038a00bc41280390312061c31a85250c862eac2b08ee10eed091e0298831030e0624322815d104a0a6c09a80390c1a16f418682470c6a20cc32185610a7614fc43a883e848f213431582470a522112186c053038a00e4430824d8c8615820e2c62b00e5057613181e680e718d409a86450072190c30a85610a3a091c059828d0ce2097403987f51256249c49b883111f612b4850830b111e441c35286e5124a1dbc29a849908ca24b2039c67104ba098c12280b30072158428e8135030e01cc47c88d51232207442682dd031a0a6c0bf90a100ce22a4184910700ae1b8458e872080e719ec33882630676091405980390ac2147413f813500e618fc46b890d115e242c3f8882d05ba12b414d817f214203f4445801d00660c341b9832f0e4a093438f86ff02ba126c0e280590e9901ce33d86710676091405980390ac2147409a81870616173485080fd003a012403380730536093422782dd031a137c39686ff0fb60714758822504523232227c889220e1fb2126c29b0cf61b843749281049a0b2c46e407384c60cec12288ab0c7a1fa444386e700ae1a8403c8073089e00dc01d88c121be2142338ceeb0cce0d0231ec2630fd2441c44345cd800600e42b081890aca034c85d854302c614e4306883f1d260f0c423833b04c600bc2e281451a6e052441242478c8a06240c385cf09fa45bc418884d10520bf418b83190c1a079c33d82dd105a208c2de8825048e05e4758829b1da1172e2b290eb0c11168e2a786df07020dec6c4454f976236140e08d648a4706345c2852314a2023450e4523812227ca27fcb910de22e12271cb5f16d62d940df837916c2411c5b344e1889613ec31e44df8cf60c2c39243d587aa0c1601f830487ab13ec2258a6d143e19ec294808d0c790c1627d844b0e460f5c51487550cf614a4393428394d2289c53a8283140d0b8e0be8a23144a2884513834b06c62d4216fc2b70342079a16cca6f060e0c145394269889612c427d863d04d21caa102c17f09f6113c01f82c705b212b456e82dd04090b6601f844f02fe153c35186a10eb2093403b83d51586015402d83ad04862b6a163c4fb0962153c3ac83d6850700fc391422b837a06fc5eb417b829220845e64149837a06fc60440538c2e18541a686e30ace0cd4122833b04c209742d185a7033618243428cb50b7a172c76b85cd00a627b433d822b02922a4c54d8a3914ca2ac4185817b05be0a6c778414989fe0a0c1658149058d0a0e27f8a5715c22a145828a3d142d05260a48282858f2b4c53d8af5149228f450841498cf60c0c32b86710faa3b3c757871d058e28bc0a48a4285072a045298adf15e60a6c18182d88457014c27f819b059608ac14184df075e13845098ad515f6292c1718a7c89c30ebc291867b0606195c75887d51d9e3abc38e82c7141a052452242c785ae041416344df94ee010c01f89e513c6277c32b818d1b210a0e26f828306060c2c56542838cf619c43ea82831d5e293456b8afd142a02447a344df9436296c5728a8916120b8e01f84de85071f643508ecf08860b8c0a48a3314120a0c53842e38886291c5078ac50507010c02d8076829306349408149166108ae33d822b14762abc54f8a6b157205ec181852d20824a02115c52305c618ac11589e1050508ae5058aa91546298c548805b060e069411542838a460c0c32b8eb10faa1f5c3ba871909c60ebc54e8a67152a2a9414d81a505050b8e291867b05c60c0c32b89e11d621f543ba84e309c20ebc55b846515690b8e5568a0b153228dc55584ad089e0b8c01e80910f7927862918657020a28d451689e102fe2a32506ca33075e28c24f6c05309fe29043158a0d059627b2506ca8714b2286457149ed93da29745068aa094bb29fc53b8a5d075e298458684df151d29de53b8c5094ff2b645748ac715ce07c453f4a1994322acc5838a3d85360634048803b0f6d28365068a3d15822afc55e8abb02fe113c0488465075e2d5421d4a5d94ba2c2c54584df81220a6c26f4a7798ea07f461a4a41835e0b2c53b805314822bac5768af1154e2bbc56481f113da29fe1d78c509483014c5208a8714da29fc53989ed03e2312a520c05309fe290457c8ab3159a07c40c68d6894830a544f68a41034a3102520ca9714822b3c0c680910f6d29de0298a7715c62ba45688ac715ce27b40d283af18852a3633d830321064a02541ca8309ea13ec5464a83950a13cc54146498cf619222d3c5150b4e19aa691c4bf09821d92687c5550ab612a25e9cbd306922eb46cf818917ae07a41d281bf1a130de445e4cf58a6a14e40374ce9a1e22cf420c90328fdf09ec75190f90fde))) (q (q (ReplayFast.packedGroup 6 0x24ba135c343068a0d1c696837700bd08d64e8894b126a259c4e08307052a195c33640cb8ce614742de859104c60d0417e80cb1c5e08d418e83110c6a05741348533031605e40a1894b103624d44418295007a140c3db41438a02050c3fd8863049f00f43dc414385b6198c3e187c91d9e1c5c7588939028625320bcc9971132263c7a6895481970bf4339851d0b1216f42c890bb1ea214ec29a8635061e0a2c0f6804900e6265c40189071132263c4aa80570dd501ce039885d10f6220c43b888510c60b8427a80ca80e7112c2818179007a1ee44db89d1095e01ca0bcc81b0ff6203c40f82e7019502364b68867011a00f43ff414f85ee144c1a081090146039601891b503d902461a1834504c63bac3068589056e014c0d085b903de189428784c71faa123404880a3006102461a183470a1e012c1fc408d90ce1ee44c140538c8602341778053068e0d0c127861705aa06840028345074605e430a80910066013c13582b9015a3e2c0a7829b050606cc16c88b50fd622e44138853052a008407242838122154404682ef0c8a014c30b83430c2a0d141d1800505aa19ac0bc8033057202b41a3824f009e3e2c0a7829b096209ac2c881a10c5218ac717830f036219c412285f9215e0b6445a88c3115a0b8c3f5830505050b661a183450b460b643948bea85b3008c01287de85730ae416c426b80660bbc30a80050c8a09ac16cc94901fa129405782cf02260a7606c828d059509ae0278033034200141a18345015a3e2c0a7829b04d60a741a586df0046200a14dc005015a00cc0d0891f11c222fc3ff8523003e20ea048c05305aa0d1c1a1824f0ac214640288615000a185c057850b02f20d141d182d9053622fc46488c3115a09ac42980910086306a16cc05106860d1c48f89291246236c42e892f0962112c1a580431aa62c5c6338c6909aa29e214dc0530686185400286170ac21464057850b068a0e8c1a3824f05aa0b6447588e1053623c442b80911a02340c26b8d0485b302342b085190a16014c002861705aa06841a3818d0686093c1a283a30c2a0c2416c8d2b02460c4c08142d985b225ea184c3431ae5093e28a824e85b3263c1a589a8811b02340bcc2d50c2e0adc13182df0ce2183411a817903690b5613085ad1dd50a76135829b031a24a41a58922853723ac1a588e484d723241a588c284d300148e841c586860d141a38d2d06f2017a046c053011a0d141a18643074600cc0e242479c1608163088e02838b0d0c1a28660811b014c1a283430c860e8c30b891f12a2023416a861512e6071415b82630ce23bac30685ad23660b7a0e2c34506860e8c48f893f052a158c1a3819f117e06cc3c181c51dd616ac2d6866512da23842b0818d0a3a35cc599826b1af235dc59a84710e2e44120e2c8bf04ba240c01981a5177d023602983450686190c1d18617123e254416a86150c5218ac4b9898712ee0c0c2568179033e22fc04681c504c2097447081b1120600cc0c681f114aa35840e08bac838b014c30b891f02f222fc14d862b12ee18a44c38529055a3bac30686710b5a16f414688e11d62173c0c687d5010a1a72046c34506860e8c45f89870cf620ec046911f0ffd05e6156861704c63bac33885ad05160b7a0a7c03510e625cc421898b125223244058025132501ce33d8efa80a7185c02986450072000c0c480730fa218542b080ad015e053c0bc853f0c6a031418c829082f3191400187d10072158430a80af029e0bec28e80ad010a15940e2925b048e0e8c1028927126e2474447867b02f2138449085ab07ee109c875424780720d7c2d5866a840b00e42b0864524b6053c17d86150a3a0e8c102853b0a6a109c123824f8b560fda123c63505f600e43358187031219140ae8135000617e43388eef051a04a44a4804904d2091c46a88c7117a093c4604269938626344d38979049f19ec27042058a3a061c0c4815d026a000c2b285cb1ea216ac2fc8e2f077e19c431a83110a6604a41028247138626344d388a112f219ec0bc84e0848f061c6968d2b031a1dc446f420591aa231c45e88c51506233444388c1117612c422186571df1071601c8561000602bc0a782fb0a3a061c0c4815d026a18343048335048a09742c885ab06be472c165928502521c5429983710c6a152c14880b3048e081446a88c5110e07144574247926e249444781c511f508160198371031215940c3829b048e168c46f898512e21ff44b689010cf60c2c10242478c7e063444488f911ce071618486a4829f0bec01c80030ce614dc2a286770d0a0b2c30685ab0252472c0a7407380a6061c0c4864502ba04d403981c5048e130426384cf099620c4414882506de3b7441c80350289091e01c80030c2a158459086270c5219cc2a283710c1203642d585cf0a9617c20e2c187031219140ae80390006159406d86430ac22c8431386290ce614dc2a2867710c20dc43068e2901720cec12e82cb00de00bc09488650ff2212c36b4145831a168a039c05300e6190c0a2863502fa036c0c381890c8a057409a80390006159430a8561048e091419d825d22de00bc06990bb0a86058c29c860906e23a4c1e185910b560ea428886c70116071445988c70fd2232c46083d51179091e00180390ac218d40be80db030e06240ae81350aca3bac30686710b2216ac333925b062e) (ReplayFast.packedGroup 6 0x2102370c2a90c651b7e5b08fd316bd09862ff825d04c105260bd81491ace07046cc46d9830e0cc492e4043830e30f462a81fd18f900ee01d804311c51b5e20390228d9f450c2aa8153031215940c385bd0bbe177420f8417043e0c741ff845708b208ec8b68175009e16dc12d8585006618d406286710eee1a743678bb916d60f9c60346cf8eee15942db835b0312061c367832712f919c622c80330ce22092367c04f0aca061c2b787fd12da237c48d8eb70c791b1e0df86a583f605622e0c98512fa170448046a38d46271c2b7897e8d4715b42b8897c8d3b06240c38bf90ed22f120a4c189030e2ef40a48bcc8ce3115c3e7879e8133000c04c408990aa236404488288b2f233c2cb88aa808700ec02188548b27333466183cd182500ee338803b0b2519c63f0803f10d119b61218cb3133d181e1bd81bd1b6d164e0218800887710ec2c942c98312061c6238c3b037a2db2021c2c900861fb2039c8ed00e6239a27ac187043213d44d04605859242021e9c3d31001173632081e680e7237c29380728b53061c42a85a9123513d60c389b511ee13d44c0426188b601ac22f846106b615941df91432396098430282630c0e172c296866d0ce2237c4b6896f0b9a2402338c1890aca061c01183750b461ca42718bd302f62fcc6038bc917f208041e888348cdb061c46588ab118a13d445e46658312097411e466380d6440231fc03709dd18f601f859709dd1826462816f117917c601881e88b2723cc2c988f68b9b00fc02d84b31825172e0c3880d0fda20143fe84f586c6246a208c6a10ebe1eac03b8411079e4522101c20309ea3eca2e2c41f00d516be20f85ad846201aa2cdc18904b601a411d45998b32222c02d87e48b33017402c87f08ac702d441245478c8a06240c385468a9319140c481870a5a3d3c0ae45478af60572296c461006513e627c84f510d114a678d81208a4b159422b845b0b65148e1bd88bc8a3b188c07982d08a330624034823e817702ec05c8822816f222c05b882c8a27131431144af81d6132425745119b3e06240c381e9119608ae1158bad038235b2285c58708c2160a281c189030e14041118227104114060c481870a0207040e18c8a8a0306240c38c93037a3282278c501031213c464c45018312088c1138dac89ff367c8958ca689e3089465e44df830e0bcc791827c89ab028c31241f192c607c4489448986de132c24444af85a2188a24dc0a30245122601c8ed8889f12b4279868112b111263208052888f06f465144138312061c209443b8b2e16644e441458312061c467897d11e60514498442790da41242e285c313950fde20f856087ab15940c383d10966138c01187ec87a7265447187c510d10ebe340867f138d0dde2cb87c086eb061c0c485a306ea070c0de8db286eb06240c3832717d50ca601c824c864f1ca436f43258a5e111a191cb7316fe06fc5b843138eee1e1a186cc5f025a33da02fc4ff00be1daa185c05719a50c26279843a8177054c24780b9017620ca183c5570ab60fe2039c17f095e01ca182c3010c190b8e28485330ac10b8626583a285b714dc126425184a211442f942d9804a0ae62a78beb037e2f02070c6cf01c10a6e7bb859b22c50a1e1cd921d1db905ce82e828f211215fc0b9428385160a1c1a0426d981a07fc64a426b87c227a4262835e827b3cd4161813c814b0ac40524255830e3b54003424f86f610148114235967a0d7a049c00b01250716273912c82f304e40254173894e18ca0accdbf029f393c7424143871231fa082c61118c9040634b921081cb1c0c3cd80cb8ca61722048c2271f6e3fac772408d8d5a1cbc0238355025644ca02fc1bd038633b2024c4fb00bd00f61318eeb0c1a00f4024407388a61c9a024c263056e012202fc44b06960f4a024c5890fa641340c481e6807b014c31282631dd602441a183450c1a0adc7ea8073091200f4024828d051e0232024c2b70b9e03942e782b7041200c40f7403d80e60d1415b84c704c63bac3068091019618d48ea80b3091e001402985070912154427885af06863f540a78347036e0134024803d236a07b401880c702460b3c0bc8323043e42b40808d2d1a6a017c0d38e330df61d0c8c88104807b16bc026800508de07e41a18345068e098c0db820906822cdc0f382d3024e06d486a8173215a26640bc81011a5a017c73c8f1d06ee0dd41bc86f3020a268c403886f113a19f401e87b0820b0d1c1d78fa718e504064e0895f10f627144ce88a3046a1934296810102b1032e15b86290ba619d40da808d84120572024c5910b120adc263814f011a01340028345068e16f4082820906822cdc0f381ef05a6049c018900b0166451421b817302f2012406585470a9226744518813046a1122082c5910b1202340268005236a07b4018900b051a18d40638123059e05e406589c110f6093c40940cb86860d1c12a8d2d038a0f346834073856e098c30680911dd616bc263834506863f540a780530ac2042404286730a3a16bc1a385890b7a164413182b7011a032c169820f05d6079c0f7826909da01244cb886b131e2554082879480930d1c27681a30896050c31581ad009201cc194823509ea09ac35187cd0cc6245c18589d0846b257c18189c48287112c1a384ed046a19f428081430cc60c9c19287c90f9a1a8c38b826b04da)) (q (ReplayFast.packedGroup 6 0x68209ecdd11a8a0b0c705412d825a04f2481c90318ee07ec6c9490383fe22fc61b48f1873200c2475c187031207a241dc83b164d23960fe8ea691c307f4348476f89421dba46dc35f16723b72383c3990ac10f962c58b57077d0556161907b0e0e0552171c58b07ca0f6c1718dc291931d4c39c83b508d2395a461d1011015153e24a8cea8573153c15c48ad8c2237fa2a7c54f115a070c6d9457d8afa408245ac01507a222d245fc20103fa314a45ccdff1b9e0b0c6a148b5a0a245fa458c8b1002600245d848b1986200345b248ad837a153a454c1c10ae91f6e5e78b7704462efa136c26d18221f6c64648a786da0dc42518940912f003444b48a383fe07f4618486d838e07241a0477b838e07243bd86f584ee0d02358c1fb0dea1a6c907466987c233a41af404583f60f3402289f4867f390c19f8f76808b004c38487010d621cdc376804520da008c0c945d790be3a1c6a484d71a3108be117836f06e2496c1a2904510da175c141862f04ee190c43c90ef0cd212143124509a1e63a0c21585091ece01bc0b684ea913b123c62b40c1892a030244dc40722b1024e1e2801b1cba46140494899879a49848ab489783f638da447c1bd10e907d60fd81f48a3f132428f4885916222bc0034883897e12a2440c3d104022c64892487da12221ec1ff8eba90f71624809487787d243ca43ac22306fd21ce025804d03f22762437c1ff1b6121b60da918d06e10eee1e7812d002248d2085c3e31d1a378c1dd83bd21fe0e14210810b0ac10eee59d83bb110121ae214856090d321941b6884f1652158434183bc8d6f1adc0304867801a004c5b14865870e490a431c4c30061218615a911490bf217c70e84dd1c19217e26c84db1c292176407803290b707ec68948579e7249ba42ac1fd0121214e72680828f0b465c72790f6812b3f2c3618094816302b4058807f0f091ede42987b71935214e6d08223044e36d214dc3cb1cae0d442378373053517f62fe858290a313146aa484d8632410a28bc5171895212e230857900a5210e1168283185d20fe14780d8871744dc1c5883d9076307c1b6483ba2e23eea375c3cd24e112b625686ea84df05fc1374839890648fa3e0c2430f8119c622d86709067003c8db47618a421d82418c40b184d1cce15b88a68cbb1974399482f868e3b5a2bdc07d105d09561a38254807b15ec01e482b8a62416a413c3191079208e00d887c90430204769481f88620db240ec2ef1969206e320861d05ea390a409c6330a7a18c2069c08101a51afe1f982110d7e4442407c21904be3f6a1d9c223080e069c75a83b28d7f06741af835b0c3616ec2dc85890d7d009e00c80dd004d203674881a68dfb0d6c64491630c82155437e480b8c6a18c48ea8d0f0a7e201e2608560900704748964451863a0c5c06842a5856622f446888cf054a114483e46078312061c1ba86070b4501664c4889700b220023ffc88911ce01643f647fb8aca0efc0c3891b096629dc3fcc40713110c460c483108fd703f425b87e58146188a3f0c7b505910c46188918684db09b43ed81fd18251f7e0c481871156237c1858501064d1c8602788af11ae241439087f08f9b1f2c0c482231b9637046dd81fd080e239a3e5c6f10312061c3e543e7843e13fc1f387cd0fb6238c2c983cf07a233023edc1fb040232ba1f3ccd5199e0f9c39147d786f60de43c047d59b36363c2028d8a8fa3039c7ac47cf87a23d7a16ec8d705ba23ea3e6c1890de2303c1128c10847b06240c3825b03ca0ccc11e47cb9ade088c6b347c9840207ec6f747c591ae1fc401f89048f6f1edc66244ff8312061c27f8c968f87130431847c1996613c448447bd9ab6187202ec6f10292231402e88868f7306240c381e9029619142c047a786da06243c387a70f620dec64d87b7844a32a23d8c189193a089465547a792fa170c4b7478783122dd41128b728eeb2f5c1118b7e8d470c5c8d842b38d460aca2b8c901122615c445744ff991a089464544f189e213fa3b8ccb310090fde034843307ed1da60c48069047e061c0a487690a020c2c5b881bf16e51dae26f861e82f71dac0bd476f893a15823b5c0330b06019c3b4876b115e233c2e188c48edb2c9c1fc476b8d460c2a2ccc5991136201402b89088ed316643788908888f111c5c141498312061c0a4430b8a022dfa0bdc585006606240c3830b0d4605ec6cc430b8b0a019c44387e9115e0acc18547678d96188a3acc72d0c451d5613a83408d0f01d434386bb12fa26ac4c8875507ad1cb68ee91e48e5704d42d5804e8977209446884bb01c11ca60c48031030e16040f488bd104a1fa4159802117c11b7e0c481870dbd1c9e177861e840712ec29082028497092c12b87f08e4b239c47985bf11f11c8e0c382190312305462a804313ee3122172c61b0155022e172808b10b51c8601f84b30591147e05180f68933062418e823c88f712f43114465937a26b427989b30a3e119423d40e1854a0384881447b893211ec3b3876c84c706240c38edb03d2098c2c046398c720a9491e471f86fa22f238cc4c9099e188a38bc00310551c560bf817d0fb91c0e12c806a8dff0a4431946f18452089c6cf46eb89e62562045c2e5011620c2374c305084d1b963bb87e90f4e2092371c189030e197c3c188bc8b2f088c457456b8b2e2302172c2e50ad6) (ReplayFast.packedGroup 6 0x61c26187890556158422d8f250065011628b853b008a130c25440458a2e14ec01c8187097a158420c845b08ae0d6c0188bdb1ba235d46f98e010dca01143dc804f18b512f628b84c1097a00c45ed86e50eb223aa28bc039083a1dba284c8cf11aa16fc46244eb8c5e17441d844db88b601aa075c4c901d60b42249c51900dd1246153847a8177190c31940b9817202ec422448986c618d223ec2a70c4511461598be0889315842618443899e18ba211c189030e305c725827c880306244918cce8793000c0c48565047e114423e43c78c5a03421d1c1890aca08fc60b8e4b1c5e17721b1c18906c502de05b890c86c745bc92642a1884e16645c1405f8312061c02f8b91171a34245c541bb8c8223aa03ac0390aca06ec03a821f054213c426d84230bc90a860dd803900ea087c67a84ea83a716040c48187006207a409ec2b30dca2f8203ac1bb092206ec01c91bf059e04f4221896903760e8c24481d30aca061c1df895700ea117415082e10af225842ee85bf1bfa376c8338d7e8543061c1f183e1043223741508d691f9e35f2150c2051bb20804625420583fa0a8203ac13d059e255c4ad81bb0746122403a894f06c608121d1c1bb0072108c317413d8886124c26d85090c5e074c2b283bf0802154c2aa837100ea145c12e83a308920dc4167813d078d0e8e2bc83a307c2183a09ec13d0a7a19341e489b48a7b26e41b189848a2f06ec2b284010a72177428c4509888601d432a891889b706ec01c91be892706ec248c0390a6613aa239c5810b0e1754018823c888706ec01c84238a6e13aa204c90512160d2c48044038ac2116c8b14401837600e427543c1921224341b18900837701d4167840112ba1024167840112ba06ec0e9856507820f0c03a8039031234f4699849111de42744df864d138638a42ed8443121e10ac1118c8688030b3c03a81d30aca0f0c24984010bb6194c4b444018926074c2398565078601d4167818911fe100426d8da7044a088c70d842b196d100624982cf11fe100c4ad81d308e6108c20081891a9234cc24a8223044a344464385091a99124e0e984730aca0f041e18075007206240dd86570ca20b0c6998491092638a42ed84430856321c1118915213a235a249c9cf213a23e2248c1fb03fa145c8b4893688e701d469e84db1ba9110e20181d30aca0f0c216c6430761108e2b283c30072108c210836f10f20ec2201c1d30aca44e401c84030ede1002201c5650072074c1e18b250a7644e4593848f07fe01d4167819508062574204c2c32399100e0c384db1bee3dbc6bc440180ea0b3c6a2813d1c06136c4ae41d380ea0b3c276840103a60652200c4ed059e351c200885f12b9100603a8d470586374a1e4c2cf12ca26041b1813c878f255c4d2864d13410ee601c8edd06be12fc4a041bb830e06ea15dc4d709ba35220e9c2bb239906564d78d48811f15942f287c080eb0b3c01c81871bba36046a7808f002e004c00d800d19fe31946ff8be71b9a382c1dc8e1510be13b44ae819503a6266c2028407080610047138cbf213220441fb80750d723b3c33789c30a8a250c2b080e711e1074e6e68e0b1c3a0ffc1db874b1ca60d941b491e706e6123c6908b950a86074a1dcc0390aca378c1f1906307820ee41cd8418811f023c632893f1c4a10241e390350a6a45a21e3c4091a9e38743578dff1bba2d241678e1510be13b44ae8195088626c42338e69078e0f242398e27085a19cc70589c309221922239c1891b5e37742de8225121e08fc9318e0b08e3101475044439c2a217c70e848f0a7614f429f87631336270c450847108e63be422189390e921cbc22283508813124c6a78e1d127e38943578dff011e31940c48daf1bba2d245a6803907da13ac2b091690882385442f898d0792252c247876308e20d2c4bc8b2508c2266c8dd8811137607e412b920d0ef21024277494ba28626c470584670d323a8439c836306a5124e70e893f1c4a1abc6ff808f18ca353c01c855309d645a470a885f129626c42338643134e39a44de90ff098a13241e383c91c1625e4423837909263c824a5c4bf097a25e44d3834b1d0124fe70e86af1bfe353c6ee81891b5e061c6c081fd241a32fc34b86990e121d4c74281f31ce2389c10f8e15085601aa357c08f18ca37740c48daf030e3604357885b1c4a07f483a8be70d2e1bcc24581931f8606fc711485b87e61efa357cd4f011e319470e8039214a0f141f18e811c29023e3578dff127e0d6c0478ddd031236bc0c38d8120ea2f9c1ce885b1c4524fe3578dff1a9e37740c48daf030e36041e2868f1ca21c1449f8cbf044624e493783e11c4924fe0c48daf1a9e1abc6ff808f1bba1a5c34c87090ea63a1471389391d0610ac8f792889273385442f83b48d5f353c49c83c5030e360404780030d5d24e60c38d81011e353c001893f0d5f1a3c0008e5d0d5e099c49c493f807215941e68e1523820f0249cce5b011a33fa49bcdd91c4a0b0c6a5409b832e026c70c493583f63a9a498c1630ac124be9378e891efd24b67fb835a925711fc7464929978e30040df8bb6924f129c06c486b862a19e220cc41910d524961ad835f030a2d6426283a89247248c11482271b45248e64f82251959247e58d80d8923b085c8d38218922f2df45e2822317a9244e2f4822510dd241e84e866b05ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1334069816100063fc426284ab0166061c28982a70c5e0ec404385bd1f2e0d0413e8245010a02ac78d811509761a142c88465054618ec07087bb10921eac2b685ec804300e40328021164a14f401288790c5e0c6c27e84590ac2131423e40bb830e08ac6cf40658072008459286350c66150443c40218502008431a806501760ad414080210312061c8b7862f03ce151c8b1404980920d2c1c140bb85020194010844301760aac18040bb81760a06032802100ea000c140829f06620ccc1908315024212dc38c802100ca0a0414f8333060300cc75c429f853e18cc15ec2ab09f90a7e019894885030194010803903120ad41408b21099e1bfc18d863285030a7c03282b500ea000c0c481870ab6116c07c82bd066a0c840f381210b02028c14042bd80ca0ad42ad80f9053e176c2a0802100ea000c0c482910c6619e42e281750502028c090429f80ca0ad42a0802100ea00e42b2853d062a2cdc31980870596133c2e782ed05de15840bc85b508ae072e01d8131852e318205dc0210c6902de0fd80132031019605b806500420dbc03a8003031200c447584731db6098c19a833b22de0b2c0128635039619e42e2841702ea156409440b7804219143708065817614f40c480b7004201d4001829f025201940b282910c8a161c317813103a50a7e01080b7017614f4012803909d21064215842c839700e431a8647164102ee05b802100ea00e405d806702ca059c31986352196171412640bb8042176c31a40b7804202dc2ed8488816f00d43728021016e116c05d81cb0b0e0a7c05c8b9c853f00e42a18300839702ec01082bd0dca00d40c4831317362e642cb8b6e817702dc22d802106de00e429e80250ac210f42e89216816f00d4372802106de06242c281d317c219140e580bb08ae0d6c14f82bd09fa0c643ed80b6857b18d488080b8853f1b9401a8313174234245cf41cb8a82009429e86348177074c010836f007215942b0843d0bbe18a405d402580ea000c29a8543025100860c48021004a00e429d81cb0ac2130c01a84c10b0e1b940e990ad17c2094e3ed8570839700940108e490a7601d400181870ab6116c22b82bd0b0a00cc0e586e5053e013412982190a4a0be410a833521610a7e012853b1c9200842ad845b08ae072c37280330b0a110403a8039030e0cbc01b8139234e013c0fc83d3053e149410b86cb082b042431244038796301a1e9c189030e2de45f58bc117a22ec48f68836853f1b9401985850c961b9445e8825119e23043f484b904ae0d2c03d88c70d7a186c30a869f11660acc14f88d0865f009429d8e490042156c22d82bd03961b94019858500ea00e4001818704a6051c17b833502ea0b2c022425387fe06240c3867105721a7436f882313f5072e019807500063ae44a491c5066633740ba81210a3e188a012c0210a7601d401c8003031215940c3802509860ad42b0845b08ae094c140858103ce0cd419d825f02ea0b2c2db81210d0a072c3104281856a3ae400e845708b603e403a81870502072c09d8139022e15942db9292857b00e429d8561082a12a214bc5650b6e10ec922428188ae116c22080850006013405786171d9214941e9803b08763182129c0390a76130c2b08075000602f44a284a9082a13a2012c53b007200942b0845b0062458c47541bb920216fc41640258982156c01280210a7606240c3849d0c6210f42e885810be10096010853b00ea00e40018189030e42f48b7862b0a7a0aa4094812103ce160422d876f1ab610f43b286850c3900860c48187004a45bc31584bd00420aa401881e480430624012862b22de12f4010821f0a7601d401c81bb0ac211ec15384fd02ca019a0ddc587006a116c09e40e382ee1ecc0f888f4804b009429d803901c6107468740258042392429d83ff007213e401284c10c4e15845a2841f08b606ec0c481870b0a1b945f0811f04a62eac5e08bc31f5646e2129c58517c2087c0d28bdb117a412c1bc8bee823f24f445b856f128d00960128021043e18c41318587023e1144098c4db0ba2183419a8086823f009413184f90dc90096010821f06661914012853b007218c486585c501c7218c2b0404589d204a2012c645066618c401280870b0223aa012c6450b0e13e41998631010e04f2010c4031202009402284f9105a06243f88021177d0116018801d0806015429d807501fe00e4261811f0ac223fc28b845b08ae23f448889050fe200cc3408257126605fc3f186bb0d4202147578689026223ec0508858804b011424783ff1c6606dc019848f07fe01147198f630806240427c882d004a12e40be829700aa01d403387f102ca114c12980790d7a1b0436680e305022f9c5e78b0f065e0b4c15e82cb11fd100e022853b091e0ffc01c85db08063d8c719827f036e00cc27c87770c6213042b0845b0c0b161432544038312100c27c84730dca2efa239c189030e23ac12d84730c8a079227cc78909f115e601c84e880cb019403a80030af204a22dfc0210fe113e629d80390986252475c85610666107c928411f80aa14ec03a80ff0072130c2b0806708b6115c0b2811f0226244401987f10596243c42c84f9056a2cdc1698604880714ec01c8189030e00c401984c3056a096c20181e68af3019424b453d861e0b2c19c84fc8a2f06248b7862b006212f629d80390312) (ReplayFast.packedGroup 6 0x1ee42c286e520ba017a08bc64300c902ae053830b004a012403286450072000c0c38117034a14942b084c1098e0dbc76e80ab227e191c04581b9806223ac372805e834b029c18580250092019401080750072000c0c48565030e086436c813f0ac213041b7882101aa10f48b686290c8e488c2ef413f814e115c0264117827e149408b413f814e0c2c1948064822f029c22d8457009e072a053c117014d047e5b68bed079a2fea08bc025009200e408b853b00ca13042b0803108ae116c3228075031215940c3833b027e0bdc17d81e50b6e0a5c2c281b8814f00e408b853b00ca13042b0845708b601d40c3811f027208ac05381a50d0a086414b9121037108ae03a811f027200940248039022e14ec03284c10ac2115c22d8003015a185c1d58525052e458c0dcc025009200c40c4818711d61b943388bcb177606fc603411f804a012401c81170a760194260856108ae3924322802100ea000c0c38f5904fa013c31580d1091a05843128b3f0cd5045e012804900ca008403a80390aca034c0b18115022e44e4126411780ca0094024802100ea034c00180d50c52058c410836f086e090c22d86ce804b019401c8b25004a21e2024c065099e008403a80390006159408b853b018e158422d845700920134090811f0a4a16dc1778280823f008408b80c700ea000c0248123024200e403284cf0a76158422b81b9103a00ec01c853b0ac2115c026845b057d012601c8065099e045c29d856108ae01d4024813b05f60bcc20a40498072019426781170a76158422b864500ea061c024811f0272013c42e80fc823f012434280650c8a12dc01c84d51eb101260328039099e045c29d856108ae116c01080c71c9206242b281870b6e06940248f59139a08540738067066a097c2c2862720ba177c19787b700ae046c5e9822b04460894064411b8aca177c1c0837b1c7e181c82540578aca177c2c288bd0b820522024c5650072019426781170a76158422d84570b6e07e40d28591000601d401080c7023604a426984411c9219141ff8189030e00dc09c820b01fa007401981e70ad2015c3fe8809102a2004258829d0696012410f88951b9d015e0bf80570bb6047c12b85f302973cfc03d411f9356272c4be88a5132219ec29882c680af1a1c14e88a500ae244208dc03900ca133c08b853b0ac2116c01080c700ea1594176811b0596370c24b83150bbe019c82e8242822f01942678039022e1584012c02502960bb418541178042047c0738065007206240c384570066045c17f8685101e013c6ca8f590676448416f438389ca238a189c7f511b200fc49042ff822e047c019845706b6155401080e700ca133c2928f8b0c2e1d1c17f429d849617cc3d786c10eb601ec3fe880907ae200208bc11f0066115c22d8565030e013414e85250b6e0be408b429d8042047c073829d08ae0134019845b00ca00e40c48187043200ec15f866b0676185440d82de857f061c10c8297057d0a7622b804d08b6019432281870c2e44fc29281ca823f0dbc03284cf0072061c84d829d023e185c050830b0ac2116c22b8525009a08640e5430b804201d4001830a853b019484d84cf004201d401c800301460a742b0830b82c614d4091429d88de01941ff81870aaa116c22b8b95009a069410c803b053a185414b429d830e2db461d8c6b18de003478a41a580ca1854292411f80ca426c267802100ea00e40018565030e41a4057813b0c4a19ac0a5856108b6115c08f89cd1f25052e01080750006058c14e8024823f00e4032909b00ea000c057813b0c4a19ac83480850c8a00840598565030e110422d84570b6e27340a58585023e2d0428880bb117a231c46788c106021a0427081150a56221a08fc36f08ae116c2c2832f0aaa110476e8065004202cc01c85650626089411180c9082e177c27486290602069408f830a86030c0446640c983121edc0a480c917060e0445e432f9dba000c480888508120dd2189c45b03122efc2c28edd06de1b8a180c8c70fd2233c465817f089d08ae2c28189219608ac0a48dc91b761c7c5e6422b8312412c378850316e5021e154826280cb0084043849f09d6021c01084af00ca074a074cec3025103260a48c091c62148c71f408780ca008403a8039010e058c2b0845b0e1e074a043c065004201d401c8003010e3374012812102521584469845b03a603a415881090c45021e03280750072000c04380250242158422d8581019200cc0e980fd0276019401c8087004a158400180750242116c2c080c900661faa064c065004200e40c4818704c6079c018833b05fe1f42043c065004200e40018189030e021c29d856108b6115c2c080c901a208ac0f382a3866a0cec165422b8b020acc01980fd04560a7e05087e48457013411582eb0503037c19a82ca845701340c48565030e00ec2db8b6b188a30e463d81bd0ad503262c080c9061e00c416588eb05da0bac49d82b30dca00ec5b540878042000c06c830f05963b7c393406580722c9422c8065164218ba032c075004200e459284cd00ca02cc25584c501a6000c7f882a902c218bc04380e10312061c11583a10ece079a115c4c50ece3b6a070c3af0e2a01d400180850156045414080e1108a2124423884104561f72140c3af136626b44e389bd102e08ae22a84ac80cb008403a8039164a)) (q (ReplayFast.packedGroup 6 0x4d40dc856101c613140248003020601d4055812101c2049c010856509d20efc044866b0b56074a044c0210aca017409a81b90006040c03a80ab024e00e404484e9077e42741a4866700960ff2071c04900ba00e409a81b90ac2038c24f8b970c46061c92940e38092017401c813503721584001810300ea02ac09080e1024e19e40108565030e05d42d680e3067211f433586331a46188c25f84e904ce06941df8877005e16ac15986e516d62ee49188bd681c70d0417a862281c3062426186330556031414840ab8072017409a81b90ac2012407084c90156188c07580a101e90386024803900ba04d40dc856105f61a1433c85bd0956040c01080e116560cac26284830eca3e2c81a80e3068200c42fc80870279038e0018075007213a40948293172e0aa40ba805501c6008446288d1117a232c31d816f0ebe1eea071c0350dca192a070c0490072017409a81b90ac20bec34284ab0cf2188c07084bf01c60d040f2811702a105de46388bd0696230208bc72b03a5038e02e8135037219e402485f903a5038603a8189030e18cc153829104fa0d0405980d30bf20382044c13500ba06e401c8561095619e40818049004201d40018187022e022409382fb0d0a038c30d8177096e09f41a085ad0bf205d4059849f01c105de2558679004206240c38293055e0ac415391750c660ee425f802f057223144688825118e22f446684450cfe18ec0be84f30a4241aa071c0390006017408180750112049c3428049026a06e42b08679022e00840c481870c46131459e817b165643fc26487650062021c15c86db1be5022602e8135037200e4274804900ba04d40dc80390ac219e408b8075031208ac19c82f50112057c1488b2b0c45022611582f5067600842b283bf213a017409a81b90cf201d402480390ac2045c08a84ab020606240ba823b0166127c2f086330b56209c77586230ad2214459e8587010e00746e780e302ee022431c81f08457017409a81b90cf22d0c0108565077e01d402480390ac2045c08a81890cd609ac2d585e1045605d411d849f0af61b2c12d85fd0c66188c4138851048508ae010805d026a06e433c85650bc200e433580490ac2045c03a815f0b5a0d0411586231656214426487ad0eca090e01886e505662faa115c189030e0abc1588583005e0e9415c872883cb000c13a8838822f040c01080750072000c08b812105f61a14274903503ca1fcc2d687551071079617d86850b7a12ac0108003031215940c383bf206a2d0c0f585ab0fe6178441c823b0142091412d85fd005e0e9415c82a5104906e62a28537022d04d602481350c6106960c38f97055e09f209ac13500ba0124067847d0c5e05ee29f832a819f13f4067862e826b01740248039026a1584317832b0c4605ec153849f09f905ee3e1862e826b017408b80490269045e03a8003024604a417d82ca80bb012403a80390006045c02e856102f601d40018537062a04a20bdc813061e04a409ac5330c5d017608b8039066219ac01080750006154c02e817b206a13a409a812882f7045c03a805d00720cc424180031eb2048409ac30f1655017608b805d00720cc43358335066601240108189030e188c09a84d1034a00c40f2872d0dca05ec18f862d0b320c8c2b1417b830e06241998335006207940108631062e3d44306817a834b045c0108068826b008425f8135027f3bdc037413580ea034c010862f063e0c6c2cc80b91909045e1908319009218c202ec03900ea017419081690891017601c83310cd60cd41998049004201d4001805d0156158408b8135201604fc09081290fe614cc29b80d9091a0c5c84b8c1d00de3d4486b80a6827f0c3c4094135822e01d400180a30242048c064c30f0191045e19a80750006188c16880a10242048c61180c98a6618ca055c4c90a39017603a8039000601742b084c30992188c16880a108860c54090405d866a0ccc03a80030aa63ae407e80530c46028c09081230a660c3c06c405380ea000c05081210246308c29980d88093185c30a8049007219ac029805d099615844258645004201d40c4884f0c8221c42a585b1011608fc132834102d219dc053c599084e017e66b861119a1017601c84cb0ac219140108075000606240c384130afe079c427802d05c20cd42a580ad07e60b2c86f91d080a700e4024866b0c2a061c30b8645004206241b6805f099e1584032864100a621c402e81e70116096c3e0405d8072133c2b0802110e2019476e836d00ea15940c380ab07f2029c4e685b70e0600cc4a4832f02c601743d380c8815701d483480332135029e01c8565030e08548604065804201d42b2905280bf185c0018615015a012402f87f31dba00841b680390cd6191403a81890c8619042b0803111d6014c438808b047e019484e8b3f065e05a433b805d0ed21424064408b80422c7c03a4065804221c4475836d00ea062411f8265068205a433b87690b32142406488ae80bf185c0018615015a3b74010836d011619040dc404980ea00e400182fb05de048409380258a720932010c039014e0c2c01081170ac100860108025009201d40538065030e02ac30b8ee70c8a00e40c4856508b6115c09f85b7006200ec33586150676022c0f286e516b50086012804900ea029c03280ab0c2e3b9c0108135213a0d6c30a808b0062) (ReplayFast.packedGroup 6 0x233c4628887119609242e1852708221b9c6e24053800600d406c8053055600841b88025031215940c3826108be1c6c03483bf06b649342cc80870156023c45787f1078224040118b7a811f00841b881890f6e100404486db088e1e1c202837b12dd02263d88cc8810f0624926802508be0d6c0108565030e20642fb85e506360d048d3821900ef09b43ef4053800600d406c80250ab6247c01080750312159402985dd0bc218a4032924d00e70a8c14f812080cb00847b9807480a7000c01a80d9004a00842aa8189092608fc14680498cf2029a01ac0b3004a156c03a815f018a0584063803500920cec19e82a304c203f40128555004201d401c81890aca061c31a86790bc22e9c8b6817900a611742db866b052e32ec2b285b700ea05e4032803b18c101962b285b700420efc03a817906e2009422081870142028c08a835f06020b241898383031a246c3da87f91b1d014e03a8179010a00841b880250882161483b80530142028c08a814506021a04039817f00ca23bc474830911d901ce32787fc80cb02ec0108371031215940c3817f00ca008c2d181fb09c50196012844112ea25e4256897080a7008401284630b0a0dc42aa807501fe00e40018189030e049c27483db0cd616a42e584f505ce19f43ca8505210a04cc05d8eaf00e607f42ca85a312f9012601a8021018e0dc403a8161018a057c0128555088203fc00181890aca061c38d823b0c6a18cc5cb867921360d042f0808505a604ec23085f708be41dc1df91a704f208642e580af0b5200ec39082490c2a04bc27a86dd1d5e19f43ca85050d4201cc3fd8076806b031c03a8161018a057c0738635004200942aa80390312159431986790a92178460b823b22da096c019845d009e16dc7ac866b0395009603a80390006009405c8053006a012406c80ef1261012605c8035004a01242e78632809300e4029802501e6158401a80b900ea000c0248065010e048a032c03900a60094079856101e20262024c0250092019201ac0b9004a012403a80030556022401a853d09fa18bc18c85cf0242019605084d4806b02e40448025004200d41d183710072014c077856100ca023a044c0250556014c03a80390006062418d829101de03142b085370252048c1518eee80a702e40128053129218bc319831b0579014e05c8025009200e45cb80e100a603242b080fd017a0222067c26d07ce235a064c0e1004a0124064405381c200940248039019e0a8c07080b9172e00940018553013203f406c80531dde02ba070c0b9172e00841b88035004a01d401c8003031213248a985610146019404c8089024603641518537249a023a067c5610193133c30e40bd8142189205cc00300ea00e401284c30ac214fc299812919ba048c17684b70092129405e8624806b009401080750072000c01a84c30ac214fc299806f092e04a2045c07500063ae407b8cdd20dd00d60128039006a00940108075031218cc31782ab06363dcc148405d8546008424c8518806b133c0458560804b009415181870312017432285cd00ba00e4126808b00ba191404c80b9006a009401080c906221b942cc8b7681930174322809900ca154c05c80250092008403a80390aca161443880c905963b7c17682eb0c4a3b9c02585b507f60422064c0b9006a0094010830f0ed2158a05cc05d005e190401c84cb0ac2008442783a8804b000c03a8025025201743228039017202642b040b98c860172012c05d0072009401c805d0192191403a80d3017213f40438039049a017205cc03900ba0324010813f0072017416d803900ba032401083711dea02e2064c533100d02e60108599004215942f2833500ba01d401c808f197a139c37440ab8042061c64b84ff1922323c202890881330084427807502c605a40b384fd1185021e29b863480bb01240c480ab01920c6402e86c505210176024861d0156032403a8163051200e42b0802102be026402480030aca061c23784c501721b2c611842309be44fc59e812709d20efc1e2803104ce0624043872d00961b94129805c8193012401c861d10262cac2b040b98092187a055c04900ea000c0558123025233743b540ab80921ef4024807501a6000c0c386330a7a14a204cc0490c3a02640678d5b10a218ba04cc0750156033c08a80490042026401a80690dca2ddc2cc8e4b0ed5026603a80ab019e045406481390276021401080030312061c0348031010e2e9c13181e901a2166419e82af0ad208540568d5b0172026464140cf819201d405580490072000c0c38129019e1514190856101c205d424f8f1a81c3033c0018075019204a42a283210cf200e42b0856500420f0c0558139027601240c385ad068208540708633165612fc056876d23ba0abc2dc802f0dca3bac1598297180d038603a80ab0272061c09d8021019e000c06481290a8a0c8433c85ad042a0d0402a85bd007215842b283c3009218b415482a706e202b424084c507f200d42c386e50b723bac2e582b30f020512067c00300ea0324094803901c218bc318853f019e12442b040e1863218c2064c075015604ec76582ca815701d401c8ee70e2e15840448edf0192146a044c0750006474202ec18716d62ee45eb8beb03f63c2a024c0750072000c024805d020604d40dc856101560484070808905ca3b9a044c03900ba))) (q (q (ReplayFast.packedGroup 6 0x46848b7803f08ba0db4405403f80420624045823f09321c0c012855523421c9419d805d007215940c383bf009e16dc043866b1f760a5c28682c9007e07ec3ea8804811700d40108663084d021e0108565077e011401285550072013c2db8721093201748d0833b0e4a19ac14b87e10a190116010821f00d6087c0128021008a20642784077804a00847f04057806a00942ad8eb912920ad42854045843e00842b2804500a617842784053804a06240c384610a5a00c415a815c808b087c02284f1030e06240f48035004a156c01085650bc217dc2ff85e508c2117c88086e506b6166475c808b00ae0ce410a404583121f6a021c3790dad00d6012802100ea06240c380350086118422f836d06b600c47b980450bf607a4372807700a6021c04788bd0fd2231402d8b7b06f22de2047c087004a010c01a84610062008403a8f730aca117c1df8187031201142fd81e90dca01dc02989170bee0d6c1b682b9064e25bc3fe896b00b62e02043c07700a60094021803508c2061c0c48031008a17ec0f486e5004201d47b98775179101de022802100ea010c7b980350ba60f22029c025008600d42308187031200c402285fb03d21b942fb80210aca117c1df835b06da20b4457890512020b6434e8327080501160108075004a010c7b9856508be0efc230836d0312021a021c053008a00d4012802100ea06242b28f73047e109c021805f00ee11741c683bf0f8101de01887b90b09017e0c4823f0042000c0c3805f006207a40a486e50fd22314442805b1705017e0c4823f0006061c02f81e9029213c4442405f80421594012845d077e11040c48187003a00bc8d7825f101e079c2c88339042a19b43b8803704ae052c2f740438042014c0c480751ee608fc0228427006a00942b281870086017c03b88eb0062117402785b70e4600ec342829719aa366c6e58e471bde1f24009883680ef01dc0188be480ef0094010856506e611741c68397073e0efc2db8bf717de2e0c5fe8b47181501ce0128189030e0ccc19a8edb16ba079a022c0250aaa19e4190804480bf0624029802100ea3dcc11f842700be0084029818900ea3dcc11f8427030e010c00e81e9036e00d4012807300ee022632082c080ef1f2c0c4823f004a00842b283bf08c6013c2db838d072e1c8c3e687b7110237ba039c189047e00942b281bb0fe21174038804f0b6e1c8a021c0530312008403a8f73047e00d401285550aca061c03986e5003e117402785b704da16640b08679084e010c3e480710f961fc2039c035005e014c0c4802100ea3dcc11f807302c201141504073831208fc0128555004219e42138be480a700d40128555004201d401c8003031215942ee85e1043e0c7c843804500a6057c1df8c17047645b423182cb04b6013c2db8373005e19ac14b807301aa189c28584e9074a049c1dc848b1eb1007e41487ed003e22aa039c025030e09fc314850b00e62ddc1368501115501ce0c4818700e62fd471e8d8b1b72246c3054073831201cc6d5818703561d3437b84070dda363c63a92291bcd01ce0c48187180e31ec6e38d97001a01c40de880c80a7008401285650bba00d4001845d00a6035431481d280a7009401a845d004201d47b981870aca17840c48031174e1b942c285dd0c4e1142022c03500ea000c1e380d2806b00940108565006a0114029845d08be00cc03985dd0bc20c7c2cd407380e6008401a802500a601a42ad8039114e117c22e80b30aaa06240c3823f0b3201dc1ee83db043209b4473888911ae237c47983250f6e0de40444077804a014c01a802100d2062411f855b0072229c3e04073804a014c02280350072039c2aa807500060f641f584e91769014e01a804501da014c0108565077e039c012818900e632941c78077010f08fc3e04077804201d400181890aca17742f08c17063e0b2c8b681290242013c88740738042118c0124065998e019472284071c7d0196207840b1c69014e0108565077e00940c4818708c214b41ad815d00d217ec300823f101e166402780ce808b00d4012855b0aaa008403a8039000606242b28187008a118422f835b00d20efc02984e90252048c66e82a306220bb425b80fd0e3616641659069062a037c2f280650c02021a032c02100d20d6c1b681890ed20cbc0bb87b680af00841b6818700ed014e0128555007213a4012855b00ea000c094812319ba1c32022c035004a01d4001808f08ba011476e83d907d601cc24d8bb4808b014c0c48065047e00d40108025011e16642ad8039114e1174022855500ea000c0c38057025201cc1ee82e3043209b446b88df0fda23cc3d380890fae1eda02bc189047e00942aa8021030e0a8c435871b084e161402b8b8302363312047c0530312019411f8035004a156c0108075000615940c383bf00e604a40918cdd054603f438d81390146051c1af85990b6e021e1f3872080e700942aa857880a7011401a802100ea3dcc01085650bba178418f80250c4e156c03a80030312392c11d807301f9011601a80250aaa008403a8039000606242b280d900a6329422e8461077e021c2f0924d05460112043c02508c2117465285550312061c043871b08260cd4946408780420dc42b283bf031208fc2cc80ab010e1da422385830c52109a043c0210b320094220807501fe000c44288c10fd2) (ReplayFast.packedGroup 6 0x244403988fb05ba0152029c0490072007c012800308ba00c401a855b00660ad407c803b00ea061c630817904be085a01cc01f004a000c22e803308be011401c8591007e0124335805304b6097c8cc40538072164401f80490cd6007c012800308ba00c401982b508be011401081890aca061c1a0821700ae4662024c01f004a000c22e803100660ad40c4818706620cec60b81e70ad2012201fc01f004a000c22e803100660ad40108189030e01ac12d808903cd000e0128555004201d401c80030aca0efc029803f00b2164402e85ad00ca013c14b866b0d0a0bbc274812680bb01642c8802100a6159401f85e10bba0c7c01c8189182e45b4335804f052d016601080530aca00fc2f085dd063e007c01a8025030e118c1c7805904b201944e68b3f0c8a0174687863280bb007c01a82ab0f5a00ba02cc0530aca00ec02785b718c100fe029803b004200e40c48565007e08fc034831d093204dc19d804f0b6e19ac098403f80b2014c01d801f003a011401a80250ab61104010807512221fc4035824b00f61b043d7803f00ba013409c807300be17bc07c8591067a0192039c0451222092c3f88021121200ec0128555088201d407f8427011621ac445859911fe14bc0ad405d807e00ec02287f1004a110400f801d00a62444125807b0d821ebc2aa80210aca061c10c85910b66452417c8427042a0cd433c403f804a007c029802108c60e6402289050aca0efc01d804f0b6e00fa02cc0530042007c012839f08c5014e0108565077e00ec00f8045004a061c230852d00a617ec300808706b6203c482804f007f235c2598c60807701140128187006e00fc02c803b0bf6180404382190f89016600f8025007e0e7c22f916280ab01143f8817f0496007c00e80250aaa110401087811d5a166414a882711f90126010802508be15942f080450fe2244400f801d006a15540ba86790b32109c3c0403f803e00d40128555004206242b2818700a600ec22e803100660ad40f3833504b601ac2f08175009100ee02a8037008a15940c3803f120a273401d4057a12608fa01dc0372262061c10c802100ea00ec342899500ae01a4089811512a6263432884f680af44c40228905006a00942aa8021030e469402c826c80ab00dc00f8025004215940c383c5077e015410c8463139a0e3c03585e10f8101561e2803f004215941df8037003e0074012807501fe16dc231803b07321a143da88f711ce1fb4479805700aa01a44998113022a1ae446e88ef0ee61d8202bc04511ae00842b283c5077e00d401285550b2646943ff403f806e061c2c88219052e1a1401d401f804a00840c48565030e00fc00f846108be17ec2fb85ff077e0d6c032804f00ae017403983cf07a2377c69c8d83116238ac4518d1280e7017402b8025003e117c01f85ff0bee01940c381890bf607a446088e303fe02ea02ec025003e117c01f85ff0bee01940278187031217ec0f484610aca017440088c112da008c36f405d80ae009400f845f007e17fc2fb8065009e061c0c485fb03d211841ad80210aca0efc1b684b311be22ac1ea837480af009400f845f007e17fc2fb8065009e00842b283bf030e06242fd81e908c20d6c1b6805c803f00fc2de80250882008403a81890aca061c2f0801f11d62e9c12d856900ae015476d83390c8a0abc1608581194a1c540398037009e013440781150b2201dc03c85eb09de1ea43ee915f102d01e61d7802508820084424899f138e080c4dd4077932213bc4004073804a15941608039030e2734335912080bb01cc45e88c11156047c3da891b06f631aa00fc025006a156c00f8eb901ee252402b8cdd05620aac042805d00e706240c387830c9501761d788cf0fd222dc45d88b302fe095c8518ecd0da9007e0108565007e17742f0831f006a00942aa8189003e46941b1916d00e6017441280b508ba1e7a039c00300ea00842b285e1006a00942aa91a50bba0c7c0c48c17059604a401c86e508ba0efc274405d831200842b2803f0bba178418f801f22da305c01280390c0a117402785b70cd60a5c5f1401f803e01748b08189030e1e0a02ec01f22c2192a00fc025007e16bc02a80210aca17742f085bd0882233c3f48257003e1e0403c86b90d821d743d785ef0b22017422e82b30c12189c465405d80ca1e7a00fc7e9119e00942b281870dca1174460863d003e01942c8863f139900fe0128555004201d401c81890aca00fc02b809900e616146c6845d077e01dc11f805d234201a40b28499026e0cec02785b70cd60a5c286811f003e1ed463e82c90a1101de0108565004a00fc04c80730b0a11741df8077011d01ce04c803f00ae15a411e8045122200d40128555004201d407f80730fe201ac0ba86791116166421387a51231026601f8077004a00842b2845f010e0efc047c06b0f8101960c3891c807f01140128021031215940c381e9007e118422f836d06b60efc04389090fe222bc480806b00460c9c0324087804201d40c4823f0cca0594034403f830e06240f48045006a00942ad8555004201d4001803f029222143f488c5119e08fc02e91a100d2059445d88d5093204dc181833d22de22ac75c88b705ae209414c826e807f061c0c481e9008a00942aa8021000600fc44291a10a1100fe0c3818903d200d4012855500421da405d808b0932)) (q (ReplayFast.packedGroup 6 0x7aa150c48b1d190a7e2079022853b15cc6bc429b9f4e1c248bf429986e601920a0c3f102810a5e315864321dd0a56726905d094e0a3c5c3429180fe02ea144c345018909d6861840b044e41549254257a4c61fda10ecfed21c9034e00f809f8cb6383200fc38b013e007c06980bd03ee09f40cb809b2456006434b824900c107de6e781971ba9034e05e814d003e065405e807f013e37dc6bc809b1fba38746ea868f1ca2034c70b821d07fe3a841a28659015607dc1128e1a81a7034c03042298c22388a0bec61119fd027e1c5809f02ab02f40a6c1971159032e26b8dfe817307ec0099254813f369c6fb81851af2027c1a28007013635e400d86991baa387414882270195027e65b81551ba901860d58e1a805b4174844828f005a433a00fc01f0cb6383400fc38b00c2027c07f843f08620d1490d84a3003d027e13e80f51c3602e413e80ff1baa06146d3817d0136027c62f885f0451027e1089111009e012c1fa82f3013e05320bec36102f908a691d87530d36465470e42198bd221ba05cc27d017203d60cb80bc8173375470d80b9043a0ffc80a8da7044a41cc70e40b99c3635e413e80611c2e05546d381bf0f0a02e444c8e1903f203d462f41558726498c2a6926921ce386413a8f4107da469a03dc01521c5018614a815500f608644ea8185003a18448ff8e271b5e0a2400a806080f7055414a8219030a47fc3088daf1c4a37747fa8223162233fa030c4d913de102c11486b310621d2c4158e8f0f361f6403085c70d42115412b807a843322b40aac295068a37dc65b8155030a369c70e821913a6386a10cc40b045241cc6ea41559c320f2c0c28da71fce006467b82191a36375411181551c390a5613e885f052a15cc00d861105130d1465f86990ea639c44f78288852b0d146bc8cb700361a647508aff08160a4e70c82918156386a144ce27050302ac712427d915a37da13cc015002233c213ac283039e06ca135c01504d509c6349821f0d924014037426f802a1c42136c58b06d509ae1e68e752475099680b83ba84c7218475c4261801e41e212ec2c3249509662c5805684a7162c823424f849e002c0088b62849f2e240048c1883a7074c5c4800d19c1074e00b81d282eb05d485e83310e2509366158bd9001633c20a4c1491fc9092e125801b001e2eba125cd73001a2f620aac4dd02a9092637d87090f2509160cf87e70341090e9068fa110e908fe0cf8ea90341032e20587530f46032c861409588de099c04a423d8386492211dc3cb1f7d08c60fe86f30e12215a0a8c18b02a108ae0cb8d48843301f405e405f80be3a8a10bc07f239d085628a890680e701cc87c420380fe41ba100c07d18e107c6007824e83d30b0c35a41e7879a0082014c1c107023fec0148fe283cb10747dd41d380162eba0e8cdbf209e3f1a0e5c35f250601320ddc3731e0906e60558c62836302ac70441ab868a02aa0d2c7430ea20636202901f1dfa0d920c4d1191ef645820bdc17b1c35061e09c804c82ff143c246417d817a380a046c1fb011900c6900803082f711d467e417784620d020b7c39d0df9038e07191d882cf0f347f3408d879a02320b2d0c31c35058e1a180c882c340ec415415d880a49ea0adc44b058d02c62078229016105460d181bd125102360468000829f0f3423a8eaa8297087c0354149803647b20a3c22508f105161b9873c805315d41968028827f0d1c09ec197000d04de91480131cbd02360468e5c826b11d42d0408d84ce0232099c1fd106d04c601c835a825f006c6fb411f880a3a842358f68823721840f740898c82022208bc48b20ee0d7c1b983c50d19044e81e828f1c9a421c4938543205d042603e80ba8207135c75040fd8796232207dc22d1f8903e640f8f990afa3d6a07bd1350cb2395207ac39324c60fb402740ef802e1a5a076c791053503ae76e847f22f103961a180570f7e122c40d85a71eed038e81f8ce281c308043778f6c81bf0dec67140d988ce3b1a069c22524b1000e001834c81a3000c41740cf800645ea066c00322d503260018f18818f000c79b40c580063cca05ec0031d8102ee0018ebe800f000c00340b9829e465a05ac1fd00360f2c7ec833e81631e6c23640af80060d0c82640ab80064132053c225080a029c32a86590b920e9c1db40a7880a089443f80e503ed028e9278fc110f502861e68eaa8133034487080d4811f09ec751907701f6017a045c0d5036e463a044c6310c66204c8d0903d1a1e220c59340878c823ec4043900103aa12840e88079167a206a043cfb91f6214ec1c481b1224e161c12e902b0baa116c1828b3d07de0d6203cc283068246c40da407782d6019a03ac6951b7d01ce13d8ea320ee00b402f4065907a0dba02fc48b01620d7a02ec3391d7901661c8874680af000c2b3405584e24362029c003140101261478e6a808b08a42d2403f86f22d1a01dc0030f3900e61cd8706806b00648dc402580163c12010c02106ce119c2358ff9069d008639d873f0e5e1c141a784690769007e001806923c203340034003807e00e400f802500061174019845f0076011401a855500421594024833504b605d448885e10fe201cc2cc84ee809300942aa80030ab6014c1f68049003e11740188033056a117c0228021031215940c381e7068208542b482c105fa42542da823f0c2e) (ReplayFast.packedGroup 6 0x48440e7405d81823754060829d009200c402e80bf032a380c70d812f011102fe03f80fb1c0637dc70d8e0d03e202fc5ef405d80620304024829d00ba38740028d49025e1a5c3848f35208a07f42c58e18811b162c822405d81820a74024803100fe03ec0028df70d2e41142c592111c310126060803100ba03bc0f28d79011a01fc12b8048811b030402e803110a603fc6bc8143071601941b98bdf03a6385c67b926d245d017606f808d006203040ca811d00ba435411b8f2900fa439c916405d9baa3874701805d10be0b0c3a787530da61a6c0868f3503ea04ac0fc81fd18be01441f98e18811b037c0608031011a19a414e8dd51a92387470d8e1903fa3cd43808791025a0394245821d1c2d04b667b8f29002e3d2206fc0c10062001403f811d01be375467b80170591037e06f811d006201fc0608cf71c06383470d80170319037e08e8031018219a406f8c5f1baa3864009869708f21bcc10f8f75224904766bc80c18062053430880c10716079493188650ac2050c6c08be71c4637743558e2507de08d2077c1e5084a21a2060c0c1029a00c2060d25719b604742b980c1006203bc30890d5046e00c470a812d2172045a096c0ff1e5103be30880051bae005c0778231050104763089257018215cc018811d1c4e38540ae84050e96394c8f381491d4904760ca80811c2a375c00b82de81e7052c23c40f185863cd48c2810c81d3004c00b8c208183184406040df8552378c74684c5090a2cf420c88031949030601881971bfe037c018808d07c63a3487380c10916121485240c19d1a382c6f1837301fe02041548e87110619e48ec86350e8209fc59e86c90182054c65240df99b6184401881971bfe037c14e80310cd2382c1028c6500263d24794828f20ee051469040df99b61844018829d18ca495c0fd801301fe444c7a484951ed609fc23c83ff04e1023611b90d51d0610ac2c6806f023a42ec4264049832a034c70e8dd50586317c4f58bde806300c40248b03032a0b3c0038e1d1baa13b4161885f12bd017670d8a051c19012605e8031009208dc87391452459012692b861100920a745818031032a006c06f8e14809300c458182cf09da02ec00388b91a5a257a018c0bd011a01241488b0300ba001c2a68dd51c0638346fb8d79003603a409c818702f20f140fc803101e603c4096906908de0d547d6873707fe484480d8b3f1c3103a66fb8c5f00f60b741e683790ea6385c80f81d71eb6386a02ec08d160601241488e031c1a2f7c6fb8d7906f603a4873807b018a04e402e407b9bee317c16e873900f503a60468049052237dc5ef837b01d2134c135815b18bd055e1e688328277014c70c41218c2236046ee8c6508ee3852046c0bd00920a440908007068e02340bc81f9030e0f1409c854d052222b42b9801b006203cc078812d1fb241a2096c2f1238e0d041f691ad04d1023645685730036184466d8c65011a385202ec15700b9048692b80490522092c09088ad0c2234848fe8be68243057c81e8285025a210c09d812105d20bbc890415b82be0a3c8a28203054e04b202ec1390f8e46b402e40e982be10e48d680e882af017413484e90aae141c131821680bb0b2c174805c825b40f48448285045a07ba044ce0d10be11c2024c0bd0091021e5f38c6503f63e143798f7d010e388a024c0491c06495c024c1571baa2c0c0ab8049032a13b46bc8e1d1c1a33dc26e82c3025a022462f415799b6012458181950ae60af486a8f5b228a09fc0db86111c2a33fc5a68b491a42005c24a80ef0ec61cf40c081571d021bcc118915702b50af658180490ae606543088e1519fe052600b80df9bd2389a044c00712be21cc8d682bc809301246ea8cdb00930a74024823721aa3d6c0db8089017643142a6914505060b6407d86970de6455c0c98c5f03f23e42044c0491eb606dc14e8149228a022416b8d1b0d161aa467b8bdf01be37da16bc34305931a5c11881cf81563862044d0d504fe08dc09184950111048e3088d20811306040a9806680930a745818049011202ec70680fb017e386a07dc01b243d02fe20290231bee0dcc1bc803303ae385a044c0bf00922c0c14e8e0d1a36022470d8bdf03e237da044c1490d161aa48738e1b19ee2f7c8f484051c2e03ec0ea8ea11ed2134c247808920524a1c09140bf960602fa024cb03009202fc05d82d8817f439c0af82c9211220fc0e784a500d210d48fa845709d2469c16b404983aa02fc0eb804923e502fe5818149059202fc30882de817f052416480bf04fe022430882e0817f0b2405f42e197fe34947168f131a1502fe30880bf05bf389c5158d20817f2ffc6928d0b01ba125405f4149800e0d0c0a4412d83f604b216ecdf718be1ac46ea42db9c2e37dc70c90c718bd0b663088dff1a42388c78b8cfe825309dc312412382523bbc09142d782be10e4636812285a7087c74c42d1884a4782166c1c110e90b069318b3d05810b260af828f107e0a1461442c79f0e3ddc40d866a85833b748128f8724c6337a15fc3eb1ced046e0088ce681330a3c81e90890abe046c04c42bd85da0b32045c28f0116422215cc4d90a9d063634c87450ea6063215ac00900e21572159c00b1d3d072e8d381ca855f3acc747873f0e963c3a155d0231dfa39fa154c42903890a9e3208ce4854b103c8a842a38cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x2de2458ea30f7e09ec5d240a3834601cc05180b6819b09fc0e0837d113a3e8a065c425019601a429f85e681970d0c06280cd05a102de75190f90062097c5d140a3891641dc87c87bf04f615fc10a8620813b3e847d2409183f227fa004c009023900b601680e080bf030c434402d9c9a00b2018c27b00bd007e1d6801e802700c4009408d90760dba044d07701d501ee1f7848706bd004e009829c807f046c61f4013827200fc00d827d007e005c03d8013080e045c02e4013807e005c0098043013e0f8c3df805d82fa33da021c10518bd00fe09c808d007e01742c4807b0112010c6fb869901221d1439c8e1706f245cc1b286d7078a0ffc1df8e0c8087023401f805d00f60224068809d0122184404f80431c45027634c87531bea101c06583b681231a6439c858903ae39ac86285f5249e45d4051831706e60ab47e68b3f01e1023603d809100ba022401f808d06c232cc04e902303ae39ac8628373062e04342c2408d9bea02346fb409da0460de47078e17023e3882048c05300bb022403d8091013a37dc70c8dd51c1a101c02e409d80f60224048809d0d2e1a643798709016e384406fc4071d4211ac88640b781fa3de46e9409d80f602240488df51bf6101c06f4091812237dc70c81011ba9024609f827c811b047c6fe4089827201ec04480af03d6027c1b08cb30555022603d808901a203b2044c08d007e01ec1b080911966024404e86990e8a1d4c7878088812302740b180911d1a378c24283730072476c0e24091812218448c0920b1a41023603d80b7011a03b634c87450ea63c3c04f408d8686023205bc07b016e065404f885f248102de06880b700f5024670b8e191baa012470d840f012102de05b83e306b60dcc14f8098816f1a5c3848195239208147db80b68113383c7088e1310aa374a043c3e10f7d012645f89031bd500fe01f808704960a440e9403f827201ec01f8049113630ca024c07b007e101c0248df7020637fa01fc03f00a6027a01fc04900f60224203803f01da45646fd40ed880e04b46fb80df9b9e07f49138f6b1a2d00fe5ec8be3007e0f2c5f08b130e921cbc0764099a302386a024c07b013201241a18b150172386c6ea80f71c39012603d809901be38640248dd481bf101c3088cdb1ed638948e18d208173047c8c04099811216444f3805324fa1844706408980f60224068809e811330cc0448cdb2302184406f8e248113386470d80df1ba9021e03d80870496074c433800d16ee2ea42458bdf1d1a2f7415c8b9d00fa039404c4087832a04e403d91c9025e1a643a280b9011201240908149010e0b3c276885f2482385470982c312be02aa0a4cdf51cde37da044c08917b902e634b87090686217c9208bdd1c2a02e479a8e1303fa02ac090412fa39201ec34b87091866014c09781459c4a184470c412f83fa037c79a80d11c4d04b6203837b047504867088e6f1c31037e0fe8fb70e16037c3808023211d037e20782270d6e3eda05cc68b1d1e1a5c3d08709081e089c14f825d1f6e0a948fc926f0b92018c0b08250811339bc5ef4087881e47ea03dc29d00f6091a03fc58d00ad01ee09c91c900f6021c05c80df028609f470692691c32034c5ef8e1d04963ed47f3868b0d1e1c241e28e8f0e0a05cc0448d1b10f607a470d819500fe09d206fc61100f6472404380b9028609f470a92691c4a065c069824b068a02ac0b9839103aa190492f8e2720021284217913502ea065426981828173021c8e480b902423d0470640b980f602e40a18df6817318440a18dfe810f01ec8e49015010e2f7c05c81431bee00345a18e1b1c3a040472a8e19058635241f4839107c902e65a18e1b0172317a043d1c900f6405430883ad068a2f9c00680871bfe040493e8056810f042c5f8808719fd01ee8e4814500f6037c069812f1c2e38345ef812d1bee00344468fe703f21d5a096c0d317be003444686ab03f238641f9804e81bf042c3088df70076094c04d407ba392051406f8349025a034c3088e171c1a01ec1c08bde825b47240a280df168604bc70b8c5f1c3604b409d412f8c22051206fc12f01a6219c3088e171c1a317c5ef81c303f6455c06f86910de6386432c875103560592097cb430c22385c6fb8e1b025e089c70c892f07162f7a0a2d1c91c3a388c0a28c65029237fc0a680d317ce0e040e18197003639847d48f0304ce11bc23a80db015a33fa0a6c13f1c3905261a28e1d0216034c5f381491c4e1aac0578e248293070c0068e15044e10bc49781951c4a031405d909719fe06ec74341459c4605245a181451c4e37fc09680531c4905260fd801301a622345f341459c462d0c7138227025e38941c5892f17cd04e665f8611196d04be1a28258825b0f441138218823b01c44f8410d8c06090207dccb7032e32c2078c3c5139903be1e8927081c305cc14a40df846223841e7875101c219441da40b79c4e318c16180b68183079416040bf802e00345c74093890a0d5a044c1f90416084c1418f4880bb429c3a8921080931a5c11840318182375401880c1009201746bc808904da034c70e8df71c1a04bc5ef847718be393468d8fb51fd21c247f386d1078a01fc42f80f080ff04bc34586a91bee08ac915807f012608f4133805980b2385a044c09b1bed01760608dd500ba00c402480c1023a00146fb812f0d2e) (ReplayFast.packedGroup 6 0x1a6121813880c7015434b86fb0d321d4c15f834303be005415583ff00c602cc06480bb0bae0ed41e2835b06be0dcc8a98b3d1d8e05b4247806f1cc6035a031c6bf186601a430880631a4101a635f8d1b00c70b1c04a927680ab002c619403984fa00a402a8069002a1a640c687450ea63c3c09c80392302018a034cc33019a04b202ac029001630cc02a8063239203ac8c040639baa03ac70d403981760a1c0508287068601a4067839900722cf47c3405580c6031c00a86bf0c2247242ce8e2300aa06540548cbf011246743a9869b013a0eca054ce59050e028604181cb07d60fc42b0816d07ed015600a86bf0b3a184408f83430192348424a8055078a02241ad835f23fe0e640348b3c80ab01547368cbe80c7375470b8063002a1afc70c83c506b60d7c1cc8b3d011232dc034809281133094090406988662c7a031c6bf1c3238746ea8063032a0b3c27682bb058603f457b81f907d608540ec8eeb1601018e08f8343002a032468d8055196e101c1578c25044639b403186fb13f901561a180c9018e47cc04483730d1a0ffc03580690bb21eb440540298052380401480a918b637cc7058e0308ea03c2014c09f018a02bc00a802908ea015407280a118c500a605780150152040406280ed079a37540148e1a81db312c83c8c62818b02bc06284750142010a062c0af18be0f3401080c5020502be13e80a9815e02a41a18e111ba6317400890790156384a057c0a9015e381c00a80ed1ba20d0c83c81b0815f04dc09d8135002206340579180826b0d0c09a8c4a827704dc054859c826f380c054813700220d0c0c68292826f0d0c6258c5b18c204d607581b8823f07747f940a980420074054861118ca047c8e48e15008f0f3c023411f80223192054cdd51c06317c706811f002202a465b401f9c06007c5ef40ed849e00440698c5a807b0d2401e80ec825f026c05e412d8452385a088c06b00d2087c088921903e50486384878d1f3e3e92066c1c10d3206a43a2878f0199011e0ff920d0d320994000829b20321e6435682211e5e167c0238e7d05ce24cc162871d0d75047e20389da823b1a6439c8a5f1f9a47c471c411b802a2fa483c41178342067c12282b724e504561a390fc821b08fc1798109a1ba437c1af406d822a01b2083c20d23a504161a0820d03b1040613c8c1900323162076cdf3027e380a073c3cb1ec100be0f08395005e0ac48eb40e183c206248b240c583c2459432090d10bfa45d410d4021a392008413e8015049e090c062834300861a6434b87530f321c24124808d230247fc5a18022818b0054127802104fa090c1a1801500861a6434b87530f321c24124808d24ae18448c091ff19fe03440558e151c4a02a6155829b07fe052a046ce1d1c360344055809f01da3862024c1c106fa0742011c3450fa6050c0249263090a019c046835f0b1e3fdc10a8431087e1874094912f0c4e008a048cb43084a448c035831d020d019e1f7844c8047178c11c8176804330cc01080151856091c8e4804300ce027c5a18053004618442ce813519fd008e70d8e19044a07fc45a87cf00460562033c3cd002a30ac7f34057860e05fa02accef1896053c6e94021802a47240108c5f17be01540ab8e0c80ab0dec0688e1b044a22d409d40219856184467f8be718ca11d41bd80c4802b003413e91c900420d1402b80f5002a034c029803d813600ea00ac27b1d4607e4006827d034604048888589002a4852010c27b2392024487c8ea3001a09f4082809f004232dc08481e100aa02a4588821f044a386c01e806701c2380a033c20d0cea019c18c880a807b00f410440e19c2e09f41bc81b72012187c31b85770f1a1cdc16d40a980fa039c0548d57051a0382084c27b0122003413e8021196e068c0809111002a2c447018c3318be087c1bd83cd21723efa010d0f91d46184492b810903c2388c1bc8021079a0f2c63282110b390426308827b034604045f3911106f6079c6324105a392003413e80d1027e2c8c70d4103a426385a080c27b21f23a8c93b87ef0e6645da01ec5890cea3d442ef845b05aa00f430f40fd8586137473940f189ae09ba072c405049200a43a18751079a0da41db846b18bd00a65018248801f003c0144091833e02440d04015802a003c5b440cb841a0672062cf9b235501de11c8076816f3a5434d879281470894923404d87d60132043c611230216748ff9257008a388a03dc86524b6106c2b0400d816e47240068087053a003403d80a301ca02bc06580491c3a386c062809e8197216c70b81bf18be24d465b40c5814e380a051c29d001a0394051885b2302184463286c71c45028e057800c8093498c43281e50ac1003605191c9028a0394006829d03fa012470b848b20ee1efc06881bf1d1a0dcc1e2877f026e31e2024c29d001a03940fe861120ee1efc0688e231c4e0dcc1e281bf0efd00368e4800d053a05141a181fd00921efc1e28e1d1c1a03140ca82bb207101261a190770f7e0dcc1e292570c22027c0848d21018a47640f189ae801b472400680cb17e20a741508dcd01e201240a880f79d4e32da078c1a3186616748ff878311c9003600691c881db224487a400d97e20a740768e1903fa034c0a88e1d051206541618691001a30ca076c0d317e20a743088c331c4a1aac71140eb834a0922070c16b0401)) (q (ReplayFast.packedGroup 6 0x387200ac0210022006c011809f002e00cc0fc81fd028a006c34c87390ea6005402783c51fae0ed47b084691c2d00ce34b87090de641d40f981931866087c0db806b13ae00ca00bc021002e004200ec12d068e01fc0588098802f005c021834708f2089403f8098802f027c02183cd03f620d481b8099025a02d432081450eca3c7c8ba40158d321d142fa916322c20dcc0db83651cce0dfa008c27d048e00541118001053a005c0688035003a11e40218bb30022051200bc01500020a7404f8407184a1bec3848036802b005409c4011801a00040fe88e5241a064400b803b007a00448458b92807b18440b780be807707f447289f9037e005c67c403785563b8c0c78fa4802b008400a827d01a200dc0a38098806f003401a80410085005613e801524ae00540108037001a03fc01d86111c2a3a0415583c507fe0d7c0798485214a010a01dc01702f900de00a8021006e065401d80290d2e1c240068005013e184405582ab19fe16741ff81fd20ea011c08880428077005c7204015804200dc7068e031bee38740068cf7002e1a5c34787090da21c1400a8e0d000a003467b80170d2e352415583ff0d1e1c143cb8709031a02340888c5e806f02ec13e4035806a026461982251fa207f40178bb30b3900d670d8bdf037a1a946df8c5f0dee2ecc3769128805f30cc44b80428047008c014c0b9013d008e7068e1b014e3872010c0010539005626e82c3169e41ec08783ff043e054c037401181d200fa000d1c90046000406880210022095400a80e1185600da011c0110042000412a80d101c200d493b8199004606dc0088001002a00a41268875196100a61f1804e8047000406880210022095401a9277033200bc0db80e1066200540118dfd049a01d2011c3e31d1a24ac15f848500a2106459e81c525050086000801104aa008c010838b0076026c13e4021802a008467c802100020d1c00a8cf7005204f467840298046004400080150082018a010c12d00460004068801104aa00846ec8dd11bb600a4653804506e60de46f18dce805300040088347002a001c02081f68043000400880d104aa00840248063005200f41bc805480c7000406880490022378c1b980558002004412a8087196e380c0228e18809300040688098805300040088255034632c46f987b71bf637f42078028804300040688023009200640104049802a0004008827d00830f8c7468de3090a04c415480928047000400880150346008c024804119f200540008011021633bc5c48c81049a0b32024c015004633e400080d1004600040088255002a33ec6778cfd19e601245c440238002004401181a300824724619800b00d1010693185e7093a0f74048804e8047010400080d1002209540d1811704e6008c0f6819d03f230cc031865f00a9018e00080d1008230cc00881a304aa045c139802303da06740fc8de306e6015604380550382385a02ac001002209548e4808701ed008e0008011066a081c06581b7009e0f141f1802300aa481470b40558046005412680010022095432e83510e621be40d391c9010e028a020c00101a2004400a81a30082436c0d0819d04ee06dc0f6833504b6041c0278f93078a0f8c126802300ba197402a83510e621aa437c8ce31fc634541128d1e80bb385c702805d17c101560118055179d0106008800101a209540d1811704e60834020802300aa472202ecf131a3901560008347000e065c08d8e1a80830f8c7468de31256121430c83a908321a8c02690ab00da0ef2011c001002209546fd8bd91be6373c6fe80491bf1004600080530021008683c813f1c350046020800101a200840708011002a33bc67d8c1919f2008c67e40418002034401080e1002a00446778cfb183233c467e8cf903fe056408682250bd206dc10c819d21a241e41e28eed008224b451f404b9a92065c6a1402387a2244a008d1c90046010c0088037a0f20262011c0d10003000400a805c8003027c011804b005e005401b86bf0002034c126815506c237dc00f8dd50486098465b8e1b0862425201bc001006e04bc13e40378002050c011c12d0046012c01b86bf0002034c00a824d18663e5434b868b0e721e3c37d86a92392003c13e40238002034c02580231e5a00dc843905d00aa0ffc1b98c331f2a3a843c782bb00c647dc0ca40639c2e375430981c11152090c35e8f1113e1008e00080d300aa30cc03186111c46184493a8dff000247240118243197d018e34586a90d321ce470b8e191a3607047fd8ce3053237da025c00101a6008201cc1231a350006000809e806b06240ce402f83be083406581a103b61bd2014c0b723d5000612380290072000401a91c90096459410881df002a00bc0704035800200e401491c900321a6434b8753049200d46658211036e0dfc10f887d013100d600c86990e7200d41bd8f83028900d65f18e6517bd000601c80290002472401a804b803201a201ac0190d2e092409680190d321ce408f801506f200d41a8835307fe0f140bd806b234e08e40824001807200a48e48019006e000434c86932222084439c86c304ce012c027812b078a025c7b084751c2d000600086a70d2e1bec34c878f0e72018c1bd800f1f06387a031cbe301ce2f8201cc03900c609f2017d165041a01dc01740638052018c0f0839d0065018e02a80632392) (ReplayFast.packedGroup 5 0x3fc0028611001630cc00b8dd680070014006800324ad003600680119b5e1844002400d800a003466d400f9ca61df444e8366800b00640098b591c2e0014009800f036e224a007c00f0026002c05980310021006e039808e8023004c0c2801117be33dc012800a8023003c009837306fa3b745ef800b01663c9c0529058801f004c5ac812d04fa00140098185189a003c5ac91b90d3210142078739013e04e4029802305b500160028246801f09f4002801316b206146268e031c2e2f7c32f8e1b01a2383437586d718be008c07d4005800a004c0c2800317be2d646fb8e171c1a026c62686eb1fce317c1e28211009d00160018df700a6026a001c0131126071c0e48065070a00740c28b59001602cc00287d30062000c04180110066163c03d925b01f208bc0a0835d02ea04343c5800f0249004600580b3006201941c28387003a019c00885610d7e0cc48d68109003500a60fc801f8d2e1c240f991c88033007c6d3400b8032002c00fc00d1ba9002e00c800b1b4d00668e4800b001a1cd2005c0390102044c123803901020654014801f007200641b0800b006a0a8c0098b5900fa04b430880d1207a422470d830d001e403c2f4810d23920b0c52740298032002c1518144803f00e400c800b05460d8401a8e1d00fa33fc63291c90b3a482414d400ba39200e404081950072004c00f8e1d1d4a38540c28be7001639bc01491450271007e01c82c3003e18449198bdf207a087c1594019807209f40cb9233003202040258dd51c3a0b4c81e4031830a00c483b84cd04c500760328385070e1a0c00e403580260f8c6f18925009a42ac22c8119225900ce061805f07be108411a402f96b2004a011d0e70029008600691c8803f0614009401d9db2356c46d401b82d2049200bc37d01c500567c7877b019500467c78209033a068413b886c801f3cf444f819c801b003c00680f50021003e010800d003600440078cb7002a38345a180531c32239409981bd1c2e0cdc5ef401580220084006800f196e088c70e8361003e06f44728e9d1c32195432c883100c1003e70e801b24c6003c5a1842500a6179c70d836d1c321274112837303fa22d47f78e9b18be065400a8e16801f387400d800f010a02f4915809b1fde0182007c3611c1a007c67b81bd1132006c1a48f850d321a2c4ee86fb0f1a1ce43548267001e016200ac38d16a5003613e8011002a2cb400b800d004200040e98139111e30ca00bc01101820056008838b005e0082008c2470022008400a801b002e04e443a868b037e007200bc01b006607f40298144802b008400880150036027c09c8223080e037c74f8ea10cb2))) (q (q (ReplayFast.packedGroup 4 0xac642401980320a72013d1c90022061461586970e1206bc10f900280470d84330829e80132d2c7c78011030a30ac004801519960cc419a81b7025a30cc1c086970f1a481c03c4009830a3d5c09c80431866014c00482b5013e101c123400d84fa0a740008f8f0046003486a8c2f239206d410f833b169606140088027025a010c6198381116a0512013c20f0cce04540948057165616ec73d90b4801b003413b8dbd050500367c7800d039a066c7ff823304123d6c0c4400d83423e3c00690e704110036147802705f206140068247052e187a006c00d035a067a006c00d0022009c17c8331030a30ac30f86250c8612342a8817100de0ffc8ac8c32801b009c17582f7001a0be4008861f0c4a190c9354027804636f410d40258516005200ec05d19f1006e6018b2f18010046008903d051e4234626821f00523a8a008c0110032091a008cc4f06c209ec793801b08de188c4a4801080030a740008daf053a00043088da68007123c0014017891e005a00dcc4d0d3219848d54009836606dc0da821f056a3d5400440038006022a00cc0031859005e00180d48023000c05640078006001a006c003024d002e1bd8071004d001606c835280070084001812d005e0042001c005032e09f40068003001602cc0098185112606dc0e4801b0106) (ReplayFast.packedGroup 3 0xa74000827d002206140029047185630cc017812d02ce03bc04f858b028900160128042800709f414e8001000a00b40138247039a06dc00881851856000c5ef837b1e063b1c06d80168007091c00881851856000c3458661001e2f82001c011030a30ac1bd905f0d1633e472986a900063e8a002c29d000209f40068027039a06dc0048011030a30ac00c824700521a6401187390036007c1bd8004803f091c06f8bdd01a22f9200dc2470022061461586990e72008c08e801f003630148da8014803f1a6439c86970f1a0dec8ac8f0313e20d4c20684b500b613ec00f83770aea349c06e8d0c80532ddc6408cb71972)) (q (ReplayFast.packedGroup 1 0xc0028011030a091c0048379051e00bc00e4009827200440c28c2b048e0024147828b002a346c67b8bdf0016317a004d05f0e7a0a3c66c40058006) (ReplayFast.packedGroup 0 0x848be8013031600041a1800680030a74000827d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27703 : (runProg 6 (evenMask 217) (s27703,get4 s27703 0) p27703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h66 h67 h69 h72 h85 h89 h105 h114 h115 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s27703 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z4014 u72 72),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1114,(R Z4779 u72 72),Z1114,Z1114⟩,⟨Z1978,(R Z6863 u105 105),Z1978,Z1978⟩,⟨Z2878,(R (R Z7697 u25 25) u89 89),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z443 65),Z4182,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1377,Z5382,Z1377,Z1377⟩,⟨Z2177,(R (R Z7042 u25 25) u89 89),Z2177,Z2177⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z621,Z4382,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5745,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z7249,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3517⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4582,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,Z6743,Z1834,Z1834⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7521 u25 25) u89 89) u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3762⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,⟨Z1159,Z4943,Z1159,Z1159⟩,⟨Z2014,(R Z6916 u125 125),Z2014,Z2014⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7719 u25 25) u89 89),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z497,Z4234,Z497,Z497⟩,⟨(R u32 Z1430 32),Z5442,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2232 123),Z7101,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3335⟩,⟨⟨(R Z665 u69 69),Z4434,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1608 96),(R Z6205 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7352 u25 25) u89 89) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4642,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1864,Z6770,Z1864,Z1864⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7568 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3824⟩⟩,⟨⟨⟨Z265,Z4094,Z265,Z265⟩,⟨(R Z1198 u85 85),Z5114,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2030,(R (R Z6960 u25 25) u89 89),Z2030,Z2030⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7797 u105 105),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4278,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1481,Z5502,Z1481,Z1481⟩,⟨(R u112 Z2274 112),Z7129,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨Z706,Z4482,Z706,Z706⟩,⟨(R u96 Z1658 96),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R (R Z7433 u85 85) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3647⟩,⟨⟨Z999,Z4704,Z999,Z999⟩,⟨(R Z1922 u69 69),Z6808,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2796,Z7608,Z2796,Z2796⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4146,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z5186,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R Z6987 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3182⟩,⟨⟨Z588,Z4332,Z588,Z588⟩,⟨(R u32 Z1532 32),Z5620,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,(R (R Z7204 u25 25) u89 89),Z2318,Z2318⟩,Z3460⟩,⟨⟨Z762,Z4538,Z762,Z762⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z7489 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3688⟩,⟨⟨Z1031,(R Z4753 u72 72),Z1031,Z1031⟩,⟨Z1956,(R (R Z6833 u25 25) u89 89),Z1956,Z1956⟩,⟨(R Z2836 u115 115),(R Z7647 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4022 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,(R Z4794 u72 72),Z1134,Z1134⟩,⟨Z1991,Z6870,Z1991,Z1991⟩,⟨Z2887,(R (R Z7701 u25 25) u89 89),Z2887,Z2887⟩⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨(R u123 Z1396 123),Z5392,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u122 Z2181 122),(R Z7075 u105 105),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3317⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4390,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5818,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7267,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4590,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z6753 u25 25) u89 89),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7533,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4062,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1167,Z4951,Z1167,Z1167⟩,⟨Z2018,Z6938,Z2018,Z2018⟩,⟨(R u123 Z3032 123),(R Z7741 u105 105),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z506 u66 66),Z4250,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1444 96),Z5456,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u105 105),(R Z7108 u85 85),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3352⟩,⟨⟨(R Z670 u69 69),Z4444,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1631 32),(R Z6265 u105 105),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R (R Z7400 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4656,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R (R Z6782 u25 25) u89 89),Z1869,Z1869⟩,⟨Z2769,(R (R Z7582 u25 25) u89 89),Z2769,Z2769⟩,Z3828⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,⟨(R u32 Z1209 32),Z5139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z6967,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 Z3092 122)⟩,⟨⟨Z548,Z4288,Z548,Z548⟩,⟨(R (R Z1513 u85 85) u89 89),Z5531,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z7141,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3427⟩,⟨⟨Z718,Z4506,Z718,Z718⟩,⟨Z1712,(R (R (R Z6529 u25 25) u89 89) u125 125),Z1712,Z1712⟩,⟨(R u48 Z2459 48),(R (R (R Z7437 u25 25) u89 89) u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3661⟩,⟨⟨Z1017,Z4714,Z1017,Z1017⟩,⟨Z1929,Z6812,Z1929,Z1929⟩,⟨(R (R Z2813 u51 51) u53 53),Z7619,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z4154,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1324,Z5321,Z1324,Z1324⟩,⟨(R u57 Z2089 57),(R Z6994 u105 105),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u122 Z3203 122)⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨(R u96 Z1546 96),Z5646,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R Z7216 u25 25) u89 89),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3465⟩,⟨⟨Z766,Z4550,Z766,Z766⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6724 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R (R (R Z7501 u25 25) u85 85) u89 89),Z2628,Z2628⟩,Z3710⟩,⟨⟨Z1038,(R Z4762 u72 72),Z1038,Z1038⟩,⟨Z1960,(R Z6841 u105 105),Z1960,Z1960⟩,⟨Z2841,(R (R Z7666 u85 85) u125 125),Z2841,Z2841⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4030 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z4850 u72 72),Z1140,Z1140⟩,⟨Z2001,(R Z6889 u85 85),Z2001,Z2001⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7707 u25 25) u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨(R Z1407 u89 89),Z5420,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2191,Z7087,Z2191,Z2191⟩,Z3322⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R u96 Z1600 96),(R Z6002 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R (R Z7296 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3533⟩,⟨⟨Z897,Z4606,Z897,Z897⟩,⟨Z1852,Z6758,Z1852,Z1852⟩,⟨Z2734,(R Z7545 u125 125),Z2734,Z2734⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4070,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1184,Z5080,Z1184,Z1184⟩,⟨Z2022,Z6949,Z2022,Z2022⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7755,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z511 u66 66),Z4260,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z5473,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R Z7118 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3378⟩,⟨⟨Z693,Z4454,Z693,Z693⟩,⟨(R u96 Z1643 96),(R Z6353 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R Z7410 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3633⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4674,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6796,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2780,Z7589,Z2780,Z2780⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4126,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1216 32),Z5150,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z6974 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3115⟩,⟨⟨(R Z559 u67 67),Z4302,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5597,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2292,(R Z7154 u105 105),Z2292,Z2292⟩,Z3445⟩,⟨⟨Z723,Z4516,Z723,Z723⟩,⟨(R (R Z1735 u33 33) u50 50),Z6533,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7445,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3668⟩,⟨⟨Z1022,Z4732,Z1022,Z1022⟩,⟨Z1943,(R Z6819 u85 85),Z1943,Z1943⟩,⟨Z2821,(R (R (R Z7634 u25 25) u85 85) u89 89),Z2821,Z2821⟩,Z3880⟩⟩,⟨⟨⟨Z354,Z4162,Z354,Z354⟩,⟨Z1347,Z5335,Z1347,Z1347⟩,⟨Z2138,(R Z7009 u105 105),Z2138,Z2138⟩,(R Z3236 u59 59)⟩,⟨⟨Z605,Z4352,Z605,Z605⟩,⟨(R u96 Z1556 96),Z5701,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R (R Z7238 u25 25) u89 89),Z2348,Z2348⟩,Z3493⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨(R (R Z1817 u67 67) u115 115),Z6734,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2648,(R (R Z7511 u85 85) u125 125),Z2648,Z2648⟩,Z3722⟩,⟨⟨Z1044,(R Z4769 u72 72),Z1044,Z1044⟩,⟨Z1968,(R Z6849 u105 105),Z1968,Z1968⟩,⟨Z2865,(R (R Z7681 u85 85) u125 125),Z2865,Z2865⟩,(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4042 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u85 85),(R Z4875 u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2007,(R (R Z6906 u25 25) u89 89),Z2007,Z2007⟩,⟨(R u122 Z2988 122),(R (R (R Z7713 u25 25) u89 89) u105 105),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z486,Z4220,Z486,Z486⟩,⟨(R u32 Z1419 32),Z5432,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u59 59),(R (R Z7096 u25 25) u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3327⟩,⟨⟨Z651,Z4418,Z651,Z651⟩,⟨(R u96 Z1604 96),Z6081,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R (R Z7345 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3575⟩,⟨⟨Z920,Z4618,Z920,Z920⟩,⟨Z1857,Z6766,Z1857,Z1857⟩,⟨Z2754,Z7553,Z2754,Z2754⟩,Z3817⟩⟩,⟨⟨⟨Z258,Z4082,Z258,Z258⟩,⟨Z1194,Z5093,Z1194,Z1194⟩,⟨Z2026,Z6953,Z2026,Z2026⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7776 u105 105),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z522,Z4268,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5483,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R (R Z7122 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3392⟩,⟨⟨Z702,Z4468,Z702,Z702⟩,⟨(R u96 Z1648 96),Z6365,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z7419,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3641⟩,⟨⟨Z990,Z4690,Z990,Z990⟩,⟨Z1899,Z6800,Z1899,Z1899⟩,⟨(R Z2785 u114 114),Z7600,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3861⟩⟩,⟨⟨⟨Z309,Z4134,Z309,Z309⟩,⟨(R u96 Z1229 96),Z5164,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R Z6982 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z564 u67 67),Z4318,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1522 32),Z5607,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,(R (R Z7177 u25 25) u89 89),Z2313,Z2313⟩,Z3452⟩,⟨⟨Z747,Z4526,Z747,Z747⟩,⟨(R Z1759 u114 114),(R (R Z6649 u105 105) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2478 112),(R Z7454 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩,⟨⟨Z1027,(R Z4737 u72 72),Z1027,Z1027⟩,⟨Z1951,(R (R Z6829 u25 25) u89 89),Z1951,Z1951⟩,⟨Z2828,(R (R (R Z7638 u25 25) u85 85) u89 89),Z2828,Z2828⟩,Z3884⟩⟩,⟨⟨⟨Z378,Z4170,Z378,Z378⟩,⟨(R u122 Z1352 122),Z5362,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2157 u58 58),(R Z7018 u105 105),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨Z614,Z4366,Z614,Z614⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R (R Z7242 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4570,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z6738,Z1821,Z1821⟩,⟨Z2671,(R (R (R Z7515 u25 25) u89 89) u105 105),Z2671,Z2671⟩,Z3758⟩,⟨⟨Z1095,(R Z4774 u72 72),Z1095,Z1095⟩,⟨Z1972,Z6857,Z1972,Z1972⟩,⟨Z2870,(R (R Z7691 u25 25) u89 89),Z2870,Z2870⟩,(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z4780 u72 72),Z1119,Z1119⟩,⟨Z1988,(R Z6864 u105 105),Z1988,Z1988⟩,⟨Z2879,(R (R (R Z7698 u25 25) u89 89) u105 105),Z2879,Z2879⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4184,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z1382 u25 25) u59 59),Z5383,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u122 Z2178 122),(R Z7056 u85 85),(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z622,Z4384,Z622,Z622⟩,⟨(R u32 Z1576 32),Z5749,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z7250 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3519⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4584,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,Z6744,Z1844,Z1844⟩,⟨(R (R Z2676 u114 114) u115 115),Z7523,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3763⟩⟩,⟨⟨⟨Z160,Z4054,Z160,Z160⟩,⟨Z1160,Z4944,Z1160,Z1160⟩,⟨Z2015,Z6932,Z2015,Z2015⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R (R Z7722 u25 25) u89 89) u125 125),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z498,Z4236,Z498,Z498⟩,⟨(R u32 Z1431 32),Z5443,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,Z7103,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R Z666 u69 69),Z4436,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1624,(R Z6206 u105 105),Z1624,Z1624⟩,⟨(R u48 Z2404 48),Z7353,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3615⟩,⟨⟨Z936,Z4644,Z936,Z936⟩,⟨Z1865,Z6771,Z1865,Z1865⟩,⟨Z2762,(R Z7570 u85 85),Z2762,Z2762⟩,Z3825⟩⟩,⟨⟨⟨Z267,Z4096,Z267,Z267⟩,⟨(R Z1200 u85 85),Z5118,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),Z6963,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7799 u105 105),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z541,Z4280,Z541,Z541⟩,⟨Z1486,Z5511,Z1486,Z1486⟩,⟨(R u112 Z2275 112),Z7132,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3417⟩,⟨⟨Z714,Z4490,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6505 u25 25) u89 89) u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z7434 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨Z1005,Z4706,Z1005,Z1005⟩,⟨(R Z1923 u69 69),Z6809,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2797,(R Z7611 u125 125),Z2797,Z2797⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4148,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5316,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2079 u72 72),(R (R Z6988 u25 25) u89 89),(R Z2079 u72 72),(R Z2079 u72 72)⟩,(R Z3184 u58 58)⟩,⟨⟨Z590,Z4334,Z590,Z590⟩,⟨(R u32 Z1533 32),Z5624,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z7205,Z2319,Z2319⟩,Z3462⟩,⟨⟨Z763,Z4542,Z763,Z763⟩,⟨Z1770,(R (R Z6720 u25 25) u89 89),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7490 u25 25) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3703⟩,⟨⟨Z1035,(R Z4755 u72 72),Z1035,Z1035⟩,⟨Z1957,(R (R Z6834 u25 25) u89 89),Z1957,Z1957⟩,⟨(R Z2838 u115 115),(R Z7648 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,(R Z4802 u72 72),Z1137,Z1137⟩,⟨Z1993,Z6874,Z1993,Z1993⟩,⟨Z2890,(R (R (R Z7704 u25 25) u89 89) u125 125),Z2890,Z2890⟩⟩,⟨⟨Z472,Z4198,Z472,Z472⟩,⟨(R u123 Z1404 123),Z5396,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 Z2182 122),Z7082,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3319⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4394,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5822,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z7271 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3525⟩,⟨⟨Z883,Z4596,Z883,Z883⟩,⟨Z1848,Z6754,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z7534,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4064,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1173,Z5014,Z1173,Z1173⟩,⟨Z2019,Z6941,Z2019,Z2019⟩,⟨(R u123 Z3035 123),Z7742,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z507 u66 66),Z4254,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1445 96),Z5457,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z7109 u85 85),Z2242,Z2242⟩,Z3359⟩,⟨⟨Z671,Z4446,Z671,Z671⟩,⟨(R u32 Z1634 32),(R Z6266 u105 105),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2408 48),Z7403,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4658,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z6793,Z1870,Z1870⟩,⟨Z2774,(R (R Z7583 u25 25) u89 89),Z2774,Z2774⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4114,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3108⟩,⟨⟨Z550,Z4290,Z550,Z550⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5537,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),Z7146,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3433⟩,⟨⟨Z719,Z4508,Z719,Z719⟩,⟨Z1723,(R (R (R Z6530 u25 25) u89 89) u125 125),Z1723,Z1723⟩,⟨(R u48 Z2464 48),(R (R Z7439 u25 25) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3663⟩,⟨⟨Z1018,Z4718,Z1018,Z1018⟩,⟨Z1930,Z6813,Z1930,Z1930⟩,⟨Z2815,Z7623,Z2815,Z2815⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z4156,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R (R Z1329 u25 25) u58 58),Z5322,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨(R u57 Z2095 57),Z6996,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3208 u125 125)⟩,⟨⟨Z595,Z4344,Z595,Z595⟩,⟨(R u96 Z1547 96),Z5662,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7220 u105 105),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3467⟩,⟨⟨Z767,Z4554,Z767,Z767⟩,⟨Z1796,Z6725,Z1796,Z1796⟩,⟨Z2645,(R Z7503 u85 85),Z2645,Z2645⟩,Z3716⟩,⟨⟨Z1039,(R Z4763 u72 72),Z1039,Z1039⟩,⟨Z1963,Z6842,Z1963,Z1963⟩,⟨Z2861,(R (R Z7668 u85 85) u105 105),Z2861,Z2861⟩,(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4032 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R Z4851 u72 72),Z1141,Z1141⟩,⟨Z2002,Z6896,Z2002,Z2002⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R Z7708 u25 25) u89 89),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨(R Z480 u9 9),Z4210,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨Z2200,Z7089,Z2200,Z2200⟩,Z3323⟩,⟨⟨Z647,Z4410,Z647,Z647⟩,⟨(R u96 Z1601 96),Z6045,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z7325 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3540⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4610,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1853,(R Z6763 u125 125),Z1853,Z1853⟩,⟨Z2748,(R Z7547 u105 105),Z2748,Z2748⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4074,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1191,Z5083,Z1191,Z1191⟩,⟨Z2023,Z6950,Z2023,Z2023⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7769 u105 105),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z512,Z4262,Z512,Z512⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R Z7119 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3384⟩,⟨⟨Z694,Z4462,Z694,Z694⟩,⟨(R u96 Z1644 96),(R (R Z6357 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R Z7412 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3635⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4682,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6797,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2781 u114 114),Z7591,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4128,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨(R u32 Z1218 32),Z5157,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z6975 u85 85) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z560 u67 67),Z4306,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1519,Z5599,Z1519,Z1519⟩,⟨Z2295,Z7159,Z2295,Z2295⟩,Z3446⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6541 u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7446 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3670⟩,⟨⟨Z1023,(R Z4733 u72 72),Z1023,Z1023⟩,⟨Z1945,(R Z6820 u85 85),Z1945,Z1945⟩,⟨Z2822,(R (R (R Z7635 u25 25) u85 85) u89 89),Z2822,Z2822⟩,Z3881⟩⟩,⟨⟨⟨Z374,Z4164,Z374,Z374⟩,⟨(R u122 Z1348 122),Z5339,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2141,Z7010,Z2141,Z2141⟩,(R u123 Z3254 123)⟩,⟨⟨Z606,Z4354,Z606,Z606⟩,⟨(R u96 Z1557 96),Z5717,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z7239 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3495⟩,⟨⟨Z774,Z4564,Z774,Z774⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7512 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3733⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z4770 u72 72),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,⟨Z2866,(R (R Z7688 u25 25) u89 89),Z2866,Z2866⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4044 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u85 85),(R Z4878 u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2009,Z6907,Z2009,Z2009⟩,⟨(R u122 Z2991 122),(R (R (R Z7714 u25 25) u89 89) u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z488,Z4222,Z488,Z488⟩,⟨(R u32 Z1424 32),Z5434,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u59 59),Z7097,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3328⟩,⟨⟨Z654,Z4426,Z654,Z654⟩,⟨(R u96 Z1605 96),Z6113,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,(R (R (R Z7346 u25 25) u89 89) u105 105),Z2399,Z2399⟩,Z3579⟩,⟨⟨(R Z931 u114 114),Z4630,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1859,(R Z6767 u85 85),Z1859,Z1859⟩,⟨(R (R Z2755 u50 50) u53 53),Z7557,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3820⟩⟩,⟨⟨⟨Z261,Z4084,Z261,Z261⟩,⟨(R Z1195 u85 85),Z5097,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2027,Z6954,Z2027,Z2027⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7781 u105 105) u125 125),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z531,Z4270,Z531,Z531⟩,⟨Z1466,Z5487,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R (R Z7123 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393⟩,⟨⟨Z703,Z4470,Z703,Z703⟩,⟨(R u96 Z1649 96),(R Z6373 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z7422 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3642⟩,⟨⟨Z991,Z4694,Z991,Z991⟩,⟨Z1911,Z6801,Z1911,Z1911⟩,⟨(R Z2786 u114 114),Z7601,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3862⟩⟩,⟨⟨⟨Z310,Z4138,Z310,Z310⟩,⟨(R u96 Z1232 96),Z5167,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z6983 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3158⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u32 Z1523 32),Z5609,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,(R (R Z7191 u25 25) u89 89),Z2314,Z2314⟩,Z3454⟩,⟨⟨Z748,Z4530,Z748,Z748⟩,⟨(R (R Z1761 u66 66) u114 114),Z6714,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7460 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3677⟩,⟨⟨Z1028,(R Z4740 u72 72),Z1028,Z1028⟩,⟨Z1953,(R (R Z6830 u25 25) u89 89),Z1953,Z1953⟩,⟨Z2833,(R (R (R Z7639 u25 25) u85 85) u89 89),Z2833,Z2833⟩,Z3886⟩⟩,⟨⟨⟨Z379,Z4172,Z379,Z379⟩,⟨(R u122 Z1353 122),Z5364,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2159 u58 58),Z7022,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z616,Z4370,Z616,Z616⟩,⟨(R u96 Z1561 96),Z5725,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R (R Z7243 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4572,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨Z2672,(R (R Z7516 u25 25) u89 89),Z2672,Z2672⟩,Z3759⟩,⟨⟨Z1101,(R Z4775 u72 72),Z1101,Z1101⟩,⟨Z1974,Z6858,Z1974,Z1974⟩,⟨Z2872,(R (R Z7692 u25 25) u89 89),Z2872,Z2872⟩,(R Z4008 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z4782 u72 72),Z1121,Z1121⟩,⟨Z1989,(R Z6865 u105 105),Z1989,Z1989⟩,⟨Z2882,(R (R Z7699 u25 25) u89 89),Z2882,Z2882⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1394,Z5385,Z1394,Z1394⟩,⟨(R u122 Z2179 122),(R (R Z7057 u25 25) u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z628,Z4386,Z628,Z628⟩,⟨(R u32 Z1577 32),Z5797,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z7256 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4586,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,Z6750,Z1845,Z1845⟩,⟨(R (R Z2677 u114 114) u115 115),Z7525,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3764⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,⟨Z1161,Z4945,Z1161,Z1161⟩,⟨Z2016,(R Z6934 u85 85),Z2016,Z2016⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R (R Z7726 u25 25) u89 89) u125 125),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z501,Z4238,Z501,Z501⟩,⟨(R u32 Z1432 32),Z5446,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 Z2234 123),(R Z7106 u125 125),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3339⟩,⟨⟨(R Z668 u69 69),Z4438,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1628 32),Z6237,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),(R Z7376 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z941,Z4646,Z941,Z941⟩,⟨Z1867,Z6773,Z1867,Z1867⟩,⟨Z2764,(R (R Z7580 u25 25) u89 89),Z2764,Z2764⟩,Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4098,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1201,Z5119,Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z6965,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7804,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z544,Z4282,Z544,Z544⟩,⟨(R Z1489 u25 25),Z5516,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z7133,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3420⟩,⟨⟨Z715,Z4494,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6506 u25 25) u89 89) u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),(R (R Z7435 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨Z1010,Z4708,Z1010,Z1010⟩,⟨Z1924,Z6810,Z1924,Z1924⟩,⟨Z2807,(R (R Z7617 u105 105) u125 125),Z2807,Z2807⟩,Z3874⟩⟩,⟨⟨⟨Z346,Z4150,Z346,Z346⟩,⟨(R Z1250 u72 72),Z5318,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2084,(R (R (R Z6991 u25 25) u89 89) u125 125),Z2084,Z2084⟩,(R u122 Z3201 122)⟩,⟨⟨Z591,Z4336,Z591,Z591⟩,⟨(R u32 Z1534 32),Z5627,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z7209,Z2330,Z2330⟩,Z3463⟩,⟨⟨Z764,Z4546,Z764,Z764⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6721,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2517 113),Z7491,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3706⟩,⟨⟨Z1036,(R Z4757 u72 72),Z1036,Z1036⟩,⟨Z1958,(R (R Z6835 u25 25) u89 89),Z1958,Z1958⟩,⟨(R Z2839 u115 115),(R Z7655 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R Z4812 u72 72),Z1138,Z1138⟩,⟨Z1995,Z6887,Z1995,Z1995⟩,⟨Z2891,(R (R (R Z7705 u25 25) u89 89) u105 105),Z2891,Z2891⟩⟩,⟨⟨Z475,Z4200,Z475,Z475⟩,⟨(R u123 Z1405 123),Z5398,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2184 u105 105),(R Z7083 u85 85),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3320⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4398,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5846,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z7272 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩,⟨⟨Z894,Z4602,Z894,Z894⟩,⟨Z1850,Z6755,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7539 u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,⟨Z1180,Z5073,Z1180,Z1180⟩,⟨Z2020,(R Z6945 u125 125),Z2020,Z2020⟩,⟨(R u123 Z3044 123),(R Z7747 u125 125),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z509 u66 66),Z4256,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1446 96),Z5458,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z7110 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3372⟩,⟨⟨Z676,Z4450,Z676,Z676⟩,⟨(R u32 Z1637 32),Z6293,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2409 48),(R Z7404 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨Z967,Z4662,Z967,Z967⟩,⟨Z1871,(R Z6794 u85 85),Z1871,Z1871⟩,⟨Z2775,(R (R Z7584 u25 25) u89 89),Z2775,Z2775⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4118,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u32 Z1212 32),Z5143,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R Z6972 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3109⟩,⟨⟨Z551,Z4294,Z551,Z551⟩,⟨(R (R Z1516 u85 85) u125 125),Z5558,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2286 112),Z7147,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3434⟩,⟨⟨Z720,Z4512,Z720,Z720⟩,⟨Z1730,(R (R (R Z6531 u25 25) u89 89) u125 125),Z1730,Z1730⟩,⟨(R u48 Z2467 48),(R (R Z7440 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3665⟩,⟨⟨Z1019,Z4722,Z1019,Z1019⟩,⟨Z1931,Z6814,Z1931,Z1931⟩,⟨Z2816,(R Z7629 u125 125),Z2816,Z2816⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u72 72),Z4158,(R (R Z351 u67 67) u72 72),(R (R Z351 u67 67) u72 72)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5326,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7000 u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3234 u59 59)⟩,⟨⟨Z599,Z4346,Z599,Z599⟩,⟨(R u96 Z1548 96),Z5679,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7221,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3488⟩,⟨⟨Z768,Z4556,Z768,Z768⟩,⟨(R (R Z1814 u67 67) u115 115),Z6726,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2646,(R Z7506 u85 85),Z2646,Z2646⟩,Z3718⟩,⟨⟨Z1040,(R Z4767 u72 72),Z1040,Z1040⟩,⟨Z1966,Z6843,Z1966,Z1966⟩,⟨Z2862,(R (R (R Z7672 u85 85) u105 105) u125 125),Z2862,Z2862⟩,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4034 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),(R Z4854 u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,Z6897,Z2004,Z2004⟩,⟨(R u122 Z2984 122),(R (R (R Z7711 u25 25) u89 89) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z483 u9 9),Z4212,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1414 32),Z5423,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,Z7090,Z2204,Z2204⟩,Z3325⟩,⟨⟨Z648,Z4414,Z648,Z648⟩,⟨(R u96 Z1602 96),Z6061,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7332 u25 25) u85 85) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4614,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1854,Z6764,Z1854,Z1854⟩,⟨Z2749,(R (R Z7551 u105 105) u125 125),Z2749,Z2749⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4078,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1192,Z5089,Z1192,Z1192⟩,⟨Z2024,Z6951,Z2024,Z2024⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7770,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z518,Z4264,Z518,Z518⟩,⟨(R u96 Z1456 96),Z5481,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R (R Z7120 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3385⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R u96 Z1645 96),(R (R Z6359 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z7415,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3637⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4686,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6798,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2782 u114 114),Z7593,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3859⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,⟨(R u32 Z1219 32),Z5158,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z6978 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z562 u67 67),Z4310,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1520 32),Z5600,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z7163,Z2306,Z2306⟩,Z3447⟩,⟨⟨Z735,Z4520,Z735,Z735⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6603 u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7452 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3672⟩,⟨⟨Z1024,(R Z4734 u72 72),Z1024,Z1024⟩,⟨Z1948,(R Z6821 u85 85),Z1948,Z1948⟩,⟨Z2823,(R (R (R (R Z7636 u25 25) u85 85) u89 89) u105 105),Z2823,Z2823⟩,Z3882⟩⟩,⟨⟨⟨Z375,Z4166,Z375,Z375⟩,⟨(R u122 Z1349 122),Z5346,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2145,Z7011,Z2145,Z2145⟩,(R u123 Z3255 123)⟩,⟨⟨Z612,Z4358,Z612,Z612⟩,⟨(R u96 Z1558 96),Z5718,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R Z7240 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3496⟩,⟨⟨Z775,Z4566,Z775,Z775⟩,⟨Z1819,(R Z6736 u85 85),Z1819,Z1819⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7513 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3735⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z4771 u72 72),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1970,Z6851,Z1970,Z1970⟩,⟨Z2867,(R (R Z7689 u25 25) u89 89),Z2867,Z2867⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4046 u72 72),Z141,Z141⟩,⟨(R Z1146 u85 85),Z4911,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2010,Z6909,Z2010,Z2010⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R (R (R Z7717 u25 25) u89 89) u105 105) u125 125),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z489,Z4224,Z489,Z489⟩,⟨(R u32 Z1425 32),Z5435,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2223 123),Z7098,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3331⟩,⟨⟨Z657,Z4430,Z657,Z657⟩,⟨(R u96 Z1606 96),Z6115,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R (R Z7347 u25 25) u89 89),Z2401,Z2401⟩,Z3591⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4632,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1860,(R (R Z6768 u25 25) u89 89),Z1860,Z1860⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7560 u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3821⟩⟩,⟨⟨⟨Z262,Z4086,Z262,Z262⟩,⟨(R Z1196 u85 85),Z5101,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2028,Z6955,Z2028,Z2028⟩,⟨(R Z3077 u59 59),Z7782,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4274,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1475,Z5493,Z1475,Z1475⟩,⟨(R u112 Z2269 112),(R (R Z7124 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394⟩,⟨⟨Z704,Z4474,Z704,Z704⟩,⟨(R u96 Z1652 96),Z6381,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7423 u25 25) u85 85) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3644⟩,⟨⟨Z992,Z4698,Z992,Z992⟩,⟨(R Z1919 u69 69),Z6802,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2787,(R Z7605 u105 105),Z2787,Z2787⟩,Z3863⟩⟩,⟨⟨⟨Z320,Z4140,Z320,Z320⟩,⟨(R u96 Z1236 96),Z5171,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R Z6984 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3179 u58 58)⟩,⟨⟨Z567,Z4326,Z567,Z567⟩,⟨(R u32 Z1530 32),Z5611,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2315,Z7197,Z2315,Z2315⟩,Z3455⟩,⟨⟨Z749,Z4534,Z749,Z749⟩,⟨(R (R Z1762 u66 66) u114 114),Z6716,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7473 u105 105) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3680⟩,⟨⟨Z1029,(R Z4751 u72 72),Z1029,Z1029⟩,⟨Z1954,(R (R Z6831 u25 25) u89 89),Z1954,Z1954⟩,⟨(R Z2834 u115 115),(R (R (R (R Z7642 u25 25) u85 85) u89 89) u125 125),(R Z2834 u115 115),(R Z2834 u115 115)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4174,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u89 89),Z5365,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2162 u58 58),Z7027,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z617,Z4374,Z617,Z617⟩,⟨Z1572,Z5733,Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R (R Z7244 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4574,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,⟨Z2673,(R (R Z7517 u25 25) u89 89),Z2673,Z2673⟩,Z3760⟩,⟨⟨Z1102,(R Z4777 u72 72),Z1102,Z1102⟩,⟨Z1976,Z6859,Z1976,Z1976⟩,⟨Z2873,(R (R Z7693 u25 25) u89 89),Z2873,Z2873⟩,(R Z4010 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z4020 u72 72),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1133,(R Z4793 u72 72),Z1133,Z1133⟩,⟨Z1990,Z6869,Z1990,Z1990⟩,⟨Z2885,(R (R Z7700 u25 25) u89 89),Z2885,Z2885⟩⟩,⟨⟨Z470,Z4190,Z470,Z470⟩,⟨(R u123 Z1395 123),Z5389,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2180,(R (R Z7071 u25 25) u89 89),Z2180,Z2180⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z634,Z4388,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5801,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7266,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3522⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1846,Z6751,Z1846,Z1846⟩,⟨(R (R Z2678 u114 114) u115 115),Z7526,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3793⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4060,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1164,Z4946,Z1164,Z1164⟩,⟨Z2017,(R (R Z6935 u25 25) u89 89),Z2017,Z2017⟩,⟨(R u123 Z3031 123),(R (R (R Z7729 u25 25) u89 89) u125 125),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z504,Z4246,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5453,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2235 123),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3351⟩,⟨⟨(R Z669 u69 69),Z4442,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1630 32),Z6253,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),(R Z7377 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3617⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4654,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1868,(R Z6778 u125 125),Z1868,Z1868⟩,⟨Z2768,(R (R (R Z7581 u25 25) u89 89) u105 105),Z2768,Z2768⟩,Z3827⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4102,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1203 32),Z5122,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z6966,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3086 123),Z7833,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z545,Z4286,Z545,Z545⟩,⟨Z1490,Z5520,Z1490,Z1490⟩,⟨(R u112 Z2280 112),Z7139,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3425⟩,⟨⟨Z716,Z4498,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6508 u25 25) u89 89) u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z7436 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3654⟩,⟨⟨Z1016,Z4710,Z1016,Z1016⟩,⟨Z1925,(R Z6811 u105 105),Z1925,Z1925⟩,⟨(R (R Z2810 u51 51) u53 53),Z7618,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z4152,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1307,Z5319,Z1307,Z1307⟩,⟨(R u57 Z2086 57),Z6993,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u122 Z3202 122)⟩,⟨⟨Z593,Z4338,Z593,Z593⟩,⟨(R u32 Z1535 32),Z5631,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R Z7214 u125 125),Z2336,Z2336⟩,Z3464⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6722,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7497,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3708⟩,⟨⟨Z1037,(R Z4761 u72 72),Z1037,Z1037⟩,⟨Z1959,(R (R (R Z6838 u25 25) u89 89) u125 125),Z1959,Z1959⟩,⟨Z2840,(R Z7662 u85 85),Z2840,Z2840⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4028 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R Z4833 u72 72),Z1139,Z1139⟩,⟨Z1996,Z6888,Z1996,Z1996⟩,⟨Z2892,(R (R Z7706 u25 25) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z477,Z4202,Z477,Z477⟩,⟨(R u123 Z1406 123),Z5411,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2189,Z7086,Z2189,Z2189⟩,Z3321⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4402,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z5987 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z7286 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3531⟩,⟨⟨Z895,Z4604,Z895,Z895⟩,⟨Z1851,(R Z6757 u105 105),Z1851,Z1851⟩,⟨(R (R Z2731 u85 85) u125 125),Z7541,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4068,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1181,Z5079,Z1181,Z1181⟩,⟨Z2021,(R (R Z6948 u25 25) u89 89),Z2021,Z2021⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R (R Z7753 u105 105) u125 125),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z510 u66 66),Z4258,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1450 96),Z5459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z7113 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3375⟩,⟨⟨Z692,Z4452,Z692,Z692⟩,⟨(R u32 Z1642 32),(R (R Z6307 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z7406,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3632⟩,⟨⟨(R Z984 u115 115),Z4666,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1873,(R (R Z6795 u25 25) u89 89),Z1873,Z1873⟩,⟨Z2776,(R (R (R Z7587 u25 25) u89 89) u125 125),Z2776,Z2776⟩,Z3831⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4122,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u32 Z1215 32),Z5144,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z6973 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 Z3112 57)⟩,⟨⟨Z557,Z4298,Z557,Z557⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5571,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2287 112),Z7148,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3437⟩,⟨⟨Z721,Z4514,Z721,Z721⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6532 u25 25) u89 89) u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R (R Z7443 u25 25) u89 89) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3666⟩,⟨⟨Z1021,Z4730,Z1021,Z1021⟩,⟨Z1934,(R (R (R Z6818 u25 25) u85 85) u89 89),Z1934,Z1934⟩,⟨Z2817,(R (R (R Z7633 u25 25) u85 85) u89 89),Z2817,Z2817⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4160,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1333 u58 58),Z5328,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2136,Z7004,Z2136,Z2136⟩,Z3235⟩,⟨⟨Z600,Z4350,Z600,Z600⟩,⟨(R u96 Z1549 96),Z5686,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R (R Z7227 u25 25) u85 85) u89 89),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3491⟩,⟨⟨Z771,Z4558,Z771,Z771⟩,⟨(R (R Z1815 u67 67) u115 115),Z6732,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2647,(R Z7508 u85 85),Z2647,Z2647⟩,Z3719⟩,⟨⟨Z1041,(R Z4768 u72 72),Z1041,Z1041⟩,⟨Z1967,Z6844,Z1967,Z1967⟩,⟨Z2864,(R Z7678 u85 85),Z2864,Z2864⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4038 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u85 85),(R Z4871 u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2006,Z6902,Z2006,Z2006⟩,⟨(R u122 Z2985 122),(R (R (R Z7712 u25 25) u89 89) u105 105),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z484 u9 9),Z4218,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1418 32),Z5430,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2211,Z7091,Z2211,Z2211⟩,Z3326⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨(R u96 Z1603 96),Z6063,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z7343 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4616,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1856,Z6765,Z1856,Z1856⟩,⟨Z2750,Z7552,Z2750,Z2750⟩,Z3816⟩⟩,⟨⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨Z2025,(R Z6952 u105 105),Z2025,Z2025⟩,⟨Z3052,(R Z7775 u125 125),Z3052,Z3052⟩⟩,⟨⟨Z519,Z4266,Z519,Z519⟩,⟨(R u96 Z1457 96),Z5482,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7121 u25 25) u89 89) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3388⟩,⟨⟨Z697,Z4466,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6361,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z7416 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3639⟩,⟨⟨Z989,Z4688,Z989,Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6799 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2783 u114 114),Z7599,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3860⟩⟩,⟨⟨⟨Z308,Z4132,Z308,Z308⟩,⟨(R u32 Z1221 32),Z5160,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R (R Z6981 u85 85) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3121⟩,⟨⟨(R Z563 u67 67),Z4314,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1521 32),Z5603,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,(R Z7169 u125 125),Z2312,Z2312⟩,Z3451⟩,⟨⟨Z737,Z4522,Z737,Z737⟩,⟨Z1749,(R Z6633 u105 105),Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7453,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3674⟩,⟨⟨Z1025,(R Z4736 u72 72),Z1025,Z1025⟩,⟨Z1950,(R Z6823 u85 85),Z1950,Z1950⟩,⟨Z2827,(R (R (R Z7637 u25 25) u85 85) u89 89),Z2827,Z2827⟩,Z3883⟩⟩,⟨⟨⟨Z377,Z4168,Z377,Z377⟩,⟨(R u122 Z1351 122),Z5351,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2151,(R Z7017 u105 105),Z2151,Z2151⟩,(R u123 Z3256 123)⟩,⟨⟨Z613,Z4362,Z613,Z613⟩,⟨(R u96 Z1559 96),Z5720,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7241 u25 25) u89 89) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3498⟩,⟨⟨Z777,Z4568,Z777,Z777⟩,⟨Z1820,(R (R Z6737 u25 25) u89 89),Z1820,Z1820⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7514 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z4773 u72 72),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1971,Z6852,Z1971,Z1971⟩,⟨Z2869,(R (R (R Z7690 u25 25) u89 89) u105 105),Z2869,Z2869⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4048 u72 72),Z158,Z158⟩,⟨Z1148,Z4937,Z1148,Z1148⟩,⟨Z2013,Z6912,Z2013,Z2013⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R (R Z7718 u25 25) u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z491,Z4230,Z491,Z491⟩,⟨(R u32 Z1426 32),Z5438,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2225 123),Z7099,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3333⟩,⟨⟨Z660,Z4432,Z660,Z660⟩,⟨(R u96 Z1607 96),Z6129,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z7349 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4634,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1863,Z6769,Z1863,Z1863⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7567 u25 25) u85 85) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3823⟩⟩,⟨⟨⟨Z263,Z4090,Z263,Z263⟩,⟨(R Z1197 u85 85),Z5111,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2029,(R Z6958 u125 125),Z2029,Z2029⟩,⟨(R Z3078 u58 58),Z7783,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4276,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1480,Z5498,Z1480,Z1480⟩,⟨(R u112 Z2273 112),(R (R (R Z7127 u25 25) u89 89) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨Z705,Z4476,Z705,Z705⟩,⟨(R u96 Z1655 96),Z6409,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R Z7429 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3645⟩,⟨⟨Z993,Z4702,Z993,Z993⟩,⟨(R Z1920 u69 69),(R (R Z6807 u25 25) u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2795,Z7607,Z2795,Z2795⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4142,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5173,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6985 u25 25) u89 89) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3181 u58 58)⟩,⟨⟨Z587,Z4330,Z587,Z587⟩,⟨(R u32 Z1531 32),Z5617,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2316,Z7202,Z2316,Z2316⟩,Z3456⟩,⟨⟨Z761,Z4536,Z761,Z761⟩,⟨(R (R Z1763 u66 66) u114 114),Z6717,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2485 112),(R Z7482 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3684⟩,⟨⟨Z1030,(R Z4752 u72 72),Z1030,Z1030⟩,⟨Z1955,(R (R (R Z6832 u25 25) u89 89) u105 105),Z1955,Z1955⟩,⟨(R Z2835 u115 115),(R Z7644 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4178,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,Z5372,Z1360,Z1360⟩,⟨(R u122 Z2176 122),(R Z7030 u125 125),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u32 Z1573 32),Z5743,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7247 u25 25) u89 89) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4578,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1832,Z6742,Z1832,Z1832⟩,⟨Z2674,(R (R Z7518 u25 25) u89 89),Z2674,Z2674⟩,Z3761⟩,⟨⟨Z1105,(R Z4778 u72 72),Z1105,Z1105⟩,⟨Z1977,(R Z6862 u125 125),Z1977,Z1977⟩,⟨Z2876,(R (R (R Z7696 u25 25) u89 89) u125 125),Z2876,Z2876⟩,(R Z4012 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27703 ok27703)
