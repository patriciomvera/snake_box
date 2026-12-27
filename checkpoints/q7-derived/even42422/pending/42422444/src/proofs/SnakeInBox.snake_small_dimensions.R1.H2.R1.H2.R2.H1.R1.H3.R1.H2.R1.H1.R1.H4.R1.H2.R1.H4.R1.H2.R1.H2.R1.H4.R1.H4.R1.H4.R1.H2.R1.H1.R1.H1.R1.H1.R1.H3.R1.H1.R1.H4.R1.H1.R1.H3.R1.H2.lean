import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s30419 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 918836589504331834) (lf 1204363) (lf 1204363)) (node (lf 11879653521) (lf 882795691481792545) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045651) (lf 1108019656671526932) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664527037) (lf 9224480037820018114642) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 82209907429036952849072140) (lf 7822203192758487072784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 9076491715581447454732) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 8707601877799440515098) (lf 138003407790235) (lf 138003407790235)) (lf 3490121)) (node (node (lf 102815008776331) (lf 9297942725255005323292) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325167) (lf 6051225688587089690638) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 945846087204618276) (lf 1941613) (lf 1941613)) (lf 783715955561054232)) (node (node (lf 12416524453) (lf 8043618180232095678508) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 1107967979624251412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528440148023) (lf 1044946171204288550) (lf 66528440148023) (lf 66528440148023)) (lf 837761900606865448))) (node (node (node (lf 11275534480) (lf 927853684363739212) (lf 11275534480) (lf 11275534480)) (node (lf 64324987412501) (lf 115457378631730) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254355) (lf 8560027923010472411158) (lf 65426915254355) (lf 65426915254355)) (lf 1056889)) (node (node (lf 46732801187861) (lf 6346391613663047041048) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254873627) (lf 909804095509151756) (lf 8254873627) (lf 8254873627)) (node (lf 2089175) (lf 909811792090644506) (lf 2089175) (lf 2089175)) (lf 3375457)) (node (node (lf 12617752730) (lf 9297915704756752678942) (lf 12617752730) (lf 12617752730)) (node (lf 1630403) (lf 7748371179367729233934) (lf 1630403) (lf 1630403)) (node (lf 1135039063399415980) (lf 8560181053094384680996) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 1116982327987077144)) (node (node (lf 7315365933) (lf 9372080992216517935150) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 882795691481792532) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372063017957162926262) (lf 1126029657402867750) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 918828892922937388))) (node (node (node (lf 42334217805837) (lf 1080980469741125716) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 8707502790911056789516) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 891795194289471510) (lf 16577650839) (lf 16577650839)) (lf 3391773)) (node (node (lf 118208171532435) (lf 7822203197156533583896) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 9076680866765797359628) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 9002902905366661087258) (lf 1925315) (lf 1925315)) (lf 3441021)) (node (node (lf 12819095695) (lf 8043591150937750011934) (lf 12819095695) (lf 12819095695)) (node (lf 47284235075655) (lf 882783596854001678) (lf 47284235075655) (lf 47284235075655)) (node (lf 111225898279994892218925104) (lf 9076843009546522525732) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 954870333855924252)) (node (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 134148203528212) (lf 113813078204559) (lf 113813078204559)) (node (lf 1121531563521933496) (lf 1126008766681628722) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 954858789453594670))) (node (node (node (lf 43432789811215) (lf 1144050655733727352) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252279746710) (lf 6051207673089068548108) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626072694859) (lf 9076689879462610255894) (lf 67626072694859) (lf 67626072694859)) (lf 3424565)) (node (node (lf 50031738724379) (lf 6198817663272125448220) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 882783596853755918) (lf 4228341791) (lf 4228341791)) (node (lf 61579698176040) (lf 9224416956638909235226) (lf 61579698176040) (lf 61579698176040)) (lf 756694357259911184)) (node (node (lf 98967322140834) (lf 7896026211044618059816) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595147973) (lf 7748542316153569624078) (lf 128106595147973) (lf 128106595147973)) (node (lf 68177774944340) (lf 891820483057057830) (lf 68177774944340) (lf 68177774944340)) (lf 900809546275553310)) (node (node (lf 3288719405) (lf 90168610816020) (lf 3288719405) (lf 3288719405)) (node (lf 5772050515) (lf 1107993268392067092) (lf 5772050515) (lf 5772050515)) (node (lf 9372081034555501134010) (lf 8707773037675025088580) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1080962877555081268)))) (node (node (node (node (lf 1597587) (lf 963872585778118714) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 1044925280483049505) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 693636808537489430) (lf 64327135158293) (lf 64327135158293)) (lf 139104597409980)) (node (node (lf 11879456911) (lf 5829873772398985314328) (lf 11879456911) (lf 11879456911)) (node (lf 12416524441) (lf 7231862344203410636812) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 84665751093274) (lf 8389369947) (lf 8389369947)) (lf 3490125)) (node (node (lf 8043618172539944263826) (lf 7896026204447548293148) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 499745) (lf 7305604285601620901902) (lf 499745) (lf 499745)) (node (lf 68726792233005) (lf 1107975676205875236) (lf 68726792233005) (lf 68726792233005)) (lf 837759151089598488)) (node (node (lf 15637881001) (lf 7896044228741662457902) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 84665750994964) (lf 1679437) (lf 1679437)) (node (lf 65978684325942) (lf 1126010965704917030) (lf 65978684325942) (lf 65978684325942)) (lf 954855490918711336))) (node (node (node (lf 109962438312080) (lf 981896879892283468) (lf 109962438312080) (lf 109962438312080)) (node (lf 93091568025198314593222676) (lf 945866977925742625) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 9224110709665224228886) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222637210) (lf 1098955282677284876) (lf 104466222637210) (lf 104466222637210)) (node (lf 2089119) (lf 1107970178647736346) (lf 2089119) (lf 2089119)) (lf 3490145)) (node (node (lf 17044242358287) (lf 6641611579735509680158) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 9076536752677232869390) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523751503) (lf 9224263839749136498724) (lf 8523751503) (lf 8523751503)) (lf 734173611149213724)) (node (node (lf 97318390243469) (lf 9371873831031705026614) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756131049612) (lf 1044925280483049492) (lf 129756131049612) (lf 129756131049612)) (node (lf 66528440295513) (lf 891820483057057842) (lf 66528440295513) (lf 66528440295513)) (lf 963864889196724268))) (node (node (node (lf 112711552835723) (lf 1144030864524427348) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170161715) (lf 738667307118788620) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401673) (lf 1062931982679687190) (lf 5973401673) (lf 5973401673)) (lf 3408159)) (node (node (lf 963870386419859607) (lf 7822239225953552613400) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 9224263826554996965388) (lf 12685107373) (lf 12685107373)) (node (lf 1089999768120737954) (lf 8560199061995336056858) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3359103)) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 1062927584633176078) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506990739632) (lf 9224434976534976888868) (lf 132506990739632) (lf 132506990739632)) (lf 1134996726765027356)) (node (node (lf 3154436111) (lf 738667307118895116) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 108856349179924) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 1044950569250865202) (lf 2056315) (lf 2056315)) (lf 1080959579020197934))) (node (node (node (lf 42884040736783) (lf 6346364587667236257808) (lf 42884040736783) (lf 42884040736783)) (node (lf 3825655861) (lf 8707538819708075819020) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374922) (lf 9076743922658138800150) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3522871)) (node (node (lf 49481915793435) (lf 6715326497336932417564) (lf 49481915793435) (lf 49481915793435)) (node (lf 8523341879) (lf 1107963581577723918) (lf 8523341879) (lf 8523341879)) (node (lf 136904835915945) (lf 882795691481808932) (lf 136904835915945) (lf 136904835915945)) (lf 900809545336029200)) (node (node (lf 3087335463) (lf 9371873823335123632168) (lf 3087335463) (lf 3087335463)) (node (lf 127556839325892) (lf 9224317870850037137422) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104933028083) (lf 1062957271447273510) (lf 139104933028083) (lf 139104933028083)) (lf 954870333990141982)) (node (node (lf 3288702993) (lf 909809593067249686) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 1062958370958917652) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372076526007534436538) (lf 8707809066472044118084) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 837769597188259894)))) (node (node (node (node (lf 565261) (lf 1135009371618508858) (lf 565261) (lf 565261)) (node (lf 1482805) (lf 107756703236129) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 9076491721079005593622) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893577470014)) (node (node (lf 14161207443) (lf 6862891440528599253016) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8560027917512914272268) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 945840589646381082) (lf 8389369933) (lf 8389369933)) (lf 3359063)) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9002704740385986658318) (lf 1564861) (lf 1564861)) (node (lf 68177036410924) (lf 7748515306650433257508) (lf 68177036410924) (lf 68177036410924)) (lf 918841536568459288)) (node (node (lf 475180) (lf 9298086850338686091310) (lf 475180) (lf 475180)) (node (lf 59929625469003) (lf 945840589646282772) (lf 59929625469003) (lf 59929625469003)) (node (lf 140204444672215) (lf 1108000964973576230) (lf 140204444672215) (lf 140204444672215)) (lf 1080956280485314600))) (node (node (node (lf 10403045515) (lf 963883580894396494) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675520925860) (lf 6051171644292049518604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134471) (lf 909809593067290646) (lf 14430134471) (lf 14430134471)) (lf 3457297)) (node (node (lf 47282624069655) (lf 9297870665461944008728) (lf 47282624069655) (lf 47282624069655)) (node (lf 1548349) (lf 945832893065084940) (lf 1548349) (lf 1548349)) (node (lf 729121) (lf 8560172040397571784730) (lf 729121) (lf 729121)) (lf 3457393)) (node (node (lf 10551816850933027127310) (lf 7822203200455068467230) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 46184589230149) (lf 891790796242862094) (lf 46184589230149) (lf 46184589230149)) (node (lf 8456634446) (lf 9224281854147646013476) (lf 8456634446) (lf 8456634446)) (lf 783715955829489692)) (node (node (lf 130304812884133) (lf 8043735281518988918842) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 1125990074983677972) (lf 5436465223) (lf 5436465223)) (node (lf 113643749955258445950812216) (lf 1107993268392067122) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144008874291871788))) (node (node (node (lf 112711552966797) (lf 1117010366271782998) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 891789696731086860) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 7305793441184017317910) (lf 8120901717) (lf 8120901717)) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 8855364980474223640600) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 8707908114877520871436) (lf 12685058205) (lf 12685058205)) (node (lf 135255501365446) (lf 9224281848650087874586) (lf 135255501365446) (lf 135255501365446)) (lf 3473791)) (node (node (lf 29140078370853) (lf 9371873817837565493278) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442498) (lf 7453367389375915655182) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846348531) (lf 108856349179942) (lf 16846348531) (lf 16846348531)) (lf 774708756708950046)) (node (node (lf 3154436111) (lf 693632410155433998) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 129749620244500) (lf 5436448841) (lf 5436448841)) (node (lf 69827243499579) (lf 1126015363751493682) (lf 69827243499579) (lf 69827243499579)) (lf 819754099167117364))) (node (node (node (lf 113811198713999) (lf 5829873768000938803216) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 693631311784656908) (lf 3825639465) (lf 3825639465)) (node (lf 16846119123) (lf 9224480004834669281302) (lf 16846119123) (lf 16846119123)) (lf 3375425)) (node (node (lf 102815008792731) (lf 8855148809891132719132) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 675618011981463566) (lf 12819325111) (lf 12819325111)) (node (lf 136904835670185) (lf 1044925280483065892) (lf 136904835670185) (lf 136904835670185)) (lf 1144003925214478352)) (node (node (lf 26940786663461) (lf 9372026945722454507560) (lf 26940786663461) (lf 26940786663461)) (node (lf 5235114059) (lf 82466727706644) (lf 5235114059) (lf 5235114059)) (node (lf 139104664330421) (lf 909835981346619430) (lf 139104664330421) (lf 139104664330421)) (lf 1116982328389730334)) (node (node (lf 7583703057) (lf 738675009941438490) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 1107996566926999572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792889672658419804) (lf 9076843027138708570180) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954863187500105782)))) (node (node (node (node (lf 11342651537) (lf 1080973872671359048) (lf 11342651537) (lf 11342651537)) (node (lf 33538661834773) (lf 107756703334433) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154714497220) (lf 7231862349700968775702) (lf 134154714497220) (lf 134154714497220)) (lf 17114783935)) (node (node (lf 29139004497941) (lf 8043483061248158040088) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115739) (lf 9224110704167666089996) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794255) (lf 1107970178647638042) (lf 1794255) (lf 1794255)) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 7379454321087469649950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 738668407570071566) (lf 1548465) (lf 1548465)) (node (lf 139104396091565) (lf 9076680879959936892964) (lf 139104396091565) (lf 139104396091565)) (lf 954870333587488792)) (node (node (lf 7315267629) (lf 9371900848231422787630) (lf 7315267629) (lf 7315267629)) (node (lf 100344237589254090412032012) (lf 1107970178647539732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372063017957968363734) (lf 1108013059601661990) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 783720904101576748))) (node (node (node (lf 24740957921293) (lf 1135020366734786638) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 7305550241306580729868) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1098960780235423766) (lf 118211661586583) (lf 118211661586583)) (lf 3473689)) (node (node (lf 118207768879251) (lf 9371702677753190219800) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1125976880844259340) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 9224254827052323602458) (lf 1990887) (lf 1990887)) (lf 3473785)) (node (node (lf 105014032031887) (lf 6862999530218191224862) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561655931074) (lf 1062927584633077774) (lf 116561655931074) (lf 116561655931074)) (node (lf 1974385) (lf 9076743930354720194596) (lf 1974385) (lf 1974385)) (lf 900809546141335580)) (node (node (lf 1062952877965025444) (lf 9372081009808703979598) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302214671) (lf 111055640772628) (lf 5302214671) (lf 5302214671)) (node (lf 136905775554745) (lf 1044943972181000242) (lf 136905775554745) (lf 136905775554745)) (lf 900815593925050414))) (node (node (node (lf 918828892453707914) (lf 1144034163059310682) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669463) (lf 1062926485121302540) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 8707745990788493377558) (lf 8120901657) (lf 8120901657)) (lf 3522857)) (node (node (lf 12349284502) (lf 8855401009271242670104) (lf 12349284502) (lf 12349284502)) (node (lf 16980091037) (lf 693632409685622798) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 9076743924857162055706) (lf 62129453998121) (lf 62129453998121)) (lf 878285499884830736)) (node (node (lf 28590255439909) (lf 9372026940224896368670) (lf 28590255439909) (lf 28590255439909)) (node (lf 57729796874311) (lf 9076680867865308987406) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727597867093) (lf 129749620244518) (lf 68727597867093) (lf 68727597867093)) (lf 810737553727979550)) (node (node (lf 104465417232526) (lf 78073983025166) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 891820483057057812) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140411) (lf 1108019656671526962) (lf 140204713140411) (lf 140204713140411)) (lf 927840490224205876))) (node (node (node (lf 927837190414786698) (lf 6346391609265000529936) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 7748326142271943819276) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 7305649328194964455450) (lf 16846119067) (lf 16846119067)) (lf 3506497)) (node (node (lf 102814874558603) (lf 6862963500321660567580) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 7453160223793056235534) (lf 12819292335) (lf 12819292335)) (node (lf 1117024664621220008) (lf 1125990074983694372) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 878288798956634136)) (node (node (lf 10920724719606218145828) (lf 6863008545114027376684) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 113813212455051) (lf 945838390622994452) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135041812513849524) (lf 1098987168514752550) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 774711505823563816)) (node (node (lf 16174686383) (lf 945840589646340122) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 1098993765584617492) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792886373586534460) (lf 9224434995226674561094) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1116992774085738550))))) (node (node (node (node (node (lf 1335435) (lf 927843788759089210) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 882795695575695396) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 1126034055449444372) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105000128748) (lf 9224480056511715786868) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10035389090458612408334) (lf 7822347307946563190800) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622761) (lf 9224065668171392303116) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 9002749782979330211866) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3539273)) (node (node (lf 120409073901723) (lf 9371729701549977747484) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 693632410490978318) (lf 516129) (lf 516129)) (node (lf 68727060930637) (lf 1044925280483164196) (lf 68727060930637) (lf 68727060930637)) (lf 878297595049787416)) (node (node (lf 128105521160357) (lf 8855401020266358947884) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 1125982378402168852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826975031351) (lf 1062960569982205990) (lf 69826975031351) (lf 69826975031351)) (lf 900812295390167080))) (node (node (node (lf 13423018128) (lf 954875282128011340) (lf 13423018128) (lf 13423018128)) (node (lf 64324987297813) (lf 135247849472033) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 8707601875600417259542) (lf 65426781003847) (lf 65426781003847)) (lf 1056881)) (node (node (lf 5704687637) (lf 6420178589958019465240) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665754) (lf 945832893064986636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761439) (lf 945840589646479386) (lf 1761439) (lf 1761439)) (lf 3408225)) (node (node (lf 103364630364300) (lf 6420241643651337650206) (lf 103364630364300) (lf 103364630364300)) (node (lf 1663171) (lf 8560027918612425900046) (lf 1663171) (lf 1663171)) (node (lf 1080994218401956012) (lf 8707755005684329529380) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1134996726496591896)) (node (node (lf 7315234829) (lf 8043618184630142189620) (lf 7315234829) (lf 7315234829)) (node (lf 130305886822541) (lf 891802890870751252) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372058511608756486326) (lf 1108019656671526950) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 927836092177694764))) (node (node (node (lf 86321394720907) (lf 1117009266760155220) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508503) (lf 9076437672385918910476) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 909809593067388950) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 819742003801809042) (lf 7895990173451506008088) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 9224254819355742208012) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 9076689881661633511450) (lf 1925283) (lf 1925283)) (lf 3473789)) (node (node (lf 855771350710796430) (lf 6863008537417445982238) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5235081287) (lf 891790796242960398) (lf 5235081287) (lf 5235081287)) (node (lf 16175169768) (lf 9224416962136467374116) (lf 16175169768) (lf 16175169768)) (lf 963859940924637212)) (node (node (lf 3288719399) (lf 639588115115261964) (lf 3288719399) (lf 3288719399)) (node (lf 13893197967) (lf 135247849373716) (lf 13893197967) (lf 13893197967)) (node (lf 136905708437688) (lf 945866977925742642) (lf 136905708437688) (lf 136905708437688)) (lf 954870335063883822))) (node (node (node (lf 43433863553039) (lf 1144052854756982908) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 675616912469835788) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 50033349713947) (lf 9002920917566147346454) (lf 50033349713947) (lf 50033349713947)) (lf 3506485)) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 909805195020632078) (lf 8523341883) (lf 8523341883)) (node (lf 65977744687144) (lf 9224434971037418749978) (lf 65977744687144) (lf 65977744687144)) (lf 774708755769425936)) (node (node (lf 98967590576290) (lf 9297978760649094119464) (lf 98967590576290) (lf 98967590576290)) (node (lf 13490512069) (lf 9076707889463073259534) (lf 13490512069) (lf 13490512069)) (node (lf 68177774944308) (lf 909834881834975270) (lf 68177774944308) (lf 68177774944308)) (lf 918823944785068062)) (node (node (lf 3288719401) (lf 8657354772) (lf 3288719401) (lf 3288719401)) (node (lf 6040485971) (lf 1126007667169984532) (lf 6040485971) (lf 6040485971)) (node (lf 9372081034555501002938) (lf 9076707919149887209540) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1116991674574110772)))) (node (node (node (node (lf 106663500726410) (lf 981886984287633466) (lf 106663500726410) (lf 106663500726410)) (node (lf 3624304691) (lf 1062939679260966945) (lf 3624304691) (lf 3624304691)) (node (lf 64327135043605) (lf 693636809342795798) (lf 64327135043605) (lf 64327135043605)) (lf 2089087)) (node (node (lf 11879456909) (lf 6346382606463792283672) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 7305649320498383061004) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 882790193923670042) (lf 6241820749) (lf 6241820749)) (lf 3457359)) (node (node (lf 8043618172539944263818) (lf 9371765730346996776988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 466977) (lf 7453178238191565750286) (lf 466977) (lf 466977)) (node (lf 68177238007884) (lf 1125990074983792676) (lf 68177238007884) (lf 68177238007884)) (lf 878304192119652376)) (node (node (lf 1044936280432255140) (lf 8043618181331607306286) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 59928820162635) (lf 882790193923571732) (lf 59928820162635) (lf 59928820162635)) (node (lf 69277219209270) (lf 1044950569250865190) (lf 69277219209270) (lf 69277219209270)) (lf 954870334661230632))) (node (node (node (lf 9597722763) (lf 1080976071694614604) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1062960569982205985) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 82466727837718) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3514795)) (node (node (lf 47832447000599) (lf 7822131139562495524888) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 1107962482066243596) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144034166482518174) (lf 1125984577425653786) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3514795)) (node (node (lf 86440483642843358226989070) (lf 6715398556030482104350) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 5167980613) (lf 9224110705267177717774) (lf 5167980613) (lf 5167980613)) (node (lf 8523751471) (lf 7748542328248197529636) (lf 8523751471) (lf 8523751471)) (lf 878288799225069596)) (node (node (lf 130304007577765) (lf 7896161326730020814902) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 1062939679260966932) (lf 129756131000460) (lf 129756131000460)) (node (lf 66528440295481) (lf 909834881834975282) (lf 66528440295481) (lf 66528440295481)) (lf 981879287706239020))) (node (node (node (lf 95118293082253) (lf 981902377450422358) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 76968364245004) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1098960780235522070) (lf 8120901719) (lf 8120901719)) (lf 3440927)) (node (node (lf 963870386419851410) (lf 8855256894083166552088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 9076707888363561631756) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 8707773014585280905242) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 1098956382189010958) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16577896691) (lf 9224471005331995918372) (lf 16577896691) (lf 16577896691)) (lf 1144003926019784732)) (node (node (lf 385063) (lf 76968364351500) (lf 385063) (lf 385063)) (node (lf 5436465225) (lf 111055640870932) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979483) (lf 1062964968028782642) (lf 69827377979483) (lf 69827377979483)) (lf 1116988376039227438))) (node (node (node (lf 87420906365067) (lf 6420151563962208682000) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655849) (lf 9076473701182937939980) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388745191374874) (lf 9224317875248083648534) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3359035)) (node (node (lf 49481915809819) (lf 7379409283991684235292) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228243487) (lf 1125977980355641358) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803273) (lf 891802890870767652) (lf 136905372803273) (lf 136905372803273)) (lf 918823943845543952)) (node (node (lf 3624206375) (lf 9371900844932887904296) (lf 3624206375) (lf 3624206375)) (node (lf 1663051) (lf 693636807732150292) (lf 1663051) (lf 1663051)) (node (lf 139104933028053) (lf 1098986069003108390) (lf 139104933028053) (lf 139104933028053)) (lf 963859941058854942)) (node (node (lf 7583703085) (lf 1107967979624341526) (lf 7583703085) (lf 7583703085)) (node (lf 133605092909203) (lf 1098987168514752532) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 9076743947946906239044) (lf 2072701) (lf 2072701)) (lf 900819991971561526)))) (node (node (node (node (lf 303125) (lf 1144016570873266234) (lf 303125) (lf 303125)) (node (lf 31339638579237) (lf 107760797122598) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154714497220) (lf 9224065673668950442006) (lf 134154714497220) (lf 134154714497220)) (lf 17114816759)) (node (node (lf 14161240211) (lf 7526974227183351070744) (lf 14161240211) (lf 14161240211)) (node (lf 4094124083) (lf 8707601870102859120652) (lf 4094124083) (lf 4094124083)) (node (lf 6241755165) (lf 1044919782924927002) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 15944730714125) (lf 6420223629252828135454) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 9076491716680959082510) (lf 1564857) (lf 1564857)) (node (lf 139104396091627) (lf 8560172045895129923620) (lf 139104396091627) (lf 139104396091627)) (lf 927831143637172248)) (node (node (lf 475182) (lf 9371873826633658515502) (lf 475182) (lf 475182)) (node (lf 59928551710733) (lf 1044919782924828692) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204444672183) (lf 1126015363751493670) (lf 140204444672183) (lf 140204444672183)) (lf 1116985077504344104))) (node (node (node (lf 13624270987) (lf 963883583041880142) (lf 13624270987) (lf 13624270987)) (node (lf 134153036562613) (lf 639588115450806284) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577650899) (lf 945838390623125526) (lf 16577650899) (lf 16577650899)) (lf 3375385)) (node (node (lf 47282624118807) (lf 6715371531134182948888) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094124085) (lf 1062926485121548300) (lf 4094124085) (lf 4094124085)) (node (lf 663585) (lf 8707745992987516633114) (lf 663585) (lf 663585)) (lf 3482023)) (node (node (lf 10551816850933027094542) (lf 9297942726354516951070) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 117111747322053) (lf 909805195020779534) (lf 117111747322053) (lf 117111747322053)) (node (lf 8456634414) (lf 8560235096289913225252) (lf 8456634414) (lf 8456634414)) (lf 810737553593761820)) (node (node (lf 130303739076749) (lf 7896161339924160348238) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 3355754516) (lf 44535523106831) (lf 44535523106831)) (node (lf 113643749955258445145505848) (lf 1126007667169984562) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 810743601377476654))) (node (node (node (lf 774704907479523466) (lf 1135024764781297750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633159703) (lf 909804095509004300) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 7453367393773962166294) (lf 5973385241) (lf 5973385241)) (lf 3424553)) (node (node (lf 10330573028833030774806) (lf 9371873814539030609944) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 9076861010750892507148) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 8560235090792355086362) (lf 1908841) (lf 1908841)) (lf 3506559)) (node (node (lf 3020234789) (lf 7896161313535881281566) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 7748515294555805351950) (lf 1646665) (lf 1646665)) (node (lf 16577880275) (lf 111055640870950) (lf 16577880275) (lf 16577880275)) (lf 878296495940796446)) (node (node (lf 104465417232526) (lf 693632416597884942) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965261) (lf 134148203626516) (lf 7583965261) (lf 7583965261)) (node (lf 68177976049722) (lf 1099008059235991602) (lf 68177976049722) (lf 68177976049722)) (lf 837768497676632116))) (node (node (node (lf 96217938911371) (lf 6420169578360718196752) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639449) (lf 7231817308207136849932) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 738675003834531866) (lf 14698569883) (lf 14698569883)) (lf 3408193)) (node (node (lf 120407194837147) (lf 9150296715071022415900) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 675618012786769934) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664621465800) (lf 1062939679260983332) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 734172511369134104)) (node (node (lf 57727112241189) (lf 9372080988917983051816) (lf 57727112241189) (lf 57727112241189)) (node (lf 6040420427) (lf 882787994900283412) (lf 6040420427) (lf 6040420427)) (node (lf 1135043461982863572) (lf 945864778902454310) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1134996726899245086)) (node (node (lf 11879702701) (lf 891797393312587802) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 1126010965704917012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672658419772) (lf 9224281872839343685702) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963870386754863158)))) (node (node (node (node (lf 13490135185) (lf 1117002669690388552) (lf 13490135185) (lf 13490135185)) (node (lf 64325524299827) (lf 108856349179937) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376307908) (lf 7305649325995941199894) (lf 16376307908) (lf 16376307908)) (lf 140204511772862)) (node (node (lf 46731190542357) (lf 8855139800492854706200) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840795) (lf 76969169698828) (lf 3959840795) (lf 3959840795)) (node (lf 2089179) (lf 1125984577425555482) (lf 2089179) (lf 2089179)) (lf 3391835)) (node (node (lf 85837127663781805736230924) (lf 7600815249972386922526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 7231862345302922264590) (lf 1515697) (lf 1515697)) (node (lf 132507057627309) (lf 9224254832549881741348) (lf 132507057627309) (lf 132507057627309)) (lf 963859940656201752)) (node (node (lf 4094009381) (lf 9298122879135705120814) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939109294114897932) (lf 1125984577425457172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372063017957968363702) (lf 1126027458379579430) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 810742501865848876))) (node (node (node (lf 42333143965709) (lf 1144027565989544014) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 7453124193896525578252) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1107967979624382486) (lf 135804116164759) (lf 135804116164759)) (lf 3490073)) (node (node (lf 100615985504407) (lf 8855211858086892765208) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 7453367388276404027404) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 7453376403172240179226) (lf 1892547) (lf 1892547)) (lf 3375485)) (node (node (lf 10671579279) (lf 7379508364282998194206) (lf 10671579279) (lf 10671579279)) (node (lf 116561924366530) (lf 1098956382188912654) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584194665) (lf 9224317882944665042980) (lf 7584194665) (lf 7584194665)) (lf 918823944650850332)) (node (node (lf 1062946280693858444) (lf 9372026969911710318676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302181903) (lf 115454224154644) (lf 5302181903) (lf 5302181903)) (node (lf 136905775456441) (lf 1062958370958917682) (lf 136905775456441) (lf 136905775456441)) (lf 918829992434565166))) (node (node (node (lf 918828892453732493) (lf 1117024659922944112) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322647) (lf 1098955282677137420) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 9076680872263355498518) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 1269787) (lf 9371909843336049639448) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 738668406630416398) (lf 1564735) (lf 1564735)) (node (lf 66527500509225) (lf 9224317877447106904090) (lf 66527500509225) (lf 66527500509225)) (lf 734172510832263184)) (node (node (lf 99517413531813) (lf 9372080983420424912926) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 9224254820455253835790) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727597867061) (lf 134148203626534) (lf 68727597867061) (lf 68727597867061)) (lf 819744752982736926)) (node (node (lf 104465417232526) (lf 891790796242821134) (lf 104465417232526) (lf 104465417232526)) (node (lf 1728595) (lf 909834881834975252) (lf 1728595) (lf 1728595)) (node (lf 139105067032763) (lf 1126035154961088562) (lf 139105067032763) (lf 139105067032763)) (lf 954862087988478004))) (node (node (node (lf 927837191354318991) (lf 6420178585559972954128) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 8559982881516640485388) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 7453223280784909303834) (lf 138003407855819) (lf 138003407855819)) (lf 3522881)) (node (node (lf 120407060603019) (lf 8043555121041219354652) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 8707538820807587446798) (lf 12819292319) (lf 12819292319)) (node (lf 16846266603) (lf 882795691481907236) (lf 16846266603) (lf 16846266603)) (lf 756694357796782104)) (node (node (lf 10920940896786848227366) (lf 8043600165833586163756) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 129207314784459) (lf 1044917583901540372) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 1107994367903711270) (lf 2023543) (lf 2023543)) (lf 783718705078321192)) (node (node (lf 11879686313) (lf 90162503909409) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610195) (lf 1099008059235991572) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067245805) (lf 9076743951245441122378) (lf 139105067245805) (lf 139105067245805)) (lf 1135007172595253302))))) (node (node (node (node (node (lf 1597579) (lf 954865386523361338) (lf 1597579) (lf 1597579)) (node (lf 16174686353) (lf 891802890870751265) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158341) (lf 1126035154961088532) (lf 64327135158341) (lf 64327135158341)) (lf 139105000128700)) (node (node (lf 10035389090458612408332) (lf 8855391997673941401616) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416622745) (lf 738667307253137420) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 9076536759274302636058) (lf 6241869909) (lf 6241869909)) (lf 3391821)) (node (node (lf 6862900449933387776138) (lf 6862999529118679597084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499769) (lf 693632411296284686) (lf 499769) (lf 499769)) (node (lf 68727060930605) (lf 1062939679261081636) (lf 68727060930605) (lf 68727060930605)) (lf 810737553325326360)) (node (node (lf 15637749925) (lf 6863008546213539004462) (lf 15637749925) (lf 15637749925)) (node (lf 8634058123378647646346) (lf 738675003700232212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69277286588502) (lf 1098989367538040870) (lf 69277286588502) (lf 69277286588502)) (lf 918826693899681832))) (node (node (node (lf 13423149200) (lf 954875284275494988) (lf 13423149200) (lf 13423149200)) (node (lf 93089501971846011145191444) (lf 1044942874347372612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 9002749780780306956310) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 1237015) (lf 6641539518842936737816) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 1044912086343532556) (lf 138001394393243) (lf 138001394393243)) (node (lf 2089167) (lf 1044919782925025306) (lf 2089167) (lf 2089167)) (lf 3440993)) (node (node (lf 12617752716) (lf 6862963501421172195358) (lf 12617752716) (lf 12617752716)) (node (lf 1728707) (lf 8707601871202370748430) (lf 1728707) (lf 1728707)) (node (lf 1135037413930401964) (lf 9002902910864219226148) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1135014318682636312)) (node (node (lf 59926403915789) (lf 7822347328837284118582) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049668) (lf 909817289648668692) (lf 129756131049668) (lf 129756131049668)) (node (lf 2039929) (lf 1126034055449444390) (lf 2039929) (lf 2039929)) (lf 954857689941966892))) (node (node (node (lf 95117487743115) (lf 1117009268907638868) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638307680295) (lf 675616911396077580) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108003719927611542) (lf 945838390623223830) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 963857191877664914) (lf 8855220865286147522584) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 8707754992490189996044) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 9224263834251578359834) (lf 1990851) (lf 1990851)) (lf 3506557)) (node (node (lf 270367) (lf 7822239229252087496734) (lf 270367) (lf 270367)) (node (lf 5771952199) (lf 909805195020877838) (lf 5771952199) (lf 5771952199)) (node (lf 16175169712) (lf 9003074047650059616292) (lf 16175169712) (lf 16175169712)) (lf 981874339434151964)) (node (node (lf 3288719375) (lf 639588121557712908) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 137447141064724) (lf 13893165199) (lf 13893165199)) (node (lf 136905708339384) (lf 1107996566926999602) (lf 136905708339384) (lf 136905708339384)) (lf 963865988708352046))) (node (node (node (lf 43433863667727) (lf 5756068777307456864272) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682399894) (lf 7231799293808627335180) (lf 135252682399894) (lf 135252682399894)) (node (lf 67626072694811) (lf 9076707893861119770646) (lf 67626072694811) (lf 67626072694811)) (lf 3359031)) (node (node (lf 31887850700827) (lf 6420178592157042720796) (lf 31887850700827) (lf 31887850700827)) (node (lf 4228309039) (lf 945833992576466958) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803303) (lf 9224480007033692536858) (lf 136905372803303) (lf 136905372803303)) (lf 783715955024183312)) (node (node (lf 30239724216359) (lf 7822347321140702724136) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 9224281842053018107918) (lf 15638012103) (lf 15638012103)) (node (lf 65978550091828) (lf 945863679390810150) (lf 65978550091828) (lf 65978550091828)) (lf 927831144039825438)) (node (node (lf 7583703087) (lf 135248588226580) (lf 7583703087) (lf 7583703087)) (node (lf 6040502355) (lf 909835981346619412) (lf 6040502355) (lf 6040502355)) (node (lf 9372081034554964132026) (lf 9224281871739832057924) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1135006073083625524)))) (node (node (node (node (lf 172045) (lf 1080966176089964602) (lf 172045) (lf 172045)) (node (lf 3892740147) (lf 1098968476816801825) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400632852) (lf 7231817313704694988822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833463)) (node (node (lf 96766755192972) (lf 6420169582758764707864) (lf 96766755192972) (lf 96766755192972)) (node (lf 16711622809) (lf 7453223273088327909388) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 891797393312628762) (lf 8389369941) (lf 8389369941)) (lf 3375445)) (node (node (lf 8043618171440365453450) (lf 9298086840443081441308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 401441) (lf 7748326143371455447054) (lf 401441) (lf 401441)) (node (lf 68177238007852) (lf 7305793448880598712356) (lf 68177238007852) (lf 68177238007852)) (lf 900809545872900120)) (node (node (lf 3959808045) (lf 9371783754641110941742) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 891797393312530452) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905775538391) (lf 1062964968028782630) (lf 136905775538391) (lf 136905775538391)) (lf 963862690173468712))) (node (node (node (lf 10403029131) (lf 1144026466477916236) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460773) (lf 1126035154961088545) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713690646) (lf 882787994900414486) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3547567)) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451571470490) (lf 1125976880844161036) (lf 137451571470490) (lf 137451571470490)) (node (lf 1056861) (lf 7453367395972985421850) (lf 1056861) (lf 1056861)) (lf 3539297)) (node (node (lf 10551681742394114621454) (lf 7379481342685233922078) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 5704851525) (lf 78068681326606) (lf 5704851525) (lf 5704851525)) (node (lf 7583948847) (lf 8560199067492894195748) (lf 7583948847) (lf 7583948847)) (lf 756694358065217564)) (node (node (lf 130304007577741) (lf 9371900852629469298742) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1098968476816801812) (lf 1695823) (lf 1695823)) (node (lf 66528306077785) (lf 945863679390810162) (lf 66528306077785) (lf 66528306077785)) (lf 1080958479508570156))) (node (node (node (lf 112710479126669) (lf 981902379597906006) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 76969169551372) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 1107967979624480790) (lf 5973401625) (lf 5973401625)) (lf 3473695)) (node (node (lf 1253401) (lf 9297978751853001097240) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 8707809035685718540300) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 9002920919765170602010) (lf 15638257863) (lf 15638257863)) (lf 3408255)) (node (node (lf 1351843) (lf 9297996769550045495326) (lf 1351843) (lf 1351843)) (node (lf 1035941177416278210) (lf 1107963581577969678) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16846332147) (lf 9224480012531250675748) (lf 16846332147) (lf 16846332147)) (lf 756694358199435294)) (node (node (lf 516143) (lf 76974471299084) (lf 516143) (lf 516143)) (node (lf 7583965263) (lf 115454224252948) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979451) (lf 1098993765584617522) (lf 69827377979451) (lf 69827377979451)) (lf 1135002774548742190))) (node (node (node (lf 113809185431691) (lf 6862873421732043227152) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 6051225687487578062860) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388745191309338) (lf 9076861016248450646038) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3391803)) (node (node (lf 87421711769747) (lf 7600770212876601507868) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341871) (lf 5682272792713718054926) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 909817289648685092) (lf 136905372803241) (lf 136905372803241)) (lf 927831143100301328)) (node (node (lf 3624255527) (lf 9298122875837170237480) (lf 3624255527) (lf 3624255527)) (node (lf 50033081294923) (lf 738672804676943892) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028021) (lf 1107993268392067110) (lf 139104933028021) (lf 139104933028021)) (lf 981874339568369694)) (node (node (lf 3288670225) (lf 1107967980363235350) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 1126008766681628692) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727732084845) (lf 9224317900536851087428) (lf 68727732084845) (lf 68727732084845)) (lf 918834390481076278)))) (node (node (node (node (lf 565269) (lf 954873083104755784) (lf 565269) (lf 565269)) (node (lf 31339638579221) (lf 108856349081633) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295908548) (lf 738672804811276310) (lf 14295908548) (lf 14295908548)) (lf 140204578889919)) (node (node (lf 115459056910483) (lf 7600761203478323494936) (lf 115459056910483) (lf 115459056910483)) (node (lf 33539064487963) (lf 9002749775282748817420) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 1062934181702844442) (lf 8389369885) (lf 8389369885)) (lf 3490135)) (node (node (lf 85835946946058649289785356) (lf 6715371534432717832222) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 9224065669270903930894) (lf 1564849) (lf 1564849)) (node (lf 139104127639757) (lf 8707745998485074772004) (lf 139104127639757) (lf 139104127639757)) (lf 927848735823216664)) (node (node (lf 1417261) (lf 7896161322331974303790) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1062934181702746132) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775308983) (lf 1062977062656868390) (lf 136905775308983) (lf 136905775308983)) (lf 1134999476013858856))) (node (node (node (lf 13624369291) (lf 1080977171206242382) (lf 13624369291) (lf 13624369291)) (node (lf 134152768102564) (lf 639588116256112652) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430134423) (lf 1044917583901671446) (lf 14430134423) (lf 14430134423)) (lf 3408153)) (node (node (lf 87421443301523) (lf 7895963151853741735960) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124077) (lf 1098955282677383180) (lf 4094124077) (lf 4094124077)) (node (lf 12987084339227268874272) (lf 9002893898167406329882) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3424633)) (node (node (lf 87421577519247) (lf 9371729702649489375262) (lf 87421577519247) (lf 87421577519247)) (node (lf 954875284611965122) (lf 945833992576614414) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7516831790) (lf 8707809048879858073636) (lf 7516831790) (lf 7516831790)) (lf 819744752848519196)) (node (node (lf 130304812884109) (lf 9298122896727891165262) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214727) (lf 107756703236116) (lf 5302214727) (lf 5302214727)) (node (lf 113643749955257345633878072) (lf 909835981346619442) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819750800632234030))) (node (node (node (lf 918820095555379338) (lf 1144031964036055126) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 945832893064839180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 7748515298953851863062) (lf 8120901705) (lf 8120901705)) (lf 3457321)) (node (node (lf 10330573028833030774804) (lf 7896161310237346398232) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12684992669) (lf 9076897039547911536652) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 8707809043382299934746) (lf 66528037642313) (lf 66528037642313)) (lf 3539327)) (node (node (lf 3557105701) (lf 9371909846634584522782) (lf 3557105701) (lf 3557105701)) (node (lf 48933166964805) (lf 8560172033800502018062) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846315731) (lf 115454224252966) (lf 16846315731) (lf 16846315731)) (lf 783715955963707422)) (node (node (lf 12752126127) (lf 738668412871671822) (lf 12752126127) (lf 12752126127)) (node (lf 7583965257) (lf 135247849472020) (lf 7583965257) (lf 7583965257)) (node (lf 69277487677498) (lf 1108015258624950322) (lf 69277487677498) (lf 69277487677498)) (lf 900818892459933748))) (node (node (node (lf 783713206245908618) (lf 7600761199080276983824) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 7305604284502109274124) (lf 8120639541) (lf 8120639541)) (node (lf 16846119115) (lf 738675004639838234) (lf 16846119115) (lf 16846119115)) (lf 3440961)) (node (node (lf 102814874558611) (lf 9371657643955939688476) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 7231799294908138962958) (lf 12819325087) (lf 12819325087)) (node (lf 1080992019110232232) (lf 1098968476816818212) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 878287699444989976)) (node (node (lf 57727649128487) (lf 8855220876281263800364) (lf 57727649128487) (lf 57727649128487)) (node (lf 6040436811) (lf 891795194289242132) (lf 6040436811) (lf 6040436811)) (node (lf 1135043461982863540) (lf 1044943972181000230) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1135014319085289502)) (node (node (lf 11879702697) (lf 909811792090505242) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 1044950569250865172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 9076743949046417866822) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981884785264377910)))) (node (node (node (node (lf 13490266257) (lf 1135017068199903304) (lf 13490266257) (lf 13490266257)) (node (lf 29140480991253) (lf 111055640870945) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 7453223278585886048278) (lf 1761367) (lf 1761367)) (lf 1056895)) (node (node (lf 46732801155093) (lf 9371648634557661675544) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873651) (lf 882782497342275596) (lf 8254873651) (lf 8254873651)) (node (lf 1794207) (lf 882790193923768346) (lf 1794207) (lf 1794207)) (lf 3440987)) (node (node (lf 103914386186381) (lf 7895963155152276619294) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222612656) (lf 7305649321597894688782) (lf 104466222612656) (lf 104466222612656)) (node (lf 139104127393965) (lf 7453376408669798318116) (lf 139104127393965) (lf 139104127393965)) (lf 981874339165716504)) (node (node (lf 3020201997) (lf 9371909855430677545006) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871749) (lf 90162503909396) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372063017957968232630) (lf 1099008059235991590) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 819749701120606252))) (node (node (node (lf 42334217707533) (lf 963886879429279828) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796951) (lf 7748272099076415275020) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650887) (lf 1125982378402299926) (lf 16577650887) (lf 16577650887)) (lf 3522841)) (node (node (lf 118209782161559) (lf 6862972505321892069400) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 7748515293456293724172) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 8560181047596826542106) (lf 1892515) (lf 1892515)) (lf 3391869)) (node (node (lf 12819095707) (lf 7600869293167915466782) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1107963581577871374) (lf 1630279) (lf 1630279)) (node (lf 7584194641) (lf 8707908128071660404772) (lf 7584194641) (lf 7584194641)) (lf 927831143905607708)) (node (node (lf 1062952877965025420) (lf 9372081013107238862932) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322785372643846045710) (lf 127550328455188) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905641238713) (lf 1098987168514752562) (lf 136905641238713) (lf 136905641238713)) (lf 927837191689322542))) (node (node (node (lf 1171471) (lf 1144046257687216240) (lf 1171471) (lf 1171471)) (node (lf 104465954168982) (lf 1107962482066096140) (lf 104465954168982) (lf 104465954168982)) (node (lf 51133398278219) (lf 9224254824853300346902) (lf 51133398278219) (lf 51133398278219)) (lf 3375413)) (node (node (lf 32437673631771) (lf 9372026936926361485336) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 78067875872782) (lf 4228341815) (lf 4228341815)) (node (lf 65978214719560) (lf 8707908122574102265882) (lf 65978214719560) (lf 65978214719560)) (lf 734173610343907344)) (node (node (lf 810742502202319010) (lf 7822203205952626606120) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101460473106039095364) (lf 9076689875064563744782) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 66528305913909) (lf 135247849472038) (lf 66528305913909) (lf 66528305913909)) (lf 837759151492251678)) (node (node (lf 12752117902) (lf 1098956383061966862) (lf 12752117902) (lf 12752117902)) (node (lf 50033618231379) (lf 945863679390810132) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204578660539) (lf 7453376426261984362564) (lf 140204578660539) (lf 140204578660539)) (lf 963869287243235380))) (node (node (node (lf 927837191354310794) (lf 6641539514444890226704) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 8707556834106585333772) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 7748371185964799000602) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 120409073885339) (lf 7600842270470639566876) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9076473702282449567758) (lf 17114325175) (lf 17114325175)) (node (lf 15906726091) (lf 891802890870865956) (lf 15906726091) (lf 15906726091)) (lf 774708756306296856)) (node (node (lf 10920940896786848227364) (lf 8855256905078282829868) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 129207314800843) (lf 1062931982679457812) (lf 129207314800843) (lf 129207314800843)) (node (lf 69827109511255) (lf 1126008766681628710) (lf 69827109511255) (lf 69827109511255)) (lf 810740302842593320)) (node (node (lf 11879686289) (lf 90168610832420) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 1108015258624950292) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067245757) (lf 9224471026222716846154) (lf 139105067245757) (lf 139105067245757)) (lf 1144014371850010678))))) (node (node (node (node (node (lf 1335443) (lf 954870335869190202) (lf 1335443) (lf 1335443)) (node (lf 8855234388183685070992) (lf 891802894830452772) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 6051225692985136201750) (lf 46734814781461) (lf 46734814781461)) (lf 139105000063164)) (node (node (lf 9731956877) (lf 9371900831738748370960) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 738667308058443788) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 9224110711864247484442) (lf 6241869901) (lf 6241869901)) (lf 3457357)) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499761) (lf 7231817309306648477710) (lf 499761) (lf 499761)) (node (lf 62129722466349) (lf 1098968476816916516) (lf 62129722466349) (lf 62129722466349)) (lf 819744752580083736)) (node (node (lf 15637815465) (lf 7822239238048180518958) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478159274122) (lf 84664945688596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69277286588470) (lf 1107996566926999590) (lf 69277286588470) (lf 69277286588470)) (lf 927833893154439208))) (node (node (node (lf 13423149208) (lf 963882481382768716) (lf 13423149208) (lf 13423149208)) (node (lf 93091568025198314593337364) (lf 909835981346619425) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 9076536757075279380502) (lf 65426781003799) (lf 65426781003799)) (lf 3449251)) (node (node (lf 30238650343447) (lf 6862900447727854010392) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610971) (lf 1062926485121449996) (lf 138001528610971) (lf 138001528610971)) (node (lf 1695903) (lf 1062934181702942746) (lf 1695903) (lf 1695903)) (lf 3473761)) (node (node (lf 1302559) (lf 8043555122140730982430) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9002749776382260445198) (lf 1613893) (lf 1613893)) (node (lf 1135039063399170220) (lf 9076689887159191650340) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 1144003925751349272)) (node (node (lf 90673421238059478307602444) (lf 9298086854736732602422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713499443340) (lf 945846087204503572) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528440393833) (lf 1126035154961088550) (lf 66528440393833) (lf 66528440393833)) (lf 954870334929666092))) (node (node (node (lf 112709673787531) (lf 1135023665269669972) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307680279) (lf 693631310173995020) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401685) (lf 1044917583901769750) (lf 5973401685) (lf 5973401685)) (lf 3359007)) (node (node (lf 963870386017198226) (lf 7600878297068635340824) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 9076689873965052117004) (lf 12685107381) (lf 12685107381)) (node (lf 1990819) (lf 7748542322750639390746) (lf 1990819) (lf 1990819)) (lf 3539325)) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 5772001351) (lf 945833992576712718) (lf 5772001351) (lf 5772001351)) (node (lf 16175136944) (lf 9076861023945032040484) (lf 16175136944) (lf 16175136944)) (lf 1080953531236483100)) (node (node (lf 401455) (lf 693631310643806220) (lf 401455) (lf 401455)) (node (lf 113813011087502) (lf 107756703334420) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905574121656) (lf 1126010965704917042) (lf 136905574121656) (lf 136905574121656)) (lf 981880387217866798))) (node (node (node (lf 25290780835855) (lf 5829855753602429288464) (lf 25290780835855) (lf 25290780835855)) (node (lf 1515577) (lf 8559964867118130970636) (lf 1515577) (lf 1515577)) (node (lf 67626072629275) (lf 9224281846451064619030) (lf 67626072629275) (lf 67626072629275)) (lf 3424567)) (node (node (lf 49480036745243) (lf 6641539521041959993372) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228309023) (lf 1098956382188765198) (lf 4228309023) (lf 4228309023)) (node (lf 136904835915977) (lf 90163309232164) (lf 136904835915977) (lf 136904835915977)) (lf 810737552788455440)) (node (node (lf 29689901285415) (lf 9298086847040151207976) (lf 29689901285415) (lf 29689901285415)) (node (lf 15638012101) (lf 9002956941965119864846) (lf 15638012101) (lf 15638012101)) (node (lf 68177573347380) (lf 1044942872669356070) (lf 68177573347380) (lf 68177573347380)) (lf 954852741804097566)) (node (node (lf 3288703017) (lf 891795194289332246) (lf 3288703017) (lf 3288703017)) (node (lf 118211795902611) (lf 945864778902454292) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298289549712696230074) (lf 8560235113882099269700) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1144013272338382900)))) (node (node (node (node (lf 303117) (lf 1116994973108994106) (lf 303117) (lf 303117)) (node (lf 3892756531) (lf 1125990074983677985) (lf 3892756531) (lf 3892756531)) (node (lf 102762974726248130400518164) (lf 7453178242589612261398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800639)) (node (node (lf 10403111059) (lf 6715317487938654404632) (lf 10403111059) (lf 10403111059)) (node (lf 9150418326558640242840) (lf 7748371178268217606156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241820701) (lf 909811792090546202) (lf 6241820701) (lf 6241820701)) (lf 3391829)) (node (node (lf 8043618172539877081226) (lf 9371900838335818137628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788214909369626001440) (lf 8559982882616152113166) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 61579966644268) (lf 7453367401470543560740) (lf 61579966644268) (lf 61579966644268)) (lf 918823944382414872)) (node (node (lf 376876) (lf 7822347324439237607470) (lf 376876) (lf 376876)) (node (lf 42336231399437) (lf 909811792090447892) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204444672231) (lf 1098993765584617510) (lf 140204444672231) (lf 140204444672231)) (lf 981877088682983464))) (node (node (node (lf 13624254603) (lf 954876381639639118) (lf 13624254603) (lf 13624254603)) (node (lf 103366442524836) (lf 639588114242846732) (lf 103366442524836) (lf 103366442524836)) (node (lf 12618104419007622332438) (lf 891795194289373206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440913)) (node (node (lf 47281013456919) (lf 8855148807692109463576) (lf 47281013456919) (lf 47281013456919)) (node (lf 137451705688218) (lf 882782497342373900) (lf 137451705688218) (lf 137451705688218)) (node (lf 761889) (lf 7748515301152875118618) (lf 761889) (lf 761889)) (lf 3441009)) (node (node (lf 10551816850933027127318) (lf 7527055295275178770462) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 5704884293) (lf 882783596853903374) (lf 5704884293) (lf 5704884293)) (node (lf 8523472943) (lf 9076707901557701165092) (lf 8523472943) (lf 8523472943)) (lf 774708756574732316)) (node (node (lf 103915460010125) (lf 9372026953419035902006) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1107975676205760532) (lf 5436465227) (lf 5436465227)) (node (lf 113643749955258445950943288) (lf 1062957271447273522) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116987276527599660))) (node (node (node (lf 112711552868493) (lf 1080981569252753494) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 882782497342128140) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385289) (lf 1125982378402398230) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 10330428900450345598996) (lf 7896134288639582126104) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685058221) (lf 9076743917160580661260) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 9076707896060143026202) (lf 16577781959) (lf 16577781959)) (lf 3441023)) (node (node (lf 1351717) (lf 7822347315643144585246) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 1125977980355887118) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443662547) (lf 107756703334438) (lf 16443662547) (lf 16443662547)) (lf 878294296917508126)) (node (node (lf 385039) (lf 891789696731193356) (lf 385039) (lf 385039)) (node (lf 5436465169) (lf 127550328553492) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 1108000964973576242) (lf 68727731871803) (lf 68727731871803)) (lf 1144009973803499566))) (node (node (node (lf 96217938927759) (lf 7600743184681767469072) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 693631310979350540) (lf 8120639543) (lf 8120639543)) (node (lf 14698569931) (lf 9076897045045469675542) (lf 14698569931) (lf 14698569931)) (lf 3506491)) (node (node (lf 87421711769739) (lf 7895918118056491204636) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341855) (lf 6051207674188580175886) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 945846087204519972) (lf 132506789159081) (lf 132506789159081)) (lf 963859940119330832)) (node (node (lf 1384489) (lf 9371909852132142661672) (lf 1384489) (lf 1384489)) (node (lf 49483258363979) (lf 82465922400276) (lf 49483258363979) (lf 49483258363979)) (node (lf 136905641074869) (lf 1126007667169984550) (lf 136905641074869) (lf 136905641074869)) (lf 1080953531370700830)) (node (node (lf 7583703081) (lf 738675003700289562) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 1098989367538040852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727732019261) (lf 8707908145663846449220) (lf 68727732019261) (lf 68727732019261)) (lf 927841589735833654)))) (node (node (node (node (lf 565285) (lf 963880282359513160) (lf 565285) (lf 565285)) (node (lf 33538661834789) (lf 108860308766758) (lf 33538661834789) (lf 33538661834789)) (node (lf 16376307922) (lf 738672805616582678) (lf 16376307922) (lf 16376307922)) (lf 17114816703)) (node (node (lf 1946361877) (lf 7895909108658213191704) (lf 1946361877) (lf 1946361877)) (node (lf 4228341811) (lf 9076536751577721241612) (lf 4228341811) (lf 4228341811)) (node (lf 1794263) (lf 1098962979258679322) (lf 1794263) (lf 1794263)) (lf 3539287)) (node (node (lf 85837127663781805736280084) (lf 6862945487022662680606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 738668406764765198) (lf 1548473) (lf 1548473)) (node (lf 139104396091597) (lf 9002893903664964468772) (lf 139104396091597) (lf 139104396091597)) (lf 954852741401444376)) (node (node (lf 3288703013) (lf 9298113871936450363438) (lf 3288703013) (lf 3288703013)) (node (lf 100344827939109294114947140) (lf 1098962979258581012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140204310192311) (lf 1099005860212703270) (lf 140204310192311) (lf 140204310192311)) (lf 1144006675268616232))) (node (node (node (lf 1155085) (lf 1117005968225271886) (lf 1155085) (lf 1155085)) (node (lf 134153036538020) (lf 7231763265011608305676) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804116164807) (lf 1062931982679588886) (lf 135804116164807) (lf 135804116164807)) (lf 3424537)) (node (node (lf 100615582834835) (lf 9297915701458217795608) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124061) (lf 1107962482066341900) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 9076680874462378754074) (lf 1925351) (lf 1925351)) (lf 3449251)) (node (node (lf 10671579287) (lf 6715425577628246376478) (lf 10671579287) (lf 10671579287)) (node (lf 112163609419970) (lf 1044913185855160334) (lf 112163609419970) (lf 112163609419970)) (node (lf 8456355886) (lf 9002956954059747770404) (lf 8456355886) (lf 8456355886)) (lf 837759151358033948)) (node (node (lf 846773498580074636) (lf 9371909873022863589454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 108856349081620) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775554793) (lf 945864778902454322) (lf 136905775554793) (lf 136905775554793)) (lf 837765199141748782))) (node (node (node (lf 918828891648401546) (lf 1135026963804553306) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407757334) (lf 1044912086343385100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 8560172038198548529174) (lf 5973286937) (lf 5973286937)) (lf 3506473)) (node (node (lf 12416393367) (lf 9371900836136794882072) (lf 12416393367) (lf 12416393367)) (node (lf 16980091053) (lf 675618010907705358) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 9002956948562189631514) (lf 66528037642281) (lf 66528037642281)) (lf 734170311808974864)) (node (node (lf 3557138469) (lf 9298239963929923944478) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 8707745986390446866446) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 127550328553510) (lf 2007157) (lf 2007157)) (lf 878297595452440606)) (node (node (lf 11812593806) (lf 78073982926862) (lf 11812593806) (lf 11812593806)) (node (lf 5436416017) (lf 137447141163028) (lf 5436416017) (lf 5436416017)) (node (lf 140204713140443) (lf 1126029657402867762) (lf 140204713140443) (lf 140204713140443)) (lf 918833290969448500))) (node (node (node (lf 927828394321764490) (lf 6198817656675055681552) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 7453178237092054122508) (lf 3825541145) (lf 3825541145)) (node (lf 14698504347) (lf 7231862351899992031258) (lf 14698504347) (lf 14698504347)) (lf 3473729)) (node (node (lf 120407060603027) (lf 9371702679952213475356) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325179) (lf 7305586271203111387150) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 1107975676205776932) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 734173610880778264)) (node (node (lf 57728185999399) (lf 6862999537914772619308) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 909809593067159572) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117027414004367540) (lf 1062958370958917670) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1144003926154002462)) (node (node (lf 11879702673) (lf 909811795781828634) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 1062964968028782612) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 8707908146763358076998) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080963977066709046)))) (node (node (node (node (lf 13490266265) (lf 1144024267454660680) (lf 13490266265) (lf 13490266265)) (node (lf 64324987412517) (lf 115454224252961) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 7748371183765775745046) (lf 48934106587207) (lf 48934106587207)) (lf 1056893)) (node (node (lf 5704491029) (lf 6198817661073102192664) (lf 5704491029) (lf 5704491029)) (node (lf 67623924949019) (lf 891789696731234316) (lf 67623924949019) (lf 67623924949019)) (node (lf 1761487) (lf 891797393312727066) (lf 1761487) (lf 1761487)) (lf 3539291)) (node (node (lf 10537353356) (lf 8043537107742221467678) (lf 10537353356) (lf 10537353356)) (node (lf 1614019) (lf 7453223274187839537166) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416012) (lf 7748524313849688014884) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 981891931351760920)) (node (node (lf 7315234853) (lf 9372026949020989390894) (lf 7315234853) (lf 7315234853)) (node (lf 112713566560397) (lf 90163309215764) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150697582724241866934) (lf 1108015258624950310) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837764099630121004))) (node (node (node (lf 5167620109) (lf 981901277938794580) (lf 5167620109) (lf 5167620109)) (node (lf 65424767508531) (lf 8559928838321111941132) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430036119) (lf 882787994900512790) (lf 14430036119) (lf 14430036119)) (lf 3375389)) (node (node (lf 100615985488019) (lf 7600842268271616311320) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 8560172032700990390284) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 8707755000186771390490) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 10671546511) (lf 7896017198347805163550) (lf 10671546511) (lf 10671546511)) (node (lf 47834058006599) (lf 1125977980355788814) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722695729) (lf 9003056033251550101540) (lf 62129722695729) (lf 62129722695729)) (lf 954852741669879836)) (node (node (lf 1062952877763625100) (lf 9372081014206750490710) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893198023) (lf 129749620146196) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437736) (lf 1107994367903711282) (lf 136905708437736) (lf 136905708437736)) (lf 927848737299611694))) (node (node (node (lf 25840603766799) (lf 1135043456478969976) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682408119) (lf 1125976880844013580) (lf 135252682408119) (lf 135252682408119)) (node (lf 51133398212635) (lf 8560181045397803286550) (lf 51133398212635) (lf 51133398212635)) (lf 3391797)) (node (node (lf 50029859676187) (lf 9372080980121890029592) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 78068681179150) (lf 4228341807) (lf 4228341807)) (node (lf 65978214719528) (lf 9003056027753991962650) (lf 65978214719528) (lf 65978214719528)) (lf 878288798419763216)) (node (node (lf 94569275629730) (lf 9297942731852075089960) (lf 94569275629730) (lf 94569275629730)) (node (lf 12101532535098593321030) (lf 9224263827654508593166) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727329169461) (lf 137447141163046) (lf 68727329169461) (lf 68727329169461)) (lf 878304192522305566)) (node (node (lf 1450033) (lf 90162369667092) (lf 1450033) (lf 1450033)) (node (lf 49483795300435) (lf 1044942872669356052) (lf 49483795300435) (lf 49483795300435)) (node (lf 9372081034555501134042) (lf 7748542345840383574084) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 981883685752750132))) (node (node (node (lf 10035244966473436872716) (lf 6862900443329807499280) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639129) (lf 9002704739286475030540) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 8560027925209495666714) (lf 138003407855771) (lf 138003407855771)) (lf 3457353)) (node (node (lf 102815008776339) (lf 7822203199355556839452) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 9224047654872394416142) (lf 12819226783) (lf 12819226783)) (node (lf 16846250187) (lf 909817289648783396) (lf 16846250187) (lf 16846250187)) (lf 878296495538143256)) (node (node (lf 11879653541) (lf 9371765739143089799212) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478226456770) (lf 1098960780235292692) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69827109511223) (lf 945866977925742630) (lf 69827109511223) (lf 69827109511223)) (lf 819747502097350696)) (node (node (lf 16174686381) (lf 90163309215777) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 1126029657402867732) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067180221) (lf 9224416987425234813010) (lf 139105067180221) (lf 139105067180221)) (lf 900822190994817082))))))
set_option maxRecDepth 524288 in
private def p30419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e051820a9dff0c847544ec987260dc275cc013176d39ee23183e49cdb0edc1a34e6980262efa728c58b07ca182c22d85e88ca3051432846cb85c639ea35fc2bd1ca112b60a384ac8d6f114c75c46b39cda39a2356c0351dfd0f4624583d08d57187c76446a784fa09722dac6210b6916ce31085b28b5f18842d74119828e046208bc147022d04560a381148237051c08d46118c3a184203fc14b00fd16c631085b08be7187c2f9408582960212040c14b01011506311854081ab052406a40d182920342067c149019d034e0a480d28beb187c2fa45f98c3e17e22f8c61f0be117de30f85f68d2b1aac34a46818d561a02327c6ab0c9d1a2e359868a8d0f1acc34346938d6e1a4a333c6b70ccd1a6e35f869a8d0b1afc342466d8d7e19b234cc6cb0d3112d635684b48d4b1a9c25a46a38d4a12d2350c6a3096919e635084b4861f19e41874f29863e382a096c145025904be0a2812e82630514098412b828a04aa041c14b010504ce0a281329d7f0c8c75f4ec3857e3b0a19bc31f066d0e0e191838286770c7c19d43f1864a0fc21f7c32507dd0fb619283ec866b0c7c19a434f86420d3a1a5c32106950d36190834c87e70c941f943f5864a0fd21bfc32306fd0e1e191838687030c8c1c0438586460e120afc14d02bd05760a6815c82c705340b14e97863e3a5a354c2d50d5119d618786750ca71adc32946b58bd6179a33dc30f096a1ad433d4f2799fe3c960098bca9e473404790c01317993c7e23183748ce319c41874f1d849a055233ec30f0cfa19ea78dc24d1e3305cc0b54f17826a01da78ac02b010e015a789cc1b18f23a2e04781351d153c46043807682ab05ac0aa820a9dcf083c77383e49e1f021c03a4ee980623ba2786c1cb166d07766ba853b1aed075e0eb831503b93c2e1dd83469e1310941a34f078aaa1322782c21104193c0e14f8e1c9e0310a41a34eff88fa0e1a77ec16f02d13bee22d83e49df317b42e945d58c1a175277bc46706e93bd623283e49de7023c09a80ca9de3072c0b64eef897a002a776c24b041d3bae30685369dd304d403e4ee78b061752772c41d068d3b8e22d83749dc3015407680749dbf0a840c94edd839e3a024c0c0df13013b6e22d8ed987720dd276bc38906e13b5623383729da707f40464ed1849a05b2767c2d90c0d3b362b886049d9707f40de4ec9858a17da763c0bd04fe0362762c4eb09da00921e8c32907a20e6a74fc14507920194655c4b51d3e04ca34fc0e30b9e08246554651825e11ac34f86509d87187c246855f0bf13b0610f8223179118c625a863101a13afe01783809d7b02240bf80249d77024c7534eb98136123c7494eb78a96132c2644eb586420d8c19b4eb39d5e1052322c6c50d561912758c54b09913abe1b180269c130c84048854f1c1118b631686508cef19dc2a04ead85420642755c32106c60ce2320c363004518960a381170c82189431a80d49d2300c4748463982f218e432ac6b30ca93a4e0a48e929d53023c753c02d00153a9618780d30cea18de35b86369d4702fc0054ea18cea0c3a1a8c351061d18be0a480d5010a18dc35b862e8cd318b433446658d96199231dc6ab0c753a7e32386a08c6318dc35b86a48c5318a4318469f8c5a1a7a323c6cb0c8d3a4e06a8e9302353a7614f820e9d3710741f04e99808a002a0b0c14d02c13a5e1b383369ca3051c7284e9586ce106a749c6410d7e18d2358c6290d6119fe359867e8cb318b432c4e91811e002a747c03500150126024800a8d7b1afc35e463d8c5a18f2746c15b03153a2e018810e9d130aac08749b1853a26c2743c24b02d93a160498e838062002a740c195031d39fe18785b306a3189c33a40f986420d4207ac0f901ea002a73ec2d102411a3e25a868f081d39ee30e84850ba239e625a86111cb61a8273bc2d101ee048273ac2f903b707d40ed46c98d921b2c35d4e73859639c6178831c9cdf0c6c18981d29cdb018c03088a2821715342644109821600040844e6b849e094c54d4e699152017c45f46738ce60c3a733c53b0a69399605688c69cc70c7c19c45a18642002a256c269095916762ce84b90b4139861258bc29cbf15442cc4e5d853a083a35ac62d0d59189e31386b4844b0b7411246a980a2048a347c6a30d131afc347462b8c561aa425a465b9a4e109469c41a78586124428481a70736196c35586889cb71b2c3644e599a76118c6984225856609a4104830f1cb2089232fc6bf0cbd396632f86bf0ce5395e27d85249cab13ec2914e5383f60b3c0ad81b6895b0af42564e51823608a432186618d6e1982727c551099112b610482dd095a0892726c4fb0991392e25b85e89c930edc1a14e4785e20aa2722c2f50285390e18f84c88cd71b2c3354e418d7e190233bc30f0d621acc33b4e3f8c3e188c28646918d961a4271ec1c9031d12b632f86610c4a189c3398643061e12b408d4e3b8392064a71cc3ad06e938de21c80ca9c6b0edc1ba4e3386a60d0a718c423068d38be20283e29c5b0c8c1cf833a9c57044c0744e29883a0f92713c42307c9389614d8e209c4707440b64e21849a083a70fc21f04193876110820c9c370e241b94e19876a0dd270bc38d06e5385614d820e9c2700ac04380789c230ed429a4e0f84a605aa706c4c30982382e015800a9c1310e41fa4e07876a0d1a702c1cb0325) (ReplayFast.packedGroup 6 0x3ee62668fcc9f230d0412181cb031e068c5478f91164200ac0ca8363010e015c1c483711f8e0eb469984cd06993e46711824d1a010d061a0819f031e3edc1c681cb0a790d06807819f031e3edc1c98389039e072c0e081911f720d04003809301223e447de83b51e013ef67de829b1aa140462aa8fcf1dc712842f443418af6067c0c781910522067c7db83891d2e13441a04e0d876a0dd422d85e59f9e107470343418aaa067c7db83930712073c0e581c1068214ec28685eb1c1a0ed41ba853108b61792706cb31153e384c70683ad1dc6179a1a0cd75154a3c341da8e0d06820cda7eccfd919253f466b983b51e0230cc0478fd0a01f067c0c78fb7071a072c1218d65033e063c0e781cb0322090c7dc900d85222cd46b983b51e020dd46aa8c3308b60a6c7458c909f73067c0c78fb91f6d402e60d900998f23f5c67e500788e23f3a802c47108623f3a801c2f903b140062f38fff893617827fec5e90bbe0b343044ffb85a618227fcc2810b853fde0488b7a9feb34447f9c015174d3fc61db8f2e9fdf005c7f6c01317b93d8e0098bf484cb10747b1426184ca0c4c1304f2f9e5e0d0a7f5cc071c4a305a7f3c09301223f9c6394fe9849e083a7f3cc1519ce3f5e1278e1486830d4c1a08375083a3f5a7f2c4111cc53f5e22d8fd69fc7094c1268af29fc3004c56e4fdf89ea13cc14585c29faf15541928fd69fbb004c5dd4fdb86c20cda7ecc29b1aad3f5e7e78fd5800e13227e9c41106753f46648829b1aa93f3e2aa83f49f9b0d941a64fcb86a60d327e4c1a3150d3eae108820a9e270ed41b84b238a7613822dac21d04190cd61278f9684a30d9c73142439f920cd412185b50b92072c7e38b231cf60dcc1b8818f0326116c0cc81a105223efc31185290b1609341288241054619ac7d58671002a277a591c427083a072c789837306e2064c22d8463075a0ee414880f9099a2c8a7e4c243066a16d47d3838d1402280c20e84230842343433f8d131f8b133479dc365069d16d67d28243866a17247e289fb13fa33a41c68fa1075e3cec1b98c1508ba109c1f083f9080a1a8c31586270d8a3f2429d85290b16161412185b49f93143c28581a10be93f1619a819f031e3edc1c6853d80262ed219ac3351f4a14f47e28fa71e27072c1b883b51f5a3c4a7e2c53d0396108c2138fc51e270dc41b981930772116c23182911e262c727e3c53b0a660dcc0c9850b0c16116c14885eb0bc53f162118a07140a108419383890cfe3a5c6904fc387ee3aaa29ec53d039639ec0c982911f4e0dc41b983ad0772116c7df853b0a52162c1298b231f8313341b0834c9f7f142c29985eb0bcb182c2f1c5e5097e178a591cc7f18423a2c5914fa78396063c2838fa30a6928262c185328a7b10740e5818f033206847bc84211f7e188c29d853d0a0e28247d383729f7f14cc2c1816c9f6b11e47454fa5833e1ad60e5818e86bb073c0c743358d6a0cd46758423076a3cbc7dd43358d6a3e9419e832706ba33c4266833486bb27f44fd853b0c1e3ed416f867f033206841b88373075e11741ae4fb58b52137422783e09f4b0cf44fe89fb064e10742108427182a3de4678867f1e753de62668fa48cff14ec16f860f0332068433f4f3b86e20dcc1d683b908b6118c58b8f3b18e519fe1c8867e8c1f0734307853285bf14ec0c8818f0a1a143c16f81c709220ae433fc38b06bb19ec35285ab0cfe0d7426e46b58d6a130c7bc8fb49d3f063c2118421084e073c5988c2f063e3a7a7dac19f031e07040e78fb51cf63edc1c483931c0e3ef65988c8d153e00c40438ee11e513ed62118eb89ef31ad425b8fb51ef13eee1da83408d6b1ad47bc433586c20d341d683349ef3067c0c78f791f6f0dc4296850e8d6b067c18f84230842109c7db84b9097a063c35a8fb9185e073c5988e9f9d223a7c6a84fb987123ad235ac19f0d693ede2118eb91f6b10747d9c363069d3e9e22e8fa702d93ec600a8b9c9f5f005c6b04fad84a605b27d5ca03140219c27d4c64f061d3e9e12882410cf53e961b0834e9ec33d847c34fa386da0f927d0c38d06e13e7e1488e8a866b0dc41c48f6f06693e7675c8cea9f37003c54f4f9988c6322a7cbc21f04153e560dc87b09f27097c13f80c49f2330ac14d8c089f1f0d4c7c6c3f71cc53e2e63b8f89802a2e127c3cf6f1cc51ad635a8f8588b60dca7c1cc7f1f03004c5c946b58322144414886b49eff118c7bec37307c63dee1c483f706753de61c48f6f06753dd60ca8f751eef05bc0af4f758712141c19b835309c13cce1c4833b066e0fdc1a98f329ee7169c2b24f71876e0dc27b7c3f707c13db623183729ecf0a947b34f6b875a0dc27b4c22104153d9e153831c9ecb0b640924f639cc63d861a983449ebf0fdc7aec2110aed3d6e211842718353d6667d8f57802a2e7a7aac40508122e827a9cd17080e2eb27a8cd0d002a2e8a62fc423084e317a7a7ce7b1e9b0dd420e83ad01f13d2e2318e3906993d260f28ea09e8f10241f04f45802a2ea27a1c02d063e002a7a0c31f02153cfe14d8f369e7b0b240de453f8a7e06642874e9f991a285c231829b06e60dd4075819307220bac74f4f3b9dd23a2c0e08f398522064a79bc20d032208440ca81629e6b00546b04f338b4e158428184dc9e630c840a68ea89e5f0dc4796c35307120cda795c14d0215)) (q (ReplayFast.packedGroup 6 0x118c65245078396063c2838a091f4d0e461c883b5202e118c73d837308420e345088a130cfe359a22ac4550b53072c768445587220ed422a819502be058c79f816f0422324c105820d0a76137c0c6857f0a650e467d08f9906e907760ee80e50672072c81443399a9e00545d941dd81ca090c19c901f0a0216a40b78391076a0ebc6ba8d61142a285c0ee84551646137c1c6850b0c1e06640d0835b0b56403c1b943919c620e422d4d0550486057c0b081950422063c0c8820b1f6e0a441c68b2f1f6a405219cc0e5067205bc8248321067a4154121839108aa06540d181630422082c106824f031a16a404790150d8b00545b745a981b605340058a07005a3f1c4e94455831e38fc7db838d06da28446b383e5084219fa1c8cfa106e228445098d670a762c8c26f84550cfd0ce61218339039640b40c78211032a057219cc32120aa0394121815f02c20654108818f04163edc1c68a07011e405216fc52f0b15039612180e505be40c40a68191031e072c7db838906760cdc1fb83611fa23a7c1f042df81ca4154121831f029a002c16f8339032a068c0af816f0722271c551802b16690e467bf89c714de00ac5814339829a0c7c00582df20aa06440c781cb1f6e0e2419b835306c2403474f8f7f1f76323216fd055005a00c416f81950346057c0b789c714650b7e0c781cb1f6e0e4c51940e584860b7c3628391032a06640d0815f02de274419c89f30a763dd426f8fc70c1e142c1b883730c4216ac2d4818d09120ebc33d8145028e03944fc49f382de362c4e3c1cb02d10ce618f8f7f138e0dc41b983b5075e1174652853b1646137c30783530c4216ac2d483390cf60fdc7c889f293a306540af816f0342066404789d11442372450f853b1eea137c307850b06e20dcc2d585a909120ebc33d49d1832a057c0b781a103320c7c4e8853b16463dd426f860f0a160d4c1b883730c4216ac2d4848906720ed41d783f70cf63e4450d49d1863e311c21383e107ee0ce41a98fbb06c636e21c8c6c505be090c0a785c90322063c0e581cd038e3edc1c48391066e0d4c4e889c71b9214ec5918f3309ba14342d582b90bea1b043298178938f0e2419b835306760fdc7bf83e107c60db44e38ca493a30e2419b835306760fdc1c88e3f011e27446e48a1f0a763ccc26e850d0b560ae482d49d187c20f8c213836d138e311a362c2df20aa090c18f814d00161b140d189d114f62c147bf8b4693a300b40188a348d8b090c0a6831f00160b7c0c78fb707261b144e88a7b805629c47bf8ab093a3063c7db9055168e0e2419b835306760fdc82a8f7f07c20f8c587836d138d1b160c781cb005a274216fc2430d8a0b7c0ca905902c60844106820b049a093c7ec814d063e002c0478c3485bf090c0a6831f0d8a002c2e48a7b011e0b7a53dc18f1f6e0e2419b835306760fdc1c881c70396064414b82931c7e3cfc53d8cd313f214ec79984dd0a1a16ac82dc5f518bf1af43394a7b87c20f8c1b689c71fb1279e21383e085bf063c7db838906760fdc0e58191064e3ad47e88e3f07c2108c210842718be279c16f49c78a7613742be85308d8b1b140c781cb138d1b1636282431e7e41540d1905913a728fc0188a7a938f1b141218f3f064e38fc0c78fb707120e4c19d83f713a229e453d89c707c2108c21082de93a3063c7db839320aa00c451946c584863cfc82a85c9005a00ac58689d113a62c3c29d90590322143c286829307120e441c58f33067617d41fb86c507c210843155059832a3dd40b18fc70422415e0c6820ca0ab0ee4829c1cf20a33fac0c7504f830a0d04810815ea09b0724813504b83460642824c24d02d5411e17a82a8a08b06540b1821107121424821c33b07ee159a81cc5552071410623f80931f9d40fe1298af29eef06547bb503d82ba40ee18c831b046540e6192814d09913aee1928eba9d0b0c947425037859e07cc18e503582da09346d65033802a2eea7fdcffb0bc140c60ca902f830a057a816c24d041540ae1268166a04f3bf481350299dfa090c813ce8102bd40962028bc0a0470e4c1c68a9ca04307fc2a2501f849a40660b5816f203140767098aa2a03706140b04f6188463d8280ccfab02c1405e6458015170d40566a7824f1859404e5979011802a2b72807c4890cf5402e0ca8190a01306540af500588c6385a7f3c42306893f36266836506823af42a240ff81fe002a7c8c37107c20eb47a7c41d069538462318f4e9c1b38346b04183830608ae11581609c1b00545db4a07829a0e4c1c68a9d1c162cba1a0c18506ca13d2121cf9104860d047e68e0d031e064c0cc81a1052238447e3837106e60ed41d7845b140a281c6868fbf0a523f9c2aa8fcf07e610741fb858b0b0a0cc416e826f08aa19f4341835e9c230e342838e111a193fae1b885070a693f9e049809120153f367c88243068238340c7819303460a447e6837106e60ed41dc845b163a2a2c6758fe7012602448048fea9fcf3ca426190109f9b141c29a83b519d605b41268cfc9c1b3e441218341039633ac7f38e0c9f7b0eb429780f9083a162a7c8cfbd04860d047c88fcd012602447d68fea9f9b40141214f9184860d047c84fbd84860d040e58f919fce4012121c34104863e4468f83b51f423cbc6884f918682090c67781cb0682090c7c88d11071a3e847e383ad1a66) (ReplayFast.packedGroup 6 0x44ce043849d00ed44c60fb831ca25f00545b6512d884a0d12895c0172255439e8738b1aa203440458d912b80262b82894c12100a5449e0ff820500ad449624b8386a2470d940134e77850e171a4d1c2c70461250673b8058920f0e9402c49058b4e1622473c905120e239c0708940920f038c4834905920a268c06f8938a2430b2c090511f849e082a88ec29b1c3d446e1c68f12a233127c1c3511796160ed45844b4b88360fc20dad11715ce08745a541ad836a06b418e5117843e088c56f5115853608327ecc21d1fb143f60e58f2a9c1f0a847024b6782e6383a572cae521fa2d9a572c40515c9444e10f902ca223024456b510f868e3bee1d68efb070d443623d8fcf070d442e10f8fd8a213110c1a75107853a387a882c2390b45440e14f820c95cb102c5725101802e439a87fc1f903a543f6202840715cd3ea60a48fa8a1af114c86b4ea582923a9233bc14b0ced39fe0a48e7e924f051449350db84d6436a87dc02f2179417e159905ea1f3423c1c1509f84fa427a854c39d2151418613990608c8b0b0c32244f3899613ca850c495214142d627e90b4a137116484d4fbf81223efa855c02f215543de13f905ca0cb13fc83250f58346063a355c4950d551a9e17c86a6a16f0b5485b50f3851a171a878c28d01b143be22d90ed883a0fd2875c00b0046023c874c28901b1439e00a8adaa1cb0e7475a50e3862a0c6c12e50e183e6074a339c14904e619ca86fc1b302bd437618d8319045d436e176844d0156160c86cc16501a6095c3328632a1af026c06a840f0d1218d286ac4ed0a8d3a9622c82791d49434e2a88e4ca1a3134c2a3467783e20f6433b490781ba241a867c02f0709433628984c88b1718342c550cb89fa00bc1d08384a1930a740c8463f8d3218fa863c4890b9e11b2279c5b709e543162308372a1870ee41b84e7f84f2116473f50c18d4642fe349842a9f53029c1368fa9026542f61cf908f1f453eee2118f469eab398c1a98fba9ea73d547a94e83897a12ec74148eb828e052c0a28871003623aa85dc357068942e60e78534a16f014409250b5873a0e12859c2d703e606da858c55109f617a2857c4fb0a9a17ec2f346ad8646024c356847d215b12fc1fa50ab873e0e027fec4ff1ff93f3e24f8fcea153423c50b4e438996390a719ce33066d429e21383e4a14b10947a345118bda144208bc117025e191c31f50a385de04c2850c2c50be906fe0d98162837706ec18c81bea13f09ec0b0509d80be0bac099509b84f216c20d8c46507c506be0d881ab063906a60d481af06393b361698ecca13300cc1e08382a12f10941f04b4396860ee41dd8db4a12b156c62550938c0e15e25a1cb43076a2d12848c1f700e20232847c49907094236615808f1911422e24b80f8a11317b42b3508788c20f8a842c18102bd420e0c08160a103057c1678160a0ff0b1c0b1507d88c20dd283dc499093e0fd283cc47b1f9d19d633a8178a0ef0e9c2915075824a0422839c407173d41c616580fd024141be0fd82c9063941662679058a0db14841698604a0d707e42a35069896e419e1b1834f093e0d32832c47b07093c5601580871e2a0154831c2d502413fe62ca8ff8a0c3026422680d0a0bf0b7413486728c8b12540208509023219142fb505d8176036250bc39d142d416e16b851d0c0d416622180f8855f0e8c19b42ad853a0a845c44237855a0c441574235846e0c5c11a504f809e0092824c3ad070540d614e820ca06314ec7bbc4e11eee143a814c1a313a1409e1cf8e96a03b0f041c34e7988120f8a493c2ef1cf123a647780a7112d223e47480a9111d2496471892701c2249280ac08700450f9e1f38416a01f0a441074e2987123c521b7ce2906dd40361ba8e29875a38a407c4feb857219ea7ecc24b04153c5e0188f169fa30a7471d4fcd853a064a7dfc43907e93ef60e781929f6b00d423e83849f4f00bc0054fa3805e0e7c1c14f9988460f822c4c24f0b113dd620b8e629e670e247894f2b82e605a2774ce9103b13a7e1ab83429cf71f3c29487c89c7f021c0294db98d7a1a8253dc46107c9288614e8e20943f0ed41a14a1b89f63caa50cc4fd005e0e841c14a1789fa0e0a504c2810b89281e0468201004d27e6019800a93e70b540de49d383f215124e8c53b0a1d19fe2aa847f01260fca307c3891d2d1616305853083430d4c27a419985f2059e13f825e81cb090c0b39055033203947d083b5034211560e590268343140459a8fcd1ae503960cc80e51aca072c81a41998486059c0cc838d1f4200541b983b508b606840c982911f7e14e41a08243204e2eda1a0c4cd068106860cc8fa1076a00540b381cb176e0eb47dc41998486039422a818f1fd60ed40cc90271ac1066622a818f1fd60eb40b380e5099a03e420e818f1fd60ebc0c98291034206647d1837308b611747df86230a52162c2c282dd04de0f84228867b1422093450c4455a0aa059c07282430382072c5978455075a0ed46b084cd1f7a03e420e8e7b19163ba480a445588aa38c46b044558a020e46266904e82cf03940b3905508aa0e347d083ad07223f1c283c01517e9115682a8de71aca2d4c0e58fc7031e0e241c981951e2a2af21c8c38d0382072c7db8b35034640720eec0151499059e072824303ba11541c881cb031e0654121815f02de059c28383731f8e))) (q (q (ReplayFast.packedGroup 6 0xe4679f8bb2870300541c0850107222ef21c0c0010a760e041d683c121722b721c0c34d01f20d4c20e8f7707020f924f0c015229902be2838331015e0fe41c689e1200a45fc20391fc93c300541fc80a5179e0e345de853b1f420eb47e58f7687f300545dc40af815e00545d29149071a47ec283436f9852023c64340af802a2e941c680af21862b6a057c507071a0dbc8fe845d07ba0fe400089df13c23e841d683af096a18f400880af238629222f7c54b0bdd2dee27885c48c5b18b436a469582d205b40b7824d02be065471e8afd011e2c4a1c0c45b07120e02331c4ff1c9d17be2db85768663115400a8b7b229200545bd8b9f0a0e470419e8331176211948c2829f0362440c74e8ef51dce174c1fc82690bde08a421686950cc50cc60048007000213fc264854d175a10141f0833107c5476e2db8598a38300542838b7b174a0e348e0836e96f700548f98b9e8a0f47bc5bd91db099a141a8edd1db002a2dec8f7924317ea472c0528bcea487476c5bd8ceea3b700545bd91db23462f3480c8ff6a3b700545bd9243229e3cfc8ed5243a3ee34025e7c18506ca2f3c8914ff7a37631f25e7d0f109ed2dee8f7801516f613345de8ff7179e40645d44b7b802a02448f7850116f60054049924524862e12922c501249a492c00a8391000e00247838b9f176249145ce524b802a47bc9258bcea49b005404891ef0a0249345bdd1bd07222dea926c01523de14049268b9f07222f3a926c0150a0249341c88ba5071a3dac7dc524d802a47bc925cba920322ef2924c29d1935491e1258f68a48b092c74e523f8b3248e625280f8a3df00548f7923908aa2eea91dc011154548e68f79237802a46f468091bb18fa48d467751ef802a48e491b8093248a02448f7923b1e7e2dc291dc4cf1e7e48ea91ec011149547be048800700123c1c91e853b23de48fc8e58b71245e2e0291fc53b23de024400380091e0e48f491f816f16460d4c1a683ad0a6218345e191f717a948fe0b08211220648ee5d9922b17a948e600a9239012248ec1c6923ea48b468c921cb89248340648e2523f86e20eb429d8f7706a610c41a5523d97ae2f1480c8b82a4772ddc5e59019177148e600a9237a37a2e740498b85173e48d614d8eeca46708b40b1501984964062918c5790ae60a1c2e251ff89fe47fa917c29f1c4148b6608824b1931489e2f59226a457072c7d65229849e3972783c4ff1e0d489e1088578a3df154c21b91eea44b34e40498c84a447004c63c522184423492752c6211d49474e8e98c24a43b0a6c702921ca43f005c8de521d8326073c58b4233858e08ca90dc011151d486614d8fbca42f00545df5215833e063a909c1951c51484618b80d8a41f278c187520d886e03e2905c43d078a03e2904c481219543ae8758024a40f12041c251ef869e47bc07c5205800247aa198c41d08b60d3c1c2835307120cc2901c011145d48061ed80e4a3ff11d48fa51fd87c210747b580f8a3f7118c1b751f9a3e62ee24fbc46d0d3627d44fb86a0a3ef0a6c70251f5877e0e1a8f9c24b1de147c62d384270b1147ae1e091eaa3df0d4c1d684dd0a6216943058598a3db093c2c551eba1160e1a8f4cd010122305a8f3c015232d479600a8c76a3c708141018024a3c3004c5b551df9886023c650514f81b6453a8eec2810b8d2dce0098b72a34b469404980911815476e5e6809116e147668ec80930122301a8eccc7d011e307a8ebcc7f012634ca8eacd110122306204fc09f01d1474e0478c82a3a330640478c76a39f30740478c7aa39b024c0478c54a3972dbc0488bba9fef3fdc5fa517fa2fe2dba8e4ccaf012230328e3c0db012947165dd8093170d470e0938f10a383118c8a451bf9726024c5fa51bd96da02445d351bb81262e9a5fbcbf701262e528dccd35012632028d1d1b9234602445b551b981b6024c8d151b7971e023c5bb51b5802e004454651b3802a004452351b1802a004452951af802e46028d6c015174946ae00881dca35300345ee51a7801a2e9a8cfc0cd233d4696622808f1945468e5bc808f1721468652a809114893b961d68ee4a33f0d4c013519d801a2f1a8cdc00f2333004c5265191801e46428cbd18b151146560098a56a32733ec0078aaea317003c8c551918026293a8c7c017225d374e1118dd2a31b005c543518b801a2e828c4c2010119461e8c38011001a2dca8c3ca65002a2912561cac3002200345f14ac39586005452f518588ca0a7c77c5183811a00828c0c011002a29228bfc08f170d45f631e86c6a2f729140478a46a2f3087452d51778d3211b28bac29d1c3945ce63b917180262e2a8b7c221222945b600b8d00a2d707247435169a2ae33ea8b3c0171ead459600b8fb0a2c7419464d5161802a2eb28afc015179945767f68d109fe7005c7f9515b89020e1a8acc01722ad3d8e0498f62a2af004c5e35049871241241a14585875a16128aac19f2295454e65c829b1b652e5e0b98b96a2a3021c010514f814a02528a6cb71011e2e228a5c29b032145265b6808f17092e5e125816a81672dfc0478b96815f02bc059826d01a945068a08c74a28f0adc35b514598fe023c6104b7d972a023c5be514396f6023c5c95141811e305a89fc21d041544f614f8e1ea277005c5ed5137810e44da89cc1b9225144de80a90e9a1d2009289ac0d90041) (ReplayFast.packedGroup 6 0x496e00b8cfca3f300548fc52598bf6148292bc3ad068d47e600b8f0524aa47e400b845524a906861a181a102d1495614d8e051739412682490309e0b00544c58f0524ad481e27f9206a2b713fc8ad4dd59b8a375450c8ab6a29b3cfc6754e4f9f5615e25f6c1cb02d2136429a45858996393a1bec37d229a2fb400a858497db0cb44c58bed229b0df44c5801524aa453492bc32d179149561be8017002a3c148a49253853a3cda782c015002e262c1968ba320322eda77ecf051dfa0582928cc79011e306a927c353225947ee27b8f7784061512773cb8d011e2dd21bec37d1dce00545eb4ee786fa005c00a8f7697db00545f6437d9dce0df28b0c4251de93b9e8b091fb1dce489c926c4070361489e79f8b9c9dcf434c232829f1dce489c5e14eb789fa3ada8b0c4651c5e005c79f9160a49700545e452278a96489c1f152458a9616dc2b9522787ee174e10692270ba50cb621283e1065a44b2921c18521bd49062128e06a43f0ed4718498b87b6262a8e3c017173d3ffe00b8cfe9fef00545ea4941a1960e840d98941037d26c62a585b71361262e059837d802a0df234acfff215d0df600b8695173d02ce00a80b2834305bc0d040b3802e02cc1be80a5238e3fda32ecfab037d0df6059921f131602ce00a80170cba02cc1be924124562eba920d149241738945d75177804e008c100818a95cb14e429a465d802a02cc00b8b9c8b5713ec08545858b0a2e0a2c5c1950a4502ce00a80b30cba1334572836b06fa4064052814f238e2ef42d58bc28167005432e8ae506fa45dc2c580af23f212e425b800107820e1c22d8f3f011e0d6c5be824d1cba082c71783e301662e6a8bbc37d22ee162e8fc8f3f06b62ff42c55177815e0df432e917723f212e425b8ae500020f041c3845b238e0d6c1268e5d041638bc1f18b830167084405983f7240b17ec2bc5177986e31b47128b7ca00b04a40e8892a97fb0934711465d97fa406400a900517f916ae213824f13ce47c47f4820b1cba16241ff82930b560f9411491770cb92ff600a920b17fa2b9479f824d015e2df427e92051c46162a5fec01515ca0df49058bfd09fa48141ad8ae9245b0a6c71d4bfd815e00545fe520b802a47e679f917e95cb0df457291f90972133480c801517862ef4213824f13ce47c4105858907ee08442d28577178147e68fc901915c947e600a900515c9448e1c78aa6a00b0df40578bc3177e401405c8bbca00b093c00491f11cba2f0450d8bc495cb00545724f3b991e023c6184bcf9932023c61d40b9979e3cec0c280b922452b961be8ae5200a0cbe2318f6d065e0f8a802c35b203e45fa572cf3f236d0df600a837d014a471c572837d002e3fde9208ff697ff00040d990df003a015a572d1fd099e0df400b800700122ffc264855123462b94802920b075a41f48fc520b9d3603e2572c4cf06fa001c0048bff0992152c2028ae522d62f028fec4cf077e3d3621e80f897ff0df400b84cf17fe41b480284fd23e63d345dc51a3899e482a7a6c4611e9940165d8901917892ffe0578bab20322efa52fc16f21bd26c6267923e86fb005c00a837d237a262e79f91a286fb0df400384cf001213242a8854b0022005c00a898b136247ec00384cf001213242a880af1762297c5ff81bf042244524d8c011002a001c267800906fa13242a8854b015e0c9c5be9005011e45ec20c8b9b23de120c4d85005815e2df4802917b23df286424c90ca931745fc5e0840503622f121bec015131647bc1be8015002e3ddc8fdc29f08ca005400b8011041e38bc1f1823b07fe03a435f820c9eef3cfc5d8437da3de00544c580db015e47ec82c83ad06fa3dda8fdc015238e262a8f7c017002a262c05784fb1e7e2eaa4c5c4cf015e2df483684fd236e262c04790591736470e1d6907c9317133c8bf80af16fa41b44c551c18d2210b2869c21d22053d367a68a7a9363023c5c780b308c2101411b89b0a0db002400390d2a00b401400a91b7016611847175005802a2e0a4c5c0150396064c14e8b8286fb0f0427e837d1b422ce411b81d70536073c232898a9f63118c6c44f77802a2f145dc846506e93d768368162815f005c0574f4f849e48b2728c24b049e3642516c2a10ba91b2e14f8fe88b172b5c0478ad88b0b023c5cd4507894a1662198c57305a608ba057c0150b162e7c2c58331015e133426784b9096e141c5d78001175214ec8028ba5173a38848168291053e08445d886cb07c6116c1c385850bd11b2e1fb8405175a15dc2bc85a50bd61374194850a8b1700542c5869588aa2eca2c5cf3f0663005405784cf097212dc283833122922e7c5ce8baf084e093c71082911ca2162c5d8435b9732023c5c043318a0e02bc26784cd097212dc19886950d960d6c9158bb286b702bc267835a8d9740645e1842713ce0fdc20286ca8d2b00048a6917f2286072c29d8e670d2a0eb484c83870712116c7bb83e506a63d3a198c507015e133c25c83db06620d6c21389e707ca0fdc20286cb179603942308bd68d97406412785891782082c1d7c5a51eb90d6e22a8bc28663141c05784cf099a45348bf91b72286072c7d086b5071a0dcc29d8fc703260eb41d7819508c214cc7bb816306a60d6c108834b205a107451686cb07c102be19880af1f610e06642808f184d02be2838331070202ba7e5c4ff070d)) (q (ReplayFast.packedGroup 6 0x19ac07680fb0d4e002c0e981a68d4f39bc257466b81160bec0a48143017e400c07d81a7254212be37e8309831a1c020d3c6ff031a1c0a07dc7090e16002a07bc0f505f605240a592a3004221a473a886b031a4a6443640f5829203ec0a2814b10ce03dc02588a1010e069c37c86f701ea4a9c45340f7828a052407d80f711420b5409240f7828a052407d86f90dee069c07b80f5114e19ac95540f7832a057c0a2814901f61be437b81a7061212bc450887d024a0b2c16c82d1114e22c4452818d114619ac44f81511416277c07b86df13fe283c11090af141919ae73a8e910d4d12be16a81b68613052c0a2814901f6219c0fe81f71142228c0c688a7034e05140a480fb0df21bdc07a415d85f244c207dc7531eca03ec3a981a702ba09fc0a280d9024a02dc18c82d5124600c4046430383fa06da0aec0fb003209fc0ca815d05a2057c117415d832a03ec00d80190ea63b1c13f81a7028a057418482cb060624ec49f8939031a24a4848893d06961d3a184c75302490c0e0ca815d10fa051416583030ee61dd4490894d01ee05444ef8a0b13fe088414e8a0d215e283a181c2cb032a05740a28303122e05444ef800d13910c0e1658311032a057443e80db095e0c24181818d0dbe17dc35d866b05461d5c0a889df1416283c11084fb141a097c2a685750b2617823abc1451232244c48e90910696246c3a7c33f139e067450246df832a05740a2829d0b9e27fc0a8874d0e9e03dc48f40fb8ea609fc0d3814b028a1d5c43d8125063203640a2814b05f21b7c36e8ee881ef03ec07b800a8eaf1d4c0a58145024a0b541658879031a21fa3a9c1a704fe052c0a2892d034e09fc4998753023a05140458e73063a0be44a4875f031a1d5a4a4c145005a09fc06c80b71d521d7443bc18d0ea91d4e0a287510ea621da499c1a704fe052c0a2804b125b1b7436f88779d5203620d3c877034e05240a58145023e021c433892d04fe24be05b80d8925b052c0a286dd0dbe002a3b4c7690ece002a43ec19f03462722360c6c10cc208a243bc1a70056047a0d3d2a510ee006c00c9063023e00dc021808b009a21f40d383110241248e3a8875300151d763ae875f0015069e13f8e7309660c340a2831d05b20b44491818d1296252448b894d034e24e2491c27f028a1d443a9800b016e097243ec877023e022c831814502420c44168887d03b2248a43ec121254a21dc00c811f009a022c01b801b09660c340a2831105b20764497892d122624a449981a782a20cac0d348778296051443b929710fd21de8318145029621e40c6887b1cea21dc09082d110fa057495852a58292052c0a28867254a0b540258122a54b052c0a2814910ce228494b88a7031a4a9445152b383ee0762958c15113de0a6c4ff52af85960aa2956c04b1da54a9e0a48145254e4aae0c688a2a553013409152a7829605140a48867254b07dc80152a1810e4a82951c02104fa4a52950c2fb1d46050a94fc46301cd4a760bf815ea5370b44117529585aa0c740fd929493e707ec4f9529981e24a5e1658e46a52b07f4010529385a20492948c2eb026139c613d8e708d2b17ec27d8694a51f1334264528d961a2d842338b68a5174a2c6efcddf08c611946f24ddf9bda119c6ef528b997232bc2308cac9cb339646438c7d08c231ea72cce5908ce11946954fb19f62364c64884671afd3ec67d8846508c2323a7d8cfb11935408628d9020a51340946b28d6b08122ed2812d289204a2eea944c40b080e363a03cc075094e01e2943c2b3250d19a633486d4a50f09c43385285840a0232941c54f07e54a0617c81f9063949fe2a69230a4fb0b5c302527b8a9e10441f85279a2320fd293bc2fb04bd49d62528386a4e708dc15582f5020d49c6163822ea4df125c88c526d892e0fca935c14d04693f7e25e8fdea4d3041424e810ca4cf0e7c19b52658f921e6428287cca4c713342678d409f530b9c7d451cd805e47d286bc48f21ad19de3118676924f18744934f0786463c1a05cc4cd017147268e691c8a21b13fc886518b8022462a854c4fd2151481e01a9206a2b700d48ad5109899e4422930c087004927e619189f89ddf0c8c0198eeea4bf0a14118523588ee0e1a90fc01517794536196832f229a48d41fc521d8642382a8a6d21f243a05348a6832106b63e9a90fc011243e47dc1978aa0a43f00448a6832106b648740a6800b006647dc90c8a32a43b005c8a68011243e0d6c90e832f24bb47dc676521d864200bc00584bd0986412490e521fa3ee2a128fcc01514953eae7d58162a29b005c91a914c8cc70c8c3314eb1829a3ac28f5c2c90551471e2fd85dea36f000c2644eef9dde412232ec24b0cb9042e27f810aa2f705347265143a3ee33aa88dc49f0b45412601991ea9e0b17b459c49e1a3ee2cfa4c5c3c101f10df60088a3086b700541be898b13c2471c78291b7243e0d6a1bec37d131627848e38f05002a46dc8a18b7d876a3a7a1bec009000e0df45be858483432b940d04b7d9e0a471c4f0898b06fa13ec00a91b722362df24c5d1c71e0a262c00a8ee69caf17ec72b49e1a0923c148e389e0a09300548e38f0522fe3c148e380172292262c773837d002245ec4a08b7d2092407c1ad504989fe002400380010b0a450c1ab9048a38f00548fc8bb308aa471a4a0c0011281471e00a91f9238d) (ReplayFast.packedGroup 6 0x31342638007093a04ec1fa8c1118d2118c14d80ea914b028404e86f2908f217c423855d0fc90cc6263814d046a0a141984793800e000c40580df0eb91e0e1b488a5074913563c8879309aa1e0a452c4c3097a0efc84591cc9147001c001813b020e01f4082847905e6228616682aa913734146a2822117552266409852f0f6d225e0038003029a225a448c14d1121225e72c88690219224e5d581a314912246076889088173d4c6888d3708162e9a448c14d1a160a6c6434055800605340dd82c900a9222e14d829d10ff004c5cd487d8446293243dc4670542202a02ac05503fa06e228cc14d059206da16bc2d7029a14640ff81b890f321e410e8dd290f32f4410f8bfa90db072c3cc4869800e000c939486582a21ad23bac1f303a91d7e0ce8aa68eaf001c00182c724e51d4e3a98ab905362a0a3a9c2a1053a29c23a7c14d25351cae0ce819f14f900ee01c803b0f411c96261814d0376147c0ff81b68e3f17241554715829a4372388cb7f1782092c5e9470b820e0b2c15545338a7614ca381d2571f451bfe16c81208df312641fa46f58a9e104436446df86420534817818501723a6436cc36500491b5e27f90488d9349b41f846b9858e0c72353c033224a0d2a341c39d06751a060ff85468a37057c0b083371cc6146c27a84f9099615bc14385c28b170eec0e790b9031e14e42c5466b806642a232cc2f900f5195e1b1843906960d3c25c84991f7d195621b90408b6723a4484459589fe41e423d8001070d12ce2aa83ec89633e3c1ef435f876a3bda186c39d09fa147a185c4fd0a490c262a8859e82b305cc0ac426387723c7a0ecc95f12ce019449041a78bf615d20bdc19d0321056e1b08e6282870a4410641358aa245ea091c1cf1dd50406019807c81ff0eec29b40f786760da207acb33076a2cc2077c15b0af103b6150829d18e902f61898311045d02de1348209044d01ce14280d880d7173430886c90be9019e1918e8e808b1a8434d846c8087011413f905d00ce010c0a3814b028a21c4044806b05f20752035c14700860514022814b10e20064470806701121ca4475872b096612c4186830b11ca01cc47890d100d615ec07680bd11da01b400580b704c103b6076835e80d705140a38043008a019c0a588710e521cac13f80ef11da01b403540ef8086051c0a288e5008a052c438801911c223ac25984b1061a0c2c07a86b90b6623cc07780ed8d06196407640ef86be03bc19f859511dd03d632a80ec81df02f41af84d309b6282447940bd84fe0cfc47780bd01b101ce0a3814500e62392076c1cb02f501ce29688ed0a56129447a4067808a010c259830d028e052c0a2806700e621c44758019250a238447884d901da23b4046909103fa239447180ef0ca61abc2a081cf0346270a077c30d061605ec0be81c9033a270a076c14b028a051c438852911ea0bf429692b311c9019e03384a7008a010c0a3814b028a21c447580190116238407684d309b2151c47840ed828e010c0a28045029621c400c808b11d6019c076900303962392076c147028a2384394872b04fe12cc258830d061605ec32b868106be0cf41e3802f00d724bc005406780ce051c0a28043008a43dc76388ee80cf107403580450086051c0a2807311d623b419f89db02960514076806680e743dc022406b808a09fc021834b01f20d4c26788eb05f602ec1314045808605240a3814b028a222443282fb00d6128c44b80450952050c24e84a71132225403980ef1116013c4498ebf06da27a407a8a2701f2133c13040f58292051c37984251d7628a2077c1490086051c0a2888900d60bec02281430952129c039802d0296219404580ef03b22232077c149028e1bcc0a288890dea063407f889081db072450a4073828e052444a889d02962194942852911350116021806b028e05240a288890de6052c43286f5017e002c039888b03fa011404640738292051c02186f30dea051444480bf00d6002c0a5886500e6023418c81f7111a063444881011c8d01ce0a381490296010c43286f30dea051444480bf001608e47548047005e224c24e84a7113222541b689f51c2a2872035c1470292010c379814b10ca051444486f500d63a8c0a381490086051444482fb04ba051c0a48043029621940a2888900de2234039888b031a224403586f30dea0c5c07f8e4680e7051c0a4814b008621940438073062e0c22039c1470292010c0a2888905f60972021c0f5008601cc076811e80e7010c07a82fb0df203bc0398123026a0972039c0ef0cd603dc07a814902960b2c0d386d90dae1a9c039800a834f19ac07b86df01e903be33580f7008605240a580ef06320b2c801808d0d4d03be07a86f90cd603dc02182fb02921bfc091831d01de03ec0d381f703ea008237cc66b01ee010c07a831b062e09f48c186f90dff03c409146f980421b7e037806b029212be07d81a7834e12bc00546a790d621a40c6886c8cd703dc02180f505f60b5494a83098636427c0db40f7a1ee03d2021c0f505f6010c13f80bb04b9010e07a82fb0086021c01084a71c2607d40ea404381ea0bec0a480f70096010c045804d253219ac18e811d05b2050c05f849d094e03ec75f86a725421bf480183088d4f052426087110e3e1bfc39287150a4a14241b68a2a8cd703d407b808b2532010c02582fb0292)))) (q (q (q (ReplayFast.packedGroup 6 0x99c18b831b0156113408d80d30c6a18dc35e8229092212543c2873b02ca04943dd80871cdd08a630f86a30bf214042a4822910420f34415422987920f4c41a4225829a1c1c3f687fb0fe61fbc0a484910792187c15f844d0d421af42fc85010a0614242a481b912f9045e26380070006130c18b83130932129c25285df070a0aac087812100e2089438387b50fda1cd43fd87f30fea1d6c24882c501320bac0548116844b001c001810f044a08a2038c0711cdd08a638087310f9a1f143e38755058a125404c80ab05ce045e06f8116844f238c75942258986131c2ef82250f2a1e3c3a6869f0f0108960b28fb110b21c7486d884a83cb009c25e82670fa21c143be87e503ca0da411287b3044e03e43ee84a521b61f9a113c7b3093e12843ec852f0fcd089618d831303a9079630f870502921f44003833306c610443eb89230922031c3ee80ab089a034c31b811b0d4605941e987b320d61f8208dcc2f1876108c61940b7851a0a2c01085b90b7a155c26382870502099c18b831b062615e447481e5067608940438e6f058202dc113811b0fa21ecc3be873302ca012c6a790570f35046e010811b0e0e08a43bf411b82360af404e8be1049a2f1a15ec6fb02ca1c0208dc14d19d22ed410e8d4e816f00dc2ab800700060534088848f00b206e42fd82ab05ca028415e811b0d6e190c38380fb0cc202da172c705228e1f4a113c0210aae089c3d9873300961e6c0c687d30556395c2ec85490fce14ac3f04227804212b43bf86fb0ef61cb40a48453013a0b9402580d50ef218d431d82bb03c2197c187822713c609344f244ad829a08a438386f30e02059402586fd02a22e742038cee845305340a48453013a035431a863b0cbe08a415d858d0c4a05945d98217173908a611481510b1a078c25686258f3a012c39a458d8f32012c39844ad82ca0b9490742c1806e00840a687f10fb61e2438b88230f8205240f1816505ca0b0439f804b0f4a054415d89fd0ce90b0615e80990926046c4f18e410ce508962de828d0516009c0108281050e16e40f2833b06d223a426385790aae130c0a684bd04ce0c5c18d8313011a06dc0929099078a163407c88a300de125c25082a90bd2089431282c10fb61e943c484ad107d189639787330e5a1d14256c151112d0b0624782c1095a1c14473845301361892256c2c1114a12b400886be895b123c37d87810e9a1e3c22980e30c49089619d892925161fd43d587df1052202c41f874503ce054402088a5095907960038027004223a42ab814d04ce0c5c18d81e5011a06dc0928225064e0d8c4948923018e1d1c41e87f10fb61e9438b873f015602640a88b6c8e8f001c063814d0e8e435c39a872f0e661d0c0a888a501562db23a3c14d0e0a1bf438d88a502a22ebc7ad8ba6844b130c25e836920920e9a0f2c4c70af2009c010855704ce0c5c1898037009e01340438e6f125a1e0c28b85fb055607943c486fb0efa1de439682bb0d6d079642086bf0e621cd439787330e8e1bcc39b81e502a2229411246bf891e0b0435b86be85830adc16082bd12ed21063e087f10fb61e9442087170e7e20140f2809902a208963118149044924b600388e9004e0c9c1b189291246031c49687c10fe21f6c38b883d0e7e059404c892e925b001c063892d0e621cd439987430de60594452892f81562dba496c48f21ae1afe38286fd114a054435f49298f121bec86b872c9247128c0618444923f0c5c48f828b05020a3418d83130b7e182430286130b4610f424f84a306d207541d1802100fa023248fc5690b7e1544302458d864203e4251858d236e01f22c6c5690b1a16fa14bc29705360a74316c12f0c5a184248dc62303de19c213ac55d04ea16c2477c14d045d229e00388a7094e127c477891b019623aa48dc8a709321294253849f11de246c0e584c7000e000c2618261018a066413f825f05e21edc08785e905360a74672491b800e247c626891381962426062816785e2059a477c8a7094e129424c81cb12363ce448f48a7898e001c25e88f3122603e448488ef093a04fc09d83f504c2229c12587ef0fea0ed466184631be9229e47988ef027e244c45348ef922623cc001807d033223bc489800311e601f40cc826100ee07dc484805d04961d6c10782e105360a74098864f0da618443fe830103a924264798003029a34240e581930522242403b800f010e2ada484c4c709861274254813b0bd22422489c8f30006125c25184a100ee01f40fb89131236246448fc4c7000e000c26185e9021e242248dc0a504c2131c00380030986092c3fa875b0ffa083c14885d101c617a40878ce49227000c47984a300fa01dc0fb84a1092e131c26189130bd2246617981d49227128c24b800700061c2c0878913121231c4672843505363804231880a8e17001c001823705e61c2a489c4a3092e001c001810f10f62424608829d086a202c2308cd891e7075c47949099bb621ec65448f3922623cc4848b5d169a10fc0e5891892130724484491991d6098448bc24b0f69244e47984bd01f22d740e481d712130ee43de48f383ae072c38ac3b50f7902f638a814d017a0752478c3a30675066600380c50332032a477c14d184e000c03b800f010e29aa475c14d184e004c5c048e9898e001c36448e3898e001c25e843111c31be407c48a7824e) (ReplayFast.packedGroup 6 0x151a136c09b04d9278e5d38bf9043e2f324efc1510815276e54a91791569273e18c86048b8316ec2e085698ad2144e26485130a852726143856d0461260e177861092fb08142a2497788ea0ea24b3c3b51e5d1e9693387a51c5925862a6920492bf126424e807c929b0744733494b8a9a13ec8e3494988224a0a49fc033221924f600089068d5b024c3569206927712e42bb4939899e3d32499c53b0a6124be23985be925b44b41a98f8d212d24a60a38145253d248e1db9052923f0eec733491d876e3b5c19d491583e606e450c81b691cf00cc80e48e1899e10dc47048bb893203e245ac2b30412417c33682a2861f079c15d830e84db09b405580d091670bcc837489f805e47fa44bc2c71ce11b062af8ec301421b02420cfc5093e3ee241fc361099a10dc1a7483586424a3a417c02f221920ae178816302c209f4837482986ce009a411c4cb23b520861998f148fef0e7c75a47ed887e1f961df834a8faf088481647a589fe0ccc23a83848f2b0e8c74b479186220c640e946ad88fa0e7c01a87910946129c3564791821e041c16581248f1f238c03344e38b4e138a3c4c27b04be0c44118478581b2009a3c1c369004d1e0618c831b04611df623d83f28ed3080c13e831c8e8f080c86a412186260c4406c81251d5204823a2c26b02ca095a318c149091e026c318473f85ca05f45b7472b843a088464147238a3e42cc291471d802633aa317d2231719115e166831c84e70f5c22b8273013218ba387c147092a36e435544ef840613bc2a346fb89d61712379c56b0b8d1b0e17081308d7f145c2a246b78afa1842357c56b0b851a8e3958a6d03463202228c26d01a509d622882748d3f0f748604675851a170a330c5830c21197e32f8661116a02b44594661814e02a44b0465f923a227c05589148c77188c7a445f98bf2348c0d18a8a8bf3067c0ce8ac48b7f154c21983f4857b10c40488e09093a0312145c1cf166908a616382f3063902de1298429016101c610f87dc80df01bc14080b7094a131c25e849f0b4616fc003849907ea0a3432184a704520a2c1438021004e0d9c03884eb057a16f63fe87b50a561fda15ec4c7097a168c0a6865f02ca0af43d987cf0f8a08942de417d849e398205bc63b02fa08a4037828b050e0a04146831b004216fc2a3831706360c4c05b81d5011a17e43ec87e10a5a1eca2fcc1d50bf219840b281cf165a087c59d4661898605343e483d30f7a14a40dc804f0f9e147c30986048bf305342fc8ce7162e08247de45f9898e001c00184c3029a05942fc87c90a521f3c30984a1093612a415583870f8e0fd40878e588c770a043f7817d06360c4c2dd8674816f0c6c18981d5098e000c25e80b700fa12a42d145bb8636151a0bec28b051a05f42c6c4eb004d05f6330828d050218ec2dd822900de0a2c1438fdf0c86134c133831706360c4c1b2814d03aa0af42fc869f02ca1f240f783cd0b1a05f432986af0a82140430481b924c916360b287b3029a0f4c0a881b9036e163450c808701320b945a1469f8fee14b43da466185160a04146831b062619843f7802709d619d63fb852d03aa1ed2330c5bb045201bc003828b05020a3418d8313004e0d9c1b286611246106c47446738f7a20d4295883a8cc3075433084c7000e19cc24d8b4b0cbd12be0038003095d19ce001807d098e001c261838707ea104c944882f0f821da403280f48cc3131c00384a3095212741fa81d50cbf104c944871710921f0486d883c8c87001c06184a3018d17e63f781650f790af615e8706816f000c18d8313016d117e0e587b484530a2c2fc87870cbe01bc2df828d0df60524143877d05021dfc003800309860534133802709d61e4431183cd0cc2031c3c68229089a16e406985830c6618dc3cb86470d46126c25483870f1e1d34321845f05ce04ba330c7910f0e128429487968bf30a1c145877d00de0a0414685f88cbf0a1c145877d051a01bc14085f9050e0a2c3be82810efe01bc0038003062e0c4c32f8613093612a430282ab0f1e1d343ca8781021e1a7a32fc28d0516009c3c385bb050e1df437d82810efe01bc26380030986053425e87970b4610f422084a3092e0da43a683870f1e029c321836d0f0a247c19987950bbe1e242e5809d1705190e6318c1d043e310a31dc28b051a008231ac24d0c4b31042118c448bf3131c25e84a522361bec3bf8007029a1294253849f0f2e030c112878d0b7b160c2dccc4d184e087c63745098942177a256c0dd18150f4e3bd81510f310b96125824d170108a63bf80ab0f19089611287f3014e1daa113c007018612f41a683370e0e1c3438787170e361c4c37b8329067e02b46284225815202ac3ad41e58e721d0c19f873c822f027404c873e816f128c0ea807c80df16e42de8557000e0a2c1438281051a099c18b831b0042009c05b856b03ca089c1b483270666104449180c7022e089411488530e461e54055844d0236034c0b286330f9a191c737806f00ba1dcc160c2e7026508a6010831706360afc16082290e1e1c4c24883c905ca0f4c2fc839b0d0e1b0a1e9c14d0a02140c2848549037222ea172c14d006e06dc09286fd00821bca160c14d062e0c6c418882709220f2416085f90d861a1c1cd8037036e04943d480410e850b060a683170636140428185090a9206e44c142298292)) (q (ReplayFast.packedGroup 6 0xbd444b85b312961264114855700f600a407790df0cbe0e9c19386b2805306dc0c583a306d200a203dc9610a9a17ec2b9828709f617841148747059e0c7417a82a70d52252c22d8897071201ec064894f01360dcc571487188ea219e309894a8d671acc433827721ad026e03d88e511121acc4338875013621c443948e580f616cc4728a1d222e044c51d8e191471239647288cf1cca22a2472ca15013626ca43ac6b310ce026c476887500be23f2439c8e500c221ca50ec6b30136219a438c6b310ce0194031809b10e12816223888083571d1c0d5854d0bf615cc4b082cf050e08ba488c7470d722584167854d0bf62872093c127083a089405687068e7b1d2c398852f0e79123624685f09103187c24689108e3f0a1c2a6831d112e0bdc44046b98d7215342fd89610ae61d1c27d871f050e253c18f8323074d263e1818024929f0b3c0d9822e92231a8435e85f08d7315342fd84fb20021d1c35c85fb12c20b3c2a6857309da0a1c0ff831d09d6002417b88971296125c507802684db111c13646b98a9a17ec3a3831f064613ec28f86b901de437c1d346b98bf613ec28f854d0ae60c7c191874712c20a1c488854d0bf615cc27d851f12c20a1c3a3894f110e00241678315036e013c01086b90c2e178444b8a0e929f1d1c2fd84fb0a3e15342b9800912c20a1c27881fb1ca6013c44380230d7228145074931860240da488c1ad074d223e178825c910f125c441c4a1129522062d185c48d73252c85786170d7121be21382530fe521ae5818b2d15e24534597486790ce21ac4a7805f131d21ae03080631261219e441888711011ace359886f10ce0194435488995f2386457b45b38b66223c05680ab111124365ba8e1916ed240648689110a5e240250ec573050e282a50dcd9111e637ea3a3c4fb0bf615343a39000942b026c3004a0fa1e2283624e80ca8e8f25842a685fb0ae60b1c143822f0a9a17ec2b984fb0a421d1c0af4a0b943608ba504c547062a0aa2502c4fb0bf615345028479093617841638e46940b0a1c4a589ff85fa27d6309825e93d307ac1ea854082470eec09149e5899e48324e7ca3103462c924a2c9db0442087c5244941893e0d3a3f5c39313a11f560e78fcc8a0f14ec285405b8aa60fd200ec2af074606fc0d990df003a39f402d43e79d2e0d9c817901b030a013c0398028809305343ea83e71c162bc43628c2d0a0e30c40248c2f0fd620561c48f708fd71f541f3814d0d8a30b40248c2f1c162bc42838c31076e38ca283c14d0faa0f9c7058af10d8a30b40248c2f005e42a41cf8c371d2e30d425fc1cf123d0f9e3d18049185e0f9c73183531c5a287c61843e787ee1fac61b8941186a30bc00083e7186220541cf9267186643e41a9853b096e12fc1f083e3083a046c22d84dd2156169428343e78fd630dc40a83e7186520560a68ebb1029250674b8367205e061482747eb855e0e8c5ff43e780020ed482a837120a22bc47bf83890382021c7708c0880931f541b18eb51d5641a41579267071230dc61880490fd630ec2678eb107ce3eca3f5c14d0fd6302475d8c3301ca431461e40499d6a0d8c0a6800b0092011c84280d90045205660487eb9e7e30aa3efc02f029a250400547d5863e1e8e3628c2c8f07459429ec53d19d101e6015808700f111de23b90aa8a3706141b3851a8ef317ec1d4472d84a6388a2c5c4fd073a162a393c5fb1cae1c7e340851e8dcf000437a46e19a6e088468045c196ea17045c046538d9e1a4c2164601815202ac4a245c188462de203fc9cf00fe0c8418f83690a8e081401245bb843a088c625444f801e291a03fc44f029a01fc2c8c2d3139115a628b83a4844f1f9c101c7d90a5e1eca0bcc3d302a21ec429787a280ff113c03f817900de001c25e85c50de612942c88593095203e42a180cb0a2e43c407b822680ff113c03f8179819a05e204cc09901361f6a03fc44f0ad2080c87990f1088201fa101c44f02f30534037814b0a8e0814010414b8406062a03fc4bd098e15a42d1857b00de15ac2dd80a504b6180410281f900fe1b9c3ee87db0fce1c143d9844721ee1d6484e852f0c961f64349849908560f743ef407f8c0207e4101820503be029416b8003029a01fc3d887970f9e1bc439382bb02a209c40a590f700ea1ddc175909d00be191c4ea867080ff18743008203040a077c11c82d700fe0f4c3cc877b0dca1c0415d8271029643dc3aa82ef1d42194c0b6817880ff1804102831903be029416b82ed0b8243dc021807f04e21b8438f82bb02a2279432981cb02f11c7e3a8909d0dc51b86138861d0c8e193c94386d3061e184438f879e80ff080c102831903be1de43c186e10e9a193402f862900fe00dc01c81250e5918062a4860106391e0e10282030dc242743a645c1800e12f406284a70a8e150c07c82030a2e0cec3c145bba1c6151a2b4c06f051a1bec2e042e585ca2dc2289c261103e20543ea87eb0e1a205c04e80ab0b062e02227c5130a8e16ec4e7844f051a15a24f2c61d05da3a822ddc44f0b761bea4e7c2030a8d0a3614685c4889f133c2a38543040a080c28b89e5139e15ac07b802487a3122c22786a50d0e0f42443c52f110d17062e0854693cb150c2a3831b0bf6171a2e0c2030ad3081401445138b82144c2a88547063215a486686088a271704289854b139e) (ReplayFast.packedGroup 6 0x10c943403f800e12f426385a31cbe01bc12e80c5014a01542ed857b000617240a3803f022a020c2bd85c905de260c06e86d31006193c29781330f6e01740eb41158b9215ec0528147000e031400184e901071d7417186110da218a43b28003003e006c3a686dd00ee0f3c0f681d70106018c3aa403f8af601542ed84bd098e168c72f806f04ba02942e48147000e000c088810501f221543bb883b007e111c424856b1d2a1bca01fc5db1026037417085c9056e12f426385a31cbe01bc12e80a5025e192433682a30c9a1ac43448e41022a20b4249803f0231045625e8e5f00de131c0a68115063a27240ef87e703b2155c411856b06d2212419380a1091e103a0ecc06f0b8e182426984eb0a02076442e41158bb6204c15b814d0bfe17f416989770fce00dc3958114828f051c42a8777102620ec40f82e101ba0cfc224812f085a1a4c3254147892a051c3ff84130ec112563b58809082703742744147800e000c22481470eba1d94171833f0ca618420a3c44909d2260c06e86cf10061a4c19f842c80ab12f472f806f098e168c2bd84c30b9217842ef82f104ba029402a849901f2104c24a854109ce051c40e88530ee620e4224833f0ca6260a273c7290e86079439c89830892194a24ac0fd255d051e25e8e5f0986131c2f085df0b460bc4003806f04ba031402a849901f2150424a82c5028e104c30e80a50af6172427384e905de260c36686d30d7a193c85085f70266155c2e380db055247ac18c805d0a0212f4801854524ca13d4297805f00321bb2273c76b0eca139c3b0454180de131c23c8475055247ac16385410b8e0da419985788a83130c2758521074a0ccc1284413897a130c26385df1cbe001c2d1806f0bc20bc412e80c500aa126407c80a50af621543bb88631076051430f8479055247ac18c82b1058e0b2c3d887e70e961254273881f003e11c43cb827102a2150436088490666104c41183688a831404282885d09d61522273c449067e0f2c114d1c10cf1015625e84c70b46397c03784c30bc20bc412e80a50bbe15ec2e4805509ce0c6415480db01fa150411484e90f621d2c32288628a831d8c41684e985de18b2273c4c3097a397c03784c70bc2177c2d182f100aa14940ea854509321232272c14d10f2226a246c673076739ec297852d10b909b60a689a284531d443b986450e5106b60a6879710921ec44ef87e680ab47ac16480fd0e4a06b402a41ab8f26038406e876c82930cc42bb41418006130c84783c680531d1c01481ff0a9a17ec2b9891109ca151a080c30105e6178204dc86b166900a62a685fb12c213ec2b9828700521ae411484c90a3e026c2f08747059e052449881010281026e2fd84fb0a3e15342b980290d7205244b082870e8e0b3c04d8101045213240a0c4e703560092080c1fd009e023418e8251074e050408042298bf615342b986b912c21d1c1678287097a282a0ecc3cd0a8106ae167828709d2282a0a4c49901a712944a540c985e2097a04dc2f3206d00a62fd89610a9a15cc14380290b8901ee1278e4e805325842a685fb0ae60a1c3a384fb0a3e06ac74682cf063a18542f082a70d52252c24c82f50452225c16d857b0a02155c2e484970052026c069814900f603242238901028e123c0ec826d12b626844e080650c460f34655426d8c3a184436786d30d26193c315842d07660f34099895683b3269c4dc89910c2219a43a2407b888e123435d8e5b0c8e1994348861103b201ec0a280ad0266220421687450766264a03dc61f11ea256403d895083b3187c4d4890b00f626ba0a4c2cf050e0c7416d855721e202940a4848d0d76396c3238611136e25544ce8065026505264cd89bf0a5e26d2069c2cf050e0c7416d80c901a609ac0a48611121e26644de89bb058a1d1433381470c75052636686cf0d7a199c3a288ff0d56265a069c9ad130e14bc4d240c9814a43c204dc09b0192184436686d30d7a193c246896d12c624840ec80ad058103264b7897312d225c447b84470c3e01ee1e6870e805325842a685fb0ae61d1c167828709f6147c0d5831d0c2a252c2f082a7092e3a34354849905ea08a444b82db0af614042ab85c9005201ec04d80d30c2225bc45c897312d225c422681490191034e36686cf0d7a18dc246896d120222dc1368962813725ac4ae852f12c901ee2bd85c900f609dc04d85b301a618cc72d8611128e436449a45b3889a114c4a9409b84ee026c2d989830d9e18dc069844d08a626ca2d9c277136e264c4d4844d21b1026e13b809b0b660194099864b0c6e199c0698745089a114c4d545b3920626844cc899f0c3e114c1e686308137260c29786cf0c6e034c2268453132901ee03d888d112a14bc44e407b8c0201ec460852f11ad01ee0a3848f00f616cc04d844711b614bc461460191a622fc29588d08b670f3446e852f1189026e440892711bd01ee43988ac805325842a685fb0ae61d1c167828709f6147c43881ab063a18544a585e1054e125c38f84cf04521aa424c82f5112e14042ab85c90b66051c014804f1ca60e9c32f832700f6026c359860110e722c445788a9079a2812359c8d9118614b44674601815a111c46388cd119603261e688808137232446a80ad115501ee13b90d70c02254c05389aa80531d1c4b082cf0a9a17ec2b98287063a13ec2f082a70d52))) (q (q (ReplayFast.packedGroup 6 0x42843a541fd829a16e41064167898e130c0a685e1102608240b387e683e3131c261814d0b92260c367862703fa30ec61384e903e208ec14b85e110124474637856b101e09c622585b083fb053405380ad04961c6c67b807302f21f720f8c9830da6193c173814d1876309c274813301b601740e480d102ba05e43d9415d85e61e4415440d1829a0b1c1548313045d014601f85c90ed61ddc0ae82610eb60ba433086cf0c6e014437b8225089a1142028c03f0eee057402880d10ed61724130875b05d2198436a85830c3a01cc3ac81f104c21d6c134814d13d630ec61382170cfa070c0cb81710eaa1d443a68289116507c63b582610eb6160c0a6824b19ee05e610e873e81a31dac130875b0b06001c62681791b7e109480380d082f3357425e80f9114e0efc6e240518ed617243bb803f02ba09843ad82e90cc21b542c180510ece187426380070006130c0a685e10eba05e411286f700e61d6415982690412288c6ae8d090cfa065c0b887510e9a0b5c00c876f03e21b720ecc4bd117505e600380030eba09843ad814d189a08243ac81678ae208d20aec0510ece1ddc3b5803f098e001c26185c9014a066406580c50eaa09fc17680c90bc217a4357845b0ee215f422586b70d9e015634983e3085501463bb876b007e131c00384c307ee0fc402a80510bd21db41ee80d112120982068c76b000e032c3ad85831b9e36441258c6880ab1ddc3b5803f098e001c26185e10ee6015403780c901961d6c2c180d10aae157c136875881a30fdc263814d01a249c42bc40558ee60fdc3b584c7000e15cc3b885590afa01540688167019503466ec8da304c231bc125875a80ab001c06286f704c208946374051800e131c1fb83f10ed6111c3bb803f000617242ed875d05c601443b8857d0d6e1b3c313863704ea1d6402a80c50dee0984112909b04f231a420480d080ab0fdc19840518eee001c00185db0eba1dac01f814d00de01542c180510eb501560a685910eb2001c00185db0eba131c1fb83f10ed600fc02a80cb0eb608246268dcf044a109437b8dbf025b3f141464055800e000c2ed875d029a01bc01f805184c2097c0cc80c506220c543aa86750bf606e4021c18d0ea100fe26384bd0af6168c72f806f00aa00fc021876b00a21d9c24c8447098e130c2e485e90eda0b3417882a9090a0f7412e80db08d6029485f869c80a300fc02a84bd1cbe001c2b5849900b6105a021c03f093215ec25e84c70b46397c0378055007e010c00382f904ba057409680a5098617242f4805b059a0aa406d84e900a1057617c825d014a131c26185c9093217a416682a902ba4a0406d84e910ba0f64378412d897a131c2d18e5f00de010c17c825d014a051402a857b0986172409685e9059a0aa494080db09d2215442c885d088e1214311869e825b126401f4043807e015426384c300860b340fe404380aa12f472f806f098e168c2bd800700061724021812d0bb60bc4154825d063a036c08380a503be13a43e7879705d61da4100812f10ba1bc4326805f07b218a404080371ec904b601f84c7098607f2021c4bd007e397c26184c70b4601bc02180a504ba0bc40fe4043897a397c02a803f029a164403784c70b4615ec00184c30b9205e4021805d00ea0764411807f025a07f624c85e883b300fc0018179097a397c02a804300ea01740a6859100de131c2d1857b0b9218241bb81d9025b051417882a9063a036c0fe84e9025a1f9c3e7885d0f62193c13882eb0c460c3a1bbc205063a0bc40ecc499216105e601f8055097a397c26385a30af6130c2e4833d11c612642f482f10552036c27488550f9e0bac097864b0d2610b42238051909215ac20b4043897a397c02a803f00860f1c0a08145007e053425e8e5f00aa164426385a30af6001c00184c30b920ddc2f482f10552036c08384e90fce1f3c42e827105d6188c097864f061e1ec428e80510375010e25e807f0b6e13ac304834f0a2e050201fc14d097a397c02a859100de131c2d1857b0006130c2e4803f0bd20b3417882a904ba036c052804300fa0764113814509d220ec3e782eb00ca04bc327840f0f2e09c424682d70f6205e44ea830e881f0bc43b4848c8087000c0ae807703ad00fe25e8e5f00aa131c2d1857b000617242ed803f05b60c5417c807d008607663bb87650a5e1d52021c06f029a010c0c584ed0919010e0a2814d0b22010c409883b0fce1e5c3e781e300ca076494386470d86036c06e86ff0e9507660a689d510ca275a021c1450c3a260c72d80430a5e020e3d9877b081e07bc0f387c905ae1e62021c8030fb21e1c3de81e3250d00fe02a85db029a12f472f859100de131c2d1857b0b920974052803f0086051404181d90c3a0bbc4c186d31cb6193c099805d03ae1cf411382d9063a077c207852f10064a1c3c3440f8f6e4a1c3bd41d990261f9c3a5879705c20acc16c827103b20b5c940814683b320ec0a2885d1236191c099805d00ca075c3e740838086015425e8e5f00de172404188130e960b6418e81fb03ea051e3d88115831a1f3a041c4bd098e168c037825d014a15ec27482ef1306036c369864f0266017473a86ff0e79010e0a684bd1cbe01542c8806f098e168c2bd8007000617243ae87770e521d6417182d90c220c7472d80430e9a07ec0fa88770ea1010e0ef861d05c6) (ReplayFast.packedGroup 6 0x174038c31d0f221f12028c007098e17741fa85d9052212f461d8c330b3e01bc028814d182a30e4136807080ab0a440a6824d182a015470f8c3880ab001c26385dd07ea30cc2ec829100a308341088f6f0af100fe26384c3029a00fc02a810100a2215406482610fe615fc428812d0fba16440a185e0825b09843f9824f029a045612681148193014442a803f098e001c2618270810b1f3c2be87ca8107204c2be880e80a3040402a8051007e131c003808304c20b0c13c80c9025a160c0a380850aae05e42ed85fb0ad60fd43fa87f1088e0f7424282db0d1a103404e90f10e0d0b6e2e4869908d211ac71280e51b1905e613082c304f204b42c18147010a155c03784c7098617242ef87fb01b241c409387070e6a42848be9060828f160c161827900de053493887d0825b0984161827900de131c00384c3029a1ff4126824f025a1f9c13685910ade177c1f881d9023504b60a6811582f23052064c055007e020c13082c304f2040426384c3029a17842c880c90ffa204c10487e68193015401f808304c20b0c13c84c3098e17a40ec814d0bc2164402880070b0602142b583f121e209843f887d1024e1c1c04e85c0810b01bc2e1408382020154028803f098e001c261814d014a066406580c504fe032412f85e105b60c4418a812d0bf606e408a828d028e02142c880830fa502160a3821101061edc29585451019020e30e84d3028a0a6c097864d0c8e18a435882e301061e6400f801909da1ee437287c913d207a41eb81a301090b8e0c6852b0a8a1eb20a3c1471025045617682e30afa045440942e3901e06343e5412d80aa00fc00380c50cea032c0a6878906ee09fc26184c7019217a40ec810108e204b4211827584ea087410f8bea84eb48845d1412d829a278c370814d043a278a080c055007e001c0a68101025a108c13a81990196031413f80c904be0c4418a82e3061e1e241988d011b9a2f3411183778fce15f43f14331800e00fc02a8101025a09d406580c504fe130c26380c908e217a2187c03f00aa040409682750332001c06280cb04fe032412f8311062a0b8c26184c70bd21784211814d0bf606e4176830f08e2372a187c14d033e11c468042ed8f6215f43d742e38986131c2f08423000e053433a86af0bf60fc46e581b91a0235540cf886c84eb10a40a68217982e004c5b8412d82020154028803f098e001c26184bd04ea098410b80f9058609e403781d90b8604b42ef83f50bf60efc0938c491886480462242c38afa16043fe427990c2160c3fc421784c2310410b81270ffa15f487887f884eb040402a803f098e001c261814d0332032c062827f0192097c2f085e906220c540ec8cfd04f21f3c2be87cb0cea17ec6dd81b9033e1e62080c055007e131c00384c3020209d40cc80cb018a1f1413f80c90bd2076413cc1cb1aa109d642a82610fe615fc10b885100de3f142e242179882094c6a8410180a2215402a803f098e001c2618101042e09c60cc80cb018a1f1413f80c90bc220240c687a905ae14ac427421790aa09843f9857f10a201bc2e1821310aa15fc428800720f20bbc30e84c70986029c622821707ee15ac2ef845b07bd085e615800720f231140a68c17028a20f401484531892067c3d48fe703760d4c93383471c7a30fc1e583ff1955059e81f8b2c820304040eb81668427036438d416782021f140b381fd83962cb20b3c05102021f1419e8065078e20c2080c347007e015442a8003075a01f403b84ab033207dc23882610fe615fc428806f0b8604040fe86fb02cd07f60fe80870751040626384c30bf604040ea41fd902e0cdc413832b187e353c4378dac82cf14a44274055807e01540a68d0900262f5202ac055201e00fc0038239019623ac0a6824b19ee004c39f40d1914e319202ac03f000e015402880d10472032c0b38809015a23aa0b3c20911d6029c056871b0fba43c419840d18416034401f8167029a34bc10e8bf082cf00fc0a688a702cd034626184c70bd2015401f8481029a034414d87e904c206640fe816799ee03f60098bc281a30534642800f002e2a047168cb680ab014426380070986172406880fd0bc2015406587fd0fe6260c36986d51cb6193c3f48297024e01cc3e882b305de18740a2829b2146017406c8267051239bc33e81c50105015626184c701fa17a422d85e107ee014401f80070b9209840528199018a09fc12f86af05b60c4418a805502ce07f614d81f183961eda0b3c14d19ee0a6c88e8da30bf6367c0dc819f0f3d0156274812f10aa2184325844b00a903f601f8007122603440288145007e172413087fd0fe6187417789830da61b5432780fd024e01cc3e881672146388c02e814d19ee32641098217054e19f40ef81c503a61ed20b3c0d1007e098402887f3024e01cc3e8814d23ee057667b821d178503f613087fd13061b4c32782ef187613a409980db00ba07240ae87b481a301440a2803f000e053411c82e7019607c442a80ad187608ec0b380fd01b609c43d881fd0b7203443f341fd829a309c0cf819713da17242ab81fd10c60b0c62f85f284e330ec001814d059247ac18a82f3036e1f3c0e48f0f15f907f60a68c27059a17ec1548c6d062a067c7ca40fd85222154608812f0c92192c35e862703fa155c07e856b04e2218207ec4c7098617242ef886301fa)) (q (ReplayFast.packedGroup 6 0x7f407981e30bf6105c04ec007018e12f4263859f0582027439087050e2e1c1c2ae81170e21027605587f90fa21fc42ae809d180102ae0a680ab18760b942dc80990e650b0600380c710a21fcc41e87dd0aba229438842bfa08e0aca15bc4a9007d0ad680a81248567131c261849d095217a2158c4a903f9045e45281170e2d0a8e26384bd095209e609b82718b320982137c03f094e0c5c18d803f0626131c261849d095217a4154813b03a609ae2a2848c84ab1f743e8805100e1090623a8386842725144ed887d150d07f618b8313098e130c2f085df02060aa2020c14d24bd00f60208712807700f401d87a081e7131c26180f301e217a20f2c1d70919078e0f1827910a1078e16188550afe1fca0bcc17910b6136440d417989ae136c40c4041829a1c6c38681790df900ee01e803b0e5d00f601e8039008100f636d803d0e750716449819d033e2962020c6eb007700ec02086e28373053439781e50bf1065e0a686ef0dc61bb43748179867e17e20b8c2dd1169052e6df84251b9d04b63da80ad0ea9049e24886230a0636e42fb406383962bc2030c0610eaa018c36e406180ca0184372411b80de0534276814a81931dfc056874c80e3046c0388d7b084a3642038c427085235ca028c24d04a6189201fc00700e2032c028803f0006130c25e80c924721294309849b0c2e49d4080807d025a1d6c3f787b500ca049c07a4147914e2d8a096c12d015a1d945a1824b049e39442128d7a825b046c31a88ea824f1294093412b98d2093462241278c2e117c080c00303aa075c0fb807681bf05348bb40c9800e401a05ec127044a1bda038c03f000e01c413f80c50c260982038c9ff007d014601f800700a2032c06282fd04fe27d202ac1cf03f901463b5803f098e12f406480550c2a09743f9859f01be032401f80550c2a09743f9876b00a22024170814d00e2305c61581cb0f8a07543ba81f503ee07e43d4878d0dde213c0cf819b04d605cc33b407180aa032401f861504ba1fcc02888090ed608243ee807101ba1d3c3a1407180a220240a684bd098e0154064803f0c2a09742cf87f304121f742c884c30bce01c40e580bd0f8901c622d8c0920820f9461940558192014440480070006053413087f300e22144080805504121f7414d812f2536041202ac05100e2214401f80550bae040440488530572187c0ec82610fe603243b582e1028a130c0a68c4d182e30ac62082410256036c06e8743028e04b4323867103be065c0b887a90f1a1aa416a81b9031613b428f414780ba07243e28301094a074c0fb883100c21bba096c2610fe60b043b5412b85c2172460582a3090219bc621864f1cda04aa080c2610259037e053810080ab09843f988090ed6001c001884b021e01540bc814680e309843f9805110121dac01f80070006037c03885d71096043c02a817981c63d3a038c5a504c21fcc40484c710a605e43ee85750412156c03841798ed609843f980a700e61c6a06fc0c900a220243b5803f000e000c0a385d702f2037c3a78105095a1d0a06fc8530b4a131c06f87dc82f309843f988090ed6001c00182090fba1d3c082874301ba04ba0a3c2610fe620243b580070006212c087805501c604be604824d182103263b5805110120b840a6831306360c5c037885101921c6c09787dd04f60a0c112878d028e3a9415b82b50e861ea40db804b0041051e0f181d50f8904be064871b00de2144310831b06261dac028880905c20acc097826104fa15ec3c681d50f8a078c73f84d309ae151c427412f8422032438d806f10a20144404803f098e12f43f982250b3e082402a85d710a6037e2ba9094819301bc4288051101200fc26384bd04fe0a143f9859f0fba082402a85d710a615d42ad8c4b00e3356c1298dd880ab20243b580070006212c08780e31952302c1298c8880a300fc2ec885300a201c406482250e36037c037828500a9037e028803f0bb2214c03880c9044a084a038c76b007e0bdc2ee884b01be176442984890b9204bc428806f04ba1fcc17381470fba0afc1348070828f0b1c4774143820e0aa2097c0510ed600fc17b85dd1096037c2ec88530912172409787f3044a0b9c137871b028601c415882bf11de1f72038c61f028a17d435d86c70c8e19f409881df00ba071403841438c3e051414282890fba1e3415f85f50d761b1c323867d0262078c0f3805d0f8a43843d4412f8bb2214c30f82f7028a0984871825d04fa15ec44b81d504ce09fc3c687dd0f8a1c6c15f82eb03c60d4484d412d844a0406878871a819309848718593112e0156428855b0fb901463b5803f05ee177442580df0bb2214c24485c900aa03243f9855705ce0144080865081bf036c06f82a905961d0a080c2e70912172409786490c961af434d86670bea17c4236830524020952064c03f0ed601543f98051029a032411a87dc8193053460b85bb16e101562ee884b0bb2214c24482f7028a131c2e4826121c609742c9889703aa099c42887dd0aea1f142ad82bf05d6040461c405185ce08e42ee884b0bb2214c2448007098e0fd417b8145029a172402a80510476032493587dd057e040410f855f07c2307a080c61f0bea1b1c0e5867d0f8a077c0ea40c990a61224148820d0aae214c30f8145098e084415f85750bea01bc35d86c70c8e19f409981df0386) (ReplayFast.packedGroup 6 0x7de275807e83e707cc0fb9128846348e42d1406b857201aa0fec3c7056504be0fe812e841300bc3d2420387821a9a0fec0a51e9d045e08b816283130fdc0c441eb81261e3a099c2ef026507a619187de83cf152c41141e18aaa1df20efc2e90cc1076e0048fd483a716dc2a5857305a617ba0dcc2830b3d031604780c4834f0abc1d181b321be06fc2778e55022f057c19d83371d9a13bc2934081899613cc2db91fa8083093c6b6403d8946168a01dc29b032500e601c81b90076395c04081db008201740d3811703c225f4030403b810200ec01c803d0006130c25e8497223212840e9894b0ad2150c098c25106ce15ac27b408183b6010402e81fc808300f424f81a7007a000c02084a1022e079403e804385e60402020c043007206e40d3803d0006053424b84a1022e01044a589d30a8a1e643aa807d0f7a1f3c18a81df040a0bbc15486e501b60f3c098864d0c52020401b817883c30bcc87f4179939e06740cf8a408087000c0e081db039e00ec01e84c3092e12840e98041223205e4246803d094200e424b894b0082000c2a28315224e049402141798072252c00181a7038201f4263814d074a05e4199848d0a8a150c18d84eb045e15da0bcc4bd1cc615ac27b854302f23c320edc49f007900ee01d8039007a127c24b84a112963ddc246403b83ea00ec0ea41ad8026479a0c4c189108e15643f1419b85e6076a0c4c55f108d050e3ce81510fa1010e0d3803d000e000c0a1404183a60b3408b403983a6010c18d831303aa00e413e8317007a12840208ff90372069c20e8003098612f430481890336148c2a384f706a6127c03e83831d2e3ee420d88e9035a0acc0a68203068a09d20cdc1d5034e00f40038003093e01f4046804d0287125c0a181168313010c01c827f04fa0082021c03d0072062418a804321c506260c48039063a0bc408b414b82961eca0c4c039007a0c4412e80438882097a020c03d098e130c0a6878104f61e2444b82310b2e0b4c2f04039807a127c0d38039020200ee1798116807306e40d38003029a01f401d80db03ce062402187990eaa1ef43da86e5028a0b9c1e781e9026219343238629010200e4398819b00821ecc15d82690ce227744ec821f13a9066e00380c3033a0ada021c1e70076069c0dc80430522000c03e82c10561010e001807d056208241518007020a07840a58041095e030c031819b014e010a020c2d1008106260c4811683c31e740c687e88313000c0d3807d0076079c06d800705220a940f5826700de09b40f0804101860adc0c482c18546066e001807d1c3e01520c4c003034e01f400380c3056e06e43cc87550f6a06243e587010c42066c7d442b7829a2c5c58c82b1122e2bba136c2910006069c03e81e704da0ac40c9426d83d601bc0f3803b0006069c03e81b904121e643aa87b503121f2c1e982bb0c420a247d487008413015410f82a283c3000c0d3807d03721ecc3ac87d10f361f8c158814505ce078431092910c8e066c33841eb83ce00ec06d8003034e01f40dc826d1ece080410281eb04120a8c158821f0fc214b43ec42b1829a0ac2104c7990eaa1ed43d9877b0f92051417382690576246c323813083d7053458c805507a61eca0f3c03b22b6000c0d3807d007a018415b81e700aa0acc3de84a103a6045c49c82cd0c1214040f58f67040a0eca0f5c003034e01f402a803d00c212843e787bd063601bc04687cb006e0ee42bf8dd483cf069c15b814d1f7a0824160418983721e640ef81e703d63d9c3bd87c90312151a01dc03b022d0b0e0e58b02858308d40324117807a131c26184971dc500ee16081a7037200f425081d3091a0b341548a09062600ec27585c30236110487880268077123407984c7097a166c890800300fa016494280610076045a160c03d0942074c24682cd0a2e1822032c7b30fb201943ac42bf85e6123215bc75b0fde01943da4273888203620dcc1b904e6021c01e82b7093e12840f242b785ae074a159cb4300aa1ef20bcc17909a90ac60e58b168547072c59d428f802e353a141c4a10b3509ce0e982d7007a127c0d3800300ee07f60eb848d094200f20dcc1b9029a06ec28e81d3807a131c26184970a1106e626384c303720b5c0ff8519200106e60a681bb007a130c391849f09421232030c061039e1ef20d3c4a30079045e5198a35049a290a04cc11701321cca0cbc2751b7a3b0467e414b8f3606343e940f38fde1ed429787fc818f092c0a540ab829a0eec1da81b5163d026608b80990e0902762bb809c807f046c013403d815600fc26380070006130c0a684bd094e127425482b301f20e1c1fa85df05ea0b3415480f1063a04ec09b81df04ba168c06381e30b8616442b585fb04aa43c40f286fb040a0b5c731851300a60e940dc8197007a00ec13940c783ca000c10282d700a6031c01d85170751031e55588f3159502ae01f84c7097a0c4c18d806f015609fc142859f034e410414184a7095204ec09b80f922b607f407981e303a623ac50d848d0a8a0b5c28b80c70006006c029803b158e2b548528a5c8507069c055828900de0c6c189803f097a13dc25384a90276074c137c5470919069e18b82bf007d02ae18b803f057e09bc01f80ab0bf60ac2055c14d046a02ac037803f05460a3a063c4c7034d02ae820826f00de00fc13e8283056e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496a293c8a71ab911ae27282e5007208dc2358c9d1b56200c43d848311c60ed46d4451980722242289c46108ce328a272c2e5007208dc003814d0a32116c241849711c649ec28982350a4e2e7c67e88911a0e003440187d3150e3be41db84e516320e8c78a4527802638645e4451f85ca00e411b814d18ea21ec67f451985ca00e411b814d0a261464009887b18e914661728039046e21ec5c44513829a3c9a281c01317110b9601c814d05ca342a27cd11900b513ce279829d0536338a279cdd70542329a277c35b015e02cc6e542a985522f62276c9d11e5a2c8a273c59923ba168a271c093215a3ed226ac4fd061a49f429144b3839e072c5994421894e01d2145c1cb051510060488e36843711bc1c2821b00020fd21fdc4cf0aa648fa1bfc3fb077e0dfa1fdc431096e0e921f7c47109650b4e25c82d30b8a0c5c143909285a712e449d82d30ae507be82d81ef0c0d0f561ea829b054237021eacc9f053a3312169c2d30c0d0b3e81d81bd859e06f2162c4110a9e0fb2119c3f507de153c20d411982c6421411940e1858a122407090c70c7e04620ffc1ff09f10dfe237837e879b07ec79e42498dce49ba11fc4fd006a0efc1c1421b892e127c1bf41ef85a6058a093c4ed09aa2a8c54d8aa90b4e272c27381ef07c23dcc2b08f99083a1084108821b153e05840b784e309be0d4c1ea834b024e3daa0f7c4ed09aa2a8c54d8aa90b4e27344e583f707f6100419d8e6307120d4c27184dd02de07bc0b0821106e2082c2b1820d079a08fc1248fea89cf2aa427684d515462a6c84384e707ee05bc731835309c513b654284e98026292a26acaa91536135455684e702de138c1a98e6307ee3dcc1108a4a89cf057c0ca90c889ab2aa454d84d514960584110816f1ee63e3c27144d9882200a226bc55508e210d41fa44d5955208445258f7307ee19fc537916f153512be7df8439097203e2256c3bb0685125629c8e54807b12a401e448f802e486a242c1a3229511b68a9846b85420a7464e4469a3522af222fc00d1545115e522800f16d9114e5ce800f149511465cc8015196d113649280dd130111265a081c91a9d10b621f80f882af055c106442b9ade11846b2441386ae3f9a207c01314a1103601a809322190ffe0cf8e3c87e30bcc22b43d7809e3b4a1bbc03100f90bd61918fa685db169c2c342eb8952126c08740b785ea02dc1758d1319d2132c68c8e2519f50bae25b8001217a0bb41bb836705d50bb605b8ba909962e749058b9e85d70bb417483eb07e20bac26580b707ae00347128a9687af0f5c73183f7096e0ffc1d6834708462eba1ffc001070e116c1f143f187ae0bb46758cf11cc60fdc2658f9919ed0ba61748ba287d70fac5cf43d785ea12dc1eb91e9173e33ec68184cb1a12339c3968b1907d20fae0068a8687d30f0c7d143d785ea0f5c6748cef096e00041f58e2d073e0fa41c243eb87ae0f7e1ec8b9c87af47dc05bc0b723ae0f5c2658093244a31cc066c5a918e902de17a82ed019a31e463f8c770996321463985a9016e4502066c2f5096e0bb40668d131a422ea48a284250e060dda066c08f05ea0bb426583df1a4e33dc68c8c271a12109412580cd01610f7e04782f505da0f7c67d8cfd182e339c05bc253016e03360b580cd02de20a21efc2ed07be16a467543df811e0bb47ad82f5096e16a46748b9d0e060f660068a8487af0bd425c84b7000e47648eb8d111c860f6491242f585da0d6c17a91d923ae132c91283d707b348ac67743d7812631e41ad91d90996489425b80011e020eb4237838685eb3d1426582f5079f00545d743cb86b6340217acf571c4a4592176c2ed05ea0f2c1e78d330126340c63f8e2519e10f3e1ec8091079e13f41eb80af1a0a308c8f98cf287af0f6404991d519f63f5c63b43cf899a001c1ec800907ad0f2e17a82ed24c60f2c1e783d99a2202cc68043cf8012001c1e783d789920fac7e243cf89fa0f3c68c80af1a8d0f3e27e8093086e26c41e780af19f631dc5d0916f1a2d0f3e5d591b91a0a45bc6a243cba4c60bd41768009000e344c6998d41015e154c69e84fd09910bd617688411a660bd49318d41086e0e961df80f885eb21041768d33012230840498c7f1a06001c17a8f070d96350a17ac841074a2ea2176c2f510822ea417683a5896e43ec1bbc00d15210bb617a884105da2ea4681914506ee109c7a38d3f000e0c148f68d4286ef0bd442092631a820c3e49c836312810bd6176835b1a2647442668ba119f60efc17a89391a310bd61ad84271e8e345c08591ed1a350bb61ad82f505da345c68984cd0216346c18783c106a32c6c198c2a11f790c3e1ad84cd0216346c07c841d1de90bb67e182f506b60bb468b8d13099a042c0d88d1a82170024003810a85db2104187884105d90c1627f8f4085eb0bd44208304861f06c46a143059752088468142f586b60bd467d916f17410bd64208d031082440c6a182ed89fe43ec175ca91001a2ea2174c00d15150b9e7b48ada85cb004c5eb42e380262eca170c01317710b760098bc085b7128c25380f885830b046e884671b850b0623184651b8d0aee0cf90c88573003c53942b7801a2a72159c01319d10aa60098d0c8547068c3f5428388c639e213ec01317c10106125804084f73d1c5d0426d87123db2134c01317c5099e0e781cb165d) (ReplayFast.packedGroup 6 0xc253810683b3098487885988283229c6e281cb122d03ee07d80e10267020c06c40fb81c2014400380030932129c08382cb056a127c2538499000601440038107097a008c013834f231201340a040d181a230ea070c051000e000c24c84a7021d029e447808380720c4c18b82aa80a300e4041889111160142041c039046e020c07080a701f6204c401852f032503ee01c80030952186c180807c814f020c05380e1098e000c25e80fb0b4612a430c810100f903ee07080ad027e03ea041c0a7098e12f40998083010b12942d14083807208dc09987e90106029c40480e1000e129440985830786129c1568085019603420a2ce05187504ce11c80a701c2131c00383c30df23bc404240a9800e3e4c1304083807208dc0538051014a020c12587e901f602a413f825d05f207c207dc261098e12f425482fb0b3201bc12e40ad800601f417c81008107029401c8237014e202407080ad000e130c77784c7000612f41e1838708de127424d808300e2040417c85a2815b00e411b80a71012038426380070006021437c83f5093a020c3ae8101015a0be43f440a7807208dc003800301f61edc24f84a30eba040418982f90fd204cc05280a701b21c22099c039046e125c40584c3000644640998085086a302461e8467186104ce01c82370942204c070805d000e000c251875d0266193c369864d0d16192c31386490d0a127c07d87b702020c544018529101a1514280854709a60be43f4861d06220bbc0a2849710160144126823b0c22172c40886050d7e155c40085af07920db4243880f077a0e5c65584eb06aa1ffa07dc1c101c2128c001849f00f902a60038003015203ea0d5c225017a1c6a054c80901521d72070c1d703b206ac140805100720b0c17281f9058200e4448836b0006130c24c838508d61f1c3cc905b0d521f34398800f01c10b9601c8237039e1eda161c1ab00a200e411b8b1516060a740f841d9835600e411b81d703b21edc16181d7007208dc0ec87b705020724156808485830a740e48b1483f3014401c92488357014414d8281007208dc00184c3093e126425382ad1012202c0d5873703f20e140eb87b705160f744028415073e047a0fcc039046e014414d82810932202c15684a5093e131c25e808503f221ec2328b6117fa388c8828dfa83f30a041568085000e000c01c823700a20a6c253875d0932202c24f81f9019608e47118b6508c64a32156c4c7000e41ea140c1d905010a8608d8ec506d20092140c039046e200c140800309860e1c0eb849b11310a060eb82a10072126c14042a1855a12840eb82a0855b075c01c8237000e131c1fa81f101090a8601c8281846e226440141f983f2118c5b4812918d507e65b2812918cd0766028803905360a7443f8890810b00e42418051046e3ec4405829b24910146028805500a2070416080838006257a028c2c1092e0b0424c8039046e014428988130582020c0ec82810006130c1c18803010a07e41b484eb0a5220320fcc14d073e0e740dd879f01ba3f2468240dd833e0674559408580a200e411b880310120b040ec82e50ffe0cfc76f8c9e81070b0424d8039046e014440482e5098e12f42cc80831dbe32a2028c2c105ca131c25e85130a32147c24e808500a216640cc826103c60a82028c0030502130c1c184bd01f20b9401c806f00a207e41d980dd00fe145c30186071d9e16dc188825f0559037625e80f9007208dc06e8538876713ac1b4839d0a91037601c83d501ba1734296885281bb215419f881e80a30b04001828109860e0c24e846f097a03e41728039098e05340eb810100ee0c4417c92a9122a168c156852109e601442e6885d0a0a1ec2028c0070196214c3fd87490ee601c402880dd19510ab603782c105ca001c0a685910d5e283c04c82ac810b00e428c84bd0a3e03e41ea851305ca1ef43e784e5010a17343e681f70765147e24c82c0810b14643e2851305ca131c25e8599010a0a861508ca88a33125c160451389360b02194c7bb0f820ca43dc44e58f7a1f1419f87b8858300e411b82c11016146414084c300060e14172846b0f56416c42b85cd24ea2162160c039046e0b9414084c300060e141c3814d09ca0b040e084a51026172c408905b0f3e3b7c63a819d033e005c5388ca707463272160c4e505020b041728039046e1edc289846503963552289c4e5007208dc3db81cb1911139614084c300060e1417285190ba2173c23592750072218c82d87b088d700e40ce819f0ea6432c27942c1898e001c00184c324f10a061728039046e131c003828109ca0b0424c846b0df2144c43d8c9e8a270f14250805503ae1f3c3e385d10f6d0b062728db511c60b02272c281098e001c2358ee50df111ae17282c10a2638e4140c03908d60a04241851e858300e4241823719421394160880a85030a04235851f802e147a272c2e505423282140c46b029a126c24e849711c623a47ff846b007208dc140854110110a06172846b09ca00e411b84c7029a12f4140859900de149c37983690a7215043ff833f24b514b601c82371022207419f83d48a4f079c2938039046e0b9429685388a83005c28c4539900620ec2e688388a4f00e4001860506220c640ea807d03f90a061728039046e149c2968803107617342c1857d10721fbc41b82810d5d14b6235814d076a)) (q (ReplayFast.packedGroup 6 0x5341588b1f0e2a2c7201ec051098e12f409b813d04ba00f203fc4611c31018e031807f0132038207bc039029a341c14e8d4a81c3098426384bd094612a42cc40998132018a03fc06300a204dc03f409d80722f046018a21180101fe031849d00fd017e3ee855b00bd01fe031809d00a2131c25e813d095206e4053807e813b018c01f84c7000e12f42ba84a9094606e41fa81e300fe105c04e40c3829a0b54025830280c7014401c84c7000e000c25e80e1020e043c385808305961d3c15582f705e2166c06180f1003e000c03e80f701e6073c03140e1892e126c070407f84c2001c0288003021e130c00f83870946078c0a380d080ab0144003800324d100fe02a803f0952126c03f4099826e014201fc10300a204dc098803f0206128c0f184bd098e166c4758131007e040c25181e3097a131c2cd80550132051e02884c7000e037c24e813b07ea05240a388a722d637120a4c01f097a03e401c80711aba369c14e8808828331846bd824b1b7d04c6081803f00a2131c25e84a304f1040e01c8003000e014402a8099020a0b643028ecf00fe00fc26384bd092e11cc2cc80e10152032c0f180730aee3d9406c8415055e006c0968e6f01e1026601c88a080ff014401c80070006041c08782d90555015601f807f013203ec02a406381ee059c127806281c3014426384bd018a166413080e081f70144003800309360bdc0874055862a0c4c1888051098e001c00184bd00aa0bc40878497018a09c202ac01f00a2131c0038003029a12f432181b901c2125c08783f1045e01f407880f700aa03cc39f824d049e305410e822681e7007c07940f78f9e1f2c2bf87b481e3037c00f814d01a2089c0a0815d1ab9038625e84c70372190c06f81ab03c6034204cc13d00a101fe028813d00720c443038315062600fc00f8051000e000c03f80d901c204140878125092e126c23980cb082a0be404c40e1862601fc06c80390622181c18a801f00a2001c00183f105e20bdc0658435092e1054083812501331e54137407f80720c4430284c7029100fe01f806f01ee17140a6859101e215ac07080390c0e01fc06f81f700a2001c00184bd06ca04c40c4802103e206dc18a81510206026407d41b780a200e4003800305560c740db810483e3014401c80070006127409e82ab063a04340dbc08b0249062600f801b025a062425481e4831304b403780510072001c00190f103120aac12f810f092e032a0c4c01f0312079207bc0f10ad6038401c8607007e01fc0fb806f003e24e42db80f706d214741d181b7003604b40eb8207063a186424641b7803e014401c80070006008409288a3011a0c54155926880ff01bc00f80510072001c001814d044a13c40c5893906d20c5407b83a305560494934403f8072038430380f10ad60534037801f00a2001c001803f036e16dc03f81f103160c540fa82ab21e204dc08781f9893612320f8c0df1cc6130c0a681f1074e263c29141f180de014400390f1026e1104012808b0196096c18e41b7807e03c42b584bd003e00e407086070a0205342c8806f00a20a340db802509ea081416b8517063a06240f89285024a228a0f8c0df097a007c1a6803724c2075c0fe8e63003e053411381f1039e1f3c3dc83290f761f041e987bd0c3a28041e483d083e3398c0a681f105620ca458d41f1843a0f4c0e58adc831301440038003031106de146806f003e014400380030032046c0c3812d063a075c246818985ee0baa0a8c4c3029a06dc83b40df803e014400184c3246900fe01c80e10c0e037c0928023007e040a096c01f00a2000c09d80768207130c026804b0a45037e078806f020616dc06f4103829a1644078856b0132001c25e801f069a00e4070860700de014400185c51146009c0118187011a0c7450c813d01f7041c22d849700a2031413081ab12190386028800700060382078c0510072001c001860501c30b641669268803f127c07080f10596007c0288007000604dc24c810681e3007c0288039000e04dc07080cb05e20aaa042c189010a1f6a05ec31506320aaa053c039058e0aaa042c189108e156c421405f8072376414e8e02803f007c05380e0803f127c26384bd010a03c402f80fb093e00e40018499094e0ab4070870b003e109c05e812d003601d4145401f81f6129424f80f103c601bc37d80e1094e00e424c870b003e017c2de80e1094e00e424c870b055a160c3e7885902ca01c461e8c33077e0f1423084b281e303840998150813b014401c84c7020603c43ab809c82a3127c25381ab11d5007e07d849f02a21dfc11284a503c623ac253801f035505462538150818f031c038415180be03ec24f84a502a223ac0f18583044a1e5a0a8c1ab003e032202fc49f00be129442a405f81f6127c01c84c7097a182c2d1849900be078c03786fb094e0384427870b0a561f1202fc0fb093e07c43c68499098e12f430585a30fe600e4001815103f20384253870b0ed6006c3e286ef00ea059402f8b3c82a3212c0288039000e000c0a6810d0eae21a43ee82c9059a1ea442981510b9635320f8c499098e03ec24f84bd0c16168c0f8822503c6007c0fc422580de2dea0fcc84b098e12f430585a30fe600e40fc88090ba2376c6d3824b18e107e626384bd0c16168c028803901e206ac3858c3b03961f120f8c051000e) (ReplayFast.packedGroup 6 0x2a604e806f199e3d8465d8f6f1d5501b60c28fb90dbe0d0436c806d2509022e001883480df323c6508b8f015233340379247181d01be650806f00c62e3c045823904b609647d581a90131022e663806f0122022c506805a815332840378063013a331c2a9808b24f610447e98091181e0fbc1258fab20b6393a037c063013a3284667808b198e323c12680a9181e3eac0378ccd0a9e10447e9807b07de416a054c0031942333c647824d198e0c940488b8f001a29dc70580a79c462c2a04ecb8f002a32b2045cc8f01163bc46474099801a29da045ccc7194209341258ccf0876303a044c41104a102162088eaa810722ec162406f9ed22e3a032c3c50699018e63d8013171d018600183231d6d017e02f8f471709017e4f889ef083e017c5c280151cf211742308a1f06b20cfc33c86a1001a3c4c72d86850736077c499405f970a3da463a4059800627e202bc1d1123d01561dc8fa080a3000c17a404d801a2e12021c26518ed00fe5c2800d14d900f67998fd2804715541d583a9082213fc93a8ffc803f29245268a4b2216296a00ccaa51542049c5554007a1d2008a001c051000e010c00f8003026e032a001c03d003212a490880028033006402184bd098e007c01e90f10b3e078c06c828501e1006601e80191cde036201cc24d04963192001c0510072001c00180fb09363a2200fc043007a131c25e804d03b2007c25e804d0032075c01e827f008603e401f8051098e001c001814d017612ac06f847303fa0154188831505e2096c1178105024a123411385470a8a1e5420a85790cea09d404280ab013a200c10e80f680ab007c00c804d03ae12f402180f9007a037c0fe8051017609fc01f84c7000e000c0a6825f0b320164082805700c61d3c2bc84e700aa052c030805e80c7015c0018007007a02ec0288059020a12f402184c7009a09fc12f8599003e00640eb80f9216e4ab419d82a10919015e01e80bb00a212f402184c7009a09fc12f8599003e00640eb84ab08e6105c2db80570d02123202bc03d00a2007c021804d017612ac23984150006001c02c81050032075c0318319024a022c02b833323c61232031c4bd0086131c026803d04fe097c2cc8051003e02ec2558473082e16dc00c81d704dd016625e8043098e013401e827f04be166400f801903ae014405d84ab08e6016444b8063082e16dc1374063897a010c263804d0b32007c00c81d701f200f406f81fd017600fc0a6857909ce015402f806500c309d40e784e480bf037c00f84bd009a00640eb804301f2017c04c4055803e006402681d709d61232026c03d04fe0144003800305fa097405d849b021e041c02c8e728087013400f8043007a128424b84a30072001c0288003021e1c2c08382cb00b2020c06c8125086a1054157826a809b006425e801f00860d3424b84a30072001c0288003021e1c2c06f804d00c2018c04c404d8032125c2518039000e0144001810f0e16007c26184a1020e016401f804c808700f424b84a30072001c0288003021e1c2c00f804300360182021c019007a015421f8497094600e400380510006043c38580df013210d40218083020e0b2c477803f098e018c20b84150aea0d9c1464063800e01442518003092e043c0418107059623bc00f84a100721c2c00c803f098e15e402fc1b5044d015601e800700a2128c00184970266043a021c00700a200f42518003092e043c04182728033007c0288039000e000c00c84a3092e0ddc385810e803300f400c801b0259006601e801f00a2001c0018043003204ec0878377093601540cc90f080ab007c26384bd015a168a00cc043007a014426384bd0032167c2cc827f05fa097424d8e8a8033007c028800300aa006409c807c8033015417c830100310156021803d00aa006413f9277015100660f1801880ab0144003800305d5006601f80511de6018c021803d003220240398851098e15d402f401980a23bcc021801f097a03e401e80070006053406f8055027604b406880c300e6043c00c84730192031c0a1865a80c7007c25e80f91072214c40e87fb10be0cfc2c08140807b0314021806f003e018c01e811b018a066c17b848c80df0314031803d003e046c0cd803905560b2c03784a9091901be00f8051000e000c0fc810680b300e405e403d807a009a021c01f00a204ec0218376807b018c062806f007e007c01080e10b8a171c49c8369007a016418a82f705e609ba02cc039098e000c15580a706320b2c1648579011a0ccc02c403d80c601bc07085c5007a031400f808900a10386062801f00a20d9c070813b01130ddc044891881c3018c27580df018a007c01c80e105560bdc15f40e1807e000c261831905960b240468521120d0316031806f00a2001c00180c5021e04ec254803d0b8a03cc01384eb01c103ce03180c500de001c0288003021e00f42e2813b027a0434278818700460c7408e808c81c3007c0f240c5893a000c0708063092e0144062806f04ba06ac0038105097a00fc263814d01be126c23985a30b860344079929b0af103ce02880c500c601bc12e84c7097a168c00f810101f2000c03e81fd035615bc12a814d022a03ca070c0510006001c082801f0622038403b80870249038624d81d701c10136956808d009a149413540e1862a007c031848d023616342a34099803e))) (q (q (ReplayFast.packedGroup 6 0x33ec1ad805083bf007c1f541db834638f20ecc3f70052102a0e2d1a7151d02de05b81da8387004454341c1946206ae0068ada831300348728ba903762eac0e285430a7625d20b8c02f09fe0f0c120401f89fe007c0d581c107d2062427f8e250646005c00981708383007c10481ab0382062600b80130311070627f8323002e004c5708bfd02e106e662c83ff15e906ae00f84ff21f645620b8c12517c1007e0d5800f02e206d4019801309fe295423d910d02ba007c8d04171802605c400790fd14ad05c600781b5035605c427f8323024a00cc0098a5d0372072c0e2818e8373285c1d68e30835706ac0078013145d06ae0d5800f03923cac8ca41b5802e46420d5c4ff064606ac092800f146a389452141ab835606d400784ff064604940dc85551d2e008c12841b9959e2ff455841b589fe0c8c0d5812502e2003c74b8367073a06d40dbcbfd07fe2b4a0dacab708463e1a0d5c01709fe0c8c0078aaf17fa0494560419b8aaa008e1ce847b03360004011419b88f6252483c818789423ff20b8c171113e061a0c4d0fd17bd061e0b881890dae005c4209067030d054e4e381531c79066627f847511cd06260b890fd031105e60bc86b4831313340079194830f099c795800f157d05c600b801302d213fc87d8bd882d3003c2074167873a3a5a0b2c4ff23e9057612482c482af003c5584151886241e20a6c43f0695052e1d18726828f005c8b840f388b63efa066c09d1f05031e04e80271f0243f402140c38122135a013c09d004e007463f80c318f231cc1da8bed143d030e63a84cf190a16a4639409d804e132c04e80430996027405dc1cb0d6a054c0b4409d98e60334642407f8026113a035c42514f5017e0ab8190804f01ac061809d0176007403f802701e6031c0a3805e8287421c1fb813d9c360cea063ccdf19c2118473c8b92804f007401380bb013a154407080c721fa154407080c71902072c35a90551f8e06543518e29160101fe061801d004e02ec04e854b01e604f403f90fd07b6007463c8e591c3101fe65e807f19c1017e63c805f190504f607080c721fa31e4640813383960ed482840c798fe3e9466e40c38266027401380c3018e3e040a585530876024409e40c798ea320c06385530285052e28181730295031e06391d8829705ac12591e08187030c05d801d007a18ba0a4cf850589030e05d80270292030c01380bb013a020c21b855301f21294273414998fa31d42a9806f0106301c64180c78496031a0a1c433027b16fc24d84e6813b04f405d8027003a02740a18147814e21fa0a1c13d003a009c05d809d07b639643078372813b1544070809d1902072c82883ad076a3f0463c414186ce3dd209ec0270176007409e809d9082004c04e8b8c827b31f441f809d18f104ce0618c7c826305cc0cf816902d6070c0ac81710321000e00183048243000c090412d80063a9a033c00300cd049e001921c824b000c2c2411d8006198a08dc00321d504560018e42820f000c705410580063932081c0031d7504060018e8481f7000c7a140f780063a42078c0031dfd037e0018ea881a3000c2d040c980063ca2005c0030015031600184c8813b072c04cc3b50341022600b9172804f009c035cc730087004c5c34027813a01ac013804301760074833808908c20262053d0c51ef6421a04cc099084612c41a240899ec23312013c0430176009c0448503049a05ac0b98b931ed2337a04cc0131719022605d8043004e02246698f1b1945022605d8043004e1bd404880c51e32329489f91be804f02241b38503049a05ac0b784f70cea009a044c0890192328a021c06b01760074643804320ce037c63c4043817631d412680d1000631f463a801d064e0c7c2a786e70822020c37a84c918f2476448e80431fa601ec58082c50932145489983a880d701ac0538098815b0fdc7b940a7803a02ec03580f1014e03cc7b080ac81e7419c05d40a7863e018c83380a681e301ac05d801d01e203dc07080f281ef155466b9113194503c600180f100d602ec18f801d01f603dc37384111fa6002c1c4809124fe18bc0628f710ef205ac0b68173038201e458740fb810603de87e8cd281e301ac04c80bb00d600740788841014d03ce1218013172903c618f80630f2a03c4889800f14fd03c63ca800f14e1029e1218cbf1c0e0ed40e58ef10b0614da035c0bb003a3214035831f00c6320c0538c74810710c404140e180060c7c72640bb817645ca06fc42314f503460638c828193093489f8b90818f3da45c240bd800602f2062c24d04a6302a061c013172102f65848e0b14e902ee00b8f88815b33048898c9e814f1f5c5c2409d990a02660098b9880df10e445d8fbe80d7090c6404063800616aa00ec01d138e323a00ec09d00c62e3c0b7816102be08440ca806f19a201ac66680ad003a332a037c09d00c605bc0b0821102be01bc05380ab19762e3c2e480bb199201ac66684091cf20f842b2844b09b6159c1a18489076227da035c09d014e018c0b7815f017633240ca81610422323c2bd855719420264665853b13a2082c0b282450a1a0834299849100d5026604e8063171e007600e809881773a5c1b384cb204213d2056c5110bda0e2482140ab899e0c3a054c4cf087a0d3a053c09d00de323c6678ca11ec232ec1b1824d015210741a583c5014d) (ReplayFast.packedGroup 6 0x7ca156c3bf095d066e1cf819a8557154c47042a188fa138a146c39d061509fe27d872684b3093c105821d178908be10e8bb48297119c516413188623de2073c38f1ed9028e05080bb014634040738b2122d6307c0e2801f01e248b406340e78176049c0e240a381763fd405d8d1f0176028c7f88b2081470c7c05080bb020e0712050c0bb003e028469580e7014634bc0988e25239d04c612680bb003e0a045d240a38176007c0508d2b014634741ad80ab1a1d028e050801f017634ac09880a323ee473a051c01f0176092c21280a3174904c605080e7803e02ec67f40a181ce02ec11780b304b202845d080ab175e037491591488143039c11780b304b202ec0a5828d1a32093414081310142118c58d827f0772253468a428d8176133c83681cb1a2a09e68288fc706da40320a5c00d01ce08bc12c84d30176007c13c824d0fae0374063808f050229848e980a102962bbc611828b87722532140c427014509e600680e7045e096405d801f1efa118c063808f01560e0454b824b06c644dc7118b2884b3039c11780b301762e9c688800d151e02ac75a8d390746090c69a422f817608bc12c827906b604c40f28d0c84f33dfc4b3925084b347cc07340a381460f82117c0bb174e005468889671a3d039e11780bb01ce45048f4835b01ba33ea073c0bb173e02ec11780e706b602940068cfb150e02ac1b18d09226e3eb40e88b18845f02ec073822f04b207948a0425981ce08bc1ad80bb084a33ec12c8f54845f02ec67e40e781763402050c35b017601741178c1914062804098846304f23464126827f1a2a0f8c1b9820b1c42100c1fe838b01420a64073427f817607641f142799c724162117c009000202ec00f80ab1d6a0d8c06e80c7070208bc3eb913723a60f141a58887075109d619080f684e7220c1a5414b89f6052a138c087226909be018822484db2f9c0598bdc82ab092c0aa426b8a6a0e240ca84948133132c04c406586ca0192132c31f01ed09766db812715610196266806484b73a6c7e2408186ce020212cc4251edd09566ee82071575092619e83bb03ae0f1c3df42458aa20412120c4fb15ca4962114c31f045d089618f800a840f00b406841f996ee2f945ed910b010a2fba0f2c3b51e3d078e0098ae283bf2bd470b8afa83732b9c8858ad6836f10dc2678fb281cf32ac07341ab8536017a0d0c84117cd06662318e348313004c89d417984da3a5a0b8c365099a3d2a0a3cbfd1bc504562678e1081c30eec0e881a081bb09b475a407f8aa2133c070404d852200fe2a686948047444c114401f803e05c4011401f809a008c417847b09fe433c1cf8091003e045400f803f009a008c4178015237a2b6c8b58b9e8047013400f802300fe24fa011c04d003e008c03fc0b70409008e03f804d0aaa11ec00f84ff07ea0fcc06e8023043503760fc8bfd1c4607dc125843b14c2004460c40b78aaa11ec27f800120ca0e1c0cd849f07d901fe00f83ea809b00fc00f804d09fe43ec7fa404d807e071400fc01f22b60f0c026401f809a00cc27f801f08f60f0c1c3401f809a007c01f84ff002e32bc00783e914f1013603f804d105e007c049802f20ca0e7c0a3407f807e007c026807f240e0e7c7f7407f89fe005c87d8cae809b00fc03f915b0902013405b800f147902de01f801700fe12048ad9207009a07240078abd073a4854566407f803e01fa026c0931f9d00fe191803f009a481c1cf80dd016e03dc0f18cfb23e6306205bc0dd007e0134903839f064602dc58d8cfb03923a1c06f8c18816f037405b817923e644ba0bcc0dd1ead045658d8cfb22d6306206ec03f009a481c1cf915b075a0c8c06e811501ee005c7848b72822b481c1cf915b075a482404480171e1206e206ec03f009a481c1cf915b064603741e080f703c636a48f98c5081bb00fc0269207073e482405b801704ce455c0b6824b037102de01f804d01130c8c06f404d807e13fc87d81df1f1600fc10481df011100fe0ef832301ba013401f9207036e0e7407b8115016e00348f9914900b1045654381cb031102de8f98a60807f03740ef803e809b03740ef84ff036e01345188a6d0392456c90383ad073a2a1c5498ed1152e154408a8e671521013606e81ab036e0134903839d02f203740e481891da2076c903839d006a13fc6a38551016d062687a8d04809b03740ef804c82f303740bc819905d105e606e81e522b605e41df8a8a82f306dc0f29207073a05e40eb80dd036e07241748841031107960db80dd03be2c0463c8a6d21ca076c64041b781ba0812098c35b23a1037619180dd006604c4112915b240e0e241ce81b701ee0eb427f800f03ca154408a9199040e067c78489d114cd081e5688b9714d1079678481e514d506de06e819902d104c6103801700ce023c0078aaf23e6299206ec24103be003c1129207036a0e7406e85c9036e004c12289c5138629040988a3e848b0ffc52c41b789fe0c8c09281b71ec2290a06eca3501ba38f2120c1df00fe089c0da81df00fe003c903839d0bf238f451c422f811e002a113c3bf22b508960ef807e840f077c00b82b883bf0f6c0ef4205a302465a05bc323001602dc02b81fd952600345d541f986fa2c6a0fbcd1900222a5a0efd1f703bd07c6267811c83cb108c88741e386460d6c08341df83be007c68084ff21f6)) (q (ReplayFast.packedGroup 6 0x7de06c82e082fb01440d6408b89fa022a0a9c207040903ce0798f5922b203ce0be80f302a607dc58b91f315de024403382ab1602389459441f785d608d40fb8091056907de0e8816d049a014415581f6846b09f419082c3012602440578c73182a33cc1648234858709f4145c01100a22a1213ecce903a209f4048828a84fb0aac5fe8d1882a705f4079815301260244161827d059602bc16391f32222434c57642c786422bc45818b39053e13f47f482c716790b2e5978af51fb22b82161c15301220b0a164c4fd058f133c2a980c485871e0c15ac1d105173a1c18a415382fa03cc0a9827d00ce01441728b03146606760ce8eac84fb004c5754153802e05f40288153036908d614f8fe904f908c610e8bb882fb03640be80d9031103ce07981ac840b46d455d800f1a1d03ce06c889f01e602ec0bed1ad1a1d03ce67680171ac503ae5a88017163d03660be80f3086e133c075855501b203e423883ef094a06b415a841b046215bc2b5882b0bc505f607980eb06d6195421b84cf0aaa3ecc15580f920da11c41f784a5056a106c118856b0bc6391c16582c9127903ce07980d902fa03ac0798657064e08145b88013046a0b1a102c0eb01e605f411a828b0026339c1028b1885172b7c5ea872d176505f607980d901d603cc0be865710820d8c11a82af0402004c5778c2118460a2c60a420196da02ec5b7417d81e605f406cc65706c6001c32b808d811a0c6c10080d91d5d05f607980eb02fa08d632b8555010a0d8c8348eb5055e001c21883d70696058c08c84a51ff505f607580f30cae09841b58555010a040c11a82db018e0b0c125824f02fa004c67b42c385ae0b6405d82c285b32b740098b1685af04a449b916b05ae004c1108cf485af2e7410f8bc081e703ac2aa82d905ae005456f8bd517660bd40798b7085eb1cb456f42d785b203ac2aa8b411b6211246a78fad05ad0b66075855505b206e40d682f5002a0044194901914950bd616c81b901d6155417a832981e6461a17ac2d9056e0104133816c856f0adc5da42d981d6040c17a8329002a0b6456e8ae91c4a2b6216cc01505b22f0c9168b9885b30b64187432985ea040c00a832915ba48ac574432982fa0ca2199d16b17850ca690c8e23170d0bd607581030aaa0bd416c8af518b60c3e5fe87a285eb029413081d704ce0b6c17a830e85b712a416d849d1c8a392a18ad18f062909f613e8017079d0c565b98c1884a736c464e8d4f04a64012187cb59160e389459742f580820afc7118c8a857f0104094892a836b33a40078a9c81d70f6c07584cf086e154c03781b7055603e404983ad036a0bd40dc8037057e2d6c77b8b06857f00540578adf057e2baa17ac0eb086e154c26780f9094a168c0db82ab075a06d411c809307b60bd418a830f1a9e11240b643159c4635ba187cef7239245ac64542f58aa6133c21b80f9075a0aac049806f002a004405782f517ae3bdc5c442f581260f6c15f8bc522d62e0a15fcef7148e2dac5c3865d17ed06d6049836b018e06d477b826984d2346a0dac017002a3bdc5d840eb81d606d432b82bf03723cc417a8b59168211b47108b2e85eb03ac15f81b5002a0bd456f8aeb14422ba215fc0eb0cae44040dac0eb036a195c82682be8617072414e8efc857f0bd415f8bb5001a2a7479883039e7e322a17ac01504263cc41c88b86836b03ac1b58657036a06b407880c7245a459c8b441ad835a46bc8c58a4e836b195c3c140eb81d606d45798aff15fa288457841b585ea06d407590130606040c1858b4d16822d3c582825308ce385c0b58a5f16910c2e181810304960c2c5ad8e9d160d0c2e00a8ad91d3a2baa181d019146a00445a041b9837228dc0068ae08373005490141b581d60dac0da808506060c2c08180c703722c645958b271e062b6a0dcc01303722b7a185c0850382004c0dc919a86072cf458b8b2d066a2cea0dac0eb21ce44ac075c0eb036a0c0c8268c2a860706d407583030092040c5fe8c7118220a7c71d430381d606d4181918685fb298c12cc00d16dd06d612c82fd036a0c2c3968dda8617040c3968ca9060b072476f41b58206357c0da8c8885fb096407582fd060702141b18eb5000e02341eb817f20790bf68d5919d155d0966075901904b10bde1eb8faa84b3096417ac3631d6a0e242188f6b0695096612c82ef9ade00545e24259a452085e6b680151785084e00891f881d703ac10b821304b230a45108c2684b3004c78e8b80842730540098b8300262e04009836b08ae040c063829f08ce1752075c0eb22d6054c102c72d1a1103ae0758ce701d6004c5eb836b01d6466c08180c7036b119c76c40eb81d61f5467c40eb836a004c0758259180903ae009800f06d603ac52e808510823aac1fb8a5b04263dcc52b41b5836a0814175cd1b002a2ec2102c36b01d608120dac01700262f8c1b581b501d7040c0638129053e119c075427d84fa3462173c00f15810b9614e8e0482631044041813105a50b662aa84711f7d0b5e61f80f381e63b6216ac4110106398c1a483ee808f0c841b18eb50c82002c0238a06859b05844f98162858f305c32b8cfa85870b9c59342c1843e3dca15fc6571a9d02e62c0856280db02e403642b99b461b2c6d2406d864201b40054231899e08c2088c11108990ad621b83fa85630e7426a41f38632) (ReplayFast.packedGroup 6 0x15469a401b81d201bc032832101ee036400e823301d2036400d80851e7e383c6e340859e7e354a00dc06f00ca02441558233003603a406c812702263c9c0f1824d010a388200dc06f00ca10e404882ab0035044e6c48d53053e04a410640e980de0194048813f01d2049c089801700221154543413f80de0194048832101ee049c08991b31e7e01bc0328091024e46bc089401b8a9e1be41a5813f057a100406b801b0cb2097a089c065012201bc32b8321055603dc119823b0226327211dc32100de019404882ab01d203dc32b8233047611b479f82439c4232da11dc06f00ca024415580e90466195c093836b018e11b40fb8e2105cd03a6032809100de049c07482ab046600445568aab0296040453741139b66052c6d840e980ca024403781270cae08cc0808d6f153a2ed42368c8b0226119c0744235802e004454242338186019210bd023224507de7128d1883d746c46d5406580de01941e289e483c72fc40068aca82cb2f2c00a8daa82a335ac7b48bb4825308c467640ad849e082c1d78588810b0a7c0f14065810a0194037408580de0404042812903ee02b40f581512456059460541eb9aba32246a9814b1abd02b6042812905aa07ac05d8217189a311c6258c170d6a06540b18211015a3aaa10bc129010a07ac037922b17aa003455b8363226d07ae16a855503ee01bc6ae8d571aa6356c2d3836320ce3aac75a84b707ee0e242b083c506e617ac1a5845b0a1106de1718ce6810b01bc08080848263092c72e4085810a072c2d491f300763042042c06f020204a40428c0918760a6c0db8c390a9e104406c8c31026230f423385d2836f0a6c70f8f3f182904c626c8c371e7e090a042c129010a04c464c8da3223a3cfc67b4131810a093c7eb820b192e08845c34129825204c461580bb08aa305a0a8cca91c1e376a098c131025248ac7fb8db082630ce4094c06f020204a40988c1123ee30ea098c5a90f4504a603781010261036609480d8826304c410b91f708a104c69158fd7202d04a625b806f08de239a07cc22b2269036603784311315020e1c78ed480df036403780f90872024409490790556020c0988b0f16262c545818b050c1a09341768b111c12116c0a2c29d0ba904c606c806f01f2024421c90790261020e036808281f301bc0a880f916062c148f98aec81f303e406c81f100de04c60988b2d1c1e2d3a098cf3f010503e607c806f02a22c1407c806f02a22c0c0978ef081f301bc07c8b4d165a3f8c77840f980de03e414f813115fa38845784131853e3fa48f98b3c81f301bc09889e080df03640fb806e819f004453740af80222a6a037c131015e033c0a284cf0aa601bc07c4145819e02bc09880d90106051409481b7209a32220dbc0d9025206dc5fe87d519c906de3ea8c9a828b05446088c1318162884604412988fa0ab2067c0af0262036c11b8129028a133c2a9806f019e30ac0b2ce0f189d033e267855300de10dc2bd81d707b60cf414d8165039205b44c48239047600542cf842f0d2e18f406790f1117905961988c3c828b04c490c816503923b7c90c8131028a04a406c809100a2004455c41658662357a0a2c131015e05146158305189d051614d830f028904a606d813104ce11b40c940f982a2304c3ea8c0a815f02bc2678437074a0362057c0af01f23fdc00a833281f335b48b58db0815f03640a88131010603e409480af002a00440b28bd103d229320b2c24f02ca07a47118a4a82cb2ff45df412981b204c40a880f90252004402881ea825304a40db813102a203e400880a504c2054411a8165093a08ca11ac05101b106de09880d9014a054425180f904c201440db801103d729bc8b58a70836f04a40088165846e1d4c735894282a307ac06c40f984ce029413081d7046e03e423684a9094626344c28583131104c606c847b02a200040b240f983ae099c2bd8253057e2ff464540d981b203e45a281b716ca0a7407c80d9168a04c45b184cf0aa601bc57c8eed166506de07c80d902622d8c5a28655003a47dc599413181f203645a2813115f22ccc0db8a2116c906de21c80f901b2410400e8e25166504c606c80f924562cca07cc0d901f2195c0988c43026203e432b80d9046a06dc63242358262020c07c865701b230c412682b51f5504c607c81b7010603640988dc52032361a098c72d01b2354c11a813101b2093c107829d03c504c606c80f9036e020c09882b9834e09f6550800d177108d607c80d9046a09f40558dc484fb020c11a901904f90ad60ca8e3c84fb03646a9808301b2361c79f8655003908d639680d901f20b5411a824f17723da46c2423581b2354a0fcc011159503e607c904d0105078e6fe8f6917e503e606c80f387f2358a041c0f303ee036404181e3163d020e07981f701f203cc06c8083036e34ba041c0d901f2020c5fe8cfe81f303cc07c81f788620d8c3f240f9810603cc06c8657064e0cf400981f91795020e04180f301f20dfc1cf83de81f3020c06c8cec810703cc04180f906fe0e7c8fe800f155503e604180f301b206dc6c3408381e607dc0f5843106fe0e241cf839d040e03e4420857b010608d46ab8a9b1ab206944e84235846a30f4604913d187103e61bf843101f212e42378fbe81f3024407c837901a1020e041841105a508d62bd83350572325a103c0b720f1)))) (q (q (q (ReplayFast.packedGroup 6 0x26c77840d986c601f675e913700f9035e0478047013b035c884808f06420362032c02706c60274032407d80620f1409d834b00fa125c0ea831105e641d206cc43f026e0d2c065849904be0bc4090810881470d8c04ec3371cc60fdc04e408d86c60234003409d87123e42032c02710820d8c011801b0642019419b80ab071202740898d8d014603dc5dd809b00360dcc1b88e5d1ed2116c1d68d9304e6363a051c01b0712028a04ec363066e0e2400d80f1226e028a032c01b1921009e03280f90642006c05980270016413404e812d006206e204ec06501f2009c01191b3209a006c0598127002a2b62013c02300ca46bc00d80b3064204b400b802680cb03e4032809d0642041409580d9158604c407b829d20fa388482683ad20b22d6206cc12b0642037c06c8131853a11847768131099e4032098ca2118b504ae00d8ded053a11a400d832101be3bb462a4105864206b406f8269053a017c0988c1881b3406462e409d80ca03e400d8321013a03640368de7020a37c426781351bde072c8288e87075a416462b4105849a2ff45aa80f718ae0a045ef40d981760c8468984cd1f720eb406c8551020a072c8288d1481b33f1420e84cd0036457405d83211a32480468a806304f6345a04ec06501f2027406c81450256133c0e58278828b0c8409584cf026a072c7438c5904ea41345ab412b8642413480c901f16b203dc62d40d980360c842d48deb099e04d46f4905516a6406413a8c54813b02ec00d8321014204b4544809d099e154406282a309f6345204ec0bb1a320c845fe8b1b245603dc60c406581f2008c00d8caf00ca11b465c8eed181a03641214065813a031c658832100ca133c09a8cb303961ad415190551f8e06545398e29160d019600d8caf196e48046598cb7049a3884148803f00c903e607c812b00220c8400d80b3025a47e2095c023202d0276036809c81f3008c0958bb5028a03e46b3806d0565051600d8d65085635bc14e801b210e0fdc944854b0ba503e62698c8b176a133c00d8d651422284c1908551028a031459784fb04ea35a42a18c2d0a76004c674900d08ba0a8c54e9137010e03e41a98d6b08324a240a88b2309ba40c470e8885047a091c2d6838b052607b433d40f9a26e021c1a98b2302de03e20a2c551018a415427d8d688257006c6b2802319160c846b6812b099a359c0a5814d085605146b7414d9ada48046b4802907ee279c61680f7165e099c1dc8e81048104fe1dc835d04d60dc2095cd6d003635940118c8b064204fc674806d1ace052c095842b214e30b406f82b682972ed46b5928901cd04fe5da821d027e40d46b7413f9ada006c6b28321025635ac94482c104b6359a095d20100c635a2094c407210d039e1108f7280cb32d47b48b8a8047008c032836301ce354c0558dc502522d140e58fad18860f140a6412981ce008c0948cff209a354a094c0e700463c92073d1f701cd04561708cec81cf008c0d580e680cb0194011816481d72e940068a8c81bb08845dc40658046006c19080eb01ba02cc79f806481bb03740118f3f1a1d03ae06e802301cf3cfc67640dd8176005c0118d6280cb081414d8e3b020e03aa011c06501ba008a032c01b00ca008c0558dcf0296374400d83631aaa072c7318337071221046e483731f8e381422d8dcb052242bc20b40659e7e0192051d0c316690196011884106c6006c032833701560e241b88ed5075a34ec6ff8d931c020d2c0b9824d2056107416f40659082006c0268cef00360a6c2da8bba809b028c05d8d328047008c0268065022a039c1ad812703b90456011801b022a019402680db025213bc02980111561014e0008087036606fc73e80528253006c0118065009a0cf4008825c822b0194011916680cb008c032801b1b5a01b46a7846301b6384435a83731c0a133c0ca838908da36c40af80e502fe36bc2a38e5480cb45a4011cf3f00ca0cbc03281711c22133c29e846300360cf41f1837506e6122c1d683c912520f9420e844706960d4c0948023022a3464710829f03b2346a094ca251a2637c400991130d1d045622380231a2a280c68c84b5164638840bb817505320a5433e4023888e004c0b98b9709c2188c011868e80cb3cfc03241139b1640a45514065809a006c03280b3024e006c247404d82260cbc089804d04c62d02089c04d003636b400d915e81d30034556404d9e7e0134197801b1fe5026e728812b1865013600d804d1bbe026c07440d9a386416204dc065022a3b645978b59245e2d6a037c3b920f9013604d80d900de01340b884630aa2133c1908e170226110c91c84e700c63b64592411388c6044c8a6826315dd026e06c801b0135036605d878280df006c7fa801700363fb2026c06f009a10fc7e2406f80de0cbc06c41139db22c62074ced91681036600d809b0176098c597406f803601bc69980a319dd01be00b80658036457202ac01b22d90136026801b00aa0194197916c80cb0154037914d08c6019471780bb184901be00b801b1a723f5c60f40558036026c05d805500cb118c06d801b00dd015600d8d64809b006c03280bb013602ec0268b1904c63402026c0bb01b23884026805481b32ca41318d3880ab01545fe8463229a077a04dcd1104c62c6a032c0db00360194231806f9db2026a032c01b19de005c6b240559642) (ReplayFast.packedGroup 6 0x7c7e68c288263306467d91f319d103c61da92411d3e3082062d241182d016e02d80311fe9016e01f836b027600c401f809d076a0dac19e805b078e075c3c181cb0f7e037c8d7405b9c0e107402d8782813b0ed467481cb1e3e31dc1b58347083a016c58d824901be06b202dcef304723bc201fc03f00b633fc92e80c680b700c4028809d038600c404e8051002201645369219146100fe01f801500ce2e9201fc03100ce343a005c033001500c601f803112ce33fa026c43b00b500fe4b3803119da04dc018803f19da013458f80c31fa234c2026c1cb020200ec00e403f807e33bc02691f3183d013601f80311a560ed4677831f009a037c0e2404d9a5603c4026860f06e100fe018831f007e0ed40989241026630547b08c2720fa30a47f884fb0aa22bbc09280c518420284741813a826300c409881451fe207041578353143d051618f80f702770794063413180620c7c0f280c701be03dc098892303f900fe0188ced007e04de8f98c1c807f00c46768137011e00fa09bd1f7003904d62658244826730540998c2282632c5c0998b2481e339641ba40e1873a13f42aa821a81031f5459040578bda1432018c031173a00c46738057010233e410483d881030a7472e820d043208544fe89fb032607340e38ea10cce0034542839f24ce3f4c1a98cef1fce44b412b40318062059c02b803101c203c481381cb02623b440068081175d04c65368e2501022a5a078d1f30062072c02b8035026a05b4098824d08ee127c25281e701e104d6006822916d904c601a91f304522982070cb9f001a409c5434031867a0dac018801f01c22ec4098801f063e3bc4006824b1532037c614412b873e3c52070c33d06d60b94018405780ae03846738cf5173a0c7c70e829d053633e463984ff0d5a04946778fbb19ed038602b812b003e04d41728bb123ee0884105800d0496093454c836f1a9a032426580e1165504d65d6800d204e2a52095c12b02ce3412095c01f1a16072c70790f518ea2a1c9338353095a041458c405780ae47bc1ef801f02430ac4089c5470d020c64302828c80af04ac19e836b0062015c5ce8cef19ea33cc6788e1d1e8e39e429d82910536109422d8c7301d630547458b1680af04ac19e836b0062007c09a81131762350c69d8d4923ee39e402b90a51c3a321c22d8b2b1f3e30a2089c01f053a47cc09080f9022638745d59185170904d60e58fcd1a9504ae19e836b006204ac27e839d1f6a04d45ce8cf522de31ca09ac4fd073a3ed400f82e5026347dc643412b867a0dac018831f02562e7467a8e1d053a0a6c67c86ad18e504ae00f82e51762350c6a491f7001a321c02b8a990126041c595412196da3874612411b812611f44a4411399de31f47078d3a8213493c9334105878611da07dc36701023dd207cc035045103c65d7800d204e2a5a075c3bb2171036600090a881af0e747e94031806233fa01fc03f04de2c7a01fc31f07763c2460e80df01d500c601f803081530d6c02c409d80a2465a01fc03f19fa3d6401a8229125a305a023c3890a2100fe67f804719ce340467e803f1632024c02c403f9a0600fc1dd8e9f19f501f619281070359011e67f80318062339a01fc3bb1a06074400f8d0b1dd634242a980571a0a13f41ce821a806331d400f8e0f1a15009e1b580268047006c011803f00aa370c6a9803123be0d6c6d580ab24563712018c03f00aa354c011801d0642002c0188b45039201f41b18047015637147d6809d188501f601f805500460074190812d03d5015601f802300aa01f405480d70146023c1b183370712006c86180d9168d035e00d80a3194502a605480a300a902a602a906706c60cdc1c4803f0046006c6518e8321862d1a03ec01b004600fc0328055108201f405580a31a0246946e48b671b9d01f600d803f00aa008c06380fb0146035a02ac06508aa00fc03e80a9007e015203ec03f004601f40634055803601546d64065807e006c03280a31aa9035e0ab8d0080cb00fc03280d701cf0d6c6a740d7807e008c1908d4f191204b405740a986b645a203ec321025a464c0088321025a4632032c03f0036355201fc0230642009c00e803f00ca0d8c19b80ab01ae02a4000808f023600e403e82f681af01941b18e630046009c1fb801b015635fc6c380a913ce3cea054c02700ca0c841b18023003a419c0968e83008e02740464065807e008c013801d0036019405480b3011e406462940a9804e008c00e8065064204b4005803101ae46c405440d7899e035c2d481f881af051c5a840a98046009c00e8321007e002c0188065067a09545a881db1bc22ff46f1813506163792032c023004e00741908065025a46c46b1409b8812039a032c01b0166358a01fc023004e006c01f83631082019404d8d2d01ae02a405091cf1a5e48a469840d786c6008c00e8321001600c458f81c90156011c6978fad013a307204dc0bb00cb009c676803f06c6008c013801d0136035c731808f00c9035e190812d001e004c529409b803635fa032c0a907ee361c4f38c30807f008c013801d003600fc68780b302a500fe0c48027804e028c013809b003602ac03280230642035c07b8cd917221f5c1268cd71cba083c66d829101ca00fc66a40d78046009c04d8363066e0e2406b801b21862c3204dc0270146009c00d80ab00ca)) (q (ReplayFast.packedGroup 6 0x2cc42aa8557047602fc27f90fb01c108ee0ef8b2f00362cc42aa8011146620bc05f423587ee00a49444233850a0a240b0414d84120532116c01319d908ae22a92168453003454f421b8aaa106c1f94217881a04dc6b2420781d22f12090c39d1d2e0482102c0bb0061080e05d81e683f72f3c137418b801a2eda0aecd7b185e01c4127858923e2279c10585a51ebe35e209cc45501763432081c4550176348207dc017003d030617e8b6f0026012460a402b8182053c011817f00561fdc44f815d165e1f546b74043a2aa010a060c1ed01820c7c06f8013177e45545c340c1829e07b407d80c11fc103ee10b80fb043601e2060c1ed018204e4081814f0356031a09cc02f073e41943ea81fc81833ae40608251204e0fdc09c90971b1a248c6bf41399fe230c2060c3bb039e14d4101853b040902fe0a38b32816b131425d82f905fe0c0488d80768057021c015832300b204e406f820700ea384c06080b5017e454480a81fb031613c4252859c83f70c640fd91288317062c18b91388273016410b809502720f0c7094139810e00ac0fa81d502720f0c03b421b83ea0754189818b04e107d618d81f504e1085e043802b020201e4103c1f303aa0c4489c4205986a3c246c54203986e3c246c641a5834a1faa0ffcaa51d3e2a720fec013178907e65198ec9167107de0a7801308a507b60a7878283d7005c0f3c4550061078e05d801e83bf02ec0eec455003d06168768f0a81df14ec28692130a1503167169267020a2082046c363018a1fb4046405383b206a49198174806706a494e81d4800f021c01581d9064a153c08081dd00a606140038fd3082207bc01980ef225107760e38270800f071c0438369000d076e0f7857883b3060411541d187520cea012c367030a40bc74b83d7004907361b08f7483930f0c23790aa838f0c940e341c385a2070a0e3c091020d0716049801c838700ac71f405380a6041a0e0c4fb207106f60b784ec822f0e7404e927d022d06be18e81af253905d618e81a92539057e28d8185205e406c1b38251059e06f42b781fe80e7061480d807302bd053605b86f501c31554070814c821b00d423e8175059e4a4c08c810c8373118473c41b5878224e2033c08f00cd06b61c790c482bf057c8408ecb0041064e1fb81b08313163c2f04187876e0dc41958e4882ff0144011417d8a76143426f85eb0b4a15d20bbc0df003905d60b18161059a0f340864173830a0d9c3c24171853a412a099c0c5026505b6193821682d308d40da4167849e0a020b2c16905d101961b5806480fb00d403e415d803613ba059c01b0165055e3fb802282270e741588fdb0225054e237815c82a3307c00d8c1a829b11ec0c382068243038406b812082970edc73690ef06e9051e70390ef1c3105162088e2c828709b41ad8bd8827f0e7c23e82a1093e42aa09ec42723d904ee1b58022826f0e7490341318756481a095c001217903c614d85b481db003c56440a1876a3b2204ec28d0d020c32040c4251df63c22019c22d0af1007e018801f00363d4400f801b0062020458e8cfd174600cc018801b013a028468e409d803613fc23d86ad02ba31e48b78d248103007c00d803119d633f408091f718f10136048804c803f02040118033003e02746738ce901660a2a04ec0330102008c062813300461fdc872801f19ce33cc542848518e502060188f510062020468e8033013a2c74050c1cf0062415409f8d22813b00c40408d1d1a3e33f4019809d1a4233ac0e580a104de00ec63c409d863e05e41b38c7901ee44dc1744081806200cc00f8cea80ab105c19d4033806200cc00d8cfd00aa31e400d914280ab00c401980550036051202ac033012600c400d826f1ea100ce02a80331a16339c0768e04806704ac01180f1006602740408351016605f2040d0e50fee04dc0988080826f2b6c5ce8a4903b62eaa098c465053e38ac1988a30813b03c40199219165500ce0958023018a0f0401980f1013a04c4674905903ed03c60958055190e2e1409b80f1160104de01180c523c904ae02a80311a5231e40958331163904ae63c8d1f174604ac9268d0c825731e468f84650256050c68e412b98f219ac09585f91d59027605980d080ab00c404e836b00aa2e8c6948d1f08c2421c1fb8407027a343204ec031026e0c8c04e8145026606b403380df0275051667e8d290faa2c7204ec32301b603dc02c809d018a04ee09880b322cd03161b180c520cd04de0118d1c826700d411487f70119031625b8202813b33f467591f324a101f6049847d09f1002e19280910015016e232829f0ba900c6018803f00b601f48b3809d23ee1e0a04ec0931f1101f601f805b012600c467d8c7723ee33a202dc031007e016c1e58cfa80b700fc02d835b00f9016e018805b1a22031468792411a22027460c40c5803e33a202dc03f0062016c06291670126005492a8b84818b0244098405b807e016c1ad923680fb00548de91f319dd016e0188d1b19f60a747028ce8807f031403e803f00b600c48808edb0bc9031603e8031026600548b380c5176104ce67d8d1b0faa2c6a062c29d018901f602d803100f903c60768fbc818b3ef456d4099864a03da02dc0311fea016c01881310266031492080f10d8a072c7688099184d04ce0988133182e109483983e082670cb460e86c50396) (ReplayFast.packedGroup 6 0x104400d80b7176e35440038228809f10441f786e7009e128c24f8f10816f20547e940b5882207840a280b68153044449288f901c623ea04bc37b02a5013e37a8411016e13640e840079fa60e2437a80910dce38b402780070a9e006c6178d7d07de107421980ad1af5001e00383ef093e128c7888f710475001e00d8bc51ee2004c05f800719f1021e14d817a810b077c6a84079976e1c746bb80151ac23dfc646831f176e003454f80df00920f9c0b38d751af641547be8f37017e116c14880ef00f217ac0fa81d50c2a178a03dc09304de01c67f880be806701c404b80331af201ec01140339ab600cc0d3808480670c7c6ce80331b1e05046cb8f3f125a14ec64b8c3901ee01be07580be806701bc0a68967006501ee0378bc1041201ea03bd055017d01be6d2806f017e021c6c7809700ee007400d8d7902020d7c64b408780de02fc6d28087003a02a46b5835b035a41f455483b5024e35e2054c087003a029c6d24087810e01bc05f80b5187202a40da892d1af102d65e0806f017e369405480671ab6325c14e8465036238ac1fb8e2d1551021e6d28da3010e019c6ad805b192d02a60548d6a810f368c6d28c392452356a037c06f1b1e021c00e8077012d021e00d8d79010e3fc46b54087802a2f02037cda500de021c6b5835b016a36741ae81a300a22aa205acedd09fa40bc94e85471eb9021e6d283db0282021c037c06f0039021e6cb81cf022e3674733835d0776021c3fb8d78812f2f0400a8d6a80f70034554407780f62aa409f8076810f2aa40d18d9c80ef01dc1cf8085955201ee0068bc080ef2f040068aa9029a3c546d28d5b00eb1f5405f407185ba33d2029c19f0ebd00761fc8d63177208b40298d7f003a0ae46c1405380e2014c08a407187f2358c03880051b0901c66c08bb91aa6088404d8e791ed210247a385650ace08346c3845b047210742d285eb0522173c6c485510bce12dc184405384fa03cc00281a71b0600740a0404f803a10444788d82800b09f41708ced009e35fc6a98023000a35c2027c01d1fa6360c1d1827c800b00144968f3f02ee30c2025c00501bd00de19880be803b045401b8d870aa6354c0198d890a022ee4025801d1b0a422470e83f7053e0714364401d8a0200cc6a980371b0e154c5dc804b1b121bd404991030039012e10882211b0a10440ed8fd2806f354c025803719d9012e0198d891aa608c481a40378066140401b8d850a9e104437a8fd3012207bc03d8c30806f006c6b880331b1200dc1fb80dd211100de2f68e6306760d4c1c48511032a058c10883450172082a019cbb9002633b401980bf020200da019cbb9002633b40198093006f021400e40338aaa006c6b88471030900860838005806e0c7c19280e1029e11540028181046642140ec90830042012c027841925120a1c3a08719104a1e2c422849308b2025c06a400581c211541928321064600cc03a844500e2001405f83c706420c8c0868832800b0c84019832501c2115403a8071088a014c00484c5000a1304191808706020bfc17980770932032c42640878226384a03ac15b00f2056c0438053000a02d2029c0e108aa0c9418f8053035205d40cd80750f22106494487c3100e06343d340cb8bd2043c7d8407581c206a40ba81c302c500ce0ad80770226056c03b80870012129c0198075019500ce01980e0833703840d4907f02e9056e0708455017e0c8419183c703ae04340e787be82270c8419183c7010e00142104077800a021c709807705fe07540f98f1703e904361dd83b91ae103860ef80e081eb00c467540cb893e032a03ac00505f20bec03a40e1863e1e0a06ac2771d2603541838638817f404c045c0e1166a02fc59f808b014e2cca05fc08b004602fc598831f01162ccc0708b3501ea49040f281f915e2037c58140bf9662028c0458b3301c22cd401483f701ea425c0cd8af08147022c08681b91662038459a80a31665022e809823d017e2cfc045810d02262ce42f680e1166a2b7420481cd166e14ec28390890a1a088c822801e8117056c59e80bf167e152c11e87f7011628cc5968171167108f60708b35017e2cfc598892d15e22b740338b03036200341fb8e2d1465056e0708b35047e08f41fb815b048908f611e80e1166a08fc1fb8243048b3d84598424386760e742bd80bf167e038459a8b2d05a60efc09e842d15e108fe0708b35017e2cfc0d889e71606019c578423d81c22cd405f8b3f0af6043411e8add166e3eec20485a7166215840898f04817f404c10480be83732b740708b35067a2ccc14181b9214a2c0c59f8af101ea08fa0cdc0e1166a066c0f28b028337038459a819b047f0c7c06f80e106e20e240fc809d9d2e09fc02a408b81c22cd40458683073a02741fb823f0bf62c0c0d88b3e84831fdc046423d967a038459a8add081221047cc8b30833741f459f410d821a007c0098ae6821b115459d403588fa00d404986f5216a04fc08640bf817e2b72070c03d167e0384596809316060a7c56e8015165e08ec70e800d1676051451940e1a0261bd459d8add007a2cfc8ba8b2c807b077c2aa803d00022b7411e847b20ca3f2c24f83ed0336038211ec1df04772ccc56e80e103be006c4b38b3081c3005459740bf801a28ca01ec1df2026077c05f8b3b00362cc4208803d03c22cca05fc1df0036))) (q (q (ReplayFast.packedGroup 6 0xd6c0118d60813f034c0474097811e010c125816b02de010c0138425011e092c1a2919f0161023e047802707b6077c04b4093808624b4013408f804e016c0ef808f1aa2007401383db008602940998094811f077c09d8d5080b724b4021402783be023c02d8027244e4712045d0bb1d3e10741d683b50b2a0072013c08f004e016c045801e81230014048408b81163cfc0499017017200140198093029a45d464d408f804e024c6448bb3002a00346a78a9b000e00740a681c9006e357a045c01b1aa2024c00d8ceb1e7e323202dc2e3029e009c049800100b62e1c063821d001e29bc045802b074240d48b1408b818a326202dc027029e1e0c002911d0065009e02d80271aaa11546804027804e022c02d80e101ba02cc04780ab1ac9016e7ee8f210086092c78c805b227e022c0d0405b808602947b18094804f010c04f8e51016e009c0098bbb1e322fd2013c0b70086027c052808b012a007c22a8d730166359422a8d8b00b608440b18161032a05bc2768d8d004e494c6c940b7811602dc06f80dc81c3347c22a8d7281bf023c4208d7281bb010c0528095177611548dd40b78116004c0d0409f9aaa2f3422a809e811702dc791808b01a747cc02140c5a23e010a05bc45501172eec6aa80b70086029404a80010172117c3d28d93053a04147de808a8173259c00e40919c3a00ca047c01303b9016e0218e510415010e06e809103be010c02d808f19dd027e0098d00811f3554047808d9e7e324202dc0bb0086004c8e540438086016c0ab80430046010c046805b83be0d6c02d8ce901ba024404b808f0605016e06e8091012e0d6c5da808f01e2322a021c35b01ba023c0ef809f029e016c645908d017203640218c948173037404780c680b7027c0a781df00b600747bf878280b7027c0ef80b903da04ac71684ff07ee016c0d88d5e80b702e406e81df013e07b409584ff01b2023c01580431b42016c6cf40b9813e053c0ef878303be036402980b92296356205cc1df22aa03845d9409f81be027c01880df03be0d6c06e808f01a6038c64580d9192a02e464d80e724ce0d4c06280eb895a02fa073c29d01ba023c0ef904b14dd02e606e808f03be038c1ad8c8b170e00043d280b881c73cfc069c1df01ba023c0488097191203646ac80e31abe06c41fb8e2d01a62a6a071c1df01ba024404b8bb300021e94070c00d1535027e0ef809f003a037404781df191202447bf8096813f037c0ef801d01ba023c1ad809f12ce322a04fc1df06b60a6c2318f7f176a027c1f140df86b6038c22a82a901c6038406f808501ce3dfc5f240e781e20772071c0e106b6037c6b88f7f1ac1038606f80e108aa2edc114835b08aa358400087a51c5a064c6be40e181be021406e809101c2050c5d180d922aa2fa2070c0f1003d037e06e808f191a3b9c22a922281bb077c06040db802600c206bc4550181035600b803081a7068c75640b9801a29ba05bc0151ac901fe27f808080cf35a415d8d6e80ab35447ce81bf042244546468055206a35f2024c093125d00fe0ef804909f601fc033803f0646049405b80330172009c6b6842307b608d41f040b9880a00547cc8bc2816f077c024915b0902034a04ec0af1a9d01fe0ef8049081a482491d821680cf077c03f403f83be00fc19e807e807f019c206804900ce024c0138455017600fc22a80fb0271019e03381df00a9019e01382030092456c1d6809d1aca019c05acf091859027610180492412009c8ad83ad002207fa04bc0e71aa9012600e80970092009c03f80150f06490c5be8bbc8093009c05a8027012e01fc04e90af016e19fc11a8d650f06012c84b8048813b009c04b82a5054e1e0c0d99085035d025e013809d012d02de20c8093043502d623f823508b60f8c6b2409d801a02d204bc02723f22a7203fc07f042601fc01382b680ff0154904802280e300446b040559c1a009e03f813700e2007404b802700aa3ae204bc13700e201540118d5080ff027400f4071813a078a02ac09d03c6015405b8071006600a41fb807f1f3203f203fc0971fba02da038c0b7026e007402a809700fe35546c8833518660994038407f826e00740388055026e007492080db00fe10247cc81fa816f027419e80f480ff036c8bf826e80ab01fc04e80b700aa11e44334055813a025c01880bb00aa0e8c0fb4097826e02e408081df012e007205cc01b013a02de00f81df1d71027627d809d000a155423f9041016e3b8a04ec0d50172115404e8389026e3c4c00e40b988aa02e206ac1370045032e1278f6881732edc79a8bb7034e08a205bc2912016046205ac011176902a62148904812f001404b40a39fe2007204bcff10145001e00d89671aa1001600380a91fa60e24002809708aa1bd4049801d1daa322204bc0050073077c0db40059fa60e240548097083a001c208801b0dea024404980b5018e3b54002829f041e10cc01c40b59cc60d4c1c48455000a3b541a28c8c81533f4c00385c902a6046c0a2811f01ae025c20e854f0822006c1bd83f31fca02441a984330942128c05481ef04a248c2054c2610b9208dc00f919b037602d405483450bf102d60dd86a3025e25ec4bc85d112fd025e20882c50676025c0ef801d08220cec1c48148809f004c5ba400783be013c2088d5f000e081a027c1df016a00740ef804f007a) (ReplayFast.packedGroup 6 0x494c6be4019806e006400d80fb055100de01b804d0062115400580c0806f013400c81df19ce353c01b805b003900de00581df005600646a7803700fa02fa01bc00b03be00ac01b81231ab901f601081011536020c644405b83d202ba01bc1df001600ac047801d09fa01f402c8037191101360ef8019051e002c0158017045e40d2013c0211495006600581df00560064090801d004e053c0268ff1017e008403f8a9b033a031a026c0050066002c883802a804f006c0028019029e02140cb800b064a08341ea829d00b603b200cc00b0036006404280270056494c675402780320214002800b003611546948197206900660f381210171002e005801f0176030c02482e28017002c22a814d003a001c06180488017002c2aa8455007e00640f48021003a00f422a801b0102323479f8d508033002c00c803f004e115479f80ce804f002c22a809c8033002c22a803f0166322a005d18b003e02ec07d8a9d00c2007400d8d610aaa02b4040803c8003025c192800103be028c0058a9d1ad205c405080c48017012402681df064a009c018800100ea028c0029253001603dc0628019014201ea051c075009a006c26880270062077c051409780ea013400d84d1004e00c40ef8059003a3c4c04b80a383820302013c1df00ea0134024814f001e02b40058005004e0062026c1df0092013422d8e19010f016400e407580ea07ac05180bf010e00c4064cedd205d028e03a83250002084a043c01700eb01d40188087019202fc06580a3008607da065c0c900ea1e0a064c0750409021e03a8031017601d401880871d2e01641c48f1305c1021e01080750062012454e80870132322a03ac049064a1154817819500ea000407b815f2296322a03ad02f032a1154027c35d017d01260ef804f00ea0122048cf3f14dd01ee79f8c9480eb034c1b580c5005602fc0a6840d00ea004490c8a6e80eb4864645404f80920184015802100e90126048807b0036077c0278bb7002a358400280330092032c6bd409180f6006c0ef8c8d05362edc00a80911ac101ee027807b08aa0554018408f8aa6023a03dc01d00f6494c0158555011d01ee00e80310356031c03d87828183494c015404f81ae030402783db01760542027c0c9009e115402080d101a7016403a40d188aa0104015814d0f45031600e80670055013e06884550d8a034422a8c2d009e3fc479f80c5017d034602780c981b60802062c07f1811013e00d83db018211540278150817b115410940b783be353a059cf3f1a9d021600d80848163115400d8164815b00840b4409f9efe323204bc02102d9025601080be8127008455540018002041a047c001028d0206000814a80ff0004137407980020342039c001044901ae00080bc80cf000449f4061800220ba02dc00102590166000805880a3000483c4045953e0e546bb402b808a007401582ee808b2f14074804380020142010c0010041010622a801c805700ac0328d7c805700047f880bf0042081a013c001019100260bf8001813e00ac013835b001235b40008041003a07c46b7808f234601d2020c001013e0192004c09f0012023c013804323e200cc127835b00563974022854d1add00ae00080238482008a004c09f004e0024000835b1ace00ac0558d98805700ac000809f0012366c0118001004e0f6c02180a5044e0252015c0010046027c00480270086109c77a8c9306b6359c099800180560004004809f1ae900ae04f8001004e023c1ed8043014a00ac2bd91f1008200cc2a6815c808b010c0138427011e0f841fb80ac805700ac020c0010082027c6be402b8056027c0008f9c8057027c0008045005635dc04f8001007e3232022c09f000235ec047805b008a08441068291041608e429d85010012019c25b806b00e6182c29883ad013e0004047802707b6010c052809522b60182039c5510bd2125c2ce406b896e154473b856d0311019e04f8001011e009c08e806180f2007202dc09f0002009c1ad8d60808b058c0b081950379010601383db00860294000809f06b6358404a808f053a029c00e80d91aee412c3ea8a9f020a02fa000c097000100ae01383db229e010a000c02706b6024c0158043084a00041f291611e12116c2318d6f075a3f2c00e402b804e016c015801d0086009c2128009011e0d6c0008a111426359c5da90971e1202041fe8403076213f435284b507ca01146b48687206a39740b8839904320854123853f0cf900ae0219241004d00260208027008624b4033804104a20fdc0308841013e023c0138043001233ac4f38d7b026a00ac7cd40678082010c05283e70a3601ca030c0610082009c1ed814080c3018400f8041008602940c1817280c3210404f8eb900c2027c033801d00d6023c14e817b09d101ae02080270212010a033c027008601ac030c09f03f90106013835b013e01040338d628083027c01380410086023c1ad807f1ade48a46b69097013e009c1ed83f72512074c92280610c0d01fe01380410086000403f406d807e322a033c02700864904020c09f004e0d6c6b08023013e009c1ad80411ade023c0588d6d053a01b46748e1f00660184033406d813e009c1ad806d1ac102c604f802706b601046b7808f027a010a020c09f004e0d6c6b084cd011e010c05881f1021601040198f9700da33a2058c09f004e)) (q (ReplayFast.packedGroup 5 0x77c00e8bb7001a010c54f400b801e002c0ef8059003a006c6ae8035082602da01ac07f1efe322200dc05903be00740058021003601fc04f400f801e008400581df00b2007401a807f02be3dfc649403583be0ce200dc071153d003e00581df00b200740078ceb1aea3ebc03f81790199003e02c81df003a002c00d807f019a118c7138cf7001e024a00dc1df0159002e0ef80011aa9002600880091495001e01f8130800b01ec6ac4001800a000400d8075029e00e2002c005000e002c01e4007803600140ef800100ea019c00e80071a9e00440108a9a8017006c01880c9000100160ef8001003601d40058d59005600d4018902f032a00146a780111536008402740358036000403a81df0056002c6ac819f051e00160028e97008e00ca013c0bf004229ba00dc1df006a0074013800b003600de6bb9055012900d6013806103be00ac04280490faa071c05f4027804e0dac00d800b016235dc54f81a306ba064405f80c5053a0212013c0b10016006c6bb801d153e068c1c980199f6e063a000c00b0036000400c8df71aee11540e58f2b1a45006600d800100320c940428049004e115479f8c8d006a03dc03b801c804f006c0008019000a0214013801f006e02ec01940378092006c1929155033e087c007835d00d6056404c80be804f040c6ba40198002006c00c8da90036492a00cc01900920004005801b03be35d46bb8d610a76071c54f80450346143a00cc001003200f40ef800b0036073c01d8d77191a4154206801c8033000400c829d0faa381405f40198016006c6fc8b5f06ba41540d18df300862b22000c019040600046a780270406259c04340278002080c00c80bf0776073c005853506860d741a98d591246068c29d801d1ace499c5524001804e080c00c800b0092029400080bf1e163ef40e783bb0faa107414d806901fe00ac82082971916325401b8c92804f080c02880010406002c0188e690406013400e80310026080c0288031177a0694013404d80160134101805100620dac062805b00a6004c6ab8bbf0a76015a02dc2030042014601880bf00a2073c00592151ab101463ea805f1e1600ac14d841d20820144063404d8032002c026803108aa00cc0028d671ad214ec037800508aa00640008d4e809b00640ef8033000a353c0058d69033e0d7400080be806f0eec2568f0b0a7614c41a9857d066e137c1c4816f2012274200cc0d50032115490f4019806e0064008804d03be2a6a026c4bf03d60004808403781aa008422a835701d5006606a84550016365406a84550016356400c808b0055006622a80010faa4042005c00b003600dc042801908aa) (q (ReplayFast.packedGroup 4 0x422a8d911aaa002419e805d004a13447f8804100061f5401540098002115418f80330282362c0548f3f1866324407b80f9017e3fc40204007803e002400380b708aa00440df8211041a0a7414d806d1add004622a82b6800f002400f8011008211546b48d4f00862a740b88485000e35ba008c009003e11546b48011001a00548118f12802b115404a800108aa35941db81991916012c05a401188aa0192004c01f0012010422a8011002a010c525401388aa024454d4009803e1154009802b001200fc00d80110276005c0068f3f030e009a00bc03f1912118c1f18e2f07ee005a004c01f04560e3422a80150032068c5258009004200340c380be8027007c00d801f003a010422a8029036202f40178015170e022403c801316dd00a6000801f003a010422a83f7080e40940148455247900a622a81e9177e2ecc79f90351cba2e1c108808902c2058c39f816f032a152c2f7817d1779007622a801b0252494c5d9401b800211548194017805200ca009d0970019003e00781ec800f001c645400f80262ecc007801d03ee004c0d5839f23de2e1c9038bbf057607f2007c1f705c6005c1b5814f002606ac063802d00e62ed2006c00f0176003400f400f9f3a0036006800f08aa2a7a007c4550315003622a800d003a015401b400d86d6) (ReplayFast.packedGroup 3 0xef800f000e0004001800c8003001c00f800112ce0102001c0ab0005000600380030156001c00680430002007c22a80590b1602fa000c0090002007c003805908aa02fc00280f9001600446c64005803e115402c80bf000a00460d1835c800b007c22a800480170034003801f08aa24b412c40098002007c003800d08aa2a8c496801301f2298a001c003001a008c0034003800e00c40018f61001211546ae8003017e3fc40208f3f125a326407c8c3a801300040018455067a0c7c005807f00b20084020815f1efe029c2688c99192600ac0728c9500c600cc04d8b868007000422a8d55000602fc03f808c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30419 : (runProg 6 (evenMask 217) (s30419,get4 s30419 0) p30419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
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
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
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
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h111 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s30419 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),Z6361,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2142,(R Z7290 u74 74),Z2142,Z2142⟩,⟨Z3202,Z7832,Z3202,Z3202⟩⟩,⟨⟨Z377,Z4819,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6944,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,Z7406,Z2341,Z2341⟩,Z3658⟩,⟨⟨Z658,Z5113,Z658,Z658⟩,⟨(R u96 Z1607 96),Z7068,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2734,(R Z7515 u89 89),Z2734,Z2734⟩,Z4066⟩,⟨⟨(R u68 Z1029 68),Z5459,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1919,(R Z7186 u74 74),Z1919,Z1919⟩,⟨Z3009,(R Z7606 u83 83),Z3009,Z3009⟩,Z4270⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4590,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1317,(R Z6507 u89 89),Z1317,Z1317⟩,⟨Z2192,Z7314,Z2192,Z2192⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z478,Z4922,Z478,Z478⟩,⟨(R u21 Z1486 21),(R Z6963 u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7436 u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3758⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5206,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2782 u114 114),Z7533,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4110⟩,⟨⟨(R u21 Z1104 21),Z5586,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1960,(R Z7205 u74 74),Z1960,Z1960⟩,⟨Z3050,(R Z7626 u83 83),Z3050,Z3050⟩,Z4334⟩⟩,⟨⟨⟨Z267,Z4658,Z267,Z267⟩,⟨Z1369,Z6896,Z1369,Z1369⟩,⟨(R u111 Z2234 111),(R Z7344 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3452⟩,⟨⟨Z551,Z4972,Z551,Z551⟩,⟨(R u32 Z1533 32),Z6999,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2516 113),Z7458,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3876⟩,⟨⟨(R u111 Z770 111),Z5242,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7118 u89 89),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨Z2866,Z7555,Z2866,Z2866⟩,Z4164⟩,⟨⟨Z1148,Z5871,Z1148,Z1148⟩,⟨Z2016,(R (R Z7224 u74 74) u83 83),Z2016,Z2016⟩,⟨(R Z3100 u128 128),(R Z7704 u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4394⟩⟩,⟨⟨⟨Z309,Z4726,Z309,Z309⟩,⟨(R (R Z1410 u83 83) u89 89),Z6918,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2312,Z7368,Z2312,Z2312⟩,Z3566⟩,⟨⟨Z628,Z5057,Z628,Z628⟩,⟨(R u32 Z1575 32),(R Z7043 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7478,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3986⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5357,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1847,Z7145,Z1847,Z1847⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7588 u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4214⟩,⟨⟨(R u32 Z1203 32),(R Z6179 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7255 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3153,Z7743,Z3153,Z3153⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1255,Z6377,Z1255,Z1255⟩,⟨Z2146,(R Z7294 u83 83),Z2146,Z2146⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u68 Z385 68),Z4904,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1456 96),Z6949,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3677⟩,⟨⟨Z667,Z5132,Z667,Z667⟩,⟨(R u32 Z1634 32),Z7073,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2754,(R Z7520 u89 89),Z2754,Z2754⟩,Z4078⟩,⟨⟨(R u68 Z1035 68),Z5536,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1924,(R (R Z7191 u74 74) u89 89),Z1924,Z1924⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7611 u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4286⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4602,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1333,Z6601,Z1333,Z1333⟩,⟨Z2209,Z7319,Z2209,Z2209⟩,Z3335⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6968 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7442 u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3762⟩,⟨⟨Z735,Z5222,Z735,Z735⟩,⟨Z1723,Z7093,Z1723,Z1723⟩,⟨(R u55 Z2795 55),Z7538,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4122⟩,⟨⟨Z1133,Z5686,Z1133,Z1133⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7209 u74 74),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3060,(R Z7688 u89 89),Z3060,Z3060⟩,Z4346⟩⟩,⟨⟨⟨Z283,Z4670,Z283,Z283⟩,⟨Z1373,(R Z6903 u74 74),Z1373,Z1373⟩,⟨(R u48 Z2247 48),(R Z7348 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3462⟩,⟨⟨(R Z563 u67 67),Z4995,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z7008,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R u113 Z2521 113) u114 114),Z7462,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,(R Z7123 u89 89),Z1799,Z1799⟩,⟨(R (R Z2892 u104 104) u128 128),Z7560,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z4182⟩,⟨⟨(R u21 Z1160 21),Z6045,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3105,(R Z7712 u89 89),Z3105,Z3105⟩,Z4406⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4736,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1414 32),Z6927,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2316 u47 47),Z7381,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3579⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5061,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1579 32),(R Z7051 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2663,(R Z7491 u83 83),Z2663,Z2663⟩,Z4010⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5396,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7157,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2973,(R Z7592 u83 83),Z2973,Z2973⟩,Z4228⟩,⟨⟨(R u32 Z1215 32),Z6261,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z7260 u74 74),Z2116,Z2116⟩,⟨Z3157,Z7749,Z3157,Z3157⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4546,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1307,(R Z6409 u83 83),Z1307,Z1307⟩,⟨Z2170,Z7305,Z2170,Z2170⟩,(R Z3234 u47 47)⟩,⟨⟨(R u65 Z447 65),Z4910,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1466,Z6953,Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R Z7416 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3716⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R u96 Z1643 96),Z7079,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7524,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4088⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5564,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1932,(R Z7195 u74 74),Z1932,Z1932⟩,⟨Z3031,(R Z7616 u83 83),Z3031,Z3031⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4626,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1355 u89 89),Z6887,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u111 Z2226 111),(R Z7324 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3395⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4935,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1519,(R Z6985 u89 89),Z1519,Z1519⟩,⟨(R u48 Z2467 48),Z7447,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3829⟩,⟨⟨(R Z748 u47 47),Z5228,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7098 u83 83),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7545,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4134⟩,⟨⟨Z1139,Z5733,Z1139,Z1139⟩,⟨(R u55 Z1983 55),(R Z7214 u74 74),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z3075,(R Z7695 u89 89),Z3075,Z3075⟩,Z4366⟩⟩,⟨⟨⟨Z293,Z4682,Z293,Z293⟩,⟨Z1378,(R Z6908 u74 74),Z1378,Z1378⟩,⟨(R u48 Z2254 48),Z7353,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3467⟩,⟨⟨Z588,Z5032,Z588,Z588⟩,⟨(R u96 Z1557 96),Z7022,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2626 u83 83) u119 119),Z7467,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,Z3884⟩,⟨⟨Z894,Z5291,Z894,Z894⟩,⟨(R Z1817 u67 67),Z7129,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2930 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4194⟩,⟨⟨(R u55 Z1167 55),Z6109,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2041 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3121,(R Z7717 u89 89),Z3121,Z3121⟩,Z4422⟩⟩,⟨⟨⟨Z336,Z4751,Z336,Z336⟩,⟨(R u32 Z1424 32),(R Z6935 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u111 Z2333 111),Z7397,(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3614⟩,⟨⟨Z647,Z5069,Z647,Z647⟩,⟨(R u96 Z1599 96),(R Z7055 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2674,(R Z7495 u83 83),Z2674,Z2674⟩,Z4046⟩,⟨⟨Z990,Z5414,Z990,Z990⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7177 u74 74) u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2991,(R Z7597 u83 83),Z2991,Z2991⟩,Z4242⟩,⟨⟨(R u32 Z1221 32),Z6295,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R Z7270 u74 74),Z2133,Z2133⟩,⟨Z3179,Z7757,Z3179,Z3179⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4574,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1313,(R Z6493 u89 89),Z1313,Z1313⟩,⟨(R (R Z2187 u74 74) u110 110),Z7310,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R u111 Z3256 111)⟩,⟨⟨Z471,Z4916,Z471,Z471⟩,⟨Z1478,Z6958,Z1478,Z1478⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7421 u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3733⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨(R u96 Z1649 96),(R Z7084 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2775,Z7529,Z2775,Z2775⟩,Z4096⟩,⟨⟨(R u21 Z1099 21),Z5571,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1946,(R Z7200 u74 74),Z1946,Z1946⟩,⟨Z3046,(R Z7621 u83 83),Z3046,Z3046⟩,Z4314⟩⟩,⟨⟨⟨Z261,Z4642,Z261,Z261⟩,⟨Z1360,Z6892,Z1360,Z1360⟩,⟨Z2230,(R Z7329 u83 83),Z2230,Z2230⟩,Z3436⟩,⟨⟨Z542,Z4951,Z542,Z542⟩,⟨(R u32 Z1523 32),(R Z6991 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2512 113),Z7452,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3862⟩,⟨⟨Z764,Z5236,Z764,Z764⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7102 u83 83),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2840,Z7550,Z2840,Z2840⟩,Z4150⟩,⟨⟨(R Z1143 u85 85),Z5837,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 Z1993 55),(R (R Z7219 u74 74) u83 83),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3082,(R Z7699 u89 89),Z3082,Z3082⟩,Z4382⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4706,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1396,(R Z6912 u74 74),Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z7357,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3515⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5043,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1561 96),(R Z7038 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2647,Z7472,Z2647,Z2647⟩,Z3976⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5309,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1824,Z7135,Z1824,Z1824⟩,⟨Z2958,(R (R Z7583 u83 83) u89 89),Z2958,Z2958⟩,Z4202⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6127 u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R Z7248 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3135,(R Z7730 u89 89),Z3135,Z3135⟩,Z4438⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4769,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z6939,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u111 Z2337 111),Z7402,(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3618⟩,⟨⟨Z652,Z5091,Z652,Z652⟩,⟨(R u96 Z1603 96),Z7060,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2680 u114 114),(R Z7500 u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4056⟩,⟨⟨(R Z1010 u4 4),Z5443,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1901,(R Z7181 u74 74),Z1901,Z1901⟩,⟨(R Z2997 u114 114),(R Z7602 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4254⟩,⟨⟨(R u96 Z1236 96),Z6321,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,(R Z7275 u74 74),Z2138,Z2138⟩,⟨Z3184,Z7790,Z3184,Z3184⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z6363,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2143,(R Z7291 u74 74),Z2143,Z2143⟩,⟨(R (R Z3205 u110 110) u128 128),Z7852,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z378 u4 4),Z4876,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1450 96),Z6945,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2346 u110 110),Z7408,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3660⟩,⟨⟨Z660,Z5114,Z660,Z660⟩,⟨(R u32 Z1630 32),(R Z7069 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2748,(R Z7516 u89 89),Z2748,Z2748⟩,Z4068⟩,⟨⟨Z1030,Z5495,Z1030,Z1030⟩,⟨Z1920,(R Z7187 u74 74),Z1920,Z1920⟩,⟨Z3018,(R Z7607 u83 83),Z3018,Z3018⟩,Z4274⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4594,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1327,(R Z6525 u89 89),Z1327,Z1327⟩,⟨Z2203,Z7315,Z2203,Z2203⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u2 Z479 2),Z4923,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1489,(R Z6964 u83 83),Z1489,Z1489⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7437 u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3759⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5208,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2783 u114 114),Z7534,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4114⟩,⟨⟨(R u21 Z1105 21),Z5603,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1969,(R Z7206 u74 74),Z1969,Z1969⟩,⟨Z3051,(R Z7630 u83 83),Z3051,Z3051⟩,Z4338⟩⟩,⟨⟨⟨Z275,Z4662,Z275,Z275⟩,⟨Z1370,Z6899,Z1370,Z1370⟩,⟨Z2235,(R Z7345 u89 89),Z2235,Z2235⟩,Z3454⟩,⟨⟨(R Z559 u67 67),Z4973,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z7000,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2517 113),Z7459,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3877⟩,⟨⟨(R Z771 u80 80),Z5247,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7119 u89 89),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),Z7556,(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,Z4166⟩,⟨⟨(R u21 Z1149 21),Z6029,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u111 Z2018 111),(R (R Z7225 u74 74) u83 83),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7705 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4396⟩⟩,⟨⟨⟨Z310,Z4730,Z310,Z310⟩,⟨(R Z1411 u83 83),(R Z6919 u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2313,Z7374,Z2313,Z2313⟩,Z3569⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u32 Z1576 32),(R Z7045 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7482,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3990⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5361,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u68 Z1848 68),Z7150,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7589 u83 83),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4218⟩,⟨⟨(R u32 Z1206 32),(R (R Z6183 u74 74) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7256 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3154,Z7746,Z3154,Z3154⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4534,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6381,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2156,(R Z7296 u89 89),Z2156,Z2156⟩,Z3211⟩,⟨⟨(R u68 Z391 68),Z4906,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1457 96),Z6950,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R Z7413 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3684⟩,⟨⟨Z668,Z5137,Z668,Z668⟩,⟨(R u32 Z1637 32),Z7074,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7521 u89 89),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4080⟩,⟨⟨(R Z1037 u83 83),Z5537,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1927,(R Z7192 u74 74),Z1927,Z1927⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7612 u83 83),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4606,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z6609,Z1348,Z1348⟩,⟨(R Z2212 u47 47),(R (R Z7321 u83 83) u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3337⟩,⟨⟨Z522,Z4930,Z522,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6969 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u111 Z2453 111),(R Z7443 u89 89),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3763⟩,⟨⟨Z745,Z5223,Z745,Z745⟩,⟨(R u2 Z1725 2),Z7094,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u55 Z2796 55),Z7539,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4124⟩,⟨⟨Z1134,Z5687,Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7210 u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3061,(R Z7689 u89 89),Z3061,Z3061⟩,Z4350⟩⟩,⟨⟨⟨Z287,Z4674,Z287,Z287⟩,⟨Z1374,(R (R Z6904 u74 74) u83 83),Z1374,Z1374⟩,⟨(R u48 Z2248 48),(R Z7350 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3463⟩,⟨⟨(R Z564 u67 67),Z4998,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),Z7014,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2603 113),Z7463,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1813 u67 67),(R Z7125 u89 89),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2921 113),Z7565,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4186⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z6049 u83 83),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u48 Z2035 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3108,(R Z7713 u89 89),Z3108,Z3108⟩,Z4410⟩⟩,⟨⟨⟨Z328,Z4737,Z328,Z328⟩,⟨(R u32 Z1418 32),Z6930,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2318 u47 47),Z7382,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3589⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5063,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1580 32),(R Z7052 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2671,(R Z7492 u83 83),Z2671,Z2671⟩,Z4014⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5402,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1871,(R Z7173 u74 74),Z1871,Z1871⟩,⟨Z2984,(R Z7594 u83 83),Z2984,Z2984⟩,Z4230⟩,⟨⟨(R u32 Z1216 32),Z6285,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2125,(R Z7262 u74 74),Z2125,Z2125⟩,⟨Z3158,Z7752,Z3158,Z3158⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4550,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1309,(R Z6411 u83 83),Z1309,Z1309⟩,⟨(R (R Z2183 u108 108) u110 110),Z7306,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R u111 Z3249 111)⟩,⟨⟨(R u65 Z450 65),Z4912,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1471 21),Z6954,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2363 48),(R Z7417 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3719⟩,⟨⟨Z676,Z5194,Z676,Z676⟩,⟨(R u96 Z1644 96),Z7080,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2762,Z7525,Z2762,Z2762⟩,Z4090⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5565,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1934,(R Z7196 u74 74),Z1934,Z1934⟩,⟨Z3032,(R Z7617 u83 83),Z3032,Z3032⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4628,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6888 u83 83),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u111 Z2227 111),(R Z7325 u83 83),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3432⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4940,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),(R Z6987 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2469 48),Z7448,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3830⟩,⟨⟨(R Z749 u47 47),Z5233,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1749,(R Z7099 u83 83),Z1749,Z1749⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7546,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z4138⟩,⟨⟨Z1140,Z5817,Z1140,Z1140⟩,⟨Z1984,(R (R (R Z7216 u74 74) u83 83) u89 89),Z1984,Z1984⟩,⟨Z3077,(R Z7696 u89 89),Z3077,Z3077⟩,Z4370⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4686,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1380,(R Z6909 u74 74),Z1380,Z1380⟩,⟨(R u48 Z2255 48),Z7354,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3510⟩,⟨⟨(R Z590 u4 4),Z5035,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1558 96),Z7029,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2628,Z7468,Z2628,Z2628⟩,Z3885⟩,⟨⟨(R u2 Z895 2),Z5292,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1818,Z7130,Z1818,Z1818⟩,⟨(R u113 Z2933 113),(R (R Z7580 u83 83) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4196⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6111,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7724 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z4426⟩⟩,⟨⟨⟨Z340,Z4754,Z340,Z340⟩,⟨(R u32 Z1425 32),Z6936,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u111 Z2334 111),(R Z7398 u83 83),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3615⟩,⟨⟨Z648,Z5070,Z648,Z648⟩,⟨(R u96 Z1600 96),(R Z7057 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2675 u114 114),(R Z7496 u83 83),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4050⟩,⟨⟨Z993,Z5417,Z993,Z993⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7178 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2993 u114 114),(R Z7598 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4246⟩,⟨⟨(R u96 Z1229 96),Z6313,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,(R Z7271 u74 74),Z2134,Z2134⟩,⟨Z3180,Z7775,Z3180,Z3180⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4578,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1314,(R Z6497 u89 89),Z1314,Z1314⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z7311,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z472,Z4917,Z472,Z472⟩,⟨(R u21 Z1483 21),(R (R Z6960 u83 83) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7422 u83 83),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3735⟩,⟨⟨Z697,Z5200,Z697,Z697⟩,⟨(R u96 Z1652 96),Z7085,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2776,Z7530,Z2776,Z2776⟩,Z4098⟩,⟨⟨(R u21 Z1100 21),Z5575,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1950,(R Z7201 u74 74),Z1950,Z1950⟩,⟨Z3047,(R Z7622 u83 83),Z3047,Z3047⟩,Z4318⟩⟩,⟨⟨⟨Z262,Z4646,Z262,Z262⟩,⟨Z1362,Z6893,Z1362,Z1362⟩,⟨Z2231,(R Z7330 u83 83),Z2231,Z2231⟩,Z3437⟩,⟨⟨Z544,Z4962,Z544,Z544⟩,⟨(R u32 Z1530 32),Z6993,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2513 113),Z7453,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3873⟩,⟨⟨(R u111 Z765 111),Z5237,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7104 u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u55 Z2841 55),Z7551,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4154⟩,⟨⟨(R Z1144 u85 85),Z5849,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u55 Z1996 55),(R (R Z7220 u74 74) u83 83),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3087,(R Z7700 u89 89),Z3087,Z3087⟩,Z4386⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4710,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1405,(R Z6914 u74 74),Z1405,Z1405⟩,⟨Z2295,Z7360,Z2295,Z2295⟩,Z3533⟩,⟨⟨Z618,Z5046,Z618,Z618⟩,⟨Z1572,(R Z7039 u74 74),Z1572,Z1572⟩,⟨Z2648,Z7473,Z2648,Z2648⟩,Z3978⟩,⟨⟨Z920,Z5312,Z920,Z920⟩,⟨Z1832,Z7136,Z1832,Z1832⟩,⟨Z2959,(R (R Z7585 u83 83) u89 89),Z2959,Z2959⟩,Z4206⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z6133,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2083,(R Z7249 u74 74),Z2083,Z2083⟩,⟨Z3141,(R Z7732 u89 89),Z3141,Z3141⟩,Z4442⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4770,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z6940,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,Z7403,Z2338,Z2338⟩,Z3619⟩,⟨⟨Z653,Z5097,Z653,Z653⟩,⟨(R u96 Z1604 96),Z7063,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2712 113),(R Z7512 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4058⟩,⟨⟨(R Z1014 u4 4),Z5449,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1905,(R Z7182 u74 74),Z1905,Z1905⟩,⟨Z2999,(R Z7603 u83 83),Z2999,Z2999⟩,Z4258⟩,⟨⟨(R u96 Z1238 96),(R Z6349 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2139,(R Z7284 u74 74),Z2139,Z2139⟩,⟨Z3189,Z7801,Z3189,Z3189⟩,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4526,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),Z6365,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2144,(R Z7292 u74 74),Z2144,Z2144⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z379 u4 4),Z4885,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1451 96),(R Z6946 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),Z7409,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3672⟩,⟨⟨Z665,Z5116,Z665,Z665⟩,⟨(R u32 Z1632 32),(R Z7071 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2749,(R Z7517 u89 89),Z2749,Z2749⟩,Z4070⟩,⟨⟨(R u68 Z1031 68),Z5521,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1922,(R Z7188 u74 74),Z1922,Z1922⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7609 u83 83),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4278⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4596,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1328,Z6547,Z1328,Z1328⟩,⟨Z2204,Z7317,Z2204,Z2204⟩,Z3331⟩,⟨⟨Z512,Z4924,Z512,Z512⟩,⟨Z1502,(R Z6965 u83 83),Z1502,Z1502⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7438 u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3760⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5211,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2785 u114 114),Z7536,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4116⟩,⟨⟨Z1114,Z5680,Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7207 u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3052,(R Z7631 u83 83),Z3052,Z3052⟩,Z4342⟩⟩,⟨⟨⟨Z276,Z4664,Z276,Z276⟩,⟨Z1371,(R Z6901 u74 74),Z1371,Z1371⟩,⟨(R Z2239 u108 108),(R Z7346 u89 89),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3456⟩,⟨⟨(R Z560 u67 67),Z4975,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z7004,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2518 113),Z7460,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5251,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7120 u89 89),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7558,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4170⟩,⟨⟨(R u21 Z1151 21),Z6031,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u111 Z2021 111),(R (R Z7226 u74 74) u83 83),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7710 u89 89),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4398⟩⟩,⟨⟨⟨Z320,Z4733,Z320,Z320⟩,⟨(R (R Z1412 u83 83) u89 89),Z6922,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2314,Z7375,Z2314,Z2314⟩,Z3572⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5059,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1577 32),(R Z7046 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2659,Z7488,Z2659,Z2659⟩,Z3994⟩,⟨⟨Z941,Z5390,Z941,Z941⟩,⟨(R u68 Z1854 68),Z7151,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7590 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4222⟩,⟨⟨(R u32 Z1210 32),(R Z6227 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7257 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3155,Z7747,Z3155,Z3155⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4538,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6389,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,Z7297,Z2159,Z2159⟩,(R u55 Z3222 55)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4907,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1458 96),Z6951,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2360 48),(R Z7414 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3707⟩,⟨⟨Z669,Z5170,Z669,Z669⟩,⟨(R u32 Z1639 32),Z7075,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7522,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4082⟩,⟨⟨(R u21 Z1044 21),Z5541,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,(R Z7193 u74 74),Z1930,Z1930⟩,⟨Z3028,(R Z7613 u83 83),Z3028,Z3028⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,Z6709,Z1351,Z1351⟩,⟨(R Z2214 u47 47),(R Z7322 u83 83),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3339⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6970 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2463 48),Z7445,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3764⟩,⟨⟨(R Z746 u47 47),Z5225,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u2 Z1727 2),(R (R Z7096 u83 83) u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u55 Z2797 55),Z7540,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4126⟩,⟨⟨Z1137,Z5692,Z1137,Z1137⟩,⟨Z1977,(R Z7212 u74 74),Z1977,Z1977⟩,⟨Z3066,(R Z7690 u89 89),Z3066,Z3066⟩,Z4354⟩⟩,⟨⟨⟨Z288,Z4676,Z288,Z288⟩,⟨Z1375,(R (R Z6906 u74 74) u89 89),Z1375,Z1375⟩,⟨(R u48 Z2249 48),(R Z7351 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3464⟩,⟨⟨Z565,Z5000,Z565,Z565⟩,⟨(R u96 Z1549 96),Z7017,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2604 113),Z7465,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u67 67),(R Z7126 u89 89),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2924 113),Z7566,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4190⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z6051 u83 83),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u48 Z2038 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3109,(R Z7715 u89 89),Z3109,Z3109⟩,Z4414⟩⟩,⟨⟨⟨Z330,Z4740,Z330,Z330⟩,⟨(R u32 Z1419 32),Z6932,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2319 u47 47),Z7390,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3591⟩,⟨⟨Z645,Z5065,Z645,Z645⟩,⟨(R u32 Z1581 32),Z7053,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2672,(R Z7493 u83 83),Z2672,Z2672⟩,Z4018⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5406,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1873,(R Z7174 u74 74),Z1873,Z1873⟩,⟨Z2985,(R Z7595 u83 83),Z2985,Z2985⟩,Z4234⟩,⟨⟨(R u32 Z1218 32),Z6287,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2130,(R Z7264 u74 74),Z2130,Z2130⟩,⟨Z3163,Z7753,Z3163,Z3163⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4562,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1310,(R Z6413 u83 83),Z1310,Z1310⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7307 u83 83),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3250⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4913,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1472,Z6956,Z1472,Z1472⟩,⟨(R u48 Z2364 48),(R Z7418 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3722⟩,⟨⟨Z692,Z5196,Z692,Z692⟩,⟨(R u96 Z1645 96),Z7081,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2768,Z7526,Z2768,Z2768⟩,Z4092⟩,⟨⟨Z1095,Z5566,Z1095,Z1095⟩,⟨Z1943,(R Z7197 u74 74),Z1943,Z1943⟩,⟨Z3035,(R Z7618 u83 83),Z3035,Z3035⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4634,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6890 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u111 Z2228 111),(R Z7326 u83 83),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3433⟩,⟨⟨Z539,Z4946,Z539,Z539⟩,⟨(R u32 Z1521 32),(R Z6989 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7450,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3860⟩,⟨⟨Z761,Z5234,Z761,Z761⟩,⟨(R Z1759 u114 114),(R Z7100 u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7547,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4142⟩,⟨⟨Z1141,Z5826,Z1141,Z1141⟩,⟨(R u55 Z1989 55),(R (R Z7217 u74 74) u83 83),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3078,(R Z7697 u89 89),Z3078,Z3078⟩,Z4374⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4690,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1383,(R Z6910 u74 74),Z1383,Z1383⟩,⟨(R u48 Z2259 48),Z7355,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3512⟩,⟨⟨(R Z591 u4 4),Z5036,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1559 96),Z7034,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2645,Z7469,Z2645,Z2645⟩,Z3886⟩,⟨⟨(R u2 Z897 2),Z5302,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1820,Z7131,Z1820,Z1820⟩,⟨(R u113 Z2936 113),(R (R Z7581 u83 83) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4198⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z6115,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2047 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7725 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z4430⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4760,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z6937,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u111 Z2335 111),(R Z7400 u89 89),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3616⟩,⟨⟨Z650,Z5072,Z650,Z650⟩,⟨(R u96 Z1601 96),Z7058,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2677 u114 114),(R Z7498 u83 83),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4052⟩,⟨⟨Z996,Z5427,Z996,Z996⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7179 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2994 u114 114),(R Z7599 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4248⟩,⟨⟨(R u96 Z1232 96),Z6317,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,(R Z7272 u74 74),Z2135,Z2135⟩,⟨Z3181,Z7780,Z3181,Z3181⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4582,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1315,(R Z6501 u89 89),Z1315,Z1315⟩,⟨Z2189,Z7312,Z2189,Z2189⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z475,Z4920,Z475,Z475⟩,⟨(R u21 Z1484 21),(R Z6961 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7434 u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3737⟩,⟨⟨Z705,Z5202,Z705,Z705⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7086,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2780,Z7531,Z2780,Z2780⟩,Z4102⟩,⟨⟨(R u21 Z1101 21),Z5576,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1956,(R (R Z7202 u74 74) u83 83),Z1956,Z1956⟩,⟨Z3048,(R Z7624 u83 83),Z3048,Z3048⟩,Z4322⟩⟩,⟨⟨⟨Z263,Z4650,Z263,Z263⟩,⟨Z1363,Z6894,Z1363,Z1363⟩,⟨(R u111 Z2232 111),(R Z7331 u83 83),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3439⟩,⟨⟨Z548,Z4968,Z548,Z548⟩,⟨(R u32 Z1531 32),Z6994,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2514 113),Z7455,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3874⟩,⟨⟨(R u111 Z766 111),Z5239,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1765,(R Z7105 u83 83),Z1765,Z1765⟩,⟨(R u55 Z2843 55),Z7552,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z4158⟩,⟨⟨(R Z1145 u85 85),Z5852,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1999 u47 47),(R (R Z7221 u74 74) u83 83),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3093,(R Z7702 u89 89),Z3093,Z3093⟩,Z4390⟩⟩,⟨⟨⟨Z300,Z4718,Z300,Z300⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6915 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2300,Z7361,Z2300,Z2300⟩,Z3563⟩,⟨⟨Z621,Z5053,Z621,Z621⟩,⟨(R u32 Z1573 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7474,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3982⟩,⟨⟨(R Z931 u114 114),Z5333,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1840 u4 4),Z7143,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2962,(R (R Z7586 u83 83) u89 89),Z2962,Z2962⟩,Z4210⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z6159,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2084,(R Z7250 u74 74),Z2084,Z2084⟩,⟨Z3147,Z7733,Z3147,Z3147⟩,Z4446⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4771,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z6941,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,Z7404,Z2339,Z2339⟩,Z3620⟩,⟨⟨Z654,Z5107,Z654,Z654⟩,⟨(R u96 Z1605 96),Z7066,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2713 113),(R Z7513 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4062⟩,⟨⟨(R Z1015 u4 4),Z5450,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1911,(R Z7183 u74 74),Z1911,Z1911⟩,⟨Z3005,(R Z7604 u83 83),Z3005,Z3005⟩,Z4262⟩,⟨⟨(R u96 Z1241 96),(R Z6351 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2140,(R Z7285 u74 74),Z2140,Z2140⟩,⟨Z3191,Z7816,Z3191,Z3191⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1250,Z6367,Z1250,Z1250⟩,⟨Z2145,Z7293,Z2145,Z2145⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u68 Z380 68),Z4888,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1452 96),(R Z6948 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),Z7410,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3675⟩,⟨⟨Z666,Z5122,Z666,Z666⟩,⟨(R u32 Z1633 32),Z7072,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2750,(R Z7519 u89 89),Z2750,Z2750⟩,Z4074⟩,⟨⟨(R u68 Z1034 68),Z5525,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1923,(R (R Z7189 u74 74) u83 83),Z1923,Z1923⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7610 u83 83),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4598,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1330,Z6569,Z1330,Z1330⟩,⟨Z2205,Z7318,Z2205,Z2205⟩,Z3333⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨Z1508,(R Z6966 u83 83),Z1508,Z1508⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7439 u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3761⟩,⟨⟨Z724,Z5217,Z724,Z724⟩,⟨Z1712,Z7092,Z1712,Z1712⟩,⟨(R Z2786 u114 114),Z7537,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4118⟩,⟨⟨Z1121,Z5685,Z1121,Z1121⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7208 u74 74),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3054,(R Z7632 u83 83),Z3054,Z3054⟩,Z4344⟩⟩,⟨⟨⟨Z277,Z4666,Z277,Z277⟩,⟨Z1372,(R Z6902 u74 74),Z1372,Z1372⟩,⟨(R u48 Z2243 48),(R Z7347 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3460⟩,⟨⟨(R Z562 u67 67),Z4994,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z7007,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2519 113),Z7461,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7121 u89 89),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),Z7559,(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,Z4174⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z6041,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R Z7238 u74 74) u89 89),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7711 u89 89),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4402⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4734,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1413,Z6926,Z1413,Z1413⟩,⟨Z2315,Z7376,Z2315,Z2315⟩,Z3575⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5060,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1578 32),(R Z7050 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2662,(R (R Z7490 u83 83) u89 89),Z2662,Z2662⟩,Z3998⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5395,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1860 68),Z7155,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7591 u83 83),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4226⟩,⟨⟨(R u32 Z1212 32),Z6257,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2113,(R Z7258 u74 74),Z2113,Z2113⟩,⟨Z3156,Z7748,Z3156,Z3156⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4542,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6397,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2162,Z7299,Z2162,Z2162⟩,(R u55 Z3229 55)⟩,⟨⟨(R u65 Z443 65),Z4909,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1463,Z6952,Z1463,Z1463⟩,⟨(R u48 Z2361 48),(R Z7415 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3708⟩,⟨⟨Z670,Z5177,Z670,Z670⟩,⟨(R u32 Z1642 32),Z7076,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7523,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4086⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5559,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1931,(R Z7194 u74 74),Z1931,Z1931⟩,⟨Z3030,(R Z7615 u83 83),Z3030,Z3030⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4622,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6884 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2215 u47 47),(R Z7323 u83 83),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3394⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4933,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6982 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2464 48),Z7446,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3828⟩,⟨⟨(R Z747 u47 47),Z5226,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u2 Z1730 2),(R Z7097 u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u55 Z2807 55),Z7544,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4130⟩,⟨⟨Z1138,Z5704,Z1138,Z1138⟩,⟨(R u55 Z1980 55),(R Z7213 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z3074,(R Z7692 u89 89),Z3074,Z3074⟩,Z4358⟩⟩,⟨⟨⟨Z289,Z4678,Z289,Z289⟩,⟨Z1376,(R Z6907 u74 74),Z1376,Z1376⟩,⟨(R u48 Z2253 48),(R Z7352 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3465⟩,⟨⟨(R Z586 u4 4),Z5030,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1556 96),Z7020,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2615 113),Z7466,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3883⟩,⟨⟨Z883,Z5285,Z883,Z883⟩,⟨(R Z1815 u67 67),(R Z7127 u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2927 113),(R (R Z7578 u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4192⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z6065,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2039 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R Z7716 u89 89),Z3115,Z3115⟩,Z4418⟩⟩,⟨⟨⟨Z334,Z4743,Z334,Z334⟩,⟨(R u32 Z1420 32),(R Z6933 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u111 Z2332 111),Z7395,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3595⟩,⟨⟨Z646,Z5067,Z646,Z646⟩,⟨(R u32 Z1582 32),Z7054,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2673,(R Z7494 u83 83),Z2673,Z2673⟩,Z4026⟩,⟨⟨Z989,Z5407,Z989,Z989⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z7175 u74 74) u83 83),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2988,(R Z7596 u83 83),Z2988,Z2988⟩,Z4238⟩,⟨⟨(R u32 Z1219 32),Z6293,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2131,(R Z7269 u74 74),Z2131,Z2131⟩,⟨Z3167,Z7754,Z3167,Z3167⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4566,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1312,(R Z6415 u83 83),Z1312,Z1312⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7309 u89 89),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,(R u111 Z3253 111)⟩,⟨⟨(R u2 Z470 2),Z4915,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u21 Z1477 21),Z6957,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7420 u83 83),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3724⟩,⟨⟨Z694,Z5197,Z694,Z694⟩,⟨(R u96 Z1648 96),(R Z7082 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2774,Z7528,Z2774,Z2774⟩,Z4094⟩,⟨⟨(R u21 Z1096 21),Z5570,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1945,(R Z7199 u74 74),Z1945,Z1945⟩,⟨Z3044,(R Z7620 u83 83),Z3044,Z3044⟩,Z4310⟩⟩,⟨⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R (R Z1358 u74 74) u89 89),Z6891,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2229,(R Z7327 u83 83),Z2229,Z2229⟩,Z3434⟩,⟨⟨Z541,Z4950,Z541,Z541⟩,⟨(R u32 Z1522 32),(R Z6990 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2511 113),Z7451,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3861⟩,⟨⟨(R u111 Z763 111),Z5235,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7101 u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7549,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4146⟩,⟨⟨(R Z1142 u85 85),Z5827,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,(R (R Z7218 u74 74) u83 83),Z1990,Z1990⟩,⟨Z3080,(R Z7698 u89 89),Z3080,Z3080⟩,Z4378⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4702,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1385,(R Z6911 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2260 48),Z7356,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3514⟩,⟨⟨(R u68 Z599 68),Z5041,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1560 96),(R Z7037 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2646,Z7471,Z2646,Z2646⟩,Z3974⟩,⟨⟨(R u2 Z900 2),Z5308,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1821,Z7132,Z1821,Z1821⟩,⟨Z2946,(R (R Z7582 u83 83) u89 89),Z2946,Z2946⟩,Z4200⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6119 u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3134,(R Z7726 u89 89),Z3134,Z3134⟩,Z4434⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4768,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z6938,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u111 Z2336 111),Z7401,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3617⟩,⟨⟨Z651,Z5087,Z651,Z651⟩,⟨(R u96 Z1602 96),Z7059,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2678 u114 114),(R Z7499 u83 83),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4054⟩,⟨⟨Z998,Z5432,Z998,Z998⟩,⟨Z1899,(R Z7180 u74 74),Z1899,Z1899⟩,⟨(R Z2996 u114 114),(R Z7600 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4250⟩,⟨⟨(R u96 Z1235 96),Z6319,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z7273 u74 74),Z2136,Z2136⟩,⟨Z3182,Z7782,Z3182,Z3182⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4586,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1316,(R Z6505 u89 89),Z1316,Z1316⟩,⟨Z2191,Z7313,Z2191,Z2191⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u2 Z477 2),Z4921,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1485,(R Z6962 u83 83),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7435 u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3741⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5203,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7087,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2781 u114 114),Z7532,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4104⟩,⟨⟨(R u21 Z1102 21),Z5583,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1957,(R (R Z7204 u74 74) u89 89),Z1957,Z1957⟩,⟨Z3049,(R Z7625 u83 83),Z3049,Z3049⟩,Z4326⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4654,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1364,Z6895,Z1364,Z1364⟩,⟨(R u111 Z2233 111),(R Z7343 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3451⟩,⟨⟨Z550,Z4971,Z550,Z550⟩,⟨(R u32 Z1532 32),Z6995,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2515 113),Z7456,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3875⟩,⟨⟨(R u111 Z768 111),Z5241,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1770,(R Z7106 u83 83),Z1770,Z1770⟩,⟨Z2853,Z7554,Z2853,Z2853⟩,Z4162⟩,⟨⟨(R Z1146 u85 85),Z5862,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u111 Z2014 111),(R (R Z7222 u74 74) u83 83),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7703 u89 89),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4392⟩⟩,⟨⟨⟨Z308,Z4722,Z308,Z308⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6916 u74 74),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2304,Z7364,Z2304,Z2304⟩,Z3564⟩,⟨⟨Z622,Z5056,Z622,Z622⟩,⟨(R u32 Z1574 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7476,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3984⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5338,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1843 u4 4),Z7144,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2965,(R (R Z7587 u83 83) u89 89),Z2965,Z2965⟩,Z4212⟩,⟨⟨Z1201,(R Z6177 u74 74),Z1201,Z1201⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7251 u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3152,Z7741,Z3152,Z3152⟩,Z4450⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4773,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1445 96),Z6943,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,Z7405,Z2340,Z2340⟩,Z3656⟩,⟨⟨Z656,Z5108,Z656,Z656⟩,⟨(R u96 Z1606 96),Z7067,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2724 113),(R Z7514 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4064⟩,⟨⟨(R u68 Z1027 68),Z5453,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1918,(R Z7185 u74 74),Z1918,Z1918⟩,⟨Z3006,(R Z7605 u83 83),Z3006,Z3006⟩,Z4266⟩,⟨⟨(R u96 Z1242 96),(R Z6357 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2141,(R Z7286 u74 74),Z2141,Z2141⟩,⟨Z3193,Z7822,Z3193,Z3193⟩,Z4514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30419 ok30419)
