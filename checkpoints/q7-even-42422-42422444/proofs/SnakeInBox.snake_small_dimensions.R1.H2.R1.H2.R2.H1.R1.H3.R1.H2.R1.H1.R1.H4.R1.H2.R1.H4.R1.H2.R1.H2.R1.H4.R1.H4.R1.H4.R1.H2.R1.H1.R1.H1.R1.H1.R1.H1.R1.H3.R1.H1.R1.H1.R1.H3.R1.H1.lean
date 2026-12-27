import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39845 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3350935) (lf 1044912086343385100) (lf 548875)) (node (lf 99517413499013) (lf 981891931620196380) (lf 108862791794726) (lf 99517413499013)) (node (lf 1564833) (lf 9298239962830412316700) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1157516373229092878) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3162407) (lf 675618010907705358) (lf 95118293049477)) (node (lf 1342130966965354506) (lf 1144027563506122819) (lf 15972810860) (lf 1342130966965354506)) (node (lf 59928820162629) (lf 8043618178033072422952) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255299691) (lf 1157559254720086038) (lf 8255299691) (lf 8255299691))) (node (node (lf 1243039678521868309) (lf 3293523) (lf 11006148628) (lf 1243039678521868309)) (node (lf 1482805) (lf 7896107262643771342864) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9371864822732938641460) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 13288128545) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952621706) (lf 3277179) (lf 134150485868566) (lf 981886983952621706)) (node (lf 138001394393243) (lf 9298113859841822457880) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 9372026971011221946454) (lf 16711885013) (lf 16711885013)) (node (lf 138004481663163) (lf 7748272096877392019464) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1188989886728896521) (lf 3211535) (lf 7748326142271943819276) (lf 1188989886728896521)) (node (lf 11678318759) (lf 963877533244899358) (lf 1098987168514752580) (lf 11678318759)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 2105567) (lf 1157560353694859278) (lf 2105567) (lf 2105567))) (node (node (lf 43433863536651) (lf 3326251) (lf 9076473702282449567758) (lf 43433863536651)) (node (lf 103365704188044) (lf 5829855753602429288464) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197523471) (lf 8855220876281263800364) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845393964) (lf 1157559254988521498) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 100066162573463) (lf 3514795) (lf 13288128532) (lf 100066162573463)) (node (lf 65424767508519) (lf 6420169582758764707864) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 8043681238323460374586) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 15570575464) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224602) (lf 878285499884830736) (lf 1044919782925172762) (lf 990895282853224602)) (node (lf 8389107741) (lf 8855148809891132719132) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 17247862817) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 738665110243147784) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900812294652559497) (lf 3211543) (lf 1098955282677530636) (lf 900812294652559497)) (node (lf 97318121824421) (lf 963877534318641198) (lf 134148204101700) (lf 97318121824421)) (node (lf 963883583378350274) (lf 8043600158137004769310) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1925315) (lf 270356) (lf 1925315) (lf 1925315))) (node (node (lf 783713206245908618) (lf 3440961) (lf 9076689875064563744782) (lf 783713206245908618)) (node (lf 131404458745999) (lf 7600761199080276983824) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998018190) (lf 9371873825534146887724) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507191861423) (lf 1071946878649925665) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 828750302635278472) (lf 3211631) (lf 130849266565140) (lf 828750302635278472)) (node (lf 105015642742935) (lf 7526983234382605828120) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 9372080998813587701818) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 16778272890) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550798350) (lf 702645109250031640) (lf 91270471270436) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 7379481341585722294300) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 17248092168) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 108860778528776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3440925) (lf 135249326424076) (lf 42333143965709)) (node (lf 6789194545579406164104) (lf 954870335869190202) (lf 1107994367904022598) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 8043708244528061857822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 1157515274254319638) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97316511015049) (lf 3342663) (lf 9076842997451894620174) (lf 97316511015049)) (node (lf 11879702701) (lf 8855148803294062952464) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9371783754641110941742) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 108862456250436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404224882845128286218) (lf 3211639) (lf 7748380190965030502422) (lf 10404224882845128286218)) (node (lf 16711622839) (lf 7379508360984463310872) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 9371927886321861476428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 1126035157578367094) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270353) (lf 963877532842246168) (lf 130852890460196) (lf 270353)) (node (lf 9371806279240076607646) (lf 8855274910680699322396) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 10805673996) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 9076842994153359736840) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 5682272791614206427148) (lf 1597579)) (node (lf 1026919682631073957) (lf 774706001822973982) (lf 127554489745446) (lf 1026919682631073957)) (node (lf 1548449) (lf 6420223629252828135454) (lf 1548449) (lf 1548449)) (node (lf 778273) (lf 9529729038) (lf 778273) (lf 778273))) (node (node (lf 7526974222789667537028) (lf 3309863) (lf 945833992576466958) (lf 7526974222789667537028)) (node (lf 7315234853) (lf 1144030862041055299) (lf 134156391448686) (lf 7315234853)) (node (lf 59929625468941) (lf 9371846801737359360040) (lf 59929625468941) (lf 59929625468941)) (node (lf 16779165931) (lf 738678859909857306) (lf 16779165931) (lf 16779165931))) (node (node (lf 30238650343447) (lf 3359063) (lf 91264028819476) (lf 30238650343447)) (node (lf 11363716799950966136868) (lf 9371846788543219826704) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 46734814781461) (lf 9372080995515052818484) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641074869) (lf 945864784204152902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069845) (lf 3416479) (lf 9002956946363166375958) (lf 51129237069845)) (node (lf 16845856923) (lf 6198817663272125448220) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 9372026973210245202010) (lf 16711884953) (lf 16711884953)) (node (lf 1135045110511911098) (lf 747672307484491784) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 110510650499205) (lf 3375377) (lf 90169349013516) (lf 110510650499205)) (node (lf 26940786663461) (lf 1116979577060089886) (lf 15570108484) (lf 26940786663461)) (node (lf 11953868503918762827842) (lf 6641611579735509680158) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105565) (lf 141297310679060) (lf 2105565) (lf 2105565))) (node (node (lf 9961593105863934074890) (lf 3359023) (lf 91268994875406) (lf 9961593105863934074890)) (node (lf 4228243495) (lf 7379382255796850196496) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967751) (lf 9150395803058917769260) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 90170758561828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117659959279767) (lf 3228003) (lf 14093533204) (lf 117659959279767)) (node (lf 11437512784544570728470) (lf 7600761203478323494936) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1761367) (lf 8043735281518988918842) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 1056876) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 17044242358287) (lf 878296495001272336) (lf 108861986488346) (lf 17044242358287)) (node (lf 16980091067) (lf 6346436651858344083484) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 88519813005320) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 747672309497905160) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 106507) (lf 3326231) (lf 7748524300655548481548) (lf 106507)) (node (lf 97318121824393) (lf 1144009971319988270) (lf 1108019656671526980) (lf 97318121824393)) (node (lf 1646665) (lf 7600896314765679738910) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 115454224113684) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310794) (lf 3547567) (lf 9530343438) (lf 927837191354310794)) (node (lf 1071961176731410574) (lf 9150287701274697891856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465169) (lf 9298140892434703007788) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 91264028819489) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454280) (lf 3375473) (lf 84672461881366) (lf 972878685320454280)) (node (lf 9076653869361651826838) (lf 8043492068447412797464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 9298113886230101524552) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 115455969345569) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031887) (lf 756688304778575896) (lf 1044925280483311652) (lf 105014032031887)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1125988426656464904) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824415) (lf 115457848393736) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9887797121270329483274) (lf 3359007) (lf 8781596011980690964492) (lf 9887797121270329483274)) (node (lf 8560118009301034123400) (lf 963880284506996808) (lf 9224471024023693590598) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 9150566932148176764958) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 10066599958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697043081) (lf 3490121) (lf 1125977980356362254) (lf 114908697043081)) (node (lf 11879686313) (lf 7379472327789397770256) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 9371846805035894243374) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731607728) (lf 1056836) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 3309943) (lf 10066886678) (lf 102815008792731)) (node (lf 12416524441) (lf 9371765728147973521432) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 7305541231908302716936) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 1143997876692082712) (lf 8781695104366632828964) (lf 1319057)) (node (lf 516129) (lf 7527172387765978988572) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 88520082161676) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 9003083039456151584776) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 11074117765) (lf 3211529) (lf 82472767504396) (lf 11074117765)) (node (lf 1368103) (lf 819741998096760862) (lf 135251071254566) (lf 1368103)) (node (lf 2105529) (lf 7895963155152276619294) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 1157552657113350158) (lf 729169) (lf 729169))) (node (node (lf 7527046286980976582788) (lf 3457321) (lf 1107963581577723918) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 1135039055815114819) (lf 137455329034356) (lf 59926403915789)) (node (lf 120960239378572) (lf 9298140890235679752232) (lf 120960239378572) (lf 120960239378572)) (node (lf 59930564993069) (lf 891797393312587802) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1252030385236410391) (lf 3391835) (lf 1098969576328445972) (lf 1252030385236410391)) (node (lf 16443187381) (lf 9298113855443775946768) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045589) (lf 9371873831031705026614) (lf 64327672045589) (lf 64327672045589)) (node (lf 134705544077493) (lf 108862456561734) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 3359103) (lf 1107967979624955926) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 6715326497336932417564) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 9298276037806919712880) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 1044909887320129544) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 92919001391241) (lf 3490065) (lf 91268860657676) (lf 92919001391241)) (node (lf 31338833174537) (lf 954870334929666092) (lf 16509747268) (lf 31338833174537)) (node (lf 1630279) (lf 7822203200455068467230) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 141298250317844) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 3424565) (lf 1044913185855406094) (lf 113809185431691)) (node (lf 61026049777679) (lf 8855121781696298680336) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 7527172396562072010796) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503584177088541573166) (lf 11007172644) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 48929945346057) (lf 3178857) (lf 16375513108) (lf 48929945346057)) (node (lf 101717107859607) (lf 9297861658262689251352) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 8855419042361449857082) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672183) (lf 15972966510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 900799095143686160) (lf 10335649818) (lf 52228882915343)) (node (lf 12684992669) (lf 6862963500321660567580) (lf 12684992669) (lf 12684992669)) (node (lf 1126020867820241050) (lf 738678858701897736) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 69827243729007) (lf 891787497708224520) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9597722763) (lf 3490073) (lf 9002902897670079692812) (lf 9597722763)) (node (lf 128104447402121) (lf 954863182198366262) (lf 130855172161606) (lf 128104447402121)) (node (lf 40136939708425) (lf 8855274911780210950174) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 17247862804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82208726765350394861289480) (lf 3260741) (lf 137448483930126) (lf 82208726765350394861289480)) (node (lf 3288719401) (lf 6420178585559972954128) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 9298276000423524368428) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788145326) (lf 11141390374) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50029859676187) (lf 3482023) (lf 90170020102166) (lf 50029859676187)) (node (lf 3825639449) (lf 9371657641756916432920) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 9298276015816687157320) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 141302814310504) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191075032088930599054) (lf 783709902542848024) (lf 1125990074983940132) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 8043600157037493141532) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 141296639574028) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 134149546344456) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 112709673787531) (lf 3490079) (lf 8781695091172493295628) (lf 112709673787531)) (node (lf 7181033517) (lf 963882483530252364) (lf 134154512400466) (lf 7181033517)) (node (lf 128107668906121) (lf 9372026940224896368670) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621449384) (lf 945838390623084566) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7674638256168252850316) (lf 3359055) (lf 891795194289242132) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 7379481334988652527632) (lf 16174686377) (lf 16174686377)) (node (lf 1522263958689046594) (lf 9371909855430677545006) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867061) (lf 141302814277700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073885339) (lf 3424633) (lf 1098960780235669526) (lf 120409073885339)) (node (lf 4094124059) (lf 7527172385566955733016) (lf 4094124059) (lf 4094124059)) (node (lf 8120901705) (lf 9298276019115222040654) (lf 8120901705) (lf 8120901705)) (node (lf 13946306040904549089338) (lf 630578721870413832) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 160532187643941) (lf 837755297094647836) (lf 1125990074984267812) (lf 160532187643941)) (node (lf 499745) (lf 9371864809538799108124) (lf 499745) (lf 499745)) (node (lf 14967070927) (lf 1157559254048997388) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 6051171644292049518604) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 40133852274697) (lf 3178765) (lf 9224047653772882788364) (lf 40133852274697)) (node (lf 161631833489447) (lf 900827138461597726) (lf 945864778902454340) (lf 161631833489447)) (node (lf 9445588753034933305504) (lf 7379472335485979164702) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1157555955648282638) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3195179) (lf 8559964868217642598414) (lf 43432789811215)) (node (lf 846773498580074636) (lf 1135043453861691459) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378572) (lf 9372080988917983051816) (lf 120960239378572) (lf 120960239378572)) (node (lf 68726792233005) (lf 17248239642) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 3408225) (lf 127550328700948) (lf 1252047979033116695)) (node (lf 134702591025317) (lf 9372080975723843518480) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 9298239977124063477814) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027413064843444) (lf 1126008769299300422) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 121508719730843) (lf 3473791) (lf 747682205102555162) (lf 121508719730843)) (node (lf 4094074909) (lf 7600770212876601507868) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 88520216551438) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 82472499068936) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 756688309946753156) (lf 3277077) (lf 9395798028) (lf 756688309946753156)) (node (lf 57727112224777) (lf 878301994572759086) (lf 1071984262045827140) (lf 57727112224777)) (node (lf 1468216364308684866) (lf 7600869293167915466782) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876611) (lf 4563673108) (lf 876611) (lf 876611))) (node (node (lf 96217938911371) (lf 3522875) (lf 108861181181966) (lf 96217938911371)) (node (lf 131403519221903) (lf 6346382602065745772560) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480378695822) (lf 9150503889449974857772) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507192090831) (lf 1044925284308811812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84628054252200188107194376) (lf 3342697) (lf 1071984262045827092) (lf 84628054252200188107194376)) (node (lf 16577454263) (lf 6420178589958019465240) (lf 16577454263) (lf 16577454263)) (node (lf 65427317907479) (lf 9298239979323086733370) (lf 65427317907479) (lf 65427317907479)) (node (lf 139654621749430) (lf 17248977012) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 52231030431767) (lf 963877532305375248) (lf 137449289236506) (lf 52231030431767)) (node (lf 4228341815) (lf 8855211860285916020764) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1157533965012746248) (lf 6241869901) (lf 6241869901)) (node (lf 69826975227999) (lf 1071931485487398920) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1155085) (lf 3277083) (lf 127552744914956) (lf 1155085)) (node (lf 128105521160357) (lf 1135007169977540662) (lf 1044943972449714246) (lf 128105521160357)) (node (lf 57730333745221) (lf 8043681222930297585694) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361844068098088) (lf 141303753916436) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849055752) (lf 3211591) (lf 9002956941965119864846) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 7526983229984559317008) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 9150404811357684154414) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991999184944) (lf 141298385125414) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 32437673615371) (lf 3277173) (lf 9224110709665224228886) (lf 32437673615371)) (node (lf 8120639513) (lf 7527046284777389129752) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 9298086866831360507980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 141303619682412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1318945) (lf 878304192119652376) (lf 8781541981979301953572) (lf 1318945)) (node (lf 17114325175) (lf 7600896313666168111132) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 76970377617420) (lf 16980353181) (lf 16980353181)) (node (lf 9445881518900173848766) (lf 945830695786921992) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 95117487743109) (lf 3227941) (lf 1125976880844734476) (lf 95117487743109)) (node (lf 7181033483) (lf 1144026463994478659) (lf 130857453863016) (lf 7181033483)) (node (lf 1044953874296258696) (lf 8855211866882985787432) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 88520753250326) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 3162451) (lf 1107967979624251412) (lf 46731190542357)) (node (lf 12483739828) (lf 9371765723749927010320) (lf 12483739828) (lf 12483739828)) (node (lf 981902380739748034) (lf 9372062977818008420398) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407239156768820) (lf 141303619682372) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 837756402579759242) (lf 3539321) (lf 115458787917846) (lf 837756402579759242)) (node (lf 8254873627) (lf 9298059816646293913624) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 9372062998708729348180) (lf 14564384969) (lf 14564384969)) (node (lf 139105067032763) (lf 5534662808028219293704) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905692598437) (lf 927848736091652124) (lf 945847186716393510) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 8855419025868775440412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 725162012908371982) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 8559928838321111941132) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 17314627594) (lf 3416479) (lf 1098955282677137420) (lf 17314627594)) (node (lf 125906229502117) (lf 1080949679992627228) (lf 7748524314949199642662) (lf 125906229502117)) (node (lf 2105535) (lf 9372026939125384740892) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 78069889245198) (lf 778333) (lf 778333))) (node (node (lf 112710479093893) (lf 3211559) (lf 78069889138702) (lf 112710479093893)) (node (lf 1342130966965370890) (lf 963886881576763476) (lf 16375513196) (lf 1342130966965370890)) (node (lf 59929625468997) (lf 9297996775047603634216) (lf 59929625468997) (lf 59929625468997)) (node (lf 909419) (lf 1157560354231730198) (lf 909419) (lf 909419))) (node (node (lf 1243039680132481045) (lf 3342675) (lf 1071946878649925652) (lf 1243039680132481045)) (node (lf 64325255864341) (lf 8043681215233716191248) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369477) (lf 8855419039062914973748) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 13288874054) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 3342715) (lf 135249997512726) (lf 1286173)) (node (lf 12819325083) (lf 9298239960631389061144) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 9372081014206750490710) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663447770) (lf 8559928836122088685576) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 1188989886728962057) (lf 3244303) (lf 9224065668171392303116) (lf 1188989886728962057)) (node (lf 12215189671) (lf 981871586225709086) (lf 1107994367903711300) (lf 12215189671)) (node (lf 1630403) (lf 8043555122140730982430) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 1125988427059118094) (lf 1826977) (lf 1826977))) (node (node (lf 43433863667727) (lf 3375405) (lf 84671925010446) (lf 43433863667727)) (node (lf 846773498580074636) (lf 6346364587667236257808) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920488879407095878) (lf 9297942734051098345516) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1957999) (lf 1157562553523453978) (lf 1957999) (lf 1957999))) (node (node (lf 117658348617879) (lf 3539297) (lf 1098987168514752532) (lf 117658348617879)) (node (lf 65425170161703) (lf 6641530511643681980440) (lf 65425170161703) (lf 65425170161703)) (node (lf 134154915848402) (lf 8043699252721969889338) (lf 134154915848402) (lf 134154915848402)) (node (lf 66528440148023) (lf 17248878696) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939724) (lf 878287698908119056) (lf 84669643653146) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 9150296715071022415900) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139035) (lf 137449759055994) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 90169080578056) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1138699) (lf 3227927) (lf 1107962482066489356) (lf 1138699)) (node (lf 101716168335525) (lf 981891932828155950) (lf 135247849947204) (lf 101716168335525)) (node (lf 113263121064130) (lf 9371765731446508404766) (lf 113263121064130) (lf 113263121064130)) (node (lf 15705342146) (lf 1318932) (lf 15705342146) (lf 15705342146))) (node (node (lf 927828394321764490) (lf 3473729) (lf 9224263827654508593166) (lf 927828394321764490)) (node (lf 855780697969049742) (lf 7822122127965194256400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 9150539918246993887276) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 1071946882073083940) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972865490711134344) (lf 3244399) (lf 134148204101652) (lf 972865490711134344)) (node (lf 135802505322663) (lf 7600770210677578252312) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 9371864833728054919240) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 17249026170) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550765582) (lf 878287699444989976) (lf 9076545771971115532324) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 7527055294175667142684) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1157552656710696968) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 891787500258377736) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217707533) (lf 3473693) (lf 137448349712396) (lf 42334217707533)) (node (lf 8560118009301034123428) (lf 963877535123947578) (lf 1126008766681940038) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 8043735266125826129950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 747686058896179222) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059465) (lf 3408201) (lf 9224416950041839468558) (lf 114908697059465)) (node (lf 11879702697) (lf 9297870661063897497616) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 7600959373956556062766) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 141300532297796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426366930954) (lf 3228023) (lf 8781397859094644441110) (lf 10404369013426366930954)) (node (lf 12416622761) (lf 7822230218754297856024) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 9150666036628746534988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 5239505895649074839560) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 981891931351760920) (lf 134151425392676) (lf 1319071)) (node (lf 516157) (lf 9150422815860589019164) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 9396297740) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 9224416946743304585224) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 13020250244) (lf 3547567) (lf 6051207673089068548108) (lf 13020250244)) (node (lf 1026915284316102788) (lf 878296495940796446) (lf 11140956198) (lf 1026915284316102788)) (node (lf 2105533) (lf 6862945487022662680606) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 10805690382) (lf 761945) (lf 761945))) (node (node (lf 7527046280383705464964) (lf 3326247) (lf 1044913185855012878) (lf 7527046280383705464964)) (node (lf 4094009357) (lf 981902379597906006) (lf 135255903092846) (lf 4094009357)) (node (lf 12249124504285802504260) (lf 8855355982071061905448) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930667) (lf 747686059164614682) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47830836387863) (lf 3424599) (lf 11140382740) (lf 47830836387863)) (node (lf 11363716799950966136852) (lf 7600977371862391160848) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158293) (lf 8043618185729653817398) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1044943972181000225) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537051025421) (lf 3473789) (lf 8781695096670051434518) (lf 33537051025421)) (node (lf 1126004373065261210) (lf 6346391615862070296604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 9298276025712291807322) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052309766652090) (lf 74771354255368) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 92919001325701) (lf 3408145) (lf 8781388846397831544844) (lf 92919001325701)) (node (lf 31338833174565) (lf 1134993975838007326) (lf 884804) (lf 31338833174565)) (node (lf 1459208065542299714) (lf 6862972508620426952734) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810593) (lf 88521021014036) (lf 1810593) (lf 1810593))) (node (node (lf 9961593105864873598986) (lf 3457327) (lf 891790796243107854) (lf 9961593105864873598986)) (node (lf 3154436111) (lf 7600743184681767469072) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 9297969755648862617644) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 891802890870751265) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 3260771) (lf 15570108436) (lf 1253401)) (node (lf 12416639143) (lf 7895909108658213191704) (lf 12416639143) (lf 12416639143)) (node (lf 48934106587207) (lf 8855392020763685584954) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684412239320891446) (lf 2105452) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696870935) (lf 878297594512916496) (lf 9224263834251578359834) (lf 34636696870935)) (node (lf 12685058221) (lf 6862945485923151052828) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051474) (lf 141296371138568) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153060609606779068) (lf 91268592222216) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1812062219) (lf 3408153) (lf 8560181039900245147660) (lf 1812062219)) (node (lf 128104984289447) (lf 963877534721294388) (lf 115462009143366) (lf 128104984289447)) (node (lf 44535120453701) (lf 7822257243650597011486) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155989721252) (lf 141301337702420) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 1187857) (lf 3178821) (lf 130851414065166) (lf 1187857)) (node (lf 8781505959783715618958) (lf 9371648630159615164432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 9150666019036560490540) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374734) (lf 91270270189606) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269787) (lf 3408241) (lf 6125057705276382412822) (lf 1269787)) (node (lf 1515577) (lf 8855148807692109463576) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 9150548940839411433544) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 1098993765584617505) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 878294296514854936) (lf 1071946878650187812) (lf 122606218076303)) (node (lf 8523341855) (lf 8043591149838238384156) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 639588115115261964) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824383) (lf 127552476479496) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9887797121271134789642) (lf 3408159) (lf 9002956940865608237068) (lf 9887797121271134789642)) (node (lf 8560118009301034107016) (lf 1080973874818842696) (lf 127557442535506) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 9298140884738121613342) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 10805755926) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559497) (lf 3539273) (lf 9003083042754686468110) (lf 114910844559497)) (node (lf 11879686289) (lf 7600833256674315042832) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9298077843139431333934) (lf 1728595) (lf 1728595)) (node (lf 1153054011328954544) (lf 2105412) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120407194837147) (lf 3342711) (lf 945838390623371286) (lf 120407194837147)) (node (lf 16711622825) (lf 7379535382582227583000) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 9372062994310682837068) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 76974940848136) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1351717) (lf 711654507528044572) (lf 9076843009546522525732) (lf 1351717)) (node (lf 1056831) (lf 8043681221830785957916) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 141296640294924) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 9224470989938833129480) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 90169349832837) (lf 3260681) (lf 7748308127873434304524) (lf 90169349832837)) (node (lf 30239724216359) (lf 837756396606275614) (lf 137450094542886) (lf 30239724216359)) (node (lf 1450145) (lf 8043537107742221467678) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 78072573599758) (lf 1056857) (lf 1056857))) (node (node (lf 1171471) (lf 3506473) (lf 675618013994729486) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 1135039060579942512) (lf 137455463252086) (lf 90673421238059478307602444)) (node (lf 13960323212) (lf 9371927866530652176424) (lf 13960323212) (lf 13960323212)) (node (lf 68727060930637) (lf 10335035418) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047977422454807) (lf 3490139) (lf 1125991174495322132) (lf 1252047977422454807)) (node (lf 12685058213) (lf 9298239956233342550032) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 7896161326730020814902) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 141300532609094) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663781805736230924) (lf 3383707) (lf 9003083047152732979222) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 6862900449926877265948) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 9372063014101892137072) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732019293) (lf 74774038609928) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110511187435657) (lf 3522833) (lf 8560036924712169029644) (lf 110511187435657)) (node (lf 57727112241161) (lf 963877534184423468) (lf 16778215492) (lf 57727112241161)) (node (lf 47834058006599) (lf 8043564129339985739806) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 91270269943828) (lf 2105553) (lf 2105553))) (node (node (lf 96217938927759) (lf 3359031) (lf 1071934784022282254) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 9297843639466133225488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 8855337969871575646252) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666798638) (lf 11006910500) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 31337759285257) (lf 3211625) (lf 16509747220) (lf 31337759285257)) (node (lf 135802102669479) (lf 9371648634557661675544) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 9150566947541339553850) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 17248927854) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 900827137522073616) (lf 130852219371546) (lf 52231030431771)) (node (lf 16980091053) (lf 7379472334386467536924) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868826) (lf 88519813398536) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 69827243728991) (lf 9127362568) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 10403029131) (lf 3522841) (lf 9076689873965052117004) (lf 10403029131)) (node (lf 97318121808009) (lf 954870335600754742) (lf 134153707094086) (lf 97318121808009)) (node (lf 57729259986953) (lf 9150422816960100646942) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 130852689133588) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907356971112272592904) (lf 3293509) (lf 8560235084195285319694) (lf 82209907356971112272592904)) (node (lf 3288719377) (lf 6641539514444890226704) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 9372080991117006307372) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696787118) (lf 17248337958) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 32437539397643) (lf 3506545) (lf 8560027923010472411158) (lf 32437539397643)) (node (lf 8120639541) (lf 7379454317788934766616) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9372062992111659581512) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456473) (lf 1157559260223012968) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104918) (lf 878297595049787416) (lf 108862657576996) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 9371765730346996776988) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 738667307118895116) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 135249057988616) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 95118293049483) (lf 3522847) (lf 9003056020057410568204) (lf 95118293049483)) (node (lf 3959791627) (lf 981896882039767116) (lf 135254024044626) (lf 3959791627)) (node (lf 1044953874766045382) (lf 9298275992726942973982) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1080992018976014504) (lf 1044917583901630486) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7674638256168252850312) (lf 3440975) (lf 10066509844) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 7527055287578597376016) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157712302146) (lf 8855419035764380090414) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528305913909) (lf 10805411908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008776331) (lf 3449251) (lf 1107967979624628246) (lf 102815008776331)) (node (lf 67624059232283) (lf 7822320290746845429784) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 9372081009808703979598) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140459) (lf 8781280757807751200776) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 160532187676709) (lf 878304192388087836) (lf 9224443983734231646244) (lf 160532187676709)) (node (lf 466993) (lf 8043708243428550230044) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 88520215658510) (lf 17114587355) (lf 17114587355)) (node (lf 3219847) (lf 639588117464072204) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 40134926082057) (lf 3244301) (lf 693631312992616460) (lf 40134926082057)) (node (lf 161631833538599) (lf 918821190502998046) (lf 1044943972181000260) (lf 161631833538599)) (node (lf 1597507) (lf 7527046288075924013086) (lf 1597507) (lf 1597507)) (node (lf 1827037) (lf 1098966829294845966) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3244331) (lf 675618016679084046) (lf 43433863553039)) (node (lf 103365905588388) (lf 1144052852273938499) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 7527055302971760164908) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 945844442769276954) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 100615985504407) (lf 3440993) (lf 7248314388) (lf 100615985504407)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 9372026953419035902006) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041811574325428) (lf 14093533217) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 121508719730829) (lf 3506559) (lf 91269800181786) (lf 121508719730829)) (node (lf 8389107765) (lf 7822131141761518780444) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185298) (lf 10805583892) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 114852675792889672658419772) (lf 7748308125674411048968) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 900803498022609028) (lf 3293461) (lf 1044912086343778316) (lf 900803498022609028)) (node (lf 89462576903014139050622984) (lf 927848737299611694) (lf 1108013059601662020) (lf 89462576903014139050622984)) (node (lf 1468220762355195970) (lf 7896017198347805163550) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 23757406274) (lf 10805084180) (lf 23757406274) (lf 23757406274))) (node (node (lf 113810124955787) (lf 3350935) (lf 8560181040999756775438) (lf 113810124955787)) (node (lf 105015105872015) (lf 6420169578360718196752) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 9371864818334892130348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192090799) (lf 1157552658589745188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462601) (lf 3178861) (lf 1099005860212703252) (lf 101715094462601)) (node (lf 12282290327) (lf 6641539518842936737816) (lf 12282290327) (lf 12282290327)) (node (lf 65426780905495) (lf 9372026955618059157562) (lf 65426780905495) (lf 65426780905495)) (node (lf 136356019486902) (lf 17248993398) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 86440483642843358226989070) (lf 981891930814890000) (lf 1098962979259252762) (lf 86440483642843358226989070)) (node (lf 4228341807) (lf 9297933718055750565916) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 9127075848) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227967) (lf 1098953083654275080) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 42333143932939) (lf 3293467) (lf 9396125708) (lf 42333143932939)) (node (lf 128104447385737) (lf 1144014369366499382) (lf 8781695123058330501190) (lf 128104447385737)) (node (lf 48933166948361) (lf 7600977379558972555294) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551554600) (lf 1157509776696098838) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 79724190736521) (lf 3227975) (lf 9076743918260092289038) (lf 79724190736521)) (node (lf 3288670225) (lf 7822131135164449013776) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 7822257252446690033710) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991998988336) (lf 1157555957258895398) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50029859659787) (lf 3309941) (lf 747680006079299606) (lf 50029859659787)) (node (lf 12416639157) (lf 8855211858086892765208) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 8855401037858544992332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360888) (lf 137449758998636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270367) (lf 900803493190197272) (lf 115459727441956) (lf 270367)) (node (lf 12819226783) (lf 7822257242551085383708) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 88520081833996) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 8781596009781667708936) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95118293082253) (lf 3260709) (lf 9003083041655174840332) (lf 95118293082253)) (node (lf 1342104577880981514) (lf 1144026468625399884) (lf 134155988795496) (lf 1342104577880981514)) (node (lf 8560262142083443769480) (lf 7379508369780556333096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 141297311383574) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 3195219) (lf 10334978068) (lf 46732801155093)) (node (lf 1491124) (lf 8043618164838932889616) (lf 1491124) (lf 1491124)) (node (lf 117661972979906) (lf 9372080992216517935150) (lf 117661972979906) (lf 117661972979906)) (node (lf 1675405039931916340) (lf 135250735710276) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981871590655615114) (lf 3187075) (lf 127553416003606) (lf 981871590655615114)) (node (lf 11585104751533025091610) (lf 9371846792941266337816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 9372081013107238862932) (lf 16711885015) (lf 16711885015)) (node (lf 140204578791643) (lf 639585918440816648) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 99517145063557) (lf 954870333855924252) (lf 1044926379994939430) (lf 99517145063557)) (node (lf 1564861) (lf 9150566931048665137180) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 725164211931660302) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 9076437672385918910476) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 1107962482066096140) (lf 1138821)) (node (lf 125906229436549) (lf 1134992876326379548) (lf 9076689888258703278118) (lf 125906229436549)) (node (lf 1548473) (lf 9372080982320913285148) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 891790796242821134) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3227943) (lf 891790796242714638) (lf 112711552835717)) (node (lf 1417261) (lf 981901280086278228) (lf 16509747308) (lf 1417261)) (node (lf 51132458639373) (lf 9371783751342576058408) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007723) (lf 1125988427595989014) (lf 1007723) (lf 1007723))) (node (node (lf 1243039680132513813) (lf 3391829) (lf 1107975676205760532) (lf 1243039680132513813)) (node (lf 64325524299797) (lf 9150485859658302554128) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995625029) (lf 9298239976024551850036) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 13288611910) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15944730714125) (lf 3375485) (lf 137449020801046) (lf 15944730714125)) (node (lf 16845889723) (lf 9372026936926361485336) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 9150666044325327929434) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663447738) (lf 639585921125171208) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 84122371432581) (lf 3260687) (lf 738667309266403340) (lf 84122371432581)) (node (lf 12215238823) (lf 981891931754414110) (lf 1126008766681628740) (lf 12215238823)) (node (lf 1728707) (lf 8855211861385427648542) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 1157562552718147598) (lf 1810649) (lf 1810649))) (node (node (lf 9961448981879765196810) (lf 3391789) (lf 8781343811501069385742) (lf 9961448981879765196810)) (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095822) (lf 9371729710346070769708) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826572574827) (lf 747687708901818404) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117659959230615) (lf 3162467) (lf 1107994367903711252) (lf 117659959230615)) (node (lf 65424633159703) (lf 6862891440528599253016) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184283858) (lf 9371864826031473524794) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826975031351) (lf 884769) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282853224588) (lf 711647910458277904) (lf 1107970178647883802) (lf 990895282853224588)) (node (lf 12685107373) (lf 9297870667660967264284) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 725156514947497992) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245757) (lf 8781388844198808289288) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1006739467) (lf 3277079) (lf 1125976880844406796) (lf 1006739467)) (node (lf 92919941079177) (lf 1080959575597277230) (lf 137447141638212) (lf 92919941079177)) (node (lf 117661167575234) (lf 7379535385880762466334) (lf 117661167575234) (lf 117661167575234)) (node (lf 16443580645) (lf 1056788) (lf 16443580645) (lf 16443580645))) (node (node (lf 927837190414786698) (lf 3506497) (lf 115458251046926) (lf 927837190414786698)) (node (lf 1071961176731410598) (lf 7895909104260166680592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 9298113870836938735660) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 1157559255659610148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878685320454294) (lf 3285391) (lf 1099009158747635732) (lf 972878685320454294)) (node (lf 135802505322647) (lf 7822131139562495524888) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 8855365006862502707272) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 1044950569250865185) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421577519247) (lf 711652308504789016) (lf 891802890871013412) (lf 87421577519247)) (node (lf 8523341879) (lf 7600842270470639566876) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 141296371859464) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 8781541966586139164680) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217805837) (lf 3490077) (lf 8560235083095773691916) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 981886979388497978) (lf 9224444002425929318470) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 8043744273325080887326) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 88520752922646) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559503) (lf 3424585) (lf 1071934784022609934) (lf 114910844559503)) (node (lf 11879702673) (lf 7379454313390888255504) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 8855337970971087274030) (lf 14027399313) (lf 14027399313)) (node (lf 132506789224625) (lf 557089) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404369013426501148682) (lf 3252619) (lf 9076545764274534137878) (lf 10404369013426501148682)) (node (lf 12416622745) (lf 7379517368183718068248) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 9298239989218691383372) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 630578715964833800) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319069) (lf 1080947480969371672) (lf 135250937036836) (lf 1319069)) (node (lf 516153) (lf 9297996768450533867548) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 17248124940) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 1098953083654602760) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 9463472261) (lf 3383707) (lf 675616914483101708) (lf 9463472261)) (node (lf 1026919682362613892) (lf 878297595452440606) (lf 130853024677926) (lf 1026919682362613892)) (node (lf 1515697) (lf 7379454321087469649950) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 9530515470) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582794) (lf 3375401) (lf 78072573493262) (lf 7527046286980976582794)) (node (lf 7315234829) (lf 1080981571400237142) (lf 137454926381166) (lf 7315234829)) (node (lf 12249124504285802504204) (lf 9298077839840896450600) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792478797) (lf 1157516374034399258) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832447000599) (lf 3539287) (lf 945847186716147732) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 7822338300747308433424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 9371846809433940754486) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 1157552660871446598) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237069837) (lf 3506557) (lf 9076843001849941131286) (lf 51129237069837)) (node (lf 1548349) (lf 6420178592157042720796) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 891787497707831304) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187370117) (lf 3440913) (lf 9224110704167666089996) (lf 110511187370117)) (node (lf 22542605918217) (lf 954870334661230632) (lf 15972810820) (lf 22542605918217)) (node (lf 1459212463588810818) (lf 7379481342685233922078) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1777873) (lf 141297579147284) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365067) (lf 3506479) (lf 9530015758) (lf 87420906365067)) (node (lf 7449468967) (lf 7895891089861657165840) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 8855256905078282829868) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 891802896977936420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13745439023113) (lf 3309923) (lf 884756) (lf 13745439023113)) (node (lf 12416639127) (lf 8043483061248158040088) (lf 12416639127) (lf 12416639127)) (node (lf 65426915254343) (lf 8043744288718243676218) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684415537855774774) (lf 15972810785) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882915351) (lf 819734301515366416) (lf 115459056353306) (lf 52228882915351)) (node (lf 12685058205) (lf 7379454319987958022172) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 725162012505718792) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153060609204125884) (lf 8560036922513145774088) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 122891) (lf 3424537) (lf 891789699281633292) (lf 122891)) (node (lf 101716168335497) (lf 837769590745808950) (lf 127556637229126) (lf 101716168335497)) (node (lf 48933166964805) (lf 7896044219945569435678) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 141302814277652) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3195205) (lf 134149948997646) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 6198817656675055681552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 9298239971626505338924) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374702) (lf 891803990382395425) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 17044376608779) (lf 3441009) (lf 738672806824542230) (lf 17044376608779)) (node (lf 3825655833) (lf 9150296712871999160344) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 9298239987019668127816) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 1108000967859552338) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 105014031999119) (lf 774702703288090648) (lf 1098968476817063972) (lf 105014031999119)) (node (lf 12819325111) (lf 6863008536317934354460) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 725157614727577612) (lf 16980353243) (lf 16980353243)) (node (lf 140204310388927) (lf 9127690248) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 86321394720907) (lf 3440927) (lf 9076743917160580661260) (lf 86321394720907)) (node (lf 3959808045) (lf 1144024264971190339) (lf 14093746258) (lf 3959808045)) (node (lf 128106595147913) (lf 9371927861033094037534) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 10067386390) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6493974569610265067656) (lf 3391821) (lf 9076870019049658892302) (lf 6493974569610265067656)) (node (lf 16174686381) (lf 8855211853688846254096) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 9298086850338686091310) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 115454224400417) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558603) (lf 3375481) (lf 82470620397590) (lf 102814874558603)) (node (lf 16711622809) (lf 7822257240352062128152) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9372081008709192351820) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 7748263089678137262088) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 878288799225069596) (lf 9224416962136467374116) (lf 29140078370853)) (node (lf 499769) (lf 7822338307344378200092) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 1071933684510367756) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 5534662810227242549260) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1122313) (lf 3293449) (lf 9002686724887965515788) (lf 1122313)) (node (lf 1324087980348211239) (lf 878304192522305566) (lf 9002956955159259398182) (lf 1324087980348211239)) (node (lf 2105521) (lf 6420241643651337650206) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 88520216379406) (lf 729121) (lf 729121))) (node (node (lf 17043571204107) (lf 3522857) (lf 82472901722126) (lf 17043571204107)) (node (lf 97318390243469) (lf 1144046255204073539) (lf 1044950569519480914) (lf 97318390243469)) (node (lf 120960239378572) (lf 9298239969427482083368) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727060930605) (lf 10805788698) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047979033067543) (lf 3318163) (lf 108856349327380) (lf 1252047979033067543)) (node (lf 16443220149) (lf 9372026932528314974224) (lf 16443220149) (lf 16443220149)) (node (lf 102762089264516544363790356) (lf 9371900852629469298742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135043461982748852) (lf 1107994370789785670) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 103914386186381) (lf 3408255) (lf 9224470997635414523926) (lf 103914386186381)) (node (lf 8389107771) (lf 7379409283991684235292) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 9372081028500401651824) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 6051207670890045292552) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110512261177481) (lf 3178773) (lf 9002758782482003574796) (lf 110512261177481)) (node (lf 26940786647049) (lf 1144008871808360492) (lf 115455969345604) (lf 26940786647049)) (node (lf 12027664488512367419458) (lf 6862999530218191224862) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1712289) (lf 91268122460180) (lf 1712289) (lf 1712289))) (node (node (lf 113810124972175) (lf 3506487) (lf 1098956382189158414) (lf 113810124972175)) (node (lf 97318524477583) (lf 5829873768000938803216) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 7600977387255553949740) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503584176538449985582) (lf 17248321572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 84628054252200188107210772) (lf 3260777) (lf 16778215444) (lf 84628054252200188107210772)) (node (lf 12819292327) (lf 6198817661073102192664) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 9298140900131284402234) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 16375513121) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 918813493921603600) (lf 134150754304026) (lf 34636696838159)) (node (lf 16980091037) (lf 7527046286976412385308) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 141296371531784) (lf 1810525) (lf 1810525)) (node (lf 69827243728959) (lf 1044909887320522760) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 10403045515) (lf 3195163) (lf 9224263826554996965388) (lf 10403045515)) (node (lf 128104984289445) (lf 963877534855512118) (lf 135253218738246) (lf 128104984289445)) (node (lf 57729796874309) (lf 9297996769550045495326) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 134148203487252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3342661) (lf 945833994321805326) (lf 82209907429036952849072140)) (node (lf 7583703087) (lf 6862900443329807499280) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 7379508373079091216430) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 1044926383820439590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029725442059) (lf 3539313) (lf 8781388851895389683734) (lf 50029725442059)) (node (lf 3825541145) (lf 6420241640352802766872) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 9372081006510169096264) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456441) (lf 1126027460996972648) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104910) (lf 878300893584719896) (lf 7748524313849688014884) (lf 8191210140627843104910)) (node (lf 12819292335) (lf 7379535384781250838556) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 738678858970333196) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 137448081276936) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112710479093899) (lf 3178789) (lf 9076842996352382992396) (lf 112710479093899)) (node (lf 7181017099) (lf 1080976068271767619) (lf 137453047332946) (lf 7181017099)) (node (lf 972891882211819656) (lf 9372080983420424912926) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117020815994978472) (lf 1044923634303172630) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7674638256168252833928) (lf 3457359) (lf 945838390622994452) (lf 7674638256168252833928)) (node (lf 12550856885) (lf 7379508356586416799760) (lf 12550856885) (lf 12550856885)) (node (lf 1522266157846519874) (lf 9298239972726016966702) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727329169461) (lf 17247862852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 3473785) (lf 1125982378402545686) (lf 120409073901723)) (node (lf 4228341787) (lf 8043681219631762702360) (lf 4228341787) (lf 4228341787)) (node (lf 8120901657) (lf 9298239993616737894484) (lf 8120901657) (lf 8120901657)) (node (lf 139105067163867) (lf 9224002615577585745928) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 99517413531813) (lf 900827138327379996) (lf 9076897052742051069988) (lf 99517413531813)) (node (lf 466977) (lf 8043735265026314502172) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 141296773791758) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 78074720927756) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1188972293469110281) (lf 3293453) (lf 7305604284502109274124) (lf 1188972293469110281)) (node (lf 100617059377319) (lf 918841536971112478) (lf 108858899480644) (lf 100617059377319)) (node (lf 565315) (lf 7600833264370896437278) (lf 565315) (lf 565315)) (node (lf 1827033) (lf 1157559254183215118) (lf 1827033) (lf 1827033))) (node (node (lf 25840603750411) (lf 3260715) (lf 8781325797102559870990) (lf 25840603750411)) (node (lf 96768634421388) (lf 1144052856904466556) (lf 96768634421388) (lf 96768634421388)) (node (lf 61029271330887) (lf 7600842279266732589100) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788193594314407980) (lf 1157552657918656538) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 118209782161559) (lf 3473761) (lf 130849266237460) (lf 118209782161559)) (node (lf 1098981675520925860) (lf 6198808653873847435288) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 9372062982216054931510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 14094180434) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413228684) (lf 3539327) (lf 891797393312874522) (lf 846764701413228684)) (node (lf 4094009373) (lf 7895918118056491204636) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185242) (lf 2105377) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792889672658288700) (lf 693629113969360904) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900812294115631236) (lf 3326229) (lf 76973062258700) (lf 900812294115631236)) (node (lf 89464347826477860678582280) (lf 954870335063883822) (lf 1126027458379579460) (lf 89464347826477860678582280)) (node (lf 1468220762757849154) (lf 8043591150937750011934) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1925349) (lf 17247535124) (lf 1925349) (lf 1925349))) (node (node (lf 113811198697611) (lf 3375425) (lf 891790798793261070) (lf 113811198697611)) (node (lf 131404458746023) (lf 6862891436130552741904) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065200782) (lf 8855364991469339918380) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140203907735759) (lf 90167201529889) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119307280507017) (lf 3244397) (lf 1108013059601661972) (lf 119307280507017)) (node (lf 16577388711) (lf 6862900447727854010392) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151126) (lf 9298276008120105762874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654554370230) (lf 16778215457) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86441664234464075638292494) (lf 1116971880478695440) (lf 1107970178648211482) (lf 86441664234464075638292494)) (node (lf 4228341791) (lf 9371720694350722990108) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 10805641224) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747998) (lf 1107960283043233800) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 42334217674763) (lf 3375389) (lf 130851279847436) (lf 42334217674763)) (node (lf 128104984289417) (lf 1144021519950659638) (lf 9076843028238220197958) (lf 128104984289417)) (node (lf 57729259970569) (lf 8043699237328807100446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598065704) (lf 738672804677034006) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316511015053) (lf 3260743) (lf 1044913186124136462) (lf 97316511015053)) (node (lf 7583703081) (lf 7895918111459421437968) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 8043618181331607306286) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991730552880) (lf 1157559255793827878) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 3342709) (lf 7305658333195195957270) (lf 50031738740763)) (node (lf 12416639145) (lf 9297933715856727310360) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 8855419052257054507084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1126030759531855982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 918841536568459288) (lf 127554355527716) (lf 270365)) (node (lf 17114325167) (lf 7896044218846057807900) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 891789696731193356) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 1044909887589253128) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112710479126669) (lf 3309861) (lf 9076897039547911536652) (lf 112710479126669)) (node (lf 1342130966965370924) (lf 963883583041880142) (lf 135255500439656) (lf 1342130966965370924)) (node (lf 1044953874766045320) (lf 9371765736944066543656) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8255283307) (lf 1071945232067444758) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801187861) (lf 3227987) (lf 747687700647411732) (lf 46732801187861)) (node (lf 1523892) (lf 7527172381168909221904) (lf 1523892) (lf 1523892)) (node (lf 119860996235458) (lf 8043618184630142189620) (lf 119860996235458) (lf 119860996235458)) (node (lf 1675407238955171892) (lf 141303753916484) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981886983952629915) (lf 3219847) (lf 10067214358) (lf 981886983952629915)) (node (lf 12685107355) (lf 9371864807339775852568) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 8855419057754612645974) (lf 14564384921) (lf 14564384921)) (node (lf 140204578791611) (lf 7305550239107557474312) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125906229469349) (lf 963877533110681628) (lf 1071947978161815590) (lf 125906229469349)) (node (lf 1564857) (lf 9298140883638609985564) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 738678859104550926) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 675616911396077580) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1597573) (lf 3482023) (lf 1125976880844013580) (lf 1597573)) (node (lf 810742502202318980) (lf 1144000075715338268) (lf 115459861659686) (lf 810742502202318980)) (node (lf 1548465) (lf 6346436652957855711262) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 891801246435426318) (lf 778321) (lf 778321))) (node (node (lf 6346382602072256233604) (lf 3260711) (lf 9529622542) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 1117009268907638868) (lf 16778215532) (lf 3020201997)) (node (lf 59928551661581) (lf 7822320299542938452008) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 738675003700289562) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3539285) (lf 1125990074983677972) (lf 1237015)) (node (lf 64324987297813) (lf 9298059812248247402512) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 9372026952319524274228) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205941) (lf 17248600134) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025429) (lf 3391869) (lf 8560235088593331830806) (lf 33537051025429)) (node (lf 138001528610971) (lf 9372080980121890029592) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 9298239996915272777818) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 9076437670186895654920) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 92918464454789) (lf 3293455) (lf 7305649320498383061004) (lf 92918464454789)) (node (lf 1384489) (lf 1080950779504255006) (lf 14093533252) (lf 1384489)) (node (lf 46734412161093) (lf 9297933719155262193694) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 88520752545812) (lf 1810641) (lf 1810641))) (node (node (lf 9961593097067841052682) (lf 3457325) (lf 90169483231246) (lf 9961593097067841052682)) (node (lf 3288719375) (lf 6862873421732043227152) (lf 3288719375) (lf 3288719375)) (node (lf 100949364644900102929432590) (lf 7822230229749414133804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 90164517175329) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419859607) (lf 3195235) (lf 1126008766681628692) (lf 963870386419859607)) (node (lf 11437260579666835849238) (lf 7379400274593406222360) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134155184308437) (lf 8043708259921224646714) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684415537923154006) (lf 1319020) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1302559) (lf 878288798419763216) (lf 1125984577425801242) (lf 1302559)) (node (lf 12685107357) (lf 9371657643955939688476) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 725157614459142152) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975708) (lf 9076536749378697986056) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1812045835) (lf 3293463) (lf 108861046964236) (lf 1812045835)) (node (lf 128104447402149) (lf 1116988373153112110) (lf 1108016358136594500) (lf 128104447402149)) (node (lf 117661570228418) (lf 7527109338470707314718) (lf 117661570228418) (lf 117661570228418)) (node (lf 15638241445) (lf 2105364) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837191354318991) (lf 3522881) (lf 127552879132686) (lf 927837191354318991)) (node (lf 1071953480082833550) (lf 8043483056850111528976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965263) (lf 8855419034664868462636) (lf 7583965263) (lf 7583965263)) (node (lf 131407411798191) (lf 1107975679092113444) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 1126034055449444372) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 7895918115857467949080) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9371873840927309676616) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 1157552661676752978) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014032031895) (lf 878288798956634136) (lf 11006410788) (lf 105014032031895)) (node (lf 4228243487) (lf 8043564128240474112028) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1157559253780561928) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 9002902895471056437256) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9887652997286160605194) (lf 3522845) (lf 945832894810177548) (lf 9887652997286160605194)) (node (lf 8560118005452542083208) (lf 981891933633462330) (lf 9076897071433748742214) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 8855419026968287068190) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 891795194289332246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316510998665) (lf 3457353) (lf 1107963581578444814) (lf 97316510998665)) (node (lf 16174686383) (lf 6420241635954756255760) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 9150485876150976970798) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804336) (lf 1318980) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 87421711769739) (lf 3277175) (lf 9224119716864478986262) (lf 87421711769739)) (node (lf 16711622837) (lf 7896026202248525037592) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 9372026965513663807564) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 630578719186059272) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 1135014318682636312) (lf 137449960325156) (lf 1319065)) (node (lf 516145) (lf 9371783744745506291740) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 76973061971980) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 1125974681821478920) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 11074084997) (lf 3178761) (lf 7305586270103599759372) (lf 11074084997)) (node (lf 1026919682631049348) (lf 878300893987373086) (lf 134151559610406) (lf 1026919682631049348)) (node (lf 1515681) (lf 7600815249972386922526) (lf 1515681) (lf 1515681)) (node (lf 761889) (lf 17248141326) (lf 761889) (lf 761889))) (node (node (lf 7527046286980775231620) (lf 3424553) (lf 1098956382188765198) (lf 7527046286980775231620)) (node (lf 59927477723173) (lf 1117024657037197379) (lf 135256305746036) (lf 59927477723173)) (node (lf 14765654221) (lf 9371864816135868874792) (lf 14765654221) (lf 14765654221)) (node (lf 68726792478765) (lf 88521021358106) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3359067) (lf 1071947978161569812) (lf 47832447049751)) (node (lf 12416622757) (lf 9371864802941729341456) (lf 12416622757) (lf 12416622757)) (node (lf 51132995510293) (lf 9371864823832450269238) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 108858899480609) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127537679366701088780) (lf 3539325) (lf 9224416954439885979670) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 6641539521041959993372) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978131) (lf 9372081016405773746266) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084845) (lf 9126969352) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110512261111941) (lf 3457297) (lf 747674508521160716) (lf 110512261111941)) (node (lf 57727112241189) (lf 878297596391964716) (lf 16375513156) (lf 57727112241189)) (node (lf 1459212463857246274) (lf 7527055295275178770462) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105561) (lf 90170758299668) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 3391797) (lf 945833992576860174) (lf 96216999387275)) (node (lf 7449468943) (lf 8043465042451602014224) (lf 7449468943) (lf 7449468943)) (node (lf 131406606491847) (lf 8043618180232095678508) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503584177088541573198) (lf 11006148641) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 31337759301641) (lf 3342691) (lf 15972810772) (lf 31337759301641)) (node (lf 16577405111) (lf 8855139800492854706200) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254295) (lf 8855401027962940342330) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672215) (lf 15973228654) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 878304191582781456) (lf 127553684439066) (lf 34636696870927)) (node (lf 16980091061) (lf 8043537106642709839900) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051418) (lf 725164211529007112) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2089087) (lf 9002758780282980319240) (lf 2089087) (lf 2089087)))) (node (node (node (lf 221195) (lf 3473689) (lf 8781541968785162420236) (lf 221195)) (node (lf 128105521160359) (lf 927841584031490102) (lf 13288439878) (lf 128105521160359)) (node (lf 57729259987013) (lf 8043618172535514284062) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 10805411860) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44533509398537) (lf 3227973) (lf 135249460641806) (lf 44533509398537)) (node (lf 3288719405) (lf 6346391609265000529936) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 9372026947921477763116) (lf 5436448785) (lf 5436448785)) (node (lf 1080995317913600174) (lf 11140382753) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 32437673631771) (lf 3457393) (lf 7305649325995941199894) (lf 32437673631771)) (node (lf 8120639543) (lf 9297870665461944008728) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 9372026963314640552008) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 1126015363751493665) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7010483411371519295630) (lf 878296495538143256) (lf 1107975676206022692) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 7379517370382741323804) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 88520081440780) (lf 14832853149) (lf 14832853149)) (node (lf 140204310257855) (lf 130851011411976) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 95117487743115) (lf 3473695) (lf 1044912086612508684) (lf 95117487743115)) (node (lf 3154485259) (lf 1144024269602144328) (lf 130855977467986) (lf 3154485259)) (node (lf 128107132035209) (lf 9298239963929923944478) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 17248206870) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7674566190327676371080) (lf 3457357) (lf 82467935666196) (lf 7674566190327676371080)) (node (lf 11879653521) (lf 9371720687753653223440) (lf 11879653521) (lf 11879653521)) (node (lf 12470404365078758056002) (lf 9150548926545760272430) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867093) (lf 141301337702468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120407060603019) (lf 3408249) (lf 1071939182068793366) (lf 120407060603019)) (node (lf 1531963) (lf 8043618169236979400728) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9298239990318203011150) (lf 5973385241) (lf 5973385241)) (node (lf 13946297033705294348346) (lf 8559919828922833928200) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 160531650773029) (lf 774704902311346204) (lf 1071946878650515492) (lf 160531650773029)) (node (lf 499761) (lf 8043699236229295472668) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 1098966829160628236) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 5682236762817187397644) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 22541666230281) (lf 3326217) (lf 9076473701182937939980) (lf 22541666230281)) (node (lf 161631296618535) (lf 900806791725080606) (lf 13288128580) (lf 161631296618535)) (node (lf 2105505) (lf 6862963501421172195358) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 141296774512654) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3162411) (lf 7748308128972945932302) (lf 25840603766799)) (node (lf 103915460010125) (lf 1144046259834699888) (lf 1098993765584830546) (lf 103915460010125)) (node (lf 14765629580) (lf 9372026945722454507560) (lf 14765629580) (lf 14765629580)) (node (lf 62129722466349) (lf 10335821850) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044239291973655) (lf 3375457) (lf 557076) (lf 10256777044239291973655)) (node (lf 16443154597) (lf 9298275985030361579536) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400518164) (lf 8855419040162426601526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982617780) (lf 1126008766681628705) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 121506572230797) (lf 3441023) (lf 90170288537626) (lf 121506572230797)) (node (lf 4094074925) (lf 7526983236581629083676) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 9372081032898448162936) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366109) (lf 675614715459846152) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 891789696731480076) (lf 110512261243017)) (node (lf 57727649128485) (lf 819750794189783086) (lf 127550597431364) (lf 57727649128485)) (node (lf 12027664488512367419458) (lf 7379508364282998194206) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9445732885817342951584) (lf 141298384551956) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198713999) (lf 3359035) (lf 1107963581578117134) (lf 113811198713999)) (node (lf 131403519221927) (lf 6198808649475800924176) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065200838) (lf 8855355984270085161004) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735787) (lf 945846087204503585) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84628054252200188107210760) (lf 3309929) (lf 115455969345556) (lf 84628054252200188107210760)) (node (lf 12819292311) (lf 6346391613663047041048) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003799) (lf 9371927876426256826426) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654621749462) (lf 16375881844) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 52228882882575) (lf 927820693310562320) (lf 135250265948186) (lf 52228882882575)) (node (lf 1564735) (lf 8043555121041219354652) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 891801246032773128) (lf 6241869909) (lf 6241869909)) (node (lf 69827243663423) (lf 74774039003144) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 84671925944459) (lf 3244315) (lf 115458116829196) (lf 84671925944459)) (node (lf 101716168319113) (lf 1116992771199623222) (lf 137452242026566) (lf 101716168319113)) (node (lf 44535120437257) (lf 9371783745845017919518) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361844068098120) (lf 141303619682324) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3162439) (lf 8781596013080202592270) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 7379409277394614468624) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 7896026214343152943150) (lf 14027448525) (lf 14027448525)) (node (lf 62129856946257) (lf 91266713174049) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738724379) (lf 3178869) (lf 9076536757075279380502) (lf 50031738724379)) (node (lf 8120639529) (lf 7379472332187444281368) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 8855365009061525962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 130849266565153) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140627843072142) (lf 819738699561877528) (lf 891802893421166628) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 7527109337371195686940) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1157515273583230988) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 8560235080896750436360) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 86321394720901) (lf 3195173) (lf 9224416948942327840780) (lf 86321394720901)) (node (lf 7181131823) (lf 1135019264605519939) (lf 15570141288) (lf 7181131823)) (node (lf 1044949476249747592) (lf 8043555127638289121320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117024664621220008) (lf 1157552657650221078) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 29139004497941) (lf 3490127) (lf 1098960780235292692) (lf 29139004497941)) (node (lf 12483739828) (lf 7379517363785671557136) (lf 12483739828) (lf 12483739828)) (node (lf 120410953392339) (lf 9372026949020989390894) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 134148203773985) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073868939) (lf 3506553) (lf 108861718052886) (lf 120409073868939)) (node (lf 67624193450011) (lf 8855337958876459368472) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 9372026969911710318676) (lf 14564384981) (lf 14564384981)) (node (lf 139105067163835) (lf 639585915219591176) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 95119098552453) (lf 918820090991370268) (lf 11140628518) (lf 95119098552453)) (node (lf 401441) (lf 8043744272225569259548) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 675618011645919246) (lf 14967038159) (lf 14967038159)) (node (lf 3252619) (lf 7748272099076415275020) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1188989885655154697) (lf 3326221) (lf 84671790792716) (lf 1188989885655154697)) (node (lf 100067236446375) (lf 954870333990141982) (lf 1071965570347876420) (lf 100067236446375)) (node (lf 581699) (lf 7822194193255813709854) (lf 581699) (lf 581699)) (node (lf 1827025) (lf 1107974028549603342) (lf 1827025) (lf 1827025))) (node (node (lf 43432789794827) (lf 3309867) (lf 9002686725987477143566) (lf 43432789794827)) (node (lf 103365905588364) (lf 5756068777307456864272) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104501263) (lf 7822203208151649861676) (lf 52232104501263) (lf 52232104501263)) (node (lf 13429734148749316948012) (lf 1157555956453589018) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782210711) (lf 3490145) (lf 135247849619476) (lf 118209782210711)) (node (lf 1499191) (lf 6346382606463792283672) (lf 1499191) (lf 1499191)) (node (lf 120960776315090) (lf 9372080996614564446262) (lf 120960776315090) (lf 120960776315090)) (node (lf 69827109511255) (lf 17248698450) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990879889489084556) (lf 684626312694005776) (lf 10335322138) (lf 990879889489084556)) (node (lf 8389107757) (lf 8043492070646436053020) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 141302814277665) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 84671522357256) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 900812294652502148) (lf 3162391) (lf 1071933684510654476) (lf 900812294652502148)) (node (lf 89464347826477860678565896) (lf 963865983540813870) (lf 130849266565188) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 6863008537417445982238) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 108862456250388) (lf 1876163) (lf 1876163))) (node (node (lf 113811198828687) (lf 3408193) (lf 9002902898769591320590) (lf 113811198828687)) (node (lf 131403384938639) (lf 7379400270195359711248) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 9298086849239174463532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 141298250907684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428007049) (lf 3309933) (lf 1126027458379579412) (lf 119309428007049)) (node (lf 16577388695) (lf 7379409281792660979736) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 9372062984415078187066) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 16778535034) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798358) (lf 1143993478645571600) (lf 747687702660694052) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 6862972507520915324956) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 9127862280) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 1125974681821151240) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 24740957921293) (lf 3391773) (lf 134149814779916) (lf 24740957921293)) (node (lf 128105521160329) (lf 900827140340645946) (lf 1071965570348187718) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 9371864810638310735902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 738678859641421846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059469) (lf 3293511) (lf 8781695092272004923406) (lf 114908697059469)) (node (lf 7583703057) (lf 8043492064049366286352) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 9297996778346138517550) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279994892218925104) (lf 1125991177113255974) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738707979) (lf 3162487) (lf 91269531746326) (lf 50031738707979)) (node (lf 12416639129) (lf 9371729699350954491928) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 9150566957436944203852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302006923448) (lf 1126034058066739316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 954870333587488792) (lf 11006738468) (lf 270361)) (node (lf 17114325151) (lf 8043618171436002656284) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 9395511308) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 8781695088973470040072) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112711552868493) (lf 3326245) (lf 9224470992137856385036) (lf 112711552868493)) (node (lf 1342130966160048138) (lf 981897981551394894) (lf 137454523727976) (lf 1342130966160048138)) (node (lf 1679437) (lf 7379535391378320605224) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 1098966829831716886) (lf 893035) (lf 893035))) (node (node (lf 1243022086335823893) (lf 3277139) (lf 90164517175316) (lf 1243022086335823893)) (node (lf 1523894) (lf 7822320286348798918672) (lf 1523894) (lf 1523894)) (node (lf 119861130453186) (lf 8855355988668131672116) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104933028069) (lf 137449758998596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 981886983818403978) (lf 3244411) (lf 130851950936086) (lf 981886983818403978)) (node (lf 16845873339) (lf 7896134288639582126104) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 9298239994716249522262) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 78074452492296) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125905424130181) (lf 981870486714081308) (lf 1098969576328691750) (lf 125905424130181)) (node (lf 1564849) (lf 9371927859933582409756) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1157515273717448718) (lf 14966972575) (lf 14966972575)) (node (lf 3326211) (lf 9395404812) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p39845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37149db8f5108da3bd4789844914b614046888569087610b49dcd2e711ad4ede1ab835918fa00dc5b44d119b8a3d4423687e50fd6346c9da86d9129a20144b887e91a3a1f6c31786290e9a1bb429346d98fca1fac68d87db0c6618a431086df0db2133426384d50d46343c6888af90932036c25f53b585ba0b7c63e803515f14ece16f84d501b14ec616f84d50dbd4ebe1d085c70e9a1e844b793ad9312261a9d5c87d11a7245446953a99016214a9d3c5c70742064272cce590e823932751c76b1d454e9621588cb8c76232c9d1c97b12494e866f582871d7d4e7e31484170816069296ec38905fd361632492dc9abf1fac3f48d5f0d2636129cec055030123fe27a87f9800623fc4a287f8a7370e240bc5399838a05ea9cbc6330c5e003423e53959102203e4bd880e91b3220c10d488b9116236421d53938aa2111a9c8c05500154e3e18381f2a71b1f942fe863682e70f440b981d4a71719a43b04bbba7160e541c88bbaa7172ec41cf8be4888f108c22353898c4212e29c3c4d926d611d29c2c4030c4207529c1c16d00154e06029808aa6ff07940d0537d8c321f044c88916a6e707949b9537b884a156a9b9c5cf26e54de60f283a7079a10629bbc4fb0b594dd6170829ea6e717c431b46eb8fd6138c37553718c42188c20c4e318fd61baa717ce311c5e10629b7c8bf07f14ac631d92b104fd1ace36a86b2a6db0894130535da6ba0fe29b5c42300154da63448642a6cf014c04353659016248a9b1c80512e14d8630c885f13122462482c9891209247e404891f0c314d7e30e84b8a6bb22f44c8c9931321215642a884192fa21029adc5850ebd215e4b28856a6b30e1419a82f8a6af0e149aac33505fd4d4e3368760969b2d3c3788b4ca6a3064c1868861116325cc458534f87560ba420c414183ce05020e7c1e3039d4d367198e37083128fe51f8840828f079c2c38146a697079c0a353498cfe477a9a3c1e307a2073a9a2c0ab2682236a9a1c88526832594411533f8f8e1cf245bc993116d4cf634386428883108c22047c58fba1f1299dc7df0b8e0fe40c988bf2673262442f53378fc61b741fc894f12a2230a99ac7df0fc61a72999c98912954cc647e896512fd4cbe32486429213264c48448f1932623c249dc97b12754cae4418216924f249c31d52a3910e21164a2884499d71f9c9518ceaa63f003424c530d8b324c32494c2110fd61f9c3f28415080624a4343878506de1b2c36682a5058612cc74c931f26554cb6988843891bf245446f532ba5424ca6027931b2595200644584f51002240a993c04d05560a0a992d2e111014c8e3fa8856a6430044966531f8cfe3caa98ec80111414c6e3fd889ea63320044455317911610f446cc80111c11fce3f9841f11b210f298ac1a902ca02ac42a882192fa2082989c41f0fd61fa433786710892089c21c82172623237c48a8888a61f1fe4001530d884214cc21e84f52617236451fc97d11f524a63f387e5147e24a43c15309808e226e21787ef91961fbc3f6c7ed00051fde44d81ef0fee21e2983c4210a0e4bea43fc80110fd4c1634192bca6074acc13e44f3884213ca980d2e1112d4ad634192b4a5ff4b9c47c52d380064b4c0f9483592f620d297ec047030a058a480c915120124ae495863aa5f718ec279892b92564be64a288fe925324a431486210b594bde156827e910718ec441897d124d4bd6158821a925328fc3f387e512521e12979c22f04314bc607d8e56a5df061408252ed8fe6220c10c52eb925618ea970c97b10e920664bd88188feb25943fa52df80a2031267cc72519f14b763f487e7062e1c52951c7eb0fce4b8496e49298806084420a82c506de109431986290c863ccc4948647091e102c20a829b0fd61f9c7958eb5055a4b7a494c21108061054162892925d5291e75a822f1e4524a615692a311361fdc494868325da1fa452386511e454bb63f58a450c754bae15692a311321fcc4418216948f291c31d52a38d064a8c74c52e98fe6220c10a4e9f8fea000a51fc7e70fca3a7c51f8786a5cf25ec46552e58fd21f942a78736a5c7014406d80c4a5c31fac3f386970d3233d251fc6290c4216b41088403082a0b1433c863d0fd21f9474c8f331e56013c15692e1147e1cdc39c854f063e4a8496dc21b258b4b144414a3f84221fa43f2841108063cec31d92a11492291c96d871f0692154451f52e1809e249c49487f30fee220c44d827f050a0a241468eb51bca004417f820b063e089c10a52df8512326c96ecca30d26328274fc2110806105416286790fd21f941b78e9f0e723a647998f3b055a4a8c44d87f7125218ec96dc7e90fca28dc5248721148d4b6633c87fd8c7624b43fdc7fd0ff6000a96bc1f125ab000c969c87512f61fb2968c18500d54b3e0068641259b014400552cb809e0a0a964c43d258f2364962c7f30fe31fc40014e9fa56e3a7a961c63b087a4b0649392bf92fa236274fc6791d3d4af631d92b105054ab64b2889a9d3f0c7c1b792ad1d3e013c9558282a55b0c7c1b792ad1d314aee3fb92b9925218ea95bc2ad1e654ad695192b38c764ac644d92af92ca24a2956c2ad25464aae10d92a991324a9e4be8882a54b013c156868305054a8e02782ad05054a8620f8f0689df1084277529f89a20b7432986dca53b0874131529b8c6618bc94cc43f08e5) (ReplayFast.packedGroup 6 0x35ae32487149acf014c9c24cbb80de002a62fcd1508ba317a587c7eb0fce1f945878cbb1b2935863f587e70fca36546da8b0e9a8719241064b7d9932193c5be4d258fce1f943f48d970fd63654319862f08fa355432780191b8534063f487e70fca365c3918d8299771a5c6694c8f8fce1f943f58d950c66105c20a840b01ea0a8c58c8cd300c61a5c6f54b0f8fd61f945874c5f88a23c325f8c7eb0fd219dc3f28d93170a325c6a7865516fb006c6e14b0f8d261a6466748af8fd61fa4319862f08ea19ba0dac6f125e1060e0da87e50fd6359c3f38d6d03061a546da8cba914f22bc4c4896e830706d475f81830fca29e43f487e727763d6432287150e260c0428088a7044e3bd453dc42f130f4eac0f848a7830606d49dd8f590c8a4f0a415c80b10651e6e20a81b50fca1f9c6b687eb1ace102c1518cbb0d2a4e820dec1a91c21060e0da8db5036a1f943f48d6b0fce35b43f58d67082a104465d86951ea2193c3288d43191e09ac00a8035005e2c3c0c18bf1273e1fac3f28d67161e13543f38d6d19761a546d0839f05b206d43ed805901164eec06c80531056349440189870f3506d63f287e91ad61f9c6b687eb1ace4f0400881b5191e19440de8cbb04161a543238f50886b10d4452d2c10c7506f63f487e51ad61fac6b381b5191e194479187e9037a080c3f581b50ce106f63f487e51ad61fac6b381b5191e19449e080110fce35b4680820d0de219243238f52836b4f0402c81eb0fca1fa46b587e71ada1fac6b387db036a350c268864f037a32ec0fa81f91a021bc4149866f1ea50a4e3f487e70e2906f616c8695073e0a4c36f9333114906d69e0805903d61f943f38d6d0fd6359c0de8015006a2c3c0f082df09aa03644158803114a06d468081f519761a541cf8292836b1f940de803716fa00d458787e91ad61f9c6b686f1036906f69e080110fca29ec3f48d6b0fce35b43148417081606f43788d0103ea180c451c1a11097014c00546038c66105c20a8091011e014407941bda782004402c81eb0fd21f946b587e71ada18cc3178417082a10444258b0f01e601440de8bf1011e171c1d081f51a020d4c30180f71ac1180e0ee9350837b18cc20a841701e6024c9e0805903d61f943f38d6d0fd6359c3ed862f0c521044205807b19760b6434a839f1b42371414988a3114e203440388691316052472881a10f422df4096814b0c0639ec0de81c518bd212e9e080110c52105c20580cb109607d4048808b117f014c0d0484b8fca18bc20b84111a0235840dac7e5278200443148417081606d407b8bf10342014c4254309900622bc184484b8fca29ec00541b58fd21f946b5857506a61f9c6b6839b0fd6359c26a82df03c24f0402c81eb0fb6188420b8403061a22bc401882b109622fc06a813507f2024c08381b503ae317a9e0c41508160a7c3f287e91ad61fac6b393c10c9e350c3288c8f27962c3c3f38d6d0c52105c2058cbb0d2a37ac02f93c8a79718cc20b8415006a03d29e4c1a517e14f0e3f487eb0ce14f069e187e50c8e1fa43f58629082e102c0d28bf1278219c29e3c9750e994f063f293c11a024f0c3f38d6d0fd6359c3198417082a07d40fd825b197603d40c18b0ea78b191c3f587e9048e19c29e0c7e90fca35ac3f38d6d0de24f046c28f58a7831f943f38d6d0fd6359c20a840b27814f0e20584150fca1fac6b387e71ada3d449e0c695053e32ea9dfc8cb085d4ef6492863a8ad315a43a653bb8fd21f946b587e71ada104420586ed0de20c7468053b790be262442553b5900e253a6b0c14916f934963b187e50fce35b431486210816100c1c585af1a4a1dac6b04f138822102c18e4db9882a102c6dc82011d8b00341514db9882a102c0058db503ea00f4037829e9b6b1054205829a8307060c142869500be02446f54d1d8fd61fa433880370cdd346e3f587e91ea63b1412d86769a2b36e46da844f1b85239e4a888e69a2300340054d0f83d60c72686c6330c52126257cc80b112906e60dc8af9188718bc314852696d3096c10541b98fd61fa40dc8b69188531f60fa829a98871f943f58d1b0fd234740dc8d0d17a7193c7914af98fca345431486330fca1f9c68f87eb1a3606e46868af91a212da6322866e95f31a4c2138ef483731f943f48d1d0fd6346c3f38d1f0c6618bc0dc80150db2343c3498af91a2a1bbc7ac847d0c8a1c4a57cc1b9002a18bc31984750fca1fac68d87e71a3e1b6468786930c52105c2088e510292147c5b4812d1cf629762a881248db318cc314848e837318cc31786d90c9a11f43f287eb1a361fa468e86d90ca231f43f38d1f276a00dc01a8b6915f2077c26a81b91a1e170c3498a5d00b2036441588ed900623b42464a5d8fca1fac68d87e71a3e1a4c6f5806114b906e63f287eb1a361fa468e86d90ca231f401a8af9006e2da401793b7276a18cc31481b9093129769cf8bd283731f943f58d1b09aa1fa468e857503be297402c80d9105620b44178803100a201c42f884d1186247409b81b917a601d400541b9820e1f9c3f28d1f0fb6188420b84030b8e0e8430c819107f206e40a581d318851b663f287eb1a361f9c68f86330c521b643498d11891e343a36cc7e50fd234743f58d1b0fce347c3ed8dc51ea211b49da86d9129a20144b893b71a223454377856d0e9934463f287e91a3a)) (q (ReplayFast.packedGroup 6 0x35ea5e9cd5500e21f9c3f287e917a6365a5bec35706b2326401b8b86961f180c3f487e706021c52301c7e70fca19243018db519a5180e3f287e70c9219145878b7d153a105c314840b11462c3c324864516fa18cc314848f050a1f9c3f287e91b2e01c46b6860301221a5c7a8864f0ca2355401a8c98961f1f9c3f284170c52102c5878d0d034a334c6b6879b00ca30125bec7e70fca1fa46cb8071082a10449cb93cd001a35545c3826b16f931b67268ef10a123d1a62bc6450c85300e2a881228f371e6c0c14be78fce1f946808be71b052ffe0ef83590aea04d49e0874c90cb24844324bf1883a4e925f3c10d1d052e165c28bff17ce05745d34b85970a315c0a88d36961f10542058649054521ce20a840b053e2c3a405c80b10e52c3e3198629092a060c5878f2a977b01c43f487e51a7e19446424b8582ae053c6364aef86f20a0203cc07915960194577407980c2018c5de40718fd61f943148417081601c403c81a518051e6e5878dea80f301c4319862900f212543cd4b158132385a54bc62f0c42110c2ad4a5d8c5e18a428f489189ee147a03cc071082a102c03c88911bd501e603887eb0fca1054205806500f1224614f8b0e900718cc314841508160a7c24a8521961e060a03cc29f199d01c63f387e50fd636543f48d9300b214845c281df0aea0d640388d07100638943148417081606843f287eb00f22a5c425485f83be171c07b92f090071fac3f28521170a200c63880711a0e01e454b8629082e102c005805100a64f5407b8e2d035237d2038c0790fca1fac4018c7100e21fa46c98521170a0d642ba80590fce365454b862f0c52188420b840b10be22bc52e8d850016014402988910342300c2e383a1101a03e46bb8b15020e042c0848d810372157427b82f51b121e1c69d81511d452c563f287eb081618a420b8079152e01c452e800b00a6068460186ed100631c402c93cf03720cec17a8e5b029e34ea52ec0790fca1fac54b8a5d00161f943f5880318e218a420b840b00a2014c70e81a11d4206a46018e8d1d0129763f287eb0fce36543f48d930c5e18a437785271aed22ce72c8e56915f1fa43f2833d0e7122463f587e50c66105c20a8411002a09ac0798c97002e2c5242fc0710822102c9e2831d0dda01c49e2864d00f21f943f487eb1b2614845c283590aea1f9c6ca8a970fb618cc31484170816002c02981a118064ebc6b0848f030521364a88890901b077c6d0480587f204dc46081b592e6213203cc7e50fd21fac6c98521170a00440da86ed06b215d43ed8415001a10445f8826b0c9a1d344b88805118225b440688b30c8a0a4c4018c7100e2084403c81b902120f0c19341b58fce1f943f58d950fd2364c31786290822102c0da48039ace1f943f58a97001600442908b850fce36543f48d930c5e18a4208840b036a3b646c286ed0fca1fa43f58d930a422e141ac85750fce1f6c31786290c42105c20a8411080600345f8826b0c9a19143a68713115e25bc4b8851f1006201442f88c100f20bfc67b8a5d03a533de3f287eb0a422e140ef80590fce36540a58169274e300a03cc0710fca1fa43f58d930a422e141ac81df0fce36543ed82f5043a34ec67b839507760fe416982cf162a01e46674bf1801a14843f587e917e24e5c32286709db336146b385210fd61f9454b87e90fce105420887150c8a002c006939704d62fc2712cc030b8e03dc97893b70269380646083f89acf105c0288d6680e31fac3f28a971c4a002c3f587e5082e1054201805100a63804161938519ee31c404b8b1500e201bc0c18b0f27a23b629eac1a1180538963f287eb0a422e143f38d950fd2364c3178629082a10442058011001a09845f893970ce219140dac527063a35dc0da8d069c031f9c3f287eb1b2a18a4310840b080601440298e0112520e2c2d78e251a761dac6c453d389661b429e8c7eb0fca1054201809305860aac67b53898fd61f9431993890da13b6e0ef813901b222fe426897310592026323866e8a434f349e4810700b21fac3f28a970c52188420b84150806002c0288053117e4e146018c710a424f3c0dc811d1b02179c4048151029e362469d85af12521e0419d82c31c0233dc36682af1db520263f387e50fd636541d085c703ba1f6c205840303222174432880d101221a44c681bf0f3a0ef43b1838b1a754f3e3f387e50fd636541d085c703ba1f6c314862107864f3c0c8885d10ca20344048869131a06fc3ce85e10ec616bc6c453cf87861f943f487eb1b260d3c3f38d950742171c3ed86290c4205446c485af0ec624a43ce8327130a3b764c988b29d1b1f9c3f287eb1b2a0e842e38417270a31c408387e91b261f6c31486211d4238740a881af1b1216bc3b189290f3a3b744c2833b101a06e4459834f064d14863f287eb082e4e1463887e71b2a2a5c3f48d930c5e18a431086ed0dde1bc46bb8d070a424f3c09484ff06760bd42d78d3b1252053c74653cf8fca1fac20b938518e213dc6c481511d314f363178417082200340a448bf8c52105c20588bea793105c208862f02894d869b08190a78325dc9ddc92110a14d463f587e5057e1b32999c11d26954bc61d081929a2b0d4c3a64c5f98be345477184531de13afe6e289169cf721344b9891a900f201c4174dc5932621a26d0c139276e064a4b0c97d12c1) (q (ReplayFast.packedGroup 6 0x1f943f48d9700e2105c319862f0c521054308860d09aa133458c8d6d01e200d4019807f00fa016464c8b8719a630141ab839d101a25c607c88c08a2306dc24f80710fce1f943ed86330c42384478684bf12e21b74263851092e306dc0de8f53093e00543f387e50fd2365c208840b129e25544a888c9112a25c45c3803719320d5c11f81eb14bb393418e83071a1125c642789751b3e3c343f387e50fd2365c3ed862f0c420d642ba874b026e1c7429d810714b9127e03887e70fca0b7416f8c99006a2c620dbc015037a1f9c3f287e91b2e01c43ed8d5509a215c40db8b87093e3d4c7088f0d1c9a214c23188e91242254c25f86dd253e0b7c64c8031163112fe3f387e50c66188435184a1097e35ca429c1bd0fce1f9431786290a26230224fc7e50fce06dc5c387e91b2e35542b8807109a206f43f587db0822102c33b825104b600c418e8b191a120b7c1a982cb0d461b744a789510a1a4f1a165c6330c42105420182ca836f06dc08387e70fca1fa46cb8d550ae200543f587db03be0d6409b8851124225dc3a6849f0cee096c286c1bd0fce1f943f48d970c5e18a4208840b063a149c68486f31af5127e3f387e50fd2365c3ed83591aaa15c400a81b7020e077c09b807109a2214c46488eb08c2248c31986211c22143430c849f0a2312e46b9450d80e21f9c3f28d5509a200543f48d970ae2041c0ef8359026e214c46488eb08c61f6c428892112ee1d340de862f0c52143446041b78fce1f946aa8015037a105c310840303ae31d49e48b870a223d4c70881b71ced14463f287e727922e1c6aa80150fd61fa433b825b12e21f9c3f281bd0c5e18a4208840b063a34242888e5701f623024b8c7e50fce4f245c386210806105c0eb8c751aaa00540de8d1b1cc206dc6ff45118fce1f943108403082e075c63a83071c5237d40dbc1b703b61f9c3f287e91b2e15c4038864f09a206f43ed862f0c5218841ac810b1b06158438e874b12e225dc4b989211236214430c81390a2223062938d7a859712fc16587e70fca35cc0388cfb0d561f9c3f28d730fd633ec368809b1c3121ce4a98603924220c22b4c2df09aa0352149c1d7036e31d20dec1bd0c9a180c37687e70fca1fa46cb87eb0fb6105c314840b10e60a4c2b48be7034a30145ff8b8706b215d43a6897112e620b446093cb0ce123060ee801500e21f9c3f2841508162c6401c82df09aa096c4604bff837a21cc3018d1c97cf06f443986030fce1f945f38d1d170d2f9e02c8873002a06f432686ed0fce1f943f48d9700e21f6c0ef83590aea1d344b88973105a2f9c9d98b1897cf1fa443981bd0ad2180c3f580350ce129762b08d82852721cc00a81bd0c9a180c37687e70fca1fa46cb8a9d00e21fac3ed84170c52102c0068293034a30140ee8a5d1aaa19dc26885710056009c5c38b1906b20b7c3a6897112e620b406c805f1b72334a52ec7e70fca102c3148417001a069460281dd001e00540de864d0dda1fa46cb80710fb610540168029170e2c641ac857505be13543a6897112e620b4460c0d900be0a8c6694873837a193430186ed0fce1f943f48d970fb6105c319862f0c5210542088149170e15a4460810717fe11d443993c303420044130833b0e2604942a8851e83431f943f38b87153a105c31786290816212c0d08c0501f235ec28f85510016359c09148c18ad218cc317847518da15a43f387e50fd2365c3768417082218bc0a48b8706b206f432687db0aea1d344b889731182246c0ef860300e2105443993c300220a4c13088af0e2629746388be71a3e0bd410e8d4119f60b541dd83f907260e44602808119a531c603887e70fca1f6c21f84f71ae6363c26385dd0c3216f42dc8c05010635b2636c5690fce1f943f48d970dda105c208862f02922e1c1ac81bd0c9a1f6c2ba874d12e225cc48d81df0c062a740388629081631b44398c71087e35cc26387130a3e13dc6c7800b0bba014c30c81a10b7a3012638cc6d10e61f943f3862f0c062a743f486330c52188422387130c86147c00584ff00a601442d78687097931b62b4862f0c6611d2587c7e90fca1cda2b4c7e9037a180c3f5866e837b1f9c3f287e91b2e2a7403884170c5e18a4208840b037a06840d280530ad205245c38b0f1aaa193c6e18019163201dc0054b0f8fce1f9420b840b0c5206f40d281a100a62a749cb800a8ad3102c3148417037a06940d080530fce1f9454e8d10837b1f943f38b0f1a121fa46cb8a9d00e2105c319862f082a10440de814908fa2e1c6aa8d250c9e2c646e1887301e6006c0288c9904d607ec00541bd8fca1f9c60281dd0dda1fa46cb8a9d00e21f6c2088403002a15a41ac8575037a193c3288d55193200bc01a88731632016416f84d501b220a4418882f132624844a888a912ee213c3a481370e3a041c0058d6718ea042c0848d831a3e4a6c1a4821d1ae6084467d8099078e1aac15941bd8fce1f943f48d970ad215d41ac8015180a07743768a9d0fb61d344bb892110a204dc439800d00161f9c3f28d6700a6014463a81bd1d392f4e24384991ad915a600a87e70fca30140ee86ed0fd2365c03887db082e18cc3178411170e05145e98473006600dc4398b191932016416f84d50ca20d5c06c8c6d106215444908d8312ee15a25e9c7e50fce2f4a636c7e70fca18bc314851f18da) (ReplayFast.packedGroup 6 0x1da469848db999e236a58cc41f1631334e20f932d0435333e4b28942999325ec43a81ee996b4a9c46647718f621dc264ec6930305148679d8f2b0f62148264cc2270ced325e3b8897fa57625fa647c51f0e25321619d812898eb14d45f34c7192523b4a58ac7eb0fd21f9c58a4c6d8ee24cc427a4c5f88422362621c6510ca6339a602c53b25852ffe0e28128930714ec5f348a191421dc445d898297cf107c964492b925613d25e9d2cb083e4aca5c3c883043120be3d886b483731fa43f2882f03721c8438f8cd683731f943f4882f03721c8c6784b7d838a03224a0c97d12812c6698b821a925f24bc31d4b159b22325432a8d4c96171db43b5808295e70de47a14a9d99421a9c64e4a5d883a4aca4b8ccaf0ed233224a7c6ad0d5601c2460caf31616028c56c48b38132026c61948a38fce1f943c281770f05225631d92c10871222e0c187eb0fce355c3538cb50d2a3562411cce31a8e1aa46a247f5835202ac00187f5104521a60ee80f906aa04e2429c70b0c8521461d8880285bb1f8c16e86530dbd06963188625075a0692419c2eb01e120c62f987d8905f336467c8cee88f30cdc17f83d1024111de23b862d08f10fbe0e08869132620a442e80d507de064236ec7e30db9203627280f090131f9c1b387030eb9200e0f281a48f370bac14f461188320c3c14c460d87421e7a288c11d06be0b2a287c5790bee136431b450d8c323afc0e144cd83c201842e28192897f1f7c2df86f50f41127e001932302c1118e1ac85750c3239ec09a42cb8afa05120dec0e104a600f2041c2cb0fca1f9c231808300a206f2231c00d0022127a165c6290c6612443f387e5082a102c6b6829f19a61e6c032939f180906f654e800a8343222c10c4083837a020c70e81a10a19020e0d0808308c60b2c236849f837a1f9c3f284170c5e18a4208840b063a052428685271a122e1c24f8e568597118c0d081bd0fce1f943f48d9700e218bc31484150822102c18e84bf1a12194464c826b04c600dc1658527170e127e07d8d7a88c7118c24f44bf837a3d4c75d87e70fca10442058a5c893f01c43f387e51aaa13443f48d970ae2020c218864f08c223a44908977034206f43ed841108160c742868d151a11118e3f387e51aaa105c3198415002a03cc58c80cd08c50a4e70e8e110e8238820dbc357047d06860f58083037a1f9c3f287e91b2e01c43f584170c6610540d08b1901e606dc6aa864f1a36202425f41b7837a1f9c3f287e91b2e01c42368035097e32643288f528343020c0de87e70fca1fa46cb8071082e18bc314840b036e003c0d081a5180a0a4c2368527097e35ec7a98e571be203f4328805f1a1232640fa8cd285271f9c3f281b7001e068400a807109aa020c21887e91b2e1f6c6aa864f0ae2118447489211006254c9d841a1802a01c426a82df03c2020c21887e70fca1fa46cb805901b220cc41788c912a2248c475884f03423554327857108c1068600a8083037a1f9c3f287e91b2e01c43ed84170c5e18a4310840308da149c6bd856d093e12fc70e8f531df219442878c990c3200dc5c381a106b20a4c09b44bf8fce1f943f48d97037a18bc31485271af6127c28588531dde3bc43a092e51df9127e72b8e3d1166141c9728e4a836f06f43f387e5153a105c31786290c4210440a48b87097e00440db8dab1cae005c64c849f278a38dc2938e3d1af6141c725800b09fa014c49485ae893f06f43f387e50fd2365c20a8411116622bc13441b78fce1f9420b84110c5e05245c381bd0c52127c0db44638fca1f9c20b84110c5e05245c381bd0fd2365c038801908c6371c4298daa897f1f943f38417082218bc0a48b87037a18a420581a5097e06de4b88c048107020c3f287e70c6606dc3f587e90c5e11d42668d551012317a266c6330fce1f943148499191e35b225fcdd11b5603346fa40838fce1f940418c050c66105420b81b701e612fc58c44638aea135416f81e10c9e006406c84631066232447544bf8fca1f9c20b84110c5e05245c381bd0c6618a423a85271aaa35ec00c80f91b55020e3f387e5153a133463a84bf0106002a266c7e70fca2a7420b8621080607544258083810602044608cd2897f1f943f38633082a105c0db80f3163201c4310807300ea12e46698d6d1ae61a5c58a449f8fce1f9454e84170c52102c45141b78fce1f943f48d9700e218cc31781b70c9a193c2398d54859706f43f387e50fd2365c45788b2836f1f9c3f287e91b2e06dc5be81b7093e144426687e50fce183458c81e1002a0b2c490883101ae036425f8955119222544a7895112ea1fa46cb87db0c22326401b825b170e15d4286874c897f016403887e70fca1f6c31986290dba1b7c25f8bd31dc5184602c87e70fca18cc3148415081608fc0f58499054635b40318cd285971f943f3860d163206dc28884cd093e00543f48d9700e21f6c44989530dba1a8c165821104a232641ab823c8c1b06dc24f8015037a1f9c3f287e91b2e105c319841501e200d4019805919322e1c1ab81df0aea18444068d7b1182334c03d8c0501f2183409c839910a234244908f13112607ac11f48c18fca1f9c6b681bd00e21a5c7ac8ef510a63942406c1bd188518463f387e50fd2365c2ba8059037a18bc314807f00fa334c602839d1182183607c85c11019133600a81bd0fce)))) (q (q (ReplayFast.packedGroup 6 0x221a9f1c227063e08629f0c7990b76231a9efc53308754f7626d8442a7b7091c110535da6ba1f0a9ecc31705f50c6618c8d4280d30a3403453d7862e0bf43bb871aa7ab191c12d846d0ce54f4627893cf88924f362948444a79714a421e40918aa24e4c22284d901214f2633086ce8123111427f846926590236048800501194f1e27e84fb0a7e4cb29e1d2d503dd4f063c4878507b220c29d9c78b0f060ea43d653b1843a19da9d7c00d007d4e9e1d787aca7470d843ae539f89521194221538ba75607ba9c2c879255a0a029b2c22726554d6e227842aa6a710ec391865ca69f14a421d534588ca11a499684ff09fa152428d8636a67708cc10c48e791ce2462998c7110c954cb62cf85a50c6d4c8e3c487ad07f61f6298bc93b27794c2e9708f0ca5e3037404352c98892110a961c7ef08554b0646f843ca57706540bc52b389b61ba2957c8df08754a7e36a865aa5370adc8a7c24b04413d660bd81e5032e18da7a9c2e105353d4628584f09e8f209c44f481f903e2352789c2e505893c3611681ee9deb0abc13f4ef18e82195a777c2ab1dc70c9410d4ed990e20fe275fc49b034e032275dc2ab04353a8e47a89189d43229421d4e9d8ce619bc1b58e8d8af61d72741c58d09a13a061b78e7b863e0bfa730c30106de0be272dc2ab04fd3966227843a9caf036c01e4e5188a610ea726c2270415392e12282069c7b1d0437d4e3792e618ea716c43b1c534c2c2784e25825a388608a8e1d908a4c3a70cc1c501810e1e1bf82fc87030e041c347a58d0e1e2c3c487cb0f4a10621c3c3870831385e2ec83b5100525be4b793ad0f39384615b8dff848208826fac2891b8d37c6228843a9bd714cc29b914e9ba3136c1788e309b8f08e40f74dc3844e07ba6d5c5290936111a6d0ce9f0fda4ab49708d9f8502365e0f98d9586de25426c9c90110f9363e15f82209b07089411182a5044e360a6c6c4491b13126c2214d838fee09fa6c0c7a30f1135ee28489589aef21f444f8d669ae70cec17f4d6d86764b726b3c1ef04fe089c15282209ac31d044938d5792c21caa6aac68708464cba636c50709e1264e48f899a93130c5c4bd497d8842000a4abc42312ad25ee1c482fc92e7240427849658fe24afc21d495989e24bfc21749578022212a4a8c30105f9251621087fc927b1cb426887af0b1a1e2a400c42110010fbe0ee83ee92671084636461187561842231c1df08c524860ee933a90d315bc434460d8fbe183248ac7e92715244e1b1934e91931fa49a9442f883a10ba3a6c7e10e991d2e3f0874a832307740c8418f83ba063a0c9c1dd03251f063ee87c08f871f743e147bd8fba1ef23dfc7dd0f7d03460f080d081a707840694429883a10a2216c41d085910ae20e842a8e931f843a44437883e10da21dc41f087503660f080d881ab078406a46df8fc61b7a09cc1df027104d60ef8134826f077c09b479d8fbe1e723d0c7df0f411e7e3ef879e8db71f8c36d48b9919222e2433c8c910cd23de490891291d3248447b48bb924223a2438c92110e1000e45d8002909322ec424483d917620f240fc8bb103d205e45d881690b7245442d4847922a211a41dc9151075207648a881c902b245440a48f592a223d2477c95111dd22ae4a888aa921725cc48548e592e62392488c9891221243e4c9890e926325144ac4859928a216241cc945107124b64b2893c9037259440d492392fa24ca408c97d102124764bd8956923725ec498463b925a18ea30cc9230c31246648e8618922f246c30c48c592321862461c9170c310fe646283f88fff230c1fc40038ffe000a27ac7eb0fca1b2a278c42109e1134621084f4837f076c0df41c183b607020ddc1db0375035e0f080d6887b107c21e41c383b6070a16ec4d105b92146040885090631f944184d4d8fd24d6a419c1e9106520360f4880c8597079c1654d47874a4dd225fc39b097d06f600781bc8ad307842b4417383c605ca07ac1e901e903be0f480ee81db07a407640f383d203ca078c1e901e1067e0f2819e833b07940ce41a383ca068a0ebc1e303ad074e0f181d28dd31fac37446e78fd61b9a27dc42509f513e621284f89a8b1f8c94f444588461112221c423088513f621284fc89ff109427f414983ce05220a1c1e7028505160f381448f5b1f9c3d647618fd21d823ecc7e50fb11d7e3f4875e8ebb1fa43ae475b8fd21d6a3acc7e90eb107460f181d083ab078c0ea47d78fca1f5a3eac7e50fa91f4e3f287d28fa31f943e847ab8fce1eaa3d4c7e70f511e9e3f387a68a23079c288488f92e6223a6a0c78d0f11231e1fc861926ca231a69fc5d7091d249631d8cc9124922f645e83f89a770fe446488c69a6f07140614d258966111a5bec05101b6022a4a1c1c52739130602a8b7c897718ec9578942859b130430f84ba858f0b1c1ff82cc9a3f19ec795482f8d0220ba68ec41f034122a64c988a89a373cec2998f1e9a2b107c4524d0d8d021ec464b4d09801a212a21cd2c70871341e02581a92689209e48a88269a0314ec21e47f580961fd220bc4170c661054079800d01e133ee3a0872a99f31c542934967928a259a4c0c945130133de205840312520e2a678c41f087a33be95f889899cf107c21c4ce383e621d631d93a310e9336678f85991d31324e3f487e500e236343288c9299af1fac3f380711b0e) (q (ReplayFast.packedGroup 6 0x110c3198621007602dc25e86c70c8502f62248ca50846110c2088223044a00ac00580bd0c851a6e9d08289051a375a208c449194a144422240bd8c66188436380bd09790d3e1a782450a22088a1a7c00f048a00fa149c00f28e1060e79581710cfe112432686330c42060c7a1829319823bac22e84871b82379422186430d0e4b3c25e4293884633020c1c6330c52123c32784490c9a1fac3f487e714ea357497592f919823bac222852903063c7c97284f70e2610420c1c7e90fce13bca2b85010f6905c63f487e70ec6060c0388f2b0cfa0a4c3b3878f02e20d3c34d87b58e263ce234dc7eb0c6618a42478a75277a4b9c6ae80710fd21f942808d8b0e6e356c38f842f1df90d3e3f587e90c6618a42478d6282e33cac149878f03061fac3f4869902e2332c20a840b19720a6a0b8c293030601c43b387630c521884205840302e2052c2d7838b19ad05c6795864d03060a4c03881710f663cec3c787e90fce18bc3148cc11e724b9464741719e560a4c74c8d9d0ae2132c3c987db118a05c499c87630892060c795807105261d9c3c98795069e1e3c32687e90fce330479c87131b1611121a7c7eb17f206442438eea82e33cac14987930ae21f6c26588c31b8a247c3c7818300e21d9c3b187eb0c5e18a4310834f02e216ac66b81691e76319c3da871f037e35f4083855c82e30a4c7958699030601c43b387eb0c52109434d816d02e2331c428800a8d373cac149878f030601c43b387690ec61fac3f487e719ae3cec38f8d2f1b161c4c69584271df10d3e4bb899b00e21d8c31486210e3a1d241f2834f06a61f14351869b0b5610949b4469b8fd6335c68b82f51a050a4e795867d030601c43b184490fd61fa43f387e50fb618a43108a911b222a4c2b882930b56361c58585df19b24ef469c814b12761a6c34e84cb0b72202c38e8b13180205a46378a970e6d2c4e0ee839d00ca4d8254bc7db0c6618840ed83cb123e230c4cd8dc50f8a07040df86a30126041c25e8a9690171fac3f386290ec618842d58d870b7233640a580710bbe1fa46c887db0c5e3cec3da87210e3e34646bf855d020e047408f8b8318de077c0df880b0c3110466418f3a85271f9c3f581831526190c3268449162a4c5c3b1840b08061a246758d39071633043f387e90fd636442248621082a10442018b1304d6361422284430aa212cc36381d7082e0a4ca3c8cf49627052c3f587e700e211243108403002a1114221855109661b1c0eb841719ea31bc58983c90bda134c04b82d328e933ae3f387eb03062a4c32187630d123cac548867d277a24ec34d869d19d63292a3ccc6f012e2c4a675c28508fe112422186c704da33aaa3bc00d27ed4c5e9728cc08e4f1ec43934db9a62e1a826afc91d2779060e3278653089219343f487e70c6618a4795867d19823bac2478423083a11746e08445030635a434b8427125e4bac43f893103de1bdc75a8cb99b0a3ce20c1cf2b0ec61fa43f386950f1e1a4c65c8f3903061d9c6af8d8b1b721c5aa3ac1c101ae21be403886ea8e708bc10b5471848a082a98dd31b285d51be18381f0a8db10aca35d2e7112d2c6624d8b18a64b18cc31784729b1718a431084f70b5534f611781ef264a085a649d3191271324618f830105f5320e3a08f38977b320c5de8b0b1925320e3f587e90fce324458587671a7234f43288c8299231f9c66b8d8b0ca232443b48c809b171fa43f38d8b0ed234caa34c4150806088c1624d1b9a363c1aa33ce29087951963a08726a8c706a4055546191be339a450c8a10505517e2948c6ca8bb0ac410b545b80961feaa2cd3cf0859515e28384eea8ab232c2165453855a085a3fbc7f70501080610082fc882f108c319841501e2105c4255451805203d2a27d3ad1189513602a817900ee0302a25d3cf0cb951267998f1f1da6108415688d8a88f0ab410d54458d4e33d2a21c7292883259c97546a58d4a18eaa1fc1ef287b4bb443b543b924e248c32e54398c42100c06280c700aa047c0e95437a58a086254ec7eb0fca2a72958c2ad256150d69da8998a86716341b78786a86309141104cc19e463296783844f1dd52a766608a9d194933064a787eb0fca32f43548cc0a85f012413f542d850e24923dbd3b919cd1e8622793a48e8f0b7c26a83a10b8e07744c689530f3e1e8436d86df0e8e1edc1fc542b8d921f62a14c3610ebd509e17280f11a1203ca1f9c1e11232245c40381b501ae0fcc09c40ef800a03c407782ef007d4dde312861d0b0615f49bb54258b9216baa11c3b1053d508617386e8a83f0b1c16482e30445507636a93170d3d506e2d484fca5570bf417d836f063e4aac95254198192030c17280f4a82f003c9c8541588fa187c2ae4ef18daa3bc2a09c5fd096d39de22484449ceb39dc73a8418a823072415d80c8a81f0484a06c57d0291502e3ce93ad26dd502629b84f0a80f0c7c111540590363a7aa01c64704b611b49ea820b08860bb495953fba7820f649fd87aca8030c9410c53ff8a524ff628084faa7f7186c3ec53f98b5213fa9a9cf67206e08cc2299353043139361428e4ca7ef109442553f5884a4e429f9c3ab05c210629f8c78b0f0a17349d353ef8e1e1e229b2c28526ca082a9f6c5070df91be63a086f8a5d34ba444c51118a0e44429f5c313070d4fa62c18144a7cf0bb437453e592ce) (ReplayFast.packedGroup 6 0x228a290c08306ae222c0fc86d90a41222e7998171010618bc332863306ae11f412284730fd21f9439c92e5063e347ca2447db81060d5c3ed81ff0c7e015c00547db86ae020c31781710cca18cc23e803503fe07e436c8629081602349c0937e8a433ccc2908f428f770cec0904481883a24920b8c08302e207e46da41719e5629d47998083044e18cc314862106ae1924323848f03fa3bac79c8f23083a1b540b88487277a379448d865b08ba33046e08443097a10a60068b7c86af3cac75a82890106089c775841d03de4b847958a75277908de97081f082e31fac3f487e71aca358c3788cfe81073cac04181710d2e3ccc36a84291a3e3ad479186451dd63ce420e892f10fe4e3c72341719e660d5c0418f2b0daa347c3f587e90fce18cc3148f230cee123c775844914ee4e92041c357046e05c43f587e90fce1f946b780830e6e10fc33b8b151e45020e3f387eb06ae08dc6b78171085212043f387e90fd63644041864b1e7619dc38f843f1afd0d5e1ab84818c8a3ccc7958f231dd6107411b8d1f2572333c54986b286af3ccc2148eb51dd610747958d1f0fd61fa43258f390c7619dc4698449129e1a64215428fa6c6245a11bcf33093605c479584290fd61f9c6ce8eb51116020c35385e91522325422184491dd608dc79186451e720a3c6ba85131c8d0a3e7758f331a3e2bb211bc7eb0fce18cc314848f1aca120424187e91b220d5c68f864d046e192c14785010e2210b468288cf03da24b434e428f8dda1f9c3f487eb1b222a4404187db1aea1c5c2b68301123e18644bb87490f76338c1478d3a91173cac79986330c52123c44586a71939222e2148eb51dd63cac7998d1f0fd61fa44458f390c9619dc2248bf10d32253e20e892f277a21fc97381f30dea10b2445cf331dd610743198629091e126c7958d1f0fd61fa43228f2311161a646458d630caa4e92445ceeb08523ad40b88f331a3e10743f487e7277a338c97383010e2e1404964842c82e33cac2148f331a3e18f43f387e5254205c43c2836f1116253c75a82892605222e214840b082a0a6c3198621096e3cac3f587e70c52222c65f8d6f0d2e123c6ac488b8852102c20a829b0c66188425b8f2b1e6618a454e869911152a76214840b082a0a6c3198621096e3cac79987eb0c5232f4349888b891e222a0b8c4290816105414d86330c4212dc9508f2b1e66347c2018eb51e0e0a2454e9469058a05c479584291d6a0a247a1840b082a0a6c79987eb0c6618bc665878f1e7219142398f2319821b546594ccb8fd61f9c04186a71999331e25d882e997311242164cb78a0e10b2393d4410e4d10a679586470c923ccc79186d5085232367918f391dd61fac3f487e70c6618bc3148d91162a1d042398f3b25ca3c7c28e85071ae910a67758d1f0c6618a424786491e72191c79186d50852107431e87e70fca1a643c78f430f0a0dbc95c92ad04fa2a4e15282ad152510a620e87eb0fd232346b18c8b0dde19544658428991b1fac3f487e71aca32343288d68995b1a442174ca58ca607ba650d38b0859323e04187eb0fce51146764c83834e0a9406448558352012c0b28855023131e644192f498df1ec4499492b8a6e24aa602c41f0ff9300614d808c9773012c98a410d989a30fc0868b3c97074b9c2174b138f32231a44ac49b11292bb628094548cb302f49508f2b0cfe3c1c32c849b15da3cec32687e90fce249c95f892317723ccc27a86871e862c4c79c878f0e824c946a84b13817a3c1c5768f3b1e5619fc9508927257e4a9c491865909362ee479987eb0fca1b445c184f50d0e3d0c31d88d325724ab43f487e70e26140458980830d2610a47754b13854a3cec7838b131802383c15f8ed304361c9421d4c019e5619fc3f487e70c6618a4026828304fe1da434b848f1ad12ee679580bd0daa2e0e038865716271c7c21d4aed9e0e02f45768b0b8fd21f949a7873695db3cac33f92a111492a5e79c87131dd6202e280842c8cb302f432c44358e3e10d232ccf2b0cfe3c1c950889482e322bc19d8f3b180a39ba05ecca502e202f47a144118fd21f9439c40bd889202f43f587e50d0e1b34222852909ea12cc152880b1e5619fc78f8e0f0842013420840bd889202f4799880b1e3e10846c48f2b14ea1b5495c8927199e248c3598659054a0ab41138a9384423b4a53ac67b1e65202e795867f10a23cac05e844910163ccc3f587e90daa362454792b9124e333c4918961088a1acc32c8529054a089c395822104263b4a428c4232679202e9728f3a88231f9c3f2892f25d64c7497c8283286613420c1c7eb0fca1a1c20886ca817b02f40c181711e8616343f387e50f0e1ed6769838912511a6e20e8eea88231fac3f28415080612cc34382c30d9902f605e8dc108ba3baa1a7c051053d02f605e84490c9e32942118445069e110c0c181710fd61f9431986210822088434d803b0f6a036c25e86cd0d0e3d0a3dac4150c6603c4390c0b100151a6e2058415053601c42ef85710fd61f9c3ed8629001a009c401869b15da33346508b5b1772078426982d30b760f241ac83a1118d1046224864f0caa3294222834f0816105414d80bd00e2060c2ef857102e21fac3f387db0c6618a4208800d092a1a6c6668c7916b632dc2dd821d03be132c48f8cad13360f1439087c0882302f42248ca50846))) (q (ReplayFast.packedGroup 6 0x18543b483bf28150dae1b588c8962f046c0a24b1586a61bc43a442d985b21b6a585c5f916152c3e06380c50bf6047c1eb805503a52c2e1ec87350fa92bce33f942e95db16241b6814895d32bb4030806515d12bb65d98063157d2a76119865d1926086254bc58902892a4e332864295231aec3744a8f9c621ba453bc7ab0d0e29d662b87ac948f00344014a45a76e04d2517c5890ec1261e3238208929f0ebc32186870f5524a62e585d109f920864108841015636ac08c407180e24fca492c0712689024603880908f4b01c43d2491380e23d62467c071278d22be038932c870301c41c0450f80e2143a308c0710c21228e0389372912b01c4489488b80e24de231bc0710c6d106603884189097003409e84168fd71fbc21647e98a4231aa3f3c15117c91f9666f8ce10ece337236cc8d312b51b1e480895a8d37364c2794659930e10b232bc49b19cd18ce12282228c5f10743fe46298bda0f2c9be462187961f0a27ac92712464a7a25dcbef18ba053c69144819716308c0ab8c16882f036c01d4415900e218a208c233042d100e1bc828283730a240f741a18a760c940d040bda63a0a02041d2d51e1901c60418071017a196479187eb0fd24f1475a8671044e3cac14481ef25c219fc95093bc817b3bac2088f39083a06e479584031e46020c05e8a7528aa1f9c3f480830a021c4a208c41d03723ccc79584031e461b5404180bd14ea1bb431d93bd11a6246c216929f0cae1bbc1138c8c88073bac20e8071278a3ad404187eb0fd219bc2248671044e3cac0dc8a750fce18bc31d887f11a607bc0f8842b085a0c0434b86990a021c5c6c886f31e7106e60388f2b0cfe06e4110822708063c8c9e28eb51dd60a24240440383721a6c04180bd00e2089411082271e5619fc31d93bd11a6246c32e8403082222bc79d44119e3e020c03887e90fce1d0479c87130a0238dc29b86d88807020c05e87e90fce4b9479d8741152d06e679580710cfe108c04182a5057e383c02681b91e46190c42886c7088e104479d84151e3e1a6c497931d05061884201939303ae3d0c707804d03723c8c0388f2b01061fa43f3836f06f20bfc74c821d082e2ef46c587131e721d043c78b171ae2026463944159e860a94795867f00e218a4310842109d624bc2d5931d05060dbc5de821d05fd1046457807083733cac33f807101061fac3f48671278a087475a82891b05060e3a086d5151d01c60dc841508060b1420881b900e212cc27a8679054a3b4c25d8f3b03064e4c737832504364a9c34d8926830710440dc807103063d0c25984f50cf2108c1528ed301061fac3f486290c423c7c2d584212656089c3388f23148e08cc5de8dc1282e33da25dc411037201c425984f50cf20a9476987e90fca4b9439c8f1f063e317a208c1b9054a01c476980830fd61fa43148621082a100c7838659058a3c8c338866f2626089c224849b042e13d4444868711be10ec58585290976346c73784ff082216bc205c0551a6d06e67698f2b01061fac3f487e50372102c9508f070cb23c8c33f82ad0cde3ccc22488950da118be20e892e881701c40dc8ed3256e1fac3f293d283733b4c0388f2b01061fac3f4867f081606e478386591e4619c433782270892085c444888511be4ab421d84bb1cde130474c892915e64b2a25dc5290a762c3c79d44118c6618bc01a8474837306e4795867f081601c476980830846110c208936912520154062800b0c6610549cb945088233b4c04187eb0fd21042205ced303723ccc04187eb0fd2102c79184118ce2089c775841d2655102e24d8f2b0fd61b543598a45097506e60388ed301061fac3f286d10966126c783865926263c8a038c84b1e863b4c70782ab082a100c1618f2b01061fac3f286330c42102c03886cd1e6612f4647878f1e72361475a829b0c860a24517407190963d0c707804d1da60aac795867f082a100c16187eb0fca1a249c486d100e23c7c0dc821b110a4ab4993827f06f20a341448e991bca255c75a41b9a5ca3cec18f83250372154473740719e863cac33f80830fd61fa43148621084213ac2d5807111160c7c2088f3b037210fc3378f2318864caa038c7eb0fce01c467a876719e5222e33f88d89097383c7698f2b0cfe1f9c3f2892907124b743c38785063e16a43438f1f1e66108463c45219a6a053c5fe41718096518a041cf2b0fca1f9c31e85210f0a3d0c33e884b01061f9431e87eb0d96222c2598e0f009a3cac3f385210f0a3d0c33e86cd054a0a0c13f8379051a0a2474c8de502e23ad2445c7e50fce18f429087851e863cac33e87eb01061b3415286cb0c66188495084b926a23b4c49793190f6b39ec10d45218c7a020c290888b1c1e4d443da488b9e5619fc3f2863d06de1fac04186cd054a0134141884ba55a3bac20e92b88db30cec73745219e563d0c33e863d0fd61f9404186cd054a1b2c24d87e91dd610742908e0f09664d447838ed3265618ec11388df19ce112433b8cc08a433bac20e8f2b1e8619f41b7863d0fd61f9404186cd054a0d5e02692bc83ff154427f4171802218fc425408386ae020c31781710cca18cc23e824503fe188436c84bd0a4231c43edc63f27211b661ab80830c5e05c4332863308fa091420a8403058a00d423981fd088e1b64a1c82fa8db3020c1ab81ff0c7e1f6c00585210c7a) (q (ReplayFast.packedGroup 6 0x3f4130821d01822bc404e8df2837707a40f18ad703ce2aa40918b010216389a07ec41d03d207943f692c325c211fc5e081ee810b0214721409587421e72042cee71bc200447588de1001a36f40f381e303762cfc0f28b271bc21fac0a68095000a22d40bd8179082a170407e8b6105ea2d941e18085073a0b5c0c8885d10c6371440381c10c0e0352042c1e703c606ec59f8b611bc2004417a8b650786079459387eb029a02542008b5703e6021443b8b711022133c01183ef044e08e411685ed16f6088c6ba88711da9105621688cd11aa204441e802302060b6c1cc81ed16ae02145b885c5099e064420a80d4916b079c0f181bb167e07945938de10fd6053404a80110812104c45a88b7085a233446a8811107a008c08181ed05362d5a45bc1e9000a078c0f381bb167e07945938de10fd6053404a8dfb0182030c20484010a02170407e850916c23a6c27e82f516ca0f0c45b819107422de43bc838a916f079c0f18b3f080221744318dc5100e07042b485ed16ee2dec360877f19ed22d60f381e3167e07945938b6b077a0e4c45a85010b8214240c88e9b10ba13ec6e288b705fe07041bd85ed0ec62c2c5bd48b5885a235441e895102051fae0f381e3167e079459389db001a004400288b516e605e45b5814f0fd52dce0028011001a22d40f381e3167e079459389db000e2dcc0bd8b7502a21fae74487eb179d2dce45a81e703ca2c9c4ed8b73175a1fae07e87ea975b0dbc20784090826079c5b0831d05ea2eb472f8dad18f6089c135936d03e2191415288790c864ab433c828298f7079c5a9822d0446398a5d6c1e716ca276c3f6880f25c22eb41138bcf1b62088c7528233064a3ae44388ec6979f1fb497081e903ca4b0c0f9847f17830a140464bad804607c46d848b583ce276c6d98ea9116a2eb45b98e650fda203c0118227045a3b2c111831f1c4a14a42228ee10a760cf477d4b7383ce079459381e3024604844488b7301fa0bd45b04bad83ce078c59f81e5164e05e45b5814f1d1d22d60f381e3167e0794593817b16ea054474741bb9bc2003400881e303ce06ec6d9812d002e39940918121063e1eec2948db3025a3994318840f03ca18ac2098ecb04c234745d68ee101f2154428f8c8690e3103c20482fb063a0c9e322874f0ce906ee0028de1002200340dd80171b7906ee20e8c7b081e078c0f28413262e4c945ca8bad04c208445e0821d179e04241a683c3064e1fb445a8871012a013c0dd4bc183ca078c5ca81e901822f0404b8da7025a1eec6fc4c7b881e07a40f181e50826079c6d8812d002e397c0908c7b172a2eb4130821d018237f45e04c7b83ce078c6d8812d1cbe048400b840f03d2104c07b8c7f18f630dc130821d018233546fec0971bf931fe0f381e30242103c0f284130f760bd4130817918fe30340a78e88a64b4b9c970842d01f607c298bc0f901ee1962448c6310c56224298ac77d0fad4c4e17a8120a6170dfc3c24d7d89ba35f2981c36306b6088a97fc5131c1d4b9620e87fa9c1f11743a0842d1c1e197296ac59909a14b261be8418a56f01540e28943254305e47acc5cf10050a862368442853b0a7420382a09e871034202835b053e081a79dc4a1089e339a79cc00905de0b8c06248bf85be135436e456386b215d409b88bf01ad157e2b1861d0abd3cce21186350c6211ca795c097078e070a791c42309b212e278fc35d05c608741344f0786b21d2277ec60103ad3be64b0872c9dd7107490b4ed39dd60bfc9a383d103aa15347694eeb87ae32fc0ea8ed38bea13fa75ac59909e53a66112822305f60bfc1e782e306c60c5420c4e8b8afe15dc2224e7b8e7a1ce42a287609cdf186c31384bc852b0a5414b84189c9713c4723d2ff085938ce1ec85f90e6a1f62707c8d3126d379622386cf0da21a1c58546eb8dd64f747184dd78886111c2bc847c9ba315ec3ac4341868208926e0c53509e136d6122800f0c8e4f6c10682931b3b088c1ea835b00e136463d487ad0c3617343ec878a9b1711f42224d8987be18040ea4d878b9a1eaa6c2c1fb0441360e1af82229aff091c1b082229afb0b9405b80f09aeb17cc3bf87d49ae30f746764d6f8bfa35a61ec87d49acb1b2c36982e71c61358ea27879c9abb175c4014d5b8baa200a6acc00f04ae082a6a8c6c71c7934e60078257041934be22e842a9a5715dc2b04d23801e091468d4d1f857e089268dc20b0756083268cc5570249345e1238222892f0e8c1074493892e189c2494d05801e392a681c7390e7a33fe2bd876099ef17f43eb4cf5902e2352679c451085533b62fe942a99d70da40904ce1825a008a645c7411916197266fc66d04d533662f885f709fd335e227842c999b09441104ccb8e6a20c2660c35d197932fe1eb811f0bf6075a65ec2e9074a1062659c513085932761238674992b10fc25c4c8f83d2079c6474c939d1606147194c8f801e323a3ddc1e303ce1eea647c24500713236026800296ff08b410b930b11012ab60f481e303ce2dfc5568099168d068620f81a09917237c49b41d18bf60742639c119087a21244704c718f8e1cda62fc77f05fd317636686d31ba20882621c3d10bea05d40e94c17a54e4afc21d872304312fc602880db001a10a45f7c08907624dfa5dec73327450b6634a82d8976715ec3af4b7d8d0e315a464c60b0c26) (ReplayFast.packedGroup 6 0xb7c62843eb8c5610243b187ab0eca0fcc31184010fae1a8c3ea871d0e3e0faa3b6c1e303ca314c0a88be28ecb078c0f287e68e3f07a40f2866902a20f1c55e8bbf09aa1afc5f0466983d2078c56a84d50992314435e8c4887e7078c0f281e7164a054459e43eb87ce0f941f585970b22078c0ec81e50c6a104c2ba828f123e19344bb89531c621d243c786db18a205445f043738ec6188c20080d30fae1a8c3ea871d0c5610243d581e903c6076431a841303ce0fcc718876506e6313c57d8d3516de34cc69887df07420d642ba82df09aa19a441593a91a7606bc0d583778ad2061409a437383d2078c0ec837306ee10d40a78c6918d62b7c38f8c668ecb07a40ec81e503ce2f7c5fe8bfb158e2cb45fc837306ee1c7e3ef83590aea0b7c26a8d3b0cd325e44aa87490f1e1b6a1f9c7630c46100406987d50e3a1f5c31584090f5619341bc83f28acb053c2e38c6a886b078c0f281e71692053c596428f8fc20d642ba828f0e950fce35181e903c607640f281e7189e2bec69a8bdf16de34cc3ef85c706b215d43a5897512ee4ed445f8d310d7a349c2f584c9123d034e31584090ec61eac0f481e303b2079431a841303ce2e143ee876d19ee313c57d8d3517be2dbc2f685c70fd210d416b82df05b60b4c4b88d3119021f949f38e310cd219ac3608d331a42349c2ba801909a6026448c83f3100e0614069443583ca2f7c31584090ec61eac69a85c70742078c62785ed0796079c5b781e915f61f740ec8635082615941fc8d3b133a25e43e2871d1b4e34c4718864d086a34cc3338d2109a615cc463443583ca2f7c31584090ec61eac69a85c70eca078c62785ed03ce2dbc0f48afb14ca1f740ec871f0aea34b448f874d09a613243c78d21086a349c21f8f109b4f076469d895503ce2dbc0f48afb0c62103c26a88bf118e19342ba875f1a6515960f18c4f0bda0f2c0f38b6f03d22bec3ee8631081e07641aa834d06b20d446408d0b1a6633f46c58d3109aa369c3af8b730e3a1ccc69487c51a5a15944c94da78c9a19b436e8d2112a615cc48f4d8b8c6a104c3348e308fd318ac20487630f56078c0f28b850eda33dc5ef8d350742313c2f683cb03d22bec3ee863508261a8c3748d310d520b7c26a87e503ce2dbc0f48afb03c6313c0ec841308020b1416480930fd2342c10e8c81002e0d546a1c0d7100e1ffa3f4c109069a3b640e1476d83c607943b687690fd133de0f181e50ece1f9e3f38c54922b1024209829a8cc70cf417d833d0d0e1f1c67b873925ba4cfc1b389151a861e0c1c285ef0446198c3838643084a16b4112862b056e106248ac6870f8e0cf46a1838519ee1ce43818663043e0adc20c862b274d198e19e87c70e724cfc2bd87610d0e350c1c28cf71a3e198c48a824b0c861b2c20c9371084618d425c4d43867a0bfa67bc37f26160ebc17c4cd586b60d22665c5331ea133062e7937e990f0df417e4c7f850e07ba63dcb651b1531be0268e5a980707740f081db156a00cc5ca4bcf8bde156a5e0c41f089e3a825d6c1dd03c201240334b7b86ca160c0a4456d8ada1bbc3a44b7982d6173c0d14b778faa2df43ec4b75823e17ec0e94b7386ce1c243b04b718096000a5b5c04f00052d9622284d9088d1a3e34786fc96c302345abc5cb091d2c2620383ff02ea0e2a583c45d0472371c32d8b05924621da581c00527312c0630087d495ff1a0c31d4af7862e1c6a57ac2fd06b60bfa578c3cd041e33046a14ae58a1213ca554c67b277929161c2833905fd26c614392ef03e6254641c887a916f003496648b5883a4efa448d2b9199e1aca438c42125f521b6097804310c307a40f284090c6a18ac209848f011a218414d47f38fe623ea431c29103dd21860f481e50022022242ec2a5105d0fbe29b83ee8fd70c5c6a147118cf6507220ac67d0c750fbe3408c6e87db11241138674846b07a40f180c2837f1e3c28983070df906ee0268e0a831f078c0f38c02829b1d3c38a412f8092378207ec78f1b71021631881e903c6079431581e7000a3784008800d010a2afc5548ad701fa03e407b8aff15ea149c384870f0e221bb45828b0706b215d41d085c7025e22440bd8b0302a206447478daf1d12218498b936304721d32097c1e903c62b5c0f38aa903ca2afc2078409082610040918b010216397c6d68e65262e089c11c86751ce903f60f481e3010a2b5c0f38aa903ca2afc6f0800d002200142078409082610046d48d9b1c7638bc0dd818f112204bc57f8e270b8215bc09083ef07da03f40df8e2b0bda05e420a8b0881fb07a44d881e315ae079c55481e5157e07640a680fd179e0d5411a8399026a133e0da8e0087db21ac4369339036a064c1f68134882b1cd46ba43ef87c60f945228192831f07a40f18ad703ca2afc0bd8b0302a238aa097c40f1bc210242008413002238bc0068da9000a021471d83ef045a4d341138221054a08d40f481e315ae079c554812f0376366c4d881e5157e07644488aff0b82063c74f8bcf255a0e640f6819310ca0fe41de827a831f07940f48085157e37840dd889115fe170420784090802104c0088e2f001a36a40028e3b07de08b49a682270442078c56b81e71552042457b814d031e21746e2804d1be60afc6658b090bda0f2c0e043ef83d2078c56b81e71552042457b8409081e104c2008e2f15ca))))) (q (q (q (ReplayFast.packedGroup 6 0x164438e873318ca17943e0899b123e15942dfc7030f5916460f181e5029e28941ba8b8503d22b7c26a83930c62103c0ec88090ebe4e8c2b28c6b0f0e19343768f610f3a262c4c693b5123e1ee445f43758c62188c20784010e621d7c5bb93a282a70dd40a9456d8c4610043c487d48a7b104c20082c48a3b087420784090c56104c3d587ad0ee6043428e430d8c6a104c35f86e882a7034c0a7837303d2078c56f80cf03b2079420486350c56104c0a982d305be30cc6338a910dd2133c35186c10d7e31646308b850f16134c2f487ab0f8615944c9415381a6053c1b981e903c62b7c1c98435019e18c40ec8d3b1c020fe44c781b50c0612ec62c830d187a054c634836b0dda1c0c2b285178f3a31aa0a9c0d3029e078c1868c3d086a07a456f81d906e60e4c70081b507f2180c25d8c59099e319c4328d3b120e263c5118153081218ac29e87ad0dda1c3c63185c1099b03e426692c30a2d14f60698393029e033c0f181e50812104c2b28c6b0c1a1e743788695187a31f424044cf8c6a104c3358e308977006426983eb82720e460c280d886e7078c3f187e118ce362c634430d83c6034c0a78a25081218d43158413061a1f8c3ef8c67151e31aa186c0d303c6053c21a81e915be03dc1c981d903ca18d431583f910ca133425d415980b21252069c435081e07a40f181d903ca10243158413173e2b1c1de80d317fa1eb437681590e061c045e58bf5071e0d4407d856f1b360b5c5d78d8b17f20b7c70081b5116204e41868015003207ac66f8bea85af005c16d84cf02710566315840903ca034c5fe87ad0dda078c5cf8159077a07a456384350c6a104c5fd83590aea0b5c7188bf905be13541b983eb07220e3c5db8bcb0a7a2ebc00b86510e9a25d418b88070546016406c453d8812104c63e43eb83ca07a456384d505be15d41ac87e10dda188c0ec84011a7622f41fc897912aa371445486030e9a3c1c32786510e3a2fac3ec86a30db60fac0f281e9158e078c5cf86310c6a17ac2f381b117e62fdc06b843f002a11ea1f5c67f03ca27fc1f5892e8a3b4cbc13143eb8cfe188c200871d0fb21a8c0f281e9158e0b7c0f18b9f26324c741f58bc704fe33b41468bf3013215a21f5cf2b012e5004159437383ca07a456384130c6a034c5fe843517f60d642ba82d71c622fe416f87e10c5610243d686ed03c62e7c1de80cf03b22e142f683711a7626744bc87c30e9a1b5479342d783ca2fec3f0862b08121eac3d686ed03c62e7c1de81e9158e28040ec8635082619345be86450e9a1ba44bc8bf905be34ec1c8838f176e2f2c63e8670821b1dcc62b40d383c607945cf83bd03d22b1c21a86350f1a0e540698bfb06b215d41b9878707d6193408682d705a60b7c5db8bc717f21afc9f3410d8f1a1e1c2ba83590fbe188c0ec84011a7625e43a5871d021a1f621f5c3590fbe07940f48ac703b218d42098e3117f20b7c69d898f03ca18d406781e30c560fac3cf85c30977123c25d43eb83ca104c31a8e3117f2078c34984bb0c6a18ac24743738fbe07940f48ac703c62e7c067862303b218d420984011eb60dcc3ea8b850bda0fac3268e3117f20b7c36a935c87d7078c0f28b9f0bda1f7c0f48ac703b20fac5fc82df09aa34ec46389790f2e1d321f5c1e303ca2e7c2f687df03d22b1c0ec863508261ba435187c3132e266c4ce93631a761d341698797178e247c36084c917e50dce3ef81e503d22b1c06781e303b218d438e83730c9a1d2c4b68979132234ec16b82d305be2edc5e38bf927ce1afc35187bf17090dce38e80cf1eb61f7c0f281e9158e18c40f181d90c6a18ac2098e311eaa2fe436a82df1a7626744bc87bf0e9215b45c286ed17ea147409bc2ff0e6a13fa069c3950fbe1e340f181e5173e0ef40f48ac7086a033c318840f03b218d420980d30f0e2e147ad81371c621d7c3b08f5517f21c7437686d505be1efc4ca899d275a34ec3ce83510b7e2f2c3848bf4826f033c7ad81e503d22b1c0f1813717f21a4c34a84bb176e0ca46e48019002e2fac3368bae865307a431a862b03ce0ca4336931f00710ca60f484090826079c020803b04b63b1209bc1e503d22b1c0f38d8b0cce2ebc087c041002e3722069c78d0c46100406987d90faa0436343878881a70e543ef81e303ca2e7c1de81e9158e10d406781d90c6a104c0f3871d0e621cbc5e8812702120d3474287c70dd22fe416f88bd1dba0ca2067c62308021d8c06987d506e61cc439780cf06f2078c0f381270c5610243b187ab03d207640f286350826313c57d8d3517be2dbc6968d0b0fbe171c1d0810f0ad6179c1a683c31cf21e3c73f874f1c6234c416f84d5118d033e3b1862308021f5438e87d70c5610243d581e303b2079c2c885990b2e0fac1f987650fbe033c0a88669021a31342b58917121614f2067c7df03c6079c09381e903b207945c98abd179a2f74084834d078615ac29e8e79121a24243ca93a9117a230c067813687d7078c0f2879086e7034c31584090ec61eac0f181e506e60fac3c8c15d02ae1dac5d243eb8ec6188c20087d50e3a1f5c0f481e50eda0fac3c8866902a22af426a84c917c21af45ec479187e615d41ac862b08121d8c3d587650fbe165c2c881e903b2079431a8413051e247c32689771c621d243c888c70e3e054455e82df17c11c7e0f481e315aa) (ReplayFast.packedGroup 6 0x1f7407c85e107e6033c318840f03b2102431586a30f8626644cd93b50dba19340c687ab0eca16ec48f85750eda049c3b0418d8d0e1e2a093c6ed132a4eb44cd81d903ca16ec3ce891f073615bc5e4870917b5043e0f181e5021a2e143ee80f903d2034c0a88abd13e617841f980cf0c6a104c0f386e91c621a8c32681350f861d943c38997133626742dd8f5b26c6049c3b68d8b0cce043c5d5412783d2079455e81d906b215d43a6891f0f32132469d8bd905a61b045df410d81f207a40f280d302a22af44f985e1019e18c420781e303b218d4209810d17c21ba4718830d0d7a1adc09a8bbf17b2031c0c6876505a6025c2648e151c461f7c3e38b7d1c3e1d7470d876d0e861d14589410d81f20794069815113e60fcc06786310c46103c0f1840103ce04340d581ad0eda0dd41f28bcd024e042474287c7072106b635181e903ca054455e8bbf012e135416f87e313e2056c2f083f303b215d40d6891f118622b44a98dc505661b747958651021250da0d6c1e5081218ac2dd8be5035e1eaa0d5c0d302a2079407c8623080206aa086c0f901a6054431181e5080204340d5c7d90fae1c740d5876d035a16ec5f281af8ee606320d6c0d307e615d41ac81e903ca054455e84d505be1f8c07c85e103b210243158413051e231c48f865112ee2eac3a486ed0f5a1d945dd839b18fa2f220d5c62308021f640f481e502a22af426a82df0fc627cc2f083f3081e078c0ec84090c56104c0f3837507ca2f340938bdd02120d3473c856b1cfa1b5473a874f0f5a39fc9f08764821b07a40f28151157a13543f189f30bc20fcc0ec86a30d8a1b245ec8099031a04343b6837507ca2f345ee81090ad61432086c575021906360f289f3081218ac2dd85b717ca2f6c0c5c8530f5904360f481e5157a135416f87e30c62076431a891f118618644a988f110561b7425380d70c9a193c218801508f62f5207cc1e903ca034c0a88abd13e627c40ad83f3019e078c1f383cb035e06ac1e383c3170a2efc5e6830d06ea2f843b684d50ac6005c3fd8bab1112147410e82150a7a3b7c36287c70ad9034e0f181e501a6313c0868d3101f20f2c1e38b85061a337207cc1e501a62f7c0f18c4f14ce18d4209810d1a621ba471881350a420e842e386a303ce2dbc07c8d330aea0d6415181e915f6033c0ec818b170a17b43e1899b133a247c69d84c905a6349c3608cdc831718d420986e903d22bec0f18c4f03b20c3435e8cdd1a4e0b4c2f584c9118d06262f68620830f25bc3a64135881218ac53b410d83ce034c5b780f91a6615d41ac82a303ca2f7c0f48afb03c6313c0ec84090c56104c16f84d5036214843d587ad021a04d41cc839d030e062c67e8caf1db6005c63e8c80821b299c0f38b6f03d22bec0f18c4f03ca0f2c0d781ab078e0f0c5c2856319ba342c0868015002e3c7c6404135835a135416f88c707f206240c68603277615a40d48134835b0b7c0d641b185be15d41ac83a105ae06b60d981b1035a0fe430193bb06ed0b5e1d085c709aa0b7c2ba8359118e18640d781ab105615a40c2846281f30a8c0698a6703ce2dbc0f28bdf03d22bec0f18c4f019e18c420781d9081218ac28b80f906aa0d341a88c811a1633f46c583751a622e1426a85ed05ae1eb43ae836b0a421c7469085c70ae618a216bc1e716de07945ef81e3189e076437687090e0634a429085c10ade358a151c0d314ce078c62780cf03ca102431a862b08261f8c3ee87df1b4634c45c2852102a71dcc53a8e3081f3034c2b2851702a6079c5b781e517be07a457d81e3189e033c318840f03b21024315841307f24dbc7008603277610d49d6888f1a4203e4640801710d234a416b87ad0ec2148432686670b8e183411f8d3103d6135434a80d9195e016415140f981a6159428b815303d22bec0678d8b01f21354698456594ce078c62781e507960f0c5c283751a15145e0f280d317be078c62784090c560e641d08cfd0b7e148207cc1e716de07945ef81e915f6078c627863103b20fe49b793bb275a10d4690836b05ae34a42e0856f01f2231c0d68134886b4eec301857309750b5e37687010a42171c3ce415383d22bec16d82df1902362c69840d3819e07a40f181d903ca10d4069814f0726289456f81530c0a184c305856f0ad615cc2ba8c6318ca316463482d707ca2e1428b85651a760b6c16f8c13099e319a2b2c63103c60d541a88c13187a1c241b545178c62103c0f1899d131e1f0438e875d0dda1c0428b43e58c62188c20784010e5e0e463af837396ee1d7216bc1e3144a07941dc83bf18820dd45c2415383c6034c0a781e915be28941c98435019e103c0ec81e50812054c609801705b60d541b98b8507ca319c3f184d505ae0ee4620837518d219441c88edb01b203dc4168c3d26c6223c3a681b70dda343a1c8c35505b6005c0f181e50812104c02c805f030a120409c82a3109e07ac42681b685af0d5416d801707f20b5c301839087cb07a40f18adf03b218d420986e90d7a0c3463080c71866132445983bb1b32350a1b9c43506aa07a40f1814f15be0b6c00b839303b218d420987dd077e0b5c69d83f9030a267430180d90c0e13543e18c670d461ba20a9c1e301a6053c0f48adf144a10d406781d903ca1024315837302a60f941a6835906a231046348c3d1b16319c26a8375170a)) (q (ReplayFast.packedGroup 6 0x18ac20487ab03d22ad426a89ed03ce2c6c31181d908021f643b9871d0c86214c37f8b9b174616dc07d8e4f051e1b54729410d81a602540ae81e503c6055c31184010bb6177c2ca85dd173a2e145cc818703ca034c04a815702ba078c4f684090c5604341ca838f174a2e3c3d6810f8e1a253a086c09501a605740ab81e303ca177c5c285dd17321b245c683bb0d861a8c0f38b1b13da176c5ce83e517460d640f48ab501f22e8426a82df13d6057c06781d9266e193c5ca843f035a3c64963843681f3034c04a815702ba078c0f2863508261ba407c85df0bba2e1435e8b9881f3034c04a815d02ae043407c81e303ca27b431a84130dd238c409a8ba5072a16ec3ef81e9156a079c58d80cf0c62103c0ec891f131a224c3ce86ed021e2e5400c81271746362c3ae80411b921f1c3c341278dda078c0f286310c561bbc2938b9a821f1bb40f181e513da18d420986e91c6204d45d2864d03d22ad40f38b1b081e102408784cf17462e24378801705b606dc6878b8e821b078c0f381e5163615cc2ba8b95021e2e8a07cc09503c6034c0ae815703ca27b431a84130dd238c409a8ba5072a1f7c35181e9156a079c58d80cf03b2181c26484d317322e5409386c1021e2e145c68ba3077e0b4c1ac935c812b034c06781e903c607640f284090c6a18ac20983f301f228545c98ad502a602543b68359021a181c26a84c918a2312437481270d822a3c3518b8518561d941e482d307424d72086c0d307e602543b6857506b2054c0f181e501f22e4c2de81e915aa033c0ec8635082604345c285df123e18644cd882b2752056437486a30f860f9c25d81ab188a005c2678c0a82b3034c1f980950eda15d40ec81e303ca03e45c985bd02a604345c285df123e254c4c6899b02aa07a456a8a13019e10243158c510ff6056c0ac86a3031a1f0c3de87ab07c61d043ce876482b71a9445f415983c607a407c8ad501a60fcc0f28b93012a1db42ba81530b7a07640868b850bbe314448f81551426033c204862b02b21eac96c878a82b3078c0f28b850eca1e1c3a386d51eb9043606983f3012a1db42ba835902a6078c0f280f9172605542de8a13019e188c0ec84090c6a18ac209840102b6247c4bb898d021a1ba43ec8c510e3a1d2437687ad0eca183434587fc821b054c06983f3012a1db42ba81e303ca03e45c985bd03b2056c30c882b03d22b540d88c49021a0c3461582d30136056406a410d83c603e40d88c490d46054c06983f3012a1db42ba81e5172616f40ec815b0c324ea441588c311e20d640f48ad50c6218d438f810d097606ac622801508f610c425141b182a6034c1f980950eda15d40f181e501f22e4c2de81d902b618649d4882b06b207a456a86310c6a049c38f810d097631140d581af802a11f20d5d3a910560faa0adc0d3012a1db40f181e501f2285406784090c56104c2ed85950bba3134624812718a2056c0d586c3035e06b43d58f5b1eaa1d9434a86510902190c60581f9053506b63e381ac835f078c21f8c450c9e3c820d6c6310c46102431585590f12062c27e41ab8c4610040c3c7d90c4618d425b854f1e39056e07c81e301a6177462481270e3e176c62683f3012a1db42ba835903d22b540f28b930c4618d4200864d021a1f6438e874b12ee10d4622843f2825043632680f90e3e078c62880d307e602543b6857506b207945c985bd03d22b5450a80cf0d4604d445f876512a6252c1d08603275a061c30686ed0de21a4c34a8c35188e043424041278c6a104c35e86e8812b054c0f180f9142a034c0f2812702b602542ed85df189a0f945c2415383c603e450a80cf03ca102431a862b08261f8c3ee87df1b4631445c2815318a9056e0f180f903ca2e4c50a80d307e618c4207856f0ad615cc6258c4d188a0f945c2810f0e3e05640ad875f0ec22dcc3998701186a30fc3b2839b01ee0d441e2892082b7043c38f81e318a2049c0f48ad508261004326866d1816005c1aa80d9105a180c4478953047a1b7410886a30d520b14615415983c607a456a81e5172618d4315805900c21264623410f8c6a104c087412783c607a456a8635082613542698c51188a043e3338e30812b034c0f181e501f22e4c2de81e915aa0fcc0ec86350826247c4628619131a4ce4482882b275202546288e311b16199c6058c4505b60d5425d409581a6078c0f280f9172605542de81e915aa0fcc06784090c6a18ac16f80950dda1eb43b2860d0d261a546238481021a30d40ac885e821b078c0f48ad5081e1024086805901b2005c18e81f51815043631a862b093102560f181e915aa07945c98a13081218ac04a8c550f5a1c043818c4b186a0d441cc84bb099903e606983f303ca1024315815101f21eb4086876d0e021c0c5ed8bc901f6390a086c62b03ca034c0a88635024e07940698151021e2f842f081e3021a2e143ee81e9157a1354315840901f21eac3c583f30aea19e44f8815b019e076448f899b125e062498e86a90505049e2dc848f17ad03e609381e903ca034c0a88abd021e2f8426a82df03c604345c287dd01f217841f980cf03b21d943c385bb1eb63d7434a86930daa2ec45eb8f5503561db41ac8575118e247c3cc89770e9906ae0f481e5157a0ca46e48019002e2f543368baa824f07a40f280d302a22af40878be109aa0b7c0f1810d170a) (q (ReplayFast.packedGroup 6 0x1e5e3138e6f1bad1e4629f8e8b09f51e361988ceb04451dfe1e782248edb014c0bf47658c361874293474d8c4e18b429347478f8e1e0a3a2c35f02891d0e04483b101151c0e27d870309fd1c9e1ed81d68e3f19ec31d46db887e1b6c21f867709b61b0437447038b92149a380c53f08d2111237fc19508311b6e17386768d8f11447c146c5a84219da352d2e125ce24740f8842d0caa1bea34ac7c70e711a3e19d82fa8d170cf417d4669855a51ca2b7c6830add19465f7808a8c530dbc17e46218e961bda309c451085916ce2d984448c1b107431d849511a65162305c5330929151e23485470889181e11682188adf19fc8724517845e0c9410c93e519f5133628b84cd21b1145e28385168adb429c2b7856c8c0b235c21d46038256008a2f4c54309f5179e3db842c8adb43342b685e18cfe43222b6d0c90ada0c1c84345dd885a171e9dc843a8b8718fc68845c189360a822dfc44f06a116de20e85b7265516f62e486368b6f24bc3fe887f04de07ba2d9c529092916c623684448adf15bc86645258aae1112291c5250c4a148a2c8c1f10de619722baccb5085915be28990868ac715b42b1842f11aa234443f89310d1e07ca2b1c6910d1a07cc2b186fc8adb1074975892f116a24c443f86fd0d3207ca2b5c931037f06fc84345698f1e1a822b2c5351781158e498887a8a7b08bc22786588a43114411686588a3b1b1c37d45178a26422227ac6850cfe43a2267c47f089211ea266c5070a12423a264c2ad255512ee33d8890892b108471b44818d021c9a23dc41d2585054e0ef815288c70f3496444378cf613d221ac6851141105e029891287f3192457843f38c7a4f5a034c04900d10fae04a87a485ab107453d40fb85be03ea0c3c2d5030d0f9e20f800287cb0d747a143e3801a105a1e5c41f1a01099e3248af684cb099c2068264878b0d7c58b43c385c22a421dfc28d15e50ee63238c9c82b70f4c0ad43a187ae2dd21cec58116e50e561ef8b0087230f7c77e438f883e3baa1bbcc8f1b690dd61b68a2e86e315ec5de436b86da2a5a1acc3d31ae90d5660b865c86a3141c1a6d3df0a6638a2194c58d0a5213fa186c45d08590b6e1b4814485af137407842a387660a3e2e987aa836f108c32141b5867606d498182fa836b0cec17d82ff03670e8c18e40fb89aa035443980fa836316cc30d85b0835f142c43841ad8a7610ea0d5c33f05f5063617082c28317077c1a8936e830f1aac36e415f85c60f5410e82c282bb3444078415b8efe05662f987d682a715d41ac8804827323b44624135923a1bf2093c6832561043e95c92ad18dd043645c898e81fb153c27f40fb85be1b6a07cc7b10e590366322874f0cdd034e4a086b0819f19f407e409583c607940be8e950c62103c0f481e303b20794204862b03ce033c069809502ba055c58d8ab501f22e843f182df09aa043409386a301b22e140c683bf0f561f0c5d28995133226442dd8395275a4ed4461879d0dba15d4376864d0ec22e8a06cc1270d4604340f280d3012a05740f481e302ae2ad407c8ba109aa1f8c4f681d9081218ac0a980d9117e254c48f85bb0b6e2e945cd87ab0f5a1dcc42940d981a602540ae815702a6049c08681e503d2078c55a80f91742135416f87e303ce2c6c0af80cf0c62103c0ec84090c56104c32680d90e3a1f1c3d58f5b174a16ec1ca8695118a245c48f8481275a4d8c3ce86ed0ec22e8c1ac8651162a0fe45c48b8f077207d45c8833d04c5036632681e503c627b40f38b1b0c62188c20784090c5610043ea875f0d0e2e8c1ac864f172a04d406c85bb0b6e2e940c58b9a81b3054c35181e503d2078c55a84d505be1f8c4f681e7163627ac0ec84090c56245c48c81b5100e4ed409c80d90db63a7c40d8159174a1eb40878853171e03ec5cd415985b21a4c03541358c6218d40d7412783ca034c04a815d03c6055c07c8ba1019e102431a862b024e1eb45d281350f0e3d6c349848f172d04d60f280d3012a05740f18157026a2e3c31584090f5a2e941ca85bb021a07a455a80f91742135416f87e303ce2c6c06781d90c6a104c0a988c512324eb4403879f0d261a545cb8481092a0a6c02c81f501b2005c5c44135812a078c069815d02ae079431584090f5a2e941ca85bb021a07a455a80f91742135416f87e313da079c58d862303b210041a881350fb21c740a98917118e4d8c1dc8b1517220dd45d1415383ca078c4f681e7163615ac2ba8b9d07ca2e8a09ac0d3012a05740f181e703ca055c58d83510c5610243d68ba5072a16ec08681e9156a03e45d084d505be1f8c4f580cf03b22e143c383bf1eb63d7c1fc88c70d161bd447b856b1c6e166a093c10d03ca034c04a815d03d2078c0ab8ab501f22e8426a82df0fc627b40f38b1b019e07643768127174a16ec1ca879d131a247c2b7856b0aea2e6c5ce8ba30e120f945c78b8506a22322093c10d03ca034c04a815d03d2078c0ab8ab501f22e8426a82df0fc627b40f38b1b03b2102431587ab024e1c0c387870d17462e6c32183590aea16dc3b9891f170a0efc1b883f8824f18ac204810d03ca034c04a815d03d2078c0ab8ab501f22e8416f87e303ce2c6c06781d90c6a104c2008b8f071e0d440938b85077e0fe469d8603133a1f0c3548b8d0592024c2b48059092a0a7c5cb80630901049e0f281e3171e) (ReplayFast.packedGroup 6 0x1124783c73f0ce93bf60ee81df02013bee33c84949dd70834107824305290d0e1a182bb04493b860ed81df0221230e22488c29dbf19d476ec2f10dd1397e33f8e5e9db714cc2784bdd883a2f7276cc74f0e252bbe0278aee9dab1a1492b4ecb8d0a1a0c9324ec7916222ca762c59924ad3ae6341868525193aa69f280f89d4317e43e84e9b8f6210d2747c5131c793a1620e8bc89b631a0c6d847718d021dc2700c6811c0139fe46692a725e9226e024889a9cfb188c318855d18f539e696292f4904306a44104e75825a0452737c0491fe9399602590c49cc71a1493a4e5f8d0a4a1a72dc2af050521a628388689b5b1a0c6d64e538baa147a727c6852309391e469830c9c771f643c1495192a207c271bc50918d5388e33f8e228807013c2014e2f8bf21f5a715c6790c7538a63a78dfd0e2a389e2e9851e973719fc5cd4e23809e2e6e3fd8b9a9c3f012c0d48e15261d217624d885c9c37140470d4165809606a40b2930e8ee71d3c39b87730e29386e39f87188d3b24ec34e4e15908a0462700d2eb12ce03e2149cc8f052537f63a787189bf704b418081029bf311246704cf588ba08cc1868cf519c137ce18f93d89b93141c6354dc58e9e1cda3d1c7190e2a1e8c28f4db988ca1ba2149cd23286209141498223041a0b841ea9303083136d615086b927a936ce25982a09b63249c19292a7288d36769ed8247041a36741054dafa60601c26d6c04f055a4d940934da987a61f626d3c4b3057e379468f4da38636083a6cdc71306ce2eca6ccc509061a25f446a4d0f845e343a0a9c7e102a536462ab873a9b17107457f496f883a25ba5efc41d17bd35de33f924e9aeb0aac3fa4d658db6192a6b1c3a70339350e34192809a831a0c317480b8892202a69ad26d0cfe18ba675c67f19d534ce144827e952304b45484d318a260c32696c51325dd34a609681029a4f11746704b05960a4a7a690c54f088d343e962945c896312c42558636995f10746574d0b855651ca680c8831d7533f6257844699ef16cc8964cc78d02331a352c3070d4933b60238ff499d70a246b34cdf8092407a035c291008e121c0c2806b085d3376386878499af0ecc3c2408981b60222657c00318f91b6e36d85b0994b107444d416590b2059264ec90112d111ae2a2846b088932061ea82c298fb240c46a886898a3234c48088688b67142420e85b318a125ce294897298d714dc24a45b3889216ca251cea30945264e9298645249906264c9818888d311a42a2844498d3114c09682330045319e324922e98cb142c2794c6386c21d82630c3d103a5316611793c298ab48bc322922898a7477c324928298a31424a2a4c4f91520aca626c5090929312628384949883113c4614c3fa4ee191c8ef4c3d883e4b1c4614c33a4ee191494147a1883e1e82615c65725c5305e8da8645235d304e146828097fb144c44d481f8a261a92035c81f00d52fee024828725a52fe62ff81d297ef126c9e54bf5a07619148204bf3a0d619148324bef8f8e1e2a5f5c22f18fd2f962eb819e97c70c1c4d8496f850e121c4b74be18a0e37025efc48726112f76023800292ff012460247e58cfa25fc3f24b158a12141c8a1498d8a122c5247bc8f713192f6e1768e3097b31424283900297af142c6e04bd595f225525e8c44f14e92f36243935a9797141c66b4bc9808e1fea5e3c0a726824ae25dfc67f05012ef620f804d0ff52eee48d865c976f144c183856297630abc3fa4baf845a2eaea1e81f0974b012c3fe4b9f8cfe1a148f84b9b851235da5cbc67f172b01343fe494f8936253a5c9c73f0cb92e462c68d410df92e3e20f945a970b08bc0f84b758cfe1a0c91f498f809a263a5b9c41f16e12dbe19e8632962f036c0434b158a0e44ea589c78f27d92c1e31e8d64960320f4095810295f718f415f93c91b1d09ae110822506ba09aa57bcaf70cf61a048f84af7a3de19f48f9459184721642579d2bf0cfe249a4b7c63b25724ef4469892d25c225bc2154af1868e088a563c3070a162a424a8c95102052af611c92d6952f364ca374a9182062544a374a8f88a232ca53dca65238d29de43f946e94eb14242164a6788a2232628388c894cb1144517c5091191288e2be81429427114467349ff8a264a5a4f9c8a5124127c6283850922610b6e16d803c933b186c31384b6933708744cac8b90071053e0a78280931f1a0c3fe497985ca1062489c67f122525de36a8289160d25d62848971847204b422e830d19ea008a4b7cca50d3d25b619e873a929f0a94971494b809e3e72490c5350879247e28385092245244e341925e8fe714d43f98dc08fdf1fbc186490d87b6074a485cd91278124262858494920f142484348ed8a12113c464c42d2772230a32dc44f25c24b9c48d81ef26b61a5c32d48c38a6a10ea45ec32b044922e60a081450b0e00f2459c5770a3d22c630d86250ab52286043808b0bae4dfa448c5f128491b6e15082510442088c1b886da90d34f4421648658aa2111242fd0c708ba3dfa427c4d7091d20b61d5829a90570d9c3b048098512013c969480788ba08e432c46c7889e1b1a402c3a305fd1fa619e821e8fcf37042288e468fcb1e3c3b747e38d0a4ef23e0c41d28a91efe19f92dc8f7b1a0c49747b987ba1ce23dbc3cd08311e96233803a8eff0f343bf479f874e4dfa3ccc3072199)))) (q (q (ReplayFast.packedGroup 6 0x6540ec81db01ce222c20c83d51a1228541368a0c85b3014c0068e02833701cc0f081db00f6269c684407383c2076c039819b09160b64487800d01b6030456782a505c20ec434b490f8336122c16c81e103b606741d88acf1416009400542d98916077c0f081db15422cdc03d82d8891701cc142848b075a4dfc0ce85d70851122e0cd80730916003406d879e8917122c0cf479f83c2076c3cf448b8bae1754245819b03c2076c2888e49097e269c56d8add001600b477b8ad6897f0a140ed8025006200cc1038c47097e287c2138a1d001512fe50c800a891701cc0ef81e103b62a8459d80e11ac62cf41368b3907aa2d340cf85d50bae2d145a081db03be0ed45a78699097e26144c5890f11de067c0ed81df076a2d3c30b860f0c12173c5a4876b1c82166c284848a969b07640d184190baa17641b08717169a3cd20cdc07303be07840ed805103362f9455080af167209b46b18b3c97cb066c142807300a200140ed835f1c26038405780310066222c5f28c2f033a067c1d685d5040e30c46238427185b31141368c2c988f37641438ea69863312c1368c30985f30bc1368c469ba70a241468dd29c27076c0f0807300a214440cf8add0baa173c56d8e4915be0fae2768f1a833701cc02881e103b6066c56782d9876206720cdd3a700e603840ef81db166e0d7c445807300a2067403ac3ad05f901ce16c8075004a01cc1f5806d01ce066c1af888b03b6380c1368a150015380e0ed8ad2833701d41f580e700da0b640128697075a066a569ca0b0015066e03a83eb05b2009403680e703361a5e1af81d903b610641ea8ad283370b6403a802507d601b41da819b0d2d2b4e506800a959b387472e46978d2e160c00584250a3d1a5e0ed8697159a38e450fca1f00152b3628884fa8d2f170c38d43eb833a067c203862701e101d603982d906be07840ed8acf00ea14440ce819f15ba0fec20383a7076a0eb42ea85cf15aa2b8c5698adb1c922b7c13686f509da1dac5688f4f1e960fac164407583c2076c34b8ad900ea00343cfc9a700151a5e00681e103b601cc56782d906be384c56a83a711160bd456985110f3e2b7434b85d50b9e2b4456d84f915be380c2768acd040e07b475b4e0383c2076c56d803704922b5c2138e0305563b22709c073001a07840ed8acf05b209b4568815f007a161c0ed81e1159e09b456883d506be14440a28697080e2d4619d82c28d2f076c0f08add159e0764964937f15c217542e7869715b613e456f86bf89da3d22039c1e103b60ec435f89a7033a0034039800a932f3b5c1558e1285b3077c0f081db15420b6435fc3b100f64edc31381a285b307840ed81df1542185c1fb83f507d218240ec8015166e4ee459e826d1672057c1ea82e505920b0c59a86a304220cac20c83b5075a2d3c59d81ed0476223c6828e87132e25341bc87c305b22d4435f8b4aa773076c0ef81e11542271c1d3819d00ee01b400553b780f620ca9dac26d16714e9630d819e82bb036c073815ca5eb00e41ae93a882bb0f5c0ea861f02b93d160f68ebc9e17139c97a4ef783c2076c2eb85cf15b22b7c776c42709da3bb272ac42500153926288819f0b9e13e271cce391dda39242898f4a9c73395471c850b1ded395628385091ca939ce7858e730a6a3d1241bd3a5106d0fe618b83f8a7530ec420c82e927514eb617582ef040d4ea617580389c3b387477053a7876201cc0ce53a5908204425a6c1df03b62d3459d53a1875a200a9ccc3ad1ab54e5e28d84fc9663077c0ee81e103b62c6c0128ab4965b1d0422e8a9c8ecf077c0ee8b2d16621d9c599533386be4cca9cac0490fe10686119845303411ede1ad87b6a71710843fd53898cfe0a0a6ffc2b51bfd4e0615e8340a6fb0bec17e835d11154de699d8233272a349a9b9c011053d226e243889aa6e30cec111536f8a2633d297fc23325fd4db6712930f063e20e46fd82faa6cb17242f98636a6c303ac12e846f00814d768cf92270b3248ca9a8d19723ce16648ed534fa41647dc2439030a69b481c909859923354d1e26d86c128414d16187832f05f54cde18b864904114cb619f873ca42b154c8ffc33f025147e619e873c99ab0bfc66a82fca22325044174f619ec20462886d10d23f247fc2859108a21b4854888910ca42b144c2849214a64b0cb41b28120a63f0f5c17f4bf981822fe40625317872a18040d581d2a61317549bf52fb8676087a97ac2f301e10fe61fc82fca5b3203c1168023a64a008a964c3d505ce10621e1c2470c8e08241e193da9eb716143ac4db59b6a3d6a3a3c6870e8d4b1e2e485770bde18da961c35b06c21c52958c46527ba19ba955d3e70ce515a62438568a53f11441168d1c9dd700447755297883e1fea47fc42111fd10e620f84389eb7003ca014ed98c8e3d6a0a6c64502992bbe3428aee898f191476c44038d0a100a0c3c4c7030d395e0068e5691b30ab434188d8a4cb4a9c75d47738c8a1dca8f9c58d030147c621192cca3df369c6c7914385e21baa89dc5092255448e33f920aa1d34cec65a830ca1cb08bca1f50d984b611b433a508f89c64f9a835c5092265400e2288c3c9b3b191c6ce4f9d84a2088a7b0c84111f613427afc25b1ebb003c1064f5b800e36727aac4491c951ace35988db19cd3d0e341828719c53cae2838e2c9e33113c1178d1c9e23) (q (ReplayFast.packedGroup 6 0x77c0ee806d1386076c58d8073021a002c0f08a9f023e00d42728b1d02ba3c2c0788b2f05ca2c841368b2502e618042ff82f516661b445948b23275a1a9c0f68ec082bb07740ef81e100da2a7c08f803503b62c6c03983d701ce38240ae8b511641057615282ab04423b3a08fc1df03ba01b44e181db163601cc65f8b2b021a002c593803f02be2c841368b2502e617fc594844100e904360ee81df001e003414e815d163d01ce0ee81df00da27040f08a9f03b62c6c4e180db016a02b45948073023e07140058b2b001e00a4593844108663a446ee8eab009e0a1ca028bac80e701b40ee81df03b62c6c0f08a9f016a2ca40598b21015a03841eb89c303b201cc58f826d164a310c086841907520e8c1be837f00160e8498b802916561d9c593844108663c5a086c1dd03be01b41ad8b2300e62c7c1ae8b1d03da078454f81db163602cc590826f015a27044e1831f0532002a039c1dd03be07840368a9f01b601cc202819a80e701b40ee81df03b62c6c0f08a9f01c20f5c0ec8419074a0eac17e406d82de01b403983d703be0764199835b075a106417a810d05d603840ce816705ba01cc1eb8333075a07641ad8419021a0bcc070816d05d605bc03681df001e291c6ae861b0bb2075c19d8330833b075430d81a2821b04340b78073075a077c0f082f507ae07641ad841907624ea40d2410d82de01cc03683ad16f2077c0f08aaf06b6183c1f883e9001e291c17a831d033a176455386ed02962acc3b5879d021a0dea199c06d00e60fac19982fc87d70e9c17e433182ba2d545ac8b5d07d62d6a16ec2dd06620b941d8c2e300710cce0b4819c86630ec40054299801e2b320d2caa5154609b4553419b881a0a6400783e482df01b4039819b02de05a417e419b834a0f120b7c07300da0f5c08d93a503a505766e98ebd050e379a036c07307ae0764036835f0236057406d80e70dfe073a0aec07300da046c1af800d07ae07640f0815d03a6075c0b48195116e26bc20c88b905d20b8c4d4826d13550576039806d00fb046c30e874480db00340ef81e100da036c02889a1001501b603983d703b205bc03d806d01ce01f40cd8419032a0ed40ae81df13ba273c4f386991e49066e039816f01ce066c036807b197e00341eb81df06b60d74103848b05ba002c9fb842313c2273c4e589d5076207b41618eab1d6e0ccc19885351bd6455a245c0e7001a0f5c0ef81cf0662320416e815d0763273c13689d285bb2764005419b87ae05a4445832d039d05be006807307ae077c0ec81e125ea00e4551835d02be2a941368aa702d2222c6c481d505e217fc55886d115561aac796407588663c02039c1df00ea076c0b7807300a600344e3800a82df07840ed81df00ea2a840b78b3707621e6a0b7c19b001e076c0ef8075138e01cc16e9383167a05bc9da42dd850a066c00783e503c2076c0ef80751542271c03981d9040e0eb40b68b3904da4e0c59e419b83b6077c03a89c700e60b742458b371ba6066c25f83a7075a2cf459d826d167212640b7c15f02de4e7225fc07300ea076c0ef82dd09162cdc0cd89c7270601d40ed81df05ba122c59b8dd303c22a840ec8b3d04da2ce40b6835b06ba2cec24ccf451669122e1d882988337076c0ef81e11542009c59a8029167e00140ec80151ba6311c2458199074e0eb459e8181167609b40f68b39033635f45a58b4309ce12645a292c7168e11042198eaa893307840ed81df1542109c24c8b408917077c0ed81e1154200a459f8a471aba122a16ec1e103b6077c03a8aa1080e0bac1728b37167209b459e82dd0052291c6238d5d167e122e2ea8b41084e2d1216ec07303b6077c03a89c72705066e1fb83f50ca60b745ea823e82db0f544bc40758336385c03a8033006200940cd807302da122c27084bf275a508c10344e18a22076c2ea8803080e0ec45698c21184e306402a80f11e160b5c2708c25183a110460d869308663c3a25fc16d00ea00cc012819b00e614440ed84f910060ec4505816f09f612fc24cc4e1093113e628885d70b9e066427c84bf05d60a6225fc1db1842306460d8c231dda307a245c16d00ea066c1af807303b2076c1d681a51aba051419b82f50676106495b82eb05ca0bcc6138c1b182a30941f5c693132d05b603a8033006200940cd851106be01cc0ed828502da0eb49d081a51aba3d6431385d5028a13e41f5820b0c7e19249c893831c72509c61843eb83b2076c623833705ea1064172869682db0a1403a8033006200940cd851103b6081c0b683a7091630dc61d8c3504da30a46be8c3908820faa0b6c0750062009414282070066066c03981db1006357431385d5188e12fc004816d00aa509c34bcc2d185e109c618448b874e0a141038dd303b6122c7a28c0a89170a141038dd304da3d140ed8c0d181230446be8441181e0fae2198ddd050e3aaa03ac19b0a220d7c0f081db07d62b4424583a700e905be0b7800a8917076c0f08add03b2200c6ae8f59259217542ec8ad915be2b8456d84fb15c61a4c35f43eb8336144403981e103b61a5c2458ad7005a0faa34bc3b1074e2b3c1368ad48917076c0f08add10063d642ea8adb09f23bda1f5c1db03c2144456e89a727062b54136879f159e05bc1d88adf1006175456d84f907d50b661e68348833701cc029800d0f3e01cc1af819b05b2) (ReplayFast.packedGroup 6 0x2742390c2af198d1bfe2bb87bb1cd51b762bb87bb1cd624542bb87bb0dba18c431185610c6a12e464786ff1b7a390c390812d155a382a390c5350a763d3237fcdb71c0e3c5471f8f09025a14dc55646df9b7a04b472146dd922a18c431585770f76188c2b084fb09fe1b7436f852682ef109448a81f505fa05dc32146df884a2454324831705fa190c0bb800a8dbb10242099372882f002420b86428c1f4cf4307829e8db30cfc09046bf8e822a7235ecc6f0d534aa475d417782ee1e0430444178c46102431584130d0e0a7c03984168d2f0a9458c465583c607945e28097173115de2048413053e0a147688f270cfe15dc0288ee71c16107408746098c46102431584010c11194e9538eee8c2f1024209829f00a6218230ac1e903c612cc061460f8c4618ac2d584168c130e2c2cec5af012915de204841310c20a7a27cc6831de9139e65c803a89c310745fe44bf894210f220bc0950c62188c0f184090c6a100420b44a78cfe09fa20bc4170715126631181e903c618d406080c3057e12da245c30d0db238f2230c6471ebd0fde39c877d07eb0f4c1c543f18c8e43621f5c36905950fa61218222878b17dc2ae43b1834608941ed841886f70c5c32487188667113c2ee433187a24c7a175c11d02890b7619e88050d150b5e2f984fe856713fc27e85770bee158214cc33d034508fe2f784fc847b1ea43d6859f0ba613f20f0c5610e05077e0ec868b073a0c5c67f84fa83b31d7c5d981a58b0213ea0d1c22305c608920cec24903370ad41104187856e08841788de482e70ea40b7c7a91b0e4e5c3d541678d9a12bc3ea415d8fb220c42fc84fe823f0d9417d411d8afa160c27d41178e7247e42bd882a821b15e494c40bb85de03d205cc64716d102b62bb85d30c6d01d634392b280e7014c2d7406fa3523b14925406d918a24442ce4035863e07840ee806d006a01bc039811b015a268c086802b006e002c55f80b901762c3c560844700ea2b12086c31f00da00d41af806f00e60f5c08d810d015a0d240ee81e1156e045c0168511078a0dac55f8ac50b0611ac08e411780e600d41af811b00de01b418f88b9015b0774012803301b602d4056800b0836108c21289f513f2045c21989fd0bf615f42ad41179cce37740248e1c821b07840ee806d006a01bc039810d0422046c08b800b005600b40128511078a0dac55b8abf158a11142c1811d95922b0c27d86551c7239cc3228674822f0f5c049861707ee0fa430481dd03c202e405d8055015a2aec1d081d3158a2b042fa860109fe2b2c35682b3115a22ac4748999094e1f14299853b1ce104364d1803101660882039c06f00da07740f081db156a2cc44f68073015e002a039c1dd00da076c01a81e1156a00c45c4806f01c6038460189ed1662185c30a83f707ea182400a8b8d00e62e8408688f3023e057408b811c82bb27b4049846111d62be411e82ad094e04763908b98821b076c0ee806d002a00d40378b311806078455a80311712185c30a83f526c623940ae8b99021a04745d3871d0e622e8c32a874a82bb07740ed89ed03c21c8455a411f8c9a38c2086c8e526c601b40ee81db171a00d40f08ab500622e240378c0301260d7c30b861507ea0fa430480150d5a047438e87c5133223d42538433173a0434399874b1745047608b84610c9a19545d185892851045e1af8433173a0474165407383ba076c5c689ed03c22ad404986170c2a0fdc1fa86090ca601cc11e82ad0dba2524478800b016212945cc40738ca6224c44788bb129a11840c38d4508622e6435186a928262e9a037c03500da185c1fb81dd03c2076c00a806f00e62ad460180311e162e245d08653022e2e6416b8d7d05d62e345c5811f111e25346a286df055e0a346e5411f87ee0fd411e823f05560a1c6e541178ca607840ed81dd156a185c30a83f707ea045c5d383d9023e061c6a28b8d0d460b94164411f87b20d7c4a9895511762be4230823d086608445ce811d0e6a0d2208bc65303b607744f586170c2a0fdc1fa81df063e1a9c08f86dd0d0a254c4aa88bb15f2118411e843325d624bc5ce88452632047408b8ebb1bed047e30b83f707d2182435386dd286a1f0a03ec2e50da101be01a806f00fa0f5c08d85ff03ad01f601a806d03ba07840ed8ab5180600c407480e7171201f432686531c622e8203ec1dd00da076c01a81e1156a00c40738c0300de005403e821119022e341558e0880fb07740ed8b890c2e18541fb83f5047a2234449888f132222a445d894d08c210c416681dd03b62e244f5849b07ee0fa430481e10d4635145d086c10d7a2e345d382b30f8601343428bc680df01f40ee81db00da00d4037851117390436326865517461ccc5d9407d8a52111c01a806d03ba07840ed8073156a300c5cc803101ce10cc702807d171a320401a81e100da076c0ee8ab5006201f4026831f014a2094422833b03be076c0888e6680fb0a9415582211d9901ce01a806f87ae046c03e81d6806b01b40ef81dd03b62c6c1eb8073197e2cac086803503ae0e440e7861f0bfe01bc734811f088e3c0208fc53527ee3c6a037c1dd03be2ca459981e1153e3c2c0788833165e0b9458f86a70da237b41468f56806b01b403981dd03be076c58d8cbf165604340f08a9f1386002c01a8b1f05d601bc16b880d1652110403a8b26806b))) (q (ReplayFast.packedGroup 6 0x15c457438180ae0e02253c0570a1d126602b86108923015c9c6441980ae2252209c0570c6d103e02b84188803015c22385f116ca13ec3c885bc869f0c7c2948cfa83f30cfc17f41e580aa072ca0c41e3838a2ffc091817786be0522097c67f1a85029e00c80a6817321f463f4097801e02e202bc6350c56123c02b8ee680e74ad415687f106de4a9c3da4061a3f20cf462f405780e6018402b84871e4d018602c812e80af07e402b80611d2a078c0f28055273501867058177083a3a7c95687ed10323c9c14684a700d2025c03041f980e605dc0f28e431e4e0614243828d176907a620e800280f3507c112405783d2079403c80570dba376a04ac53711fd015e24c805680c307a40f181e518362e2c0308ace80af01e402b8eff0d0a012474f92ad05020a34779407980ae07a40f180730092182404a80791c16015406082a50506227c0f3c04925c901e604a807300ae01e415282ab02ee18c431a8ed10442089c0f38eb1191e4f6c6de8f2108fa117436f41e780920a1c9c28c7e812b1a1479f40798092107495e407383d207940bb808d1bc1015e02b86310c4607a431581e706de0254436834f05fa0bfc18f8401000a01cc20781f90932104c77380791baa373418b8dcf0e0637bc2948513191a389446a84e71b4901e61b7840f03f2104c773817709320dbc1a782fd06020bfc436863103d2079479f8e0b1d620c5c72187031e6e2c2c2708513191a01e44ae87690df9104e1b780950802126417e86230c5601cc436841306024b4c1448de8882721b41438f3f0d0a3682207c36f0c4618ac2ce440186de02540f181e502f219521a7c0950c4618ac2d542358a6a23fa02bc0571cd507e60f181e500aa05e20fbc67b0d6506ee2848e4a831f08b40f8415184364c4421d409b883e0216962821680af157404a836f03c6079c3dd80850086048418f805700a23b447058ebb111222143fd92ad0c724c9a02bc0571bc1021602b88611bc1015e2ae86310c4607a40f1862b082610040f380850246054430487bb069e015c11a80c11ae20b1434386150f06156421284fd10a6149a02bc55d012a02140a887bb0136078c0f3812105ea0d3c304812300ae18c4311840f03d218ac209800500121bfc01c826308da2a4c33686650ab21ddc67c84fc82a3078c0f281ba813736f4768809b054a015c0f181e702420c7c02c812f0aba02541b78eb1050e08b4974827a8137078c0f380850242048c2948059025e015c0bb855d012a07a4060805505ea07a40f180c70936104c207826101363a9474484c917ce3b0c2598eac81370a1c04d8dbd03d207940f3822d19262ae400b8b1e8137078c0f28c77180e2ea40a88e94810b015c0bb81e9082610043dd82c3010a382c7688dbd1d620aac0fb40859c16079c0f181230aba104c20087bb058618ac31a80590922015c0bb862303ca026c25c818f087e1bfc002817b1d2a390c7738f1d1e4e3ac4284806a80af1eec0bb855d012a0dbc0f481e303ca18d431584130802079c0428121001e1bfc01c825b02460c7c0868f33044e002c17a8043041e123c324808d0c1e024c02b82c3071207e2307c1e903c6382c06382a51da2085444292ad27123c9a042c1e303ca1574307817b0109183e0bb855d012a103c0f1841303ce001409082f5041e081c3238268810b05dc318840f0c6a18ac209860f0ece11f41348207091e02146de8f2108ba3b9a3b3c4010c1205dc31181e903c618d431584130c8e083c002800700224cf424882c5018212f46f0809b1c15183e2ae809503c6079c98945ad91ba259c67d41f7819a0a1c573409b83d2078c0f281f71182026c64d805f1785026e04b809b18b515763dd858d0c46078c0f2862b03ce15742d685ab27364b7402a831f024614a478e8ed11c16200475d455d8f7621b40f181e7031e3c0c768860f02460484294831f0ece00142ae8dbd0db21144773460f83c61eec0c78f031da207a40f38e0b0c1e14a4090831f1d76222444088df25c210ec224876b0dfe003c020800d1d62089c63f8de08ed73c0c6de8df11dcd1d9e0f481e301821a5c06146a98d524c9a3a5c2ab04291cd697e88571d3d1bfe0f481e70075021604286df83d207945748be915fa017c65846dd82ee023236cc41f12c91956311862b0b5d02a60549343042d185e11692d68c1f078c0f381228aef1e0462b455d83d2079c01c803b044e112468e4499883a3b9a20bc73908131adc337434f83c6079c36c41f98c5610243d581771da23c9c79b8f3f1bc20aac146878f194507de0f481e303ee07e41a78065159e028c573434f83d2078c0f28abb01462ad20fcc1e303ca018c04c8061171507de0fb80610ca907de0f481e515d6019456041778aee05dc48a833d044607d417d417782ee24540fb81770aee1024209834f093107de204841308464c8414f41bb80aa05ea0bbc9150aee323c3188623081218d420987bb0dba108c0bb855d088e12f430786471cf905de37f85770dba108c48a8409082610040bb822105920a7c0dd801105fa002c1018416837715dc209840104420b241528915191e18c431a862b06de185c30488511aaa191c2938dd709fa126c2c68e0b17723a520bbc6ff0aee1b742118915191e07dc0fc81f500160bec0bb8417063e087427f85291c8606ec0f38e0b1b7a3cbc36f8e25055e) (q (ReplayFast.packedGroup 6 0x4fa2569c285012d2b46207829504a6081a567c45328c22a7a566c05101b62fe2565c8d510fe23349538ac984322b1664881f095830cec45d4831906220ba55fc04d1a652436061890d01892ad68788ab521f12aee55d90f722e214248c44abb957243d4289916a9573142c28390ee956f35245c0801916212ad629990f49567001401d4ab1884602d425c475f9f42472411991be8bcb107c20e91c48b1334540d6436d8b120db43af43c98fba0f242f288c69003200482d47798ef2361a557c33b154129de30f862d0ab525761838e3d045e29dc4ae4aad889e32ca135c2f104d52aae1178baa954f16041ce942905f52a963a7863d01b219d41788260954710849de49f3884227ca550c8bb05f52a7e20f863a95274f64a14837a948f113c0d649ff8e761ce41e98e2e83470e8c3bf81a313fd28de2068e8d0c7a22541788674943f154450ec17709f528566af8e3c9417167417d4735808e1cd24ffd303081d064e3bc819293fb0cf496e49f989b2139406149f58b1a21c24f6c73b0e0e0bea4f5c44f124a39621e2c445078a110a09ec543027a0492401c72f12860e9c40149e7824a2bb439d486197261cea257c4af10c127761d6838693b3089c5d5480f901e20fa4e8cd1b053d273e2118fc08d530bec17e836f063e1aa2424c84912d5271e33f8fcc86870d0c0d1840e921719fc24a434185760d0246dc2bd18ba0f6411241f7889e12840fb47d7889e4f7a3b0c05125e11b26207829504aa082a35ac425267918de1a48241081d0be61ff833504d10a661f482a507ba18dc1b782990d920adc20788af06fa0dfc1d286b5043a2c2c103844700220be235ac3e90c6e0a6415b88af05f50be61c78e5f07664af214cc3dd07d20a643eb8e2f0fa6187419e896d1a2e4f643b042998d6a18dc1ee89c705f204bc17193370532088c3ec8d7102ba0cec2fc844713a11ad631b83dd138e0ad41c4836f054a1ebc35a483191b610f235ac831214604bc8d984a10d6a251c98e8990906304bc5e9463787ba0fa44e782f905fa0c4c18b840f05c60ad417f833d06761f6441887d31ae2242c1c885f90416111c00281811216082c008838f0766242c10587fb1c5618da4e8d21722ee492c92a891f18d5273e1ee83e9056e272e207831305f90ece0278cde85f30f741f482e1081e0ecc14a8d4700e2080417c833d043a20c43e98d1b0c7a1e224e3c37f081e0b141f4c32b07d1242e31e890a938718b49af438180a207144e1840f07024aea4e1c0510572037406049af8a9e1002361c4470e7a17f41e986c3262926b62ab833f0e762bb468c486f8d0218ea0e0c54f0e05035606a886f038118561d18614935716143ae49a98cea36e433849a78e9e37f42e987149347191c30886428b3b0f34107820d06ba16724d0c58118e11fe63fc84f093330ad410f458385d6160c3a2811e932f0fec20382c28d43121c14686a09323013472d498b890e33ca4c2c2e305860ff413449798e8250ea4b2c2f52781255617780ec92a70bbc078488d81822234064494d807e00e427284728f3b05ec3ce817e929319fc82d49258a524ff42164915a7fe33ea488c5510801243e6af86fa91ef23dc8c1855124a923de2a7855322ed171e22785c71799181622e82390cb61812200c40109fd12462238b65092123d631e82f519b923ce3be8ed3242923c619d82248c030bf457a807087bf0f7c30048eb8236075a474c2f106ba103a0a3c7c70d0e1b32019c033028d23961c2878b07b20bfa164c3fb080e0b22467c0a3013228dc4d688c585ca03c245fc3dd0fa921ce1d4840e81af22fc43980d68a8b002469b405780ae4f6203ec2f300f90ef62a284b683830ef40e048c18c7a1c4a3cec3d103ad180630081d28e5f2c0c9c844d58b120db43ae43738e5e15ec2fc837281af135406b45bb8b76475c14690268b770a24143904c86e70dcc5d9459b8b761e7447b859a917708940d1930305fe22be1d183cf081d22b619d85bc9157379411248a987aa18c2452d39f0e02104c2a48cfc912b18f474e48938c823442448c239160a37d2447c41f114a4f7a446c4dd017502a625082b1015117160e28120832713dc38d418ba2ba4594299916081ef0e6407b85c5032638d499c818a90db114496c48618952104a41bc5490825026e116809a90670a1c98d482b83e64eac216482589ae022a0b1c89f10b6058a40cc82510322c544ff4825a46a4904285911a9033446c58a9136900b13142524801851240a23e2c3d90e6d035e16f80d68f870d940a047bb8be2111a0bbc1230252160c0bb47b7838a048a3d4cd29025a20da3cfc2f502511df690a855303f205d427f476ba72607fc2a880910a8e17c43368b650b42104a3b3c04920611bfe2fa85fb09fd1bf610d86dfa546046236ec68118f1034e36a80d3124d10d61bc84348bb30924126840e876b17641da937e8d671a1c5f7466d89f6224427f46658846003404b825b19761956236803c8c6f001c321463585fe0bec3bf83a3081d0fe61198e0e80af015c1fc463180ae36ba0b6c05702d902b602b80ac8c57015c964462380ae4d9230ac0570f6d0ec602b83b08c23015c76c460f80ae3baa304c0571b3912c602b84b0852b015c14a446380ae118a2dec0571d31167602b8cbc80e3015c038455d80ae2492048c0570121143e02b88ce89cf) (ReplayFast.packedGroup 6 0x73c80d81a9141236820fbcaaf201a2a8419e904320b619fc01482fd06de0a94605831f171a40dc6b288210dda406c5fa83890daa41143d886b081e30a9401482fd06de416c33f827d20b619fc52e4029854a302c5508335060200a46b28add056e0ad407881f681a71ec406941f7a04a40ac7f8841d131d00a6550833506020a9482d8c0b0052191456e82b7056a4164078902520563fc40fb90268593113c447402986020a946058029057e416c0788ff10bca2e5a078d05b051207cc43c92ad157e3fd2057cbbd153d00a60578c0b0c961934550832b063a0ebc1d684070c7a0bd4180833d063e2abc16493c1005203c422488c517ea107435b40f1843a03c4020874506d618b436240f18c9a0c7c82d80e301e21b140bc873f0cfe0e3c35b90611192403c8099019178e4022464d0570a6e147481b9045178e406a28ec5070a3a31b235bcbf3202a41f429b8ac880532a8410e833d06562abc17580290082038c3628e8d034a4e8a014c63f00162a8419e8aaf08e200a438185610dfe17dc06140af954208741958aaf015e1ada462c8c5201a403c80b835120252316462904320a6232483648c5a0b6231476590491b9240da462c41f15e606b2057c0050e8a22e431680af1189302e550832b155e3034a188245001e302c60f831302da22e260fcd051a8e0bf260ec3250a7616b62d68e589837000c22488d5196d3066021938a8b23246c970845d047216447074ac9a0fe380483d49158e82245432e4937a6322b2249acc9104310fd61e68349080a0e2a1bac2fd05fe33541ad83fb06390b7619f837480c30b7427b91f900c20fd248ac937126a234c4b389150859301e10d849b180d30563aa831c90c314a44304c118a523962607cad71b15303631f800f0015302ea1882450d6d30262248b2e980f0a9426043759a320dd46c84c038a922ff628d841297df13f432282fd0ef207625f4c22f064a2eaa406cadd17151ade002803f007202bc172880c881318f4204462389f613fc212864518ae37140ac874f0a321adc311846f0cdd2f9617f87890f0e1a1c719415d87f6101c1bf8b890f0e1a1c0ae4bd5847a0ebc1c34bd3a64e3a0475d4bc78a662a7c48092d4933309244cc4bc596162f120b3c63d081e061c15b822111d2059a5e2cd6f088d2f0e27e82fd273205fa4c8c4a119e226425dcc533176b142c3fc4ba98a6a04625d3cad70c752e8e09e87028fbf1f7c3f086f69743067c2e7939683b313ec17d871706c21ccc0ec434f95420d3c2004873879e21ca3b6c42326f5075e1b188ae81e30f6c05981d7039e187c2fa876d01e12e761b28148973301540644b9386ba0d8c17d426186ba0982379c3ff0de517662ec8220810b01341558084814301243fe409fa3ae191c92c409d883e027437e811918e62114050930e813b107c04e88e1087a028c04f92da813b4c641f3809d04352e463a0944290430abc4c8882111312e3625083ca97170e1c17d832b081d2e2617f878905fa0ebc1ad840e970309742074b798466514a5b4cc6b23c92d965ad814096b3088c1128227054a2d6237ac04f00924072379c2ef17f11bc65b286f119861bd466846f18de61bc46624b65995632a43778ca682e32afc7a3817096bb51bc6c98f5096b70da46c140d38cf6034a5acc4bb1b1a10da5aac63d172213ca5a8c1a922fd1b7e0d486de969f19fc9154b4d8d0a48ca5a5c045261d2a5e63391c68d372a5c63241578cfe142c183804f05124e3c34d887d10f220ec956810502ae0a020aac30728de21f441d89010a163194082815527151b1610e86c4969339d488b4b4787a203025a2d30f107234a25a1cedf0cdd05663a78dc50e760f640ac4b418e2a1c6c2c09428967f1d04a258cfa86ab114c119892306a92cf63708670967717dc64a426185c608741304b3985c20b944504b37822a4a8c10d4b35868e04a2505ca0b05f9233e04988ce9067012441944178c7a105a3eec6451c5106263ee818882c7013c0b1463786ba18da21ac04f0869079630f81e4822f0cf408b47ef883a1fba599c41f25d52afe33f8abe8d37142c34d42f987fa0be2350c67f0d411c7e20f871e83bf0fa40ef4ab18bfe2ac2475c3d711d5269e32289a693231a0c4c844f9809a13e2086c4d902190a4e0078292966319146fe4b2f8966110a3bcc3a90ef112462bf851b0a9e12446e24b2b8676049244dc41d11352ca64728e3a8ff310843fc4b27809e46ba2fdc73d0e7222c453b85fb164b15ec2094b2380924002473c12d222d076e473845e8313076c2f6818896430f6c1ea8120963f17dc2fc86d2963b0ab48544b1b89b61b4a58cc7c71a050ef62fb83bd08252bf606184b515f92c5615690de962314243054b0585e61ba2581c23323d1201640285b91d45062e0c58b030a6e14ec9014b03a4e614d49024afd895a104a0eac5f507a205d40ea4af98bf236a2576c3cf00e124ae210892a95d71d7c7da822f1f511c8620f84a10e412ba62a7844095cf4abc54f4ae3867e07e42a9815b0e7922ee345833d11752b862f785610c4a16ba361c423067e07e4361864295bf0bbc0604add86220c542074adb801a47c209bc5a9283625ec1c492dd0e1e4fbc3c383d90d0e04dc0ae48218096208256cc68113220abc888889895af234c480886882c72bbc1bc81628d371a6c9c74ad586ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47dc221824f097a4d2c26e89e9003226fa00bc41d0d620e3c03285290a7e15442a4854f0102060c20984a9083a110c233923122d2303400b418381021a1c1c7854f0aa2107400086390a52189c2cf850f0ba648c49159169222e1e0c3c487af0f960dbc1c4919f181a1cb44b48963108e4ab408c8e7505020a0c0d48fb3051a0a948568acd20710206040859f09fa060c20e838f0aa245a491580810836174c2e8819f050a0a248e3801126424fdc85681d1233e06a4504419f8102174c0c1859f083a445c1c7855122d2153c918922d000218e42948be506de0e24140919f181a22644108841215a39d456d8fb2830702042cf841d222e060c8cf941b0ba60e245f24183883a48ac81c828d0926061427e86270ba617544f78a0513ee4f9c3498a02810302041c7853f0a92104c2a78551083a45a420e9231071e01942948c0d0306119c00bc0171f65060e1c780650886136c44a8dd10305064e1b38e8c81030e3c2a7808100ca0e3c2a4854f032613dc2d4858d0a7e104c2a88529033e1e146218785083a48b4917919f246245a41c2829d081a0dac5c5841d099247da1b5c41d06ce0d6c1b5429d883a45a4918922f0f0a1d7414e82f506d7068c8fb832514ae29643778a50853b10748b4878506de0bec985831f0692103c42a90ad09620ad407280c6833f01945ea4183883a48a4916922f2462060c9154193a7662be49914065883a107c0329216810338cc57c82fe80cb26f403285f90f5e107420d85290aa2153c04086450d6a2ddc7198192810310749148065137a153c2a885f90f5e107420d8529033e1f643438643246245a404091ef181a42b43968969108e04640d48137233d067e03289bd0a9e15443d7841d0a520f643e5819387ba0894918916923ee48b40a7c2ad15910206376841d152e48c48b491f7045e2bca032c9bd010218f4032941b0b521c2c3c14065883a467c3768081152e191462a8649137a0e3c2a792310aa245a40c98529181a053c856805115b63ecc11c9117144604b44eb89c90d8a23d41ae806504ca1bcc5c5414f8c7a06a408c8843108a4ab444392f323ee48ac1448abf09f20a9462e922c810326f409b841d222e26f41c78551053a0204165836b06ca1c52040c41d233e26f41c7854f246215448b4922b032614a404081d1215a06a44e2812d1f6600341c7841d08362144005922d17ea067a040c41d137a0e3c2a891690326020456d812d1f6502060c9841d137a0e3c2a792310aa245a4915841b10a247c4990922d238e0a244e68081181a053a14ec3b5083a445c4de838f0a9e48c42a891690a7e047c428922d17ea053e4de841d233e0e3c2a891692456064c20d80010c7214a40cf800b001a00447d991c7025a39d414489c113ae210c1d092ad029e27120cfc41d000a014402b90ad238e06a41578abf0232211c44f4193937a064c0cf87750eee13f438782fc833f107481c922b03260a344de86ed0ec600042108639033e1e1c88b836f0502227c41d885b026e13f45d0919f0a02061497e8105140e28142ef839b0b35067e20e903924560a342d4859f09ee467c1f99117033e0a740c289ee832710744de838f0a9e1544376841b18ae48a45dd84f7183e1e140c98a9703b21074918916906020bd40d18be923ed064e27b8d9b0325307e4de8bbb0ef2106c321870d05f92eee20d878310a613f24dec41d0d611f4e19287d2823f1d1408f8144802f107491784492462119427292291eb61d0467d8bed137a257c00b8bba981b10745fac31f064a2a848fb4bf3937e1ec49164bed822a21243954bbd8a6e0c1c2858d511ea10be618b93370c92083c1ae800f05f20d22575c3910bf528d698c931d17a51d7e575875f146a08e48fd4a3f947e39d25cbc42126512e361b782fe970340bc7b38233207524ce99593bd04de332247ec5990d0a0de496a893311fa1ebc95686d3054a100a586c66b228529762438a5c94570c7417d4a1b85fe0e8c17d4a09941228ac34c8a1a95930c945648ee295e70c94a008ac9a7ca1cb2561c51311692976a3683be8c6318c40c64a35845a1d7a4cdc0d70d3d263e1208243081d25e6195899a92830a1c024887f263a359a464c37106c226ac222475792f24f3c6b042d9862e0dec9ec82fd16621d5c16c48c58c8a16f494d832b066a103c56e82fd07521c6a032c2e32539018e007820a80bf017c561806317d9017e02f806516191f4e0d482ab0df91ade31e86b705fd1b1631e838505fe0bf41ec86b791ea4fc2358c421244d179637f8c60865308bc2db411b823603020b2ce1f065205921abcb93170103c60258c04805300a41108249044e2a8419a85d9199a416c6058aaf0c7e192c56e82fd190e0dbc81480f100860134027800b1fde009c5fc41f78a762f02078c67f05121fda014caa1066a0cac01482fd20b6351c1b7821d054a302c19e80f1033a363c5c584630fa607dc81290430cfe40fc822901b05121ec40278a35257907de550832b00520bf4078819d08c60ecc20e8aa1065600a417e80f1033a118c19a8b8b20b6302c0fb902d1c46408a0fbc41d20b600a417e836f054a19f495e40f180520bf41b782a520b6302c33f80f1204a3fc420e835681e3416c55080290cfe0bf46a3836f054a0cac19a8aaf051209f444c92bf128203c48068ff3009a07dc81f82b708c6) (ReplayFast.packedGroup 6 0x108c7498e9721f6144c26991af0c8e190c33c8db50c7624bc7cf883b108e234c98c812d1a5239d4659842f1dc608640888305060614bc29c845709060b441e388c689a70004289874119ea3e7c007936b008613843fe930f0d1a132649886f6895319140db41278002049a251d2ad26322f4a244c52915cd11ce210845f8b3e4e5a210c413095e119c221441f83460bea16dc219089e15d2125c40f04960d2201dc2db0075107686392790942493220dc5ef1649072e0e580c287e7000499543eb8c5a05121dad2a103010e6e29f84b0871f17dc209436b89b61b32179c4490f81055e9109115238a467490e8157243108f634181db80021ff200bc001002d067e233841280331304789840a802f141c4874001883a0004142841f242e26f40cf80170032153c915923324620a2414691c720724cdc008922f040e082c3c783130326191c11e81db2451050e08e814281eb1bfca124001833e18e400080f504fe225c970889912c24a9c420841d083e485c4de8529002e00642a78551246648c48b48c0d1dc603e408c91f7245a0884111832b066a0afc15b90ad081e06a48cf8c8706020c4c0f991c6853b1cdc631873c85230f54368428f87520a3a126c2af163903d607a82a5083a067c00c8221055a47da0cfc41d0842489c20f8401242d03d6152841d0842107c90b9227245a03d485682ab23ee088400c840081eb107420f92170842489c20d8001165e12cc6928d21272614a400b80190a9248c48b4922b044230340cf86d109c603d40d3811910864ab41988cd506de2efc146828920724c848e340f58192031c02882f301ea0a84375419f978a1f541e98b8d1499060e2bf857909f500de143803682c73dfc1558faa82bf3f2c096912a82633f4c0969132821b04b48bb40cd882615ec0d24037830a058a017c4df08e500661138017083a000429489bd00320e3c91592330aa215242a79169246200bc27b8037087e2c3460680cd1b4e09348fb87af04321b4444282a5255a1bf49c48403034e0dbc9ce919e819b0e3c20e89bd0a9e48c42a89169006e3034586843f002e48cc11385291d4248b43d88af31502296c54a91f70d5608745244037805e10744de838f0a9e48c400c85490a7e005c919922b165e0434750922d095612c43d880ad1dba174454a8a9b0d2629e2017c41d137a0e3c2a792310aa245a400b9233245600dc00c82270842107c29480cd0b6a189c0178b2f1d4248b476e87b115e627a45368a89152a47dc2b986d52452094436b845f1f66238c09689050a2900be11389bd003210741c7854f246215448b48017246648ac00086390a5211240af8fb3005e4fd48cf8adb20720a34577837911321fdc953813082bf10749189169181a089c0c140cd883a0e3c2a792310aa245a42a4853f0a5212c4209810d0892119c0cf8fb2806f0da42be812b003226f400b841d0a520e3c91985510a9e45a49a59231006e2cbc9168c0d01f2212408a4019937a089c20e852900320e3c91590390a7e15442a791692462033409583692696303408a883f108a4b844438863026350048e3824523ed033600c813112a626f41c785490a7e04c4209841d0a9e48c42a89169003240e4856922b044e14a40af843f181a03347d9803b1566003c8e38863052221dca1f884123ee2e4c08c8249034e06a431a919f0b4209ae2318180819b107406688e7133d057e098841d137a0e3c2a79231003240e48568017246648ac0af8ea1245a3b7413587b1152a033436a8fb3054248a20afc131021a14a400b89bd071e15242a7841d0aa245a412687af246242b400c8b0d181a1b44393815f1422233c527424d871e1074918822715e647dc2218b0d181a22ac45f821d14b504c620e89bd071e153c918855122d2006481c8493215a005c919922b1dca3ba411384c3049a3ecc4aa80cd133e26d4098848904d61a8c25489b7053a1ecc2f589bf072a269214ec41f094509ae20e9231002e48cc7508bf2849b107400b923324560e3c2948467021a13742548c0d0f4a48b400780f9238e257c9708862821b110c1c740a7a3023f440969130803326f420e841f0032153c90b401984d6006405389bd044e10741c79231245642b48e3855122d20a748fb824d28ee09441248c0d176607448cf92290dd606a45138a2914221b54327821d245a285c0868de4853b0c94144943e84d70064053800d137a089c20e8529048a0e3c91890ad23ee15448b493f7064a500436f919e814f10747d94019853a26f400c838f0aa2005420e8529246245a491480a70022099488b83eb025a30344ed8bed13ae193c10e826b13c9029e20e90ad137a0e3c2a8916924620a7429f93f703a2467c0d48a17002a00042948443181a126c50881192666210c4e29341014d0a764de838f0aa2089c20e8529089248c40cf916883b71d0454c4019883a107c90b89bd044e10742948551246245a400c8449033f30340c1d117010339d44078ce0803310744de8017246615448b492310a7e089c294801901021ecc0c191f7064a500444488471691060e20e91691dca3ba43268015083e092c12788a5181a4e7c079934b0b6a445c09689db133e2fb4269857103b5020620e9169181a1cb488b806592d2211c73a4019883a005c91989bd0aa245a491885490a7e005411385291d4248b43d88a6d15e6)) (q (ReplayFast.packedGroup 6 0xbec17e83cd081e0e1c8dc86850b6d08a61918001022246a429683f7083e19148d68115233e13fc2c684fb0a0210947498c570cf211cc33a870905fa0dbc2bb91b90b6e22d44938c970f824bac115822909964a9c4c0821b0ede46c43c98795079111ce8d68115233e14bc27d4323a35a04548cf811123520c8c27d441fa35a045427d851909fe172418f832505f60bfc8a487090f3e0f4437f8add08260974237853887ef3e7c11682f9043222244698115022246a48d684fb0a02184c8cf42f9822a46b418f8325229213ec17d823f96f6049208ac41f233e04548da91b7047e158c17c8529022246a41fb83770b5a46ba1fbc115236a14a408891a907ee3e7a08ac23f0c920be41498114847f08fc20fc8bb05f108fe8cf82f90a52465c23991af09ee3e7c08891a9089e46b420f833b1cb2177411f88d70a0213f42f785610afa46c42e3865b203e089c9d744f7822213dc8d4447385f2107c19e9197083e04548cf8473078d08fe2948449030617742b08501047d11ce00082f9233e33341288111235246b4557832b236e158c29484250c8a315c23982eb09fa14042ee8449008219d4339816d0e121aec1c38573a36638048dc41159f3e04448d482f9155e45242b1852921f604b408a884511ba37c48cf4563863e107a27bc6052361134e28087c0883f0bfc20f82f8898f1a448d842f9898e0be48d7919b0a52134c8cb919f022246a427b8057236a113c72c88d725ce32cc87d44d38a52466c17c91af098e134a2a5d46f21f513de0078f9f233e11741198d1c89a704448d48f19233d131e17c91af022246a48cd8529063e0bec8cf83011cb2235c97092e7170a465c9ec91b5155a43ea17cd19f23360be426943f788a2131c2ee43718002236217cc4f7235a191c17c8529022246a4212864307ee19e41b8854a87db4afc1f6454b80022a7c49388df07db4a9c21d83ed043113de18f83f785f246d48d682fb21f6144c1808647022246a421286430cf213dc1fb873f0a83000448744f78c8e14a40c985dd0892114433a825b1f3d134e8cd919705f20f1e1e391b4898f144c87d42f985f2465c294839f822246a418b805708c200447cf919f203e37c446b92e7131646c217cd1ad05f246dc2a991490e9e152c2a08645084a190c294811123520e7c28d858308260fdc18f83a1233e4a7c04e8f9f214611bc9b080e301b22acc0618afd25650fde50d83f705fd0e7e26384fd0b9a1dd42d742f985f2467a190c2271e210be638e8645235a10943218679022246a429482f91f3e0c848a4832508e613f4280839f0bb911ce32284250bde2b842b08b7d0c5a11c42bd8b42864304448d48529235a0c84191c5010bba112432284250c8619e42db8323044e0c7c33a870905f50c868d6854d022246a42948645084a190c33c84fd06422b9c1cfc4490647000497585b712ce089c783872a864300042c68645235a10943218679022246a47498e97063e0c8419182fb05fe0c041b78577237216bc5738c970b6a4ef497585b7089611343d9861925c226041148d3b03e60e7c3b742f99be2114446b92d921f504468cf91ad0802044423984d3235a00042a791b70a5246bc1f48aa1063e0cd417c91b51ac246c427b867d1c2246e428bd3eb081d0be65508335084a1924997831716820bf41d48777071504468d6811108010a8e0008e78822346b423984d30a9e46dc2a8853f054646d408891b085471094324932f062e4f6454982fd05f22d043bb82a288230c3465a841089f30e6c2214473800246b48cb84d3235e13e420089af0a5214fc2a48aa1236e0c7c23991b51ac233ec4af85911f3e13dc21085170d0a46e228bc6270a1e140435290fa89ef1a0c8d94473a35e2a8420085490a7e24448a491970ac646c427b8f9f0a2e19ec33e91b308e646e228bc001125e25bc43f931d203e170c0218cea89ef0c7c29485171026211427b4563800246bc4889149232e10943218679125e205c28b85631f3d15c60268cea8ac700043218679125e4c7443f91b112de33ac80f80431125145e11c8d2721f513e68d689112292134c8d7919b09f246d420085290a9e145c8db44f9a35a134c8d7919b1222452427c89af236d13e6117842517d20c94a0083010b6e4394444867911a6190c5f791b10a0232b2269d19f000246b43b5914909a6466c200852915420c7c27c91970c8e0a4c3048f9f002243ec1d98e2489f32a8418f84010a521dac8a484f90dda1b6c7cf90fb060e144c73a8d29106a20fa29cc6e50ced14be28082f289f326bc8db84010a9214a4380864d084a46d460b8c570b7a19e418f84f9118a4e7c5fe44f9800246cc70092eb2372259c2ae872b0e7e4ac45a144d3800213e48cb91ad0c8e06dc6da8f9f0cf21dac8a4863b21f6134c20045158eca509227cd1ad0ed6452410884f9236e153c2d884831f3d13e61e380010ed645241928425236a315c33c84f9236634042db90a3045a12cc1508f9e89f300043b58db1229113de73a90fa89a7211c46f85291cea37c419291a90a9e46da241d0fb2336467c8d684831072134c303888125b2114420091a889a70c7c27d82fb0a0237ea241d19b045a07ac00a91ad084a221c43d8813280251bc0c78ce11a4e46dc8da8301089246bc17d832f154a315a1e3d0fb0a260c1c2b191b0822300048cd9149064a) (q (ReplayFast.packedGroup 6 0x10c641405d8dda018487d850900ba0c7c19f914911da14d48d78c170e9e0fb447d8dc080bb018487d85090dda0bec17f83010a7a46bc60b874f0e761ce429483d315ba09747aa867480b7467c02e805b2369017603090fb15ae21f44ad938f060e2e149f691af0b6214a46bd86992361016e0008423233e0184275805b063e0ce487d850905aa46bc97990e51112234c3fd842f008601741cc42d588d61d3c322846d0fba19d412e8adc80b70004211806105f60bfc18090fb0a120d4c8d7822f170a0b5443e883b020a4b5c021805b0733002c006901e86a71d3c32282a108da06dc20b86750cde27fc12e80748163003c12d82a10cca4f5432a80b11e1508c68db801b233e018411891b506a60e648d783f10b7e46a21f8d19f00020184211800f0016010c8da8c1b00c2108c007800b0086141c9e687f8873301848da8507236e191c230825b06020c3c1cc91a90a6617741e4cf110a390e662d88e8d07e10d4e8cb919f078e08c600d8231232e0b6e007805684630d4c8cf919b04620b6c8d7435380c204448cf42db845e0d4c10c8229287e222446982da86a7018418f82fb06022e1429e887d18a246a2118d1b7003601848cf919b02221914118831f06a646a4030853309e223ec4b0872b0e7e0fb21a9c0010b620a8423681b70a5219e497589670e561cfc33a866f04ba1ae403a85728463191403082fb060243ec2848231235214cc76d860b12b223e497084c703e508c62d881b70a523bea114c001170d006e00d919f1f3e466c0308229236a141c118919706a60c7c19f90e9229246bc5338647235206dc33c839780022e9a1a9cf9f00c2141c1a991a914ce114471691490a52279a1a9c06121f60bec18085071f3e26b48a4830b9a5220e441a88d111f221a2118c0610a0e08c418f8001045a0864a1f8889254e234c49382db898e10ba118c0610a0e0bec180818f10fa21ec48089310df61cfca2f873a8453006c7cf8061233e466c2758229062e4f640d5831f229243ec28493790fce46bc8d484690fb908a6376871d1f3e466c030919704520c7c19f9149046246bc22e90e921ca25d45558a9d0a060e5c1a98749114e0c2a118c229067e45248cd8f9f232e018416d87e7235208c425442db82220182118c67902ed08a68cd8f9f232e08b403082fb06020c4487d85090a42201c32c91a9235e112455284a880373e7c8cd801b236d044628490fa8037467c114919700c204448da850707f246bc32382db23520fdc00d8679036d006e0008111236a018428383f9235e08a48cb86471d26249c31d92a712c220ec469890104360864216842f05a2089c118801b0892116c22b867521f61cfc0d781011ea2040c39485b907320f221fbd19f063e191c03082fb036e0c0433c8c490e46005a088c2290222465a1a8c537147e5022088c06100ae43ec28480110222407a191c001090e4efa16dc45106a108a60bb81bd8cfe46c20bbc001045a249c9de92a725c20864648818e822b191c3214111913646c2030d0fb05b646b408a8387067208a49a28177235e01840078057236a13ec27f85c9022246a48cf87650e9a149c5569425019a060c46693eb18e24afc20791b31e7606f485142dba36e04448d482db229214ec8d68177235e045427d85010666467a16dc06104520b6c8cd82f9867618ca16dd1ad022a08a40308177235e003c02b84fb09fe172428081112352467c191852703060b6c11383f682ef08a48d68061022a096c007805709fe107c1fb4061a35a045427d84ff022246a47cf817701ea0e1c0309149063e466c17c91af2676222440a8c6921f50be60bb91ad022a08a427d84ff0b921094323864305f21d943a69425019a1dec39b42f989fe0c5c17e8779029905de08a91ad09fe13ec11491b702ee46bc553839f236a1d0417c919b022246a47cf91af08a6045455791490a7611dc6a542f9822246a47cf845305f21afa1cfc649062e4f6417e87791681097e123831700ae4cdc17e80111a8e4f6a0bbd1b702ee46d48d682290c8e43ec08891a91f3e10943218679233e08fe00088cb151d05de8d68229062e0bf408a84ff09f604448d48425073e15dc29d9425229217d40bb42298452465c08a91ad09f613fc030919b04be46d41c3831f047e46bc11792f311024b842a5423f845246b408a8387063e465c12f91b501ea08fc27d84ff00c2466c2e490fb0b061d94381874d060e50940668471175631c41138677160a01021c3c4ff09f60bfc39e85f302b61f1ca12425f847e46b4114811509f613fc030919b0a02465c08891a9233e097c212862318ae1dec6e240f589fe13ec571833f242a4cfc07a423fa35a08a408a84fb09fe01848cb8f9f047e0e1c8a44061867a018417f4387822a120a11fc4fb03560cfc11f42298452465c8cf91b7078e00048d6811509f6140408891a9084a1bb428c919f08e62a8419d832b0e8a452429d85dd0892113c8d78c1704a233343398c570cea01040b686bb0e7e1c241c391b3090246e2239d1ad022a13ec280811123523e7c22885dd0a7645245958b9d0d1d08a68cb919f233646dc11483c6883f060c38143f7884a00fc9bb8702864704548d6831f064a2e8c8a44229a35a045427d8501022246a48cf822904bf46bc115c22f089e2b2c2164229a33e0fdc20f8229044e097c12e8bab0602) (ReplayFast.packedGroup 6 0x1424823892780d6493a487c04b19d9243624d85f4920b1174119843691ff09bc10b48fb8cfe14b20dec97b037a4b723bac4a12582239a3a4c28d0ee91a3615687490d19128e28184a30a5923e615683711d021a3247ac1a723fd23ce33f84f891cf1a0c471c889113e2f4a46ccb75107d235e24d85dc8bf31a0c2fc48d188920a146e18e56919f0aac33f865a91330ab444c48cb913e22241568749254907b60c280470a5e20e429c881b10ea1424113842d25de040422481ed00cf04ac03380cb0081232645381aa84f70aac1fc8889113e3aec18f827a8eaf19fc3ab48c78602107a13dc2870b6a398413d48c59fee121c86a48bf9f0223cc7bc48ab8a761f4a453c3010b6922663418664912f0aac55f43f3855a1a0c1f948938cfe076a2efc2870bbd06e633f81b8910f08b404248858cfe1c8a441c22f10eb4e2c377886f911224d2431c5770c452176027807288e71a0c23946078096181a42ac04b054521263958218908f144c5f148438d0620fe02781da906708b4395945c882f1a0c143841703e520be33f8289021d208664881f290270a1c6cf480f958a4bca406c36f0cb52026180831f1555201e158882e8ffb0fe444f45f38be6284a3fdc2870a951fde29d86a48feb1d749d1836705f51fa611387e88fe70c7c3c347f1860e1ac23f6d2970b051c7e1fc871e80eb28dc03a47e5a5f214823f1c2b5229d1f66284830c8db7094466686db08da0a8432293470ce51ef65978da7161a363a3dac9410c451ece257818681cb152429f841307360ad40728b0e8f4b037c486479f88a216223cac6230cb621fc1b781f106020bda3c9d39f0e02100460188c48f0f355c27b477b8a520c7c30b4465882611941e3470589f61c146384779a54e4afc3e386870432085c18f82a5267e2fdc3694777a64a0c722f9d2bf09ed0a762f9829c837b0c7c0de47758a5a4c745df476f93fe0bfa3abd31d0a591d261b787b48e8b4be42974737a5ce147239ac1f9067e27fa395c3f911111ca611783f28e4f000c46a41b98a3a4b840dc47238512152a361c557067e27b43614711855a1a32000c00112651c3e00087568e17000450a4709800250b2050c0010141020e000808281a7000406941658002059237ec0010fc51bee0008b4a810b000404246ef80024b5a372c00117211b7e0008d008dbb00045ac46d78002220a35fc00115791ac60008b448d4b00046b0469980021cd2349c00110dd1a4600087e48d1b0004982467b8002325a334c0010db9199600088328cb7000495e441580021052039c00100e519560008f428c7700049ca463980022f2231ac00126d9188e00087bc8c2f00047004609800236c2087c001021d181e0008d0e8c0b00046d646038002387a2fcc001174917d60008bb08bd7000440445df800231622eec0011ae9171e00092d28b6b00045fd45ad80022daa2cdc00116e1033e00080ce8b07000457f44bb800212ea2bbc001191910de00084368aeb0004663457380021c422b1c0011a1915860008e208aa70004712454b800236822a0c0010fe114f600087ec8a73000474f452f80024c3a296c001125d148600092ea8a3b00049de450380024ae227cc0010c7513de00089268007000400144c780021fd224fc00119c5120e000849e81eb154c07a4481855a1042239c66925524bda235c645084a190c2a78dc50ef613fa234c2271e0d116e119822888af14cc47f4447864a439220fc0010c2d105e98092f687f300043fd43f194360fc21fbc44915cd0fc61c583fd06390fb614490e487931ddc5a043c789f211121a9c4491cad0d1e192822884ff08bc1144213845a08a20dec301175d006e0de801a8223089414c8e7a80c3114c447401ba33e000400d827f0426018408891b50a0e4bac9de863b25f24b9c1a391a917c245245788245048e3e7c18691ae868f2b5c030412595e20d1c09282270c0509fe0008061236e04448da850725d64be413f8edb235109fe0008061236e04448da93bd25ce24bc98e92eb1262141c109801b08460d4c8d7830d1c7a3e7c180800f2862341400582a5050a010c13f43539a2e232465b84490771044600082130c92018400d82931f3e0d4c8d7845d277a4b9c088842c86a7006c10980610c12004487d901f0a120c8c8d8406580ca03e2109c35304250e669ab880c86a722ec00d4213a32e46c400091b7042621d40dc4213844e084c8d980010036363c851804d1735084e000801b1552084c49792e123724c741108223054a0f5455f8289214607cc15a830117150cce000822104460a9418f8cc71b56380216ac001172909762998df084632b7417e42138002018400d92b9199e084c29485332352088442e84468427000400d94071c0102760e680c080bb1d3c60a405b8a66114c6458e508037466c00d8231233e018487d850900b6003c2758057236a148c02e91a9042602748a4833f14a6002c02183e70c5e235433c8aad022a46ba109c06100ba46a40078057236a142418f82fb05fe0c041878213235e23b45568333229223542948b010249084e180831f0c8e025c12d8aed04ba14a439d873f0a8219e408a8a3d042628b212ec3c91e5501760008061001e015c8da8ad7037a18ea02dd19f232e016c8d4805d078d0276030850717c214d404e87f311f6240c851849b10824a9c1f381190436)))) (q (q (ReplayFast.packedGroup 6 0x25ec18087830a8a1e8c23d8bab20ae089c237c46f1a111e8e96e831f12f60c0481c8d0913b211be06d800d25ba25ec1ad838900aa11ba23dd2dd063e25ec1ad8301071201545d5822708f6342400680db08dd11ee28485d3202228bc29a844920b619fc624860b08f641822a2d2dd063e25ec1ad8301071201547ff8d09001a036c5d5822708df395c4ca847108de07144a1854511464e6a3c1c8a712f5174e1c4897b00aa071495b83ad2735105e4bd8301002a015420b88a70e0a00d46d985b115b614a482b812f189900d696e803512f60d6c180838902961d8c9258f05208e142400680db0ba617744ca822710de07c22eed2dd12f60d6c19b83808ba70c7c92886830ba62eac11389948ba727d44a14417802a225c8908fff1b66012420b912e83db20e4290407380e607b22aec885207901ce00d804f0bba01cc4428fcc80e701cc212801b022622dc2ae8885084a22dc941905b108e44b22aec3f9113e21f42128b7d025e2214409905a8137026c0ed4353844e0d4a039c01b00e6013c442926c8957117c2ae83c680eb12ac1e3854f0a1e167c9cb85d30f0601d444a47838f062be43c44629810e277445045eb910a4a022f1c885249d026e0418271013513be18087a2898b1b840a344a58a6614d48b940e181c200e2039c07303db006c0278155910a48aa039c01b094a013c089809300e60f9c2ee938b1206232c0aa8f991f1e36fc6dd8c3d18ea14d4284844d089613bc652859510090556027938b1196227c43e8875044e0f9c46a890302aa142439581e903da10b4808906108922f5c23dc32720bd0556479847a80e7013c26285e30bd618a4391804f0c9a3f34039822d2502055434389328c53193433c867f12663f3411681548bd7013c7e086290105178e7c78083051244b2262c04f0226131428485e3054216c42598529025e12522f1c11303d224ba262c04f22420a8403984b3225d129600d804f094a08b443a44a58036013c45584a51f1e1cac7e981ab060217ac7e644a5809e4e2c465889f10fa21d411383e711aa044c485847b0e5607a483081ab0602200223dc3e711aa024c7228e411ffe395c22484390db211ec21685e3098a129429585051d45242e02781ed11e7204c473c67f225922ae4558f8f1f82142462888f31f9922ae00d81131156239c56d85b11ffe416c29485091215239e089801b1156013c890904703d314240f4938b194a235443e847f085a234646884289157013c14388ab054216c42598529025e313446bc127225d22ae8908509124d1cae299872a8e0b485c81c87051f6521be43e842f91a62404217842d09e221bc27948979f1e21a48904887834e47ca400c3f910fa20040f9486f8bb616e42b387d3899601b23a5c50716a91cfe34387c719ae1aca382c05310d104de9fc85a9026e127e1c48bd517c9044e089801b0e0a25ec18090c90bc20a2424f472b8a121fe2382c11300364b7418f804d112d194e39f8c988c530a24927461388a2000c36c88d50a524ff430945dd845a0fe4437841e88d7426485086a5213d0c7639594008227044c314427b91be39420e0c4af15d104c6428854f0e0a04c2089c5dd0226012c1fc887d038208b40f883010a824a9c17d831f0e95070649a8fca82270c7408941639f9a2edc7e841138bba044c13d41318a9e07044d084fa8227012c21287d30ed604c40b19169035214bc42281130801058e0258211110e150495394011dc608b40b141318ed6012c329846b0352166c29788d5108a044c27d8501085a112446b8440822714a42a78131022511ae3b590f323063e64235841f060e4602329c04b0ca6221a44bd2650a81221e4438f988fa7193402591211f8208b41fc88e710fa51bc4c947778d0e1f1c58d81468d2b0fe447145dd8bba012c2a08539254e4ab44ac45dd8bba0c7613d8777009610942a08539254e4ab43e98b7d1d76225c18f917d05f6286c455831d250a1d5434a47d380960fe43e94777829609ec769804b084a15041fc92a70fa62df475d831f0eed1f4e09788e28eef0bec50d87768bbb177413d87d3133d269602586538ca615023e9c04b126a24444d7840122f649f429487d2933f17740258935249917762ee827a8d6f1adc17e45dd809614e4956899f0ed60a8424d88970bb9267e02582ab0a724ab455f924e8edb17dc3b647ad89b612e2359c7c70d0e1acc3c2c7850b9a1eb213dc27b218a09ec4cf480f845e21f4444880e933f39949368539255a225a4b1c6230d0628d213dc27b0c53013c2e3d0c90bc21c8a13dc629171e227c444895916e6240c5c7889f1112012c0a5827b0556225c4718ebb013604bc18f8fcd05f648ac18085c7050a258c941850718da3b6c294933f2509258e17f8385001a0bec50d8b7d15ba002407388a084f72e3c44f804b112e09ec82d462992c618a4862493587f224d24b1c629105e49b249ac88912691a362f081da8c531a34314495b83e64c045df4629a19217840278289271617ac44f83010c520a02346c68d00964e2c44f888912b3225c68592768d1b1a344ac486988463442346c64d009614bc97c853d25ce4e2c44f8889112e1a3491592810d0e21a449945dd8bba45f24acc04b2716227c44b924e92ab214493c4935845e24d24a9d3f105f924d610c8c910ddd239e99e88e724a124ce61981b6925f) (q (ReplayFast.packedGroup 6 0x167c1cf811d0a4d07560ff81d5143d07062a884fb0e0615fc43241738bbe4f6418b8649168205cc17e410f821e393404241598b92153c0ac84910a320702389c32509ee08a4953822f162a3b8a379c66d0cc11b0e32593688d83397c0ed4653864a1b7a0b2c36f02c90a8e19282a288cf391c27c42498f0e194c11440eb8802152429f839908be0924209846701d6010235dd1070c2e440a2e6d08d0aa63e12257c32b066a155c20783af12c910867f485532289107e35291930c2e46521d4c39908be1eca0c3c9af1542100429f942906560cd45e28187080e0c5437582fd07522d0438b863d0a3617320c3c9af02de103c0b38713030e146c25743b39c22145a077c4010a9214fc48894770842107c31383b301de2aca335c32b066a384423189ca8cc313ec405844087cb0f941a44659844a088418f82270e1d18a600893f6893f4fe44c485a9093d093e3238423048e1c0468b8221135e097c1f48643049e4ac433883c3062618aa2efc2d90a361464200939f106d177600880568163108c00780b10015176600d85d588022a84294831f0c05173625786ca82230cf408843b38c360eca125c35d0495170e4728b888b6b0c1c40f459585c61bca2c3c407167102b630d80ac849f093c3ac4557a6ae2e2a292c5ef0f7503d63be80f48a1b109499744ef89b22cea0ebc2e303ad121626e8ab0806b07ac01a447b86da100403bc53f00ed11ce8b2861722c510fe5508701135e10043c9824f087d11662898634876716841d984fc8887456c7d48635221102b62e680ad09f910fe221843f08b21b049d84459887e088422c86610d7206da22cc8950d99110e22184590cbe19ac0db86bb044111666f286cb043a18f43384455a126420c2a98f7a885f10bc22a8617231e3f8c2a9913e88ab463489e85531fc110be8c58fdf0aa644e220fcaa1066a0cac2008cbf0a9214fc55784670826168427e85d502fa1e741be8463000a1764172897887e7192c34481b6849f1d749d1824f04450ece2ea879c86db16849cb435387f21a4a13cc501116900b621193910aae14943db802d0b0e078a0f4c6a52399063e06d840a80e70ab48f0401d825a007201ac18f006a01cc09b81e8806b00d4039818f24d509d636b821a84e308bc000827504f234f2137c1b920b508ae82c88b71f95085602485de806b00d410a818f926a013c0c74215820e01cc0898215045625ec96e838915ea0c0418f85b5175641641138263801a036c4ca422b80e607a6593888524ed063e00d897b10124b7201ac03504de07a4117818f037b06e48be418f84c6063c7d981bd0d85063e1158509031d098e40788df00e6044c1389039116e098c91887bf0d85098e108853327be10f4224849b07c6395c09d8f3904c509c640788d311be113c3eb935b19ce11fc24d83f9008609c43df82dd809e006a138c11320c2003406d808b0e863d4c97141e980e6044c914917b20b20854138927d0f7e2c9c0f4912a84e3085403981130a6609c493c85dd164e21d41a986d884e31a0c1f98353111d09be1378049110509be039922922f62324024927d0e5644aa0b0c22f0372493a01ac03500e648a4117806b837248aa01ac7a3006a1424039811300d60b748bd822f02c2404456d826f1f3105861178049050e11cc6508c0922fd01ae0398113249a45dc11787bf0356006c180804f083e26c432c8fc11026411a01ac7a3006a044c035827115b6058480842718a120854117827104df11742088d9904de3282138c5090ec636fc6dd89c709f21b0c0a5842e842b01cc7e5822d037a2c9c43a416180e6044c82c85d3045e0ecc43a406b80e61424089805900920a1c093806b003625ec2e9830122fe3024415406b850e01242848093030a01ac4d88301060e0bec17e831f06de09c41178beb194221dc43e844908aa1164953881d10b62cbc10a8bad25a24bf40b08f31055212142ca850c84e330cc400403580e614242758113249a45dc1178847006a3f0422e8177082209c46504035a08e0144926925512ba494c117803501b600342e18629050a328422483e308f6212c1b684ee908f226c9274813889211ea402c22f0e111e8e3d18015031f01cc895818f0d87006c027888285bb1b0c16e47a380e61e8c0894803a4aa3f4c56d90609003255492647a3a24244ac7c78adb045e3ffc47387088f0704bc0ed446582562cda03bc54908c901ce039813700ed1cbe19285528b471cbc2ea880280eb36cc150846d00e9151647c8fc48137168c04d441786e23f3a03bc077082e01cc0de8fc880ef105c03b8fb3037a01ca03bc41700e6151403b45a3845a000413c827516fd15160c785090a8a08b422892d91942220447f853c8a8b063c284814b0ec636fc6dd897b06023f34144886f03e5063e0de8f8e81070c044bd4077882e044c0398055010615140a5897b25ba0c0418f8783084647c403b85a30ec6063c33f828903e621dc43e887910824a9c4968ee1288e4cd421789f10a122df4897418f9f9a44b47948f25031d168e4bd830102961d8c8798f991cd239b40c74077871201540e2854712864e6c2d180770962102a3c1c97b0602052c3b18fc122423c14780818f831e1424437454580264dac82340838226015402c8049050e004c04189cf001511ee1f18e570256089c4a84417822601cc20b92dd063e) (ReplayFast.packedGroup 6 0x56416387b1049a2d7a075c04501de26bc86780eb212a07040ea805681d70114863809109ea03bc296931901d642a4192933b1efe076c00780431ca903ae022834f0a19024602280ef01d642a404890c70c8e1ad424f8249219502464d78091008a03ac8549095219e04c430490ca8263011407789af219e024484a80eb21520c946aa90cd0bc21a94294840081d7011407789af219e02441278401154204dc8638529063e006c2f086a5009e03ac86640458262059402289111c9e128a022c18702ca04c40778045049e02c43238107135e05cc0db8679082a194c7e9928f2266013415585130cb636543584415a4661d64918418782623ae4251816581de01141278131242601341fc8415241504c602280ef0c8e1ad439540458262061c022413182ca13242a781311222460a2a7c1650862132447b93f9003624442fc917e899305940228211020e26bc02682ab09921ad4362928519aa19fc40644c9826e09e6945824990ba006a0b2c04502ca061e72f84a282cb061c48880450e3a084435a81370d8a006c66a804b06de0594467917c82cb061c09b801b0d6a011419282110e3a2444362816519a9061e0228279008a1c740488137003626944b1917e812302440774045830e1704022818701de26bc4888aa1230619ac2ec4045830e09244d79231251603bc4d792930d0214b427c859b25ca006c022862920c109260c382490b810ea63f78faa8493244445d83a8830f03bc38e872b1222153c0c391f72412484c9058173221619f490785130a421d043c784c8830f03bc48884011542061c294831f0cd609222a7c72b01de214409b86c50036012c1d9889324150ece1f483b28a1b03bc2008aa10a520c7c75c84c70dbe185c3c392790e824a22263c6890a190ea607793eb07d210045509357026e103c71986370036088415282e10752003c00885d51f3240448b4917b22fa117452e43a98416081c17a86b6870f01341fc42a38c12478213cceb9094509262ec86688427013c3dd41bfa8d610b20accea105ae1f42089c47f04f103f68b7861722e903be15180ef214e198407e81132382479c488875922a1044e8f388bb08022a848f285290a920c7c6b4843f0d0a061c8ee86a523c503f68e3891122a203f409891c11222454409b801b0096479477792e5111103f609b85d881df0a8c48880ef215a425408990d1069e42a41c390c909ea06fc867854f01fa13ec2d881591efe0a248668f0d0ad621ea0dfc423064a084c28e8f7f123a0a8423685b10a52092435c8c57037e43321c3c911069e42a484a90c70bbe08bc19284f504510d3e45d84011542433c294831f161613d421f8187218e1a94866411381de0a8c08988bb15424d5c1c3832b0afe03bc08988bb219e0a8c1c390cd215a431c1a7895f0b6a421a077c0ef009a26bc26340ef81de0a8c1d489110ae21bcc417917c8de7397c3294571a416013444240ef917603bc165c04d098d03be15183a915421004585843f030e0c7c29489110cd2180c00d82cb1cbe03bc2b8912b1f9601342a945718d4a14b4941887f263a15c236fd27f0d4a4a42334d18522f6460434286a4875304dc00d804b0752181e01a888524150ea609b801b11762a849ab85d506560e1c1d4857f914a4a6c2cf840f17aa05721d4c9111176460c1c3918122d22a8418f84010a5245ec67d895f0b6a43ca1c3c79107522a82151c91105460e1c8f090a722a215fc8e086070cc326bc8f24607826e19a48f3457f826e479c8f088bb08022a843bd91e4870f15fc1c385df935e433a1c3c3870afe26bc945438792c60e1c2bf85c1935e48422bfc387054604dc2bf90cb212a42a486883250d02185c38981770a5216c47bf457f90c645fc90683250dbe4a321c3c2a3026e22ec2008aa10a520c7c1c390cb219e185c8684387870e013445d84c7910a4a121c3caa1063e100429482a3026e0e1c8bf861723090e1e1c381370bbe4a321c3c40115420c7c294861715420c7c2008529026e01341578683226a154c3328fd528ee418a158d22d0c2e48ca151c01b0546478485391510baa470415891e50a9e0e1c18f8854856345442ea91c1064a2152151c01b0f460a8c15890cb215a433c089854f21a21bcc340873685631ecc00d8431056245fc8c188f70afe457c1c386f3063e39fa158c04b0b36235433086f30a9e4a2c90888330562181c7e984c70b8249f2330c59b11aa00d490692110a9e243433047b3935e48c2151c7a30546432c8569095022642a486883250d02084c3178f7f008621a448742a38f461ecc151804b0f771a140ed42a380964a348c282a324251ece01a85f924191e8e3d1856f009e14b443f931d19d64322075d09515420c7c200853f0a52047c84380eb0aa63dfa3d1c40115420c7c29486030eaf45fc157917d0eae2afa3c9cfd521d249fa3bed0631cbe02823acc3250dbf1a1436f4743893615d2395c12f05a91c5e4d586708cd30c9433445df8d0a0b522bfd151006a457a089d0a90226429a165cb5b05951546074803a85230bfc66a8b0b052105f60be82fe8a4f302c149417d997e05f21fac34914550fc61fa83f105f5145619286a4892313fc28a84fa812315449fc809083ab0c5c00781d505f907fe113822882474f6418b864905fa0f341a4840502de4b0a048c0911da615440ff812309f6))) (q (ReplayFast.packedGroup 6 0x7b21a3c08101ae011407e8b2f030611f431384e308923494259801f006a04dc34384470d9e0a942b58a5d23bd020606b804501fa2cbc69285290892007c108875f07da2d341a390ff1f4202048a6434782ee0d1a040c32501010d1e1a38f9683db01549fa837d13f2031400981690572300207ec0d7003e07b475c842b01fa3e8a215c01f03da3ae40bb80d7003e08440f68045078e14a427f84fb0b1a14942e4942500aa4fd4009849f06ea0dbc7e785631fa90f1e7cc8325078d07b606b801f006a04dc00d81ed05ba10ac21f84fb0a02110c192885d21d247a2221d1530902455221fc01f01ae00d409b82dd0856006c2949151064a21742a99102885723e47d241ed8492472a0dfc36f003616bc2f284fd018e1404152842b085903f629680fd2632454c5bc915481fb0c943048b030451007e06b8045084603f42008077125206fc21f81ed09662cbc22481e927ea073c2d0819900260dd427e8197070614041fa840d0536023406591f7085a23344088fab003e457c096910a83d3189c056811318ae4e5c28d81e91182199c148835907160b0436841ed887e03f406b81bf008a100403b84430b423eac88584fd0a0215d4200852908e60c7c17d830122be07b46944473a426185c9064443808a100403b852902260b747d593970b1a110c18f82ff06de484c2b1920c8887110c23986170aa6443a221d1670aa6444a21fc0d701fa06fc022840100ee14a4550831f066a2f140cd843f0562066475c82dd0c5d0fc689a855323090f1e7ea86171f9d066602a85a106fa06640bf41e98c8a146c18a871a837f011420080770c4e02b42a485290e02108c25581370b3e143c3fa8be502ba14041b7838503360fd42068b9303d20b7419484b3165e4cf434384490cbe1b3c15281bf2712482a194cb290c7a26a20f4c2dd0885066e550832b0496066c20740fd81fa47041e380fd238204dc16e80fd008a10048f782a3154214a418f81e90c5e1a0c8f041e9a3922d3c0f4411387e20dd207ec0d7008a0ca407e83c70aea139c2cd8055022612cc5978d250892060c23e84e313f20a440ba830d89a613f2089c5750a5a147443f85b10b22044c1864591850e371c904430da06a164481941138aea13e44698113061a13ea089c57509f2234c08985a109fa0c36280830d241116c628e8fad1f5e16d47c4459b897615d6342921289cf0ca407e83c701ae011425d805527ea0db4009849f0a7e15241cd841309ce037c5978afd018a138c198839505720a443658add06fa18f417d851182de2d02273c36d0225127e02284ff09f6149428c84130962037c061833118863352089c04500aa14fc2a4839b0826037c06280c306623354162817502d20b8427e8113011910aea3592ca878f01148f78eb908461b0c25d80e5808a2a8419a832b08020db4072823188c608c20ecc04515420cd42008051088e10ac31380ad03b103f619491f7008a10048f78aa10a520c7c07e80d7008a2a8418f84010a5247bc9168fb32466019488b432981ae0ca409b82dd078e12ea223c04500a214fc2a4839b0f4a104a1e3c6830c0e01148f782a315423f3c93c9289063e117411c8914875f0114550832b080215249ab81d30a7e10ac2ab840f05ea0ebc5f2859f09ce27e41e3442b856a16541104329969e0ca2151c04515420a8c2004329826e12ea151c45f01ca0e6206bc0450a220ca46d980d70546454206bc5b1008a01d42948db315b6005475c842b008a024c22380d711324a02223d0110c124172215ceb908560a1c02488990afe48fa215d00d208a40fc0a7c7b1029d0ca62888015008a024c1948447093e397c2ba91df01af0a3424380491136049c28184f90a02206c956892d11a613ec0348bbf0d3e10ac294836f01ae0bfc32787f28aeb397c02482870afe397c384822f24ed127e01a81370036011c44991de888f0ca4288804507da111c5cf914d0c12127c8e5444780920a1c22386850afe15d2223d175088e48f22bfc5030a5a4ab443f8d97177d15d6402923687db00d48e343298a22011456d801507da15ac1948b9f2016182424f902a865315d483c8685065115d60228423037208bc1154329865241ba2b5c03520510fb6806903d2076409419283ec8a2315d42b542a18c2e324432a40b788da0a842d88045154209446668511016d15d602285b100ea36cc56d84230db61a2462b920b2062484c9a7920f051a033a2b5c54f0ad515c61b780bd817a14b22b5c04515b640c490591c123ee482433f896e8a9f01142118401154206748f7818706560cd431380ad081e0764361859f02b9076656e851b03b111a62969319064a500423487868a1b0a3409344c99d7212ee16e81da893f0c94692852909661484296884512ce4c6408c872d1dc6069c3d782a5018e1b4403e86ea88f71a1494944158cfe45f21a7ce770f810c861298062849f144c3f841d583ce1a4a0e7c47b008907060249060830f061c200419f9086006a0c3c5490a7e01140cf83c6816f02dc020416586f21c42098c1310aea48ec25d9242826348f425d924481df36240e783d70e7903ae289889a8123144c3f74045808a42b4077809121a213d407586470162093c4d7876b1efe42a48679095210e04b41928143026205cc86490cd0dfa1e3c289822925ce247437b8321085904c686790d12196) (q (ReplayFast.packedGroup 6 0x14a40f2915084cb113c10ac5090f8102ae15684a1009a1dd451a88e30a5214cc29a88e1104e3cec05591cf11ea45320f2c33f17fd07668e091db23a647748f084a3214e471c21281bf1f46073e45b8329205106fe156841116f2140444484fb11be30420dbc2dd02b9066e9ff87c08333013c0ae418788a61b620aec53d0db24b9c49241239cc6076a08fc60922f1044e1df91de81cb02847ff40e1890e15ca05bc67f18a502c63429290815b3144040c509220101de33f926c80eb01442e585cf0111007e488801e80e70c7c5ff401f935e007a022d1510102457a00fc073008a100403b86270a521c0400f842300ea02b49908647036e0a440ae92311fa6460c899928f03821162056c075008a01cc20080770c4e02b400f80b124623f4c8f29183226608b405b928f060e144c54840b78c8a073c28d871b05ba231a058c01f2422011400f8073080214a403a807715420cd418f819b03320b740a14091863e2a8203ac04500e6100403b8701003e02c423680b71b6601d49088091039e09e2048c6270fea044c1ba819907060d5c1fa8677081a1ba2039c091003e0114211807326420384072811f1fa649f48c1928f26de44ca08fd1732476410c88f8fbd009223e4119863b248e20446fc8b2e81cb01cc00f804508464c84070921108022a84294831f030d0386022842300e64c84007852701c101ce048801f01ca01cc09181bf1fa649f48c1928f023e44ca0dfd1eb22ae44147d3936f23e9048e039801f242210045508529063e048c0c3c1c102873f4c8c185532265048e02291ef012201441f98137075d047e289897081cb007c91840918122047c02291ef0546131a048c01f2306007c04880e52422048c0098e55008647941fc887d24fa2fac8304123803e02440729211246209940a1804500a244cc7e991e524fa08b422e8971025a4de496c8b530a020c7c29e818308fa27e427e82ff02ea0b72072c091003e03940098e550086460c550831f080214a489985531fa5039607281d881230b6c039c045002a007c218854f24224794401821524f9007e0488211030e0114211801f264201cc38086470802190c03b867902ba1fd409180550b42066427e8bc30a020e0c1798173946e19d45c9840e82bf112423441238c8e108c3218679097501ce0df8091030e0114211801f2642057c09b81731cbe14b428e84f726324b9c4b080731f3245ec8798d31230101ce0228325024607942948d250c1249e40398fce83cb33ec82c8fcb063a44aa0b9c15f037e007c022805508464c8409b80910422061c18b93d906da05cc17e831f079a0d242068361058a0dec2808519096207945cc830d034e14a413b8f9921d245ea13bc79303da053c024905c83ab006c72f883e82bf06fc0c3801f0122084408f804508464c8400d815f1f3245ec87992ff2301057e0278045064a0fe429c888910ae3b8c09181db02be14a469284ff0b1a217413b912f25fa41720afc3f912d2158467d815e824749ec99d8fd0823f047c09141bf8122084400f800f01c3038472a80430d8102460c380450846007c99080910e02191c05884010c8614a403b862705220e7c0aec51b05b102460c380450846007c990809127ea06fc007815d22be1d9c0ea84fb0a020ea490441d58a520e6a0aec01f008a02440df8423264204dc0c38173241a40c40ea92128123061c0228423003e4c841a3809102ba048c2488529073f40c4024915f0737442c7d58459241d0576022840123de14a475c801b009e007c02291ef15420c7c263842f0d4a107c2108617228e154c7f54091868e061c0228423003e4c840ae811f2062483c904910b1f560124048411f808a05741cf811f09fd0d1e0228423003e4c84293800f01c2395402187bb242507b670a852e830f0114211801f264207b40c380b1080214a481c91691f66445c024872e8653012447c431d8092154a0c3c18703da0114211801f264240e48b492291f660124119831c830f07b41088045003e003c07093f500ae061c917916924522d342948514861b13ec27f8045062e146417e84b10826310c4fc8440830f13fc1cf8490823f011409b8057062e4f646aa845f000a0bf41e683a107360d24064840d05890386022800f08464c849f580570802061c29f859f17aa047c5f2838507ca0bec187840f04a603820f6c045003e07b43808647080206dc03b862723ee0a4632383e9048e4f6c6ff825f0eba19c415d840f06260f0a0f6c01f008a108c99081ed05220c348178b4d01410c36022840123de2a84294923322d248b488b8fb3063e0192148c4232642149c8fb41ed808a05748fb41e98ece076a0dfc3e9154237fc2318335139505769f583e926ae035e6ff840e810305dc7cc4073a6f244ba00fc0450846007c1088081080201dc0df815d03d205742008529003e035c0f68fa322a20c9435d812d00e62cda0f6ceb9080214a40bb83c683d312cc59784491cbe07a42d0830c82bb06fc0228081080201dc31380ad0a921c0400f8211084600d4255859f0a1e0dd43fa815d0a020e141fa840d17260ca42598b2f267a1a1c224865f0d9e10b415288cd254e3b8c8a841bf803e035c1f68b4d238e03f60bb8fb28103007c10880d7008a03f42598b2f1a4a11240c1847d09ca138c2a4862701020d1c14881ed1cbe06fa0f6c4df09ca) (ReplayFast.packedGroup 6 0xcac1318eb9014e14d433281c120c5029e1a8917e80cb3ae402a834f11761f8c2218065054a0aec0cd86650122029a21cc5cb0b55029e29a8b65117607040b28223024a2d9c1138523014e344c5ae8507222d0596195846302ca103a0e0d0610c2e41720cdd18321e63e648b485330335019645d8225044222f418f8463066a08c4125822700ca111c0b2c19502fe05e42c681a702c9019622081c1054a10e429a866500ca41820e0c225044222f42318227088e14d422c81c10092019682e8f6b00ca3ffa22cc02d0285111e8c190f3230214cc5ae44439faa46149198a65226911067ea9063230a44d409680490a6a158221fc0db001a00e221cc66520210a468ed80191a3e22ec19d843f08721a14551852125ce4be41488edb220214248e3443f9a3e0cec15f8ccd085d10e688391d123da23b48ac411380aa071413580c1022600c43db442fa202454453d8fa282af247c0ab442b850e02f2210c59906f2013c74d43f387e616f21fac0490ff50fce19a832b04610d4634185210a5a4be41a889411ff90f9638b867286a30d445eb8dc10142142482043519576182c4a09016869f0cec7ce83ec865308e40dc43119332103a13ac4531121078e22784511f95073e0e78ce519d21a9c41141cf854a208c35686ab1a9d059629a8f60829f4c2427e40f99d52086a012c6a300320f1c8ed86a3069a00940a780f90846073a0a7d1c12202471c3418509155e22ec5b49150804b053c35180250d060ab447c82dd25ba0c7c13a414fa38244047d191c70a122abc45d8aa122a2479418f835081f3258c853402d8a6e07b44438094804b476c0128af705aa429a012c02501f2479c8e082dd02ca006a012c34d01f22bdc8f38025005a44048e088f9055a01248148adb1f46471c096850907ea053c294834e829f312459b83e523c500b6083832923ca14dc0a74025869a00940169150804b47948a8834d01f2479c57b91c1055a00940f183f2804b108c3a1802483c744048e385091f460c441fa831f0a8e086c0f1897311110fbe1bc83ee8057108c9c883ed06760714015822281f3479c88088bb23ca471c2848aa1063e0cec8a885372812327407c441f8a6e02440324085846602121fad1c708ce47721f9d1c7181e478a1e3c01f23a50d5e814828d23bd0d3600c91d286530ca48a58c6b23850ca687e8509237d00969c884c108160b940128b2105890b26096856127fe1ac213cc3fd081a0cb4092423d8a0e0c8a0cfca752201066e22885091c59054648491e2822717bc2d586250ab1006600c91e081b31144055c4f7257e066c21d405d8a3217a200cc019238e05448a8805d214e128415785f50036258c09b91c123ce22ec8f2853b10610176212805d026e006c16e885d0b5a0fe48e088e1113e22ec8f2853b1be239647d191dd116e3334089902880bb10940cf91e70d0610c47d1845101b2470403982ad06ea4794055852900b9036645d91e50a7637c446e896701b1067e45b902900924a5c6c5418f89fa34ac27f41518032063c853804d02a2479c09b8ed3033e0f1a0a8c0f523ca1a0c0a8832906de35cc8e0418f831e006421288b72052012455783c6836f10942d184fc833f0cec64282ff0a520fd20c7d1c71f4611440c7834d214d063e8e38019031e470412480f523ca3e8c3418137038a479c3d89101047e478c1ab85291439063e8e38fa308a200641f681b682a3128456c40d9812203e200cd1e123b6054400c91c7031e454411e8049009a1a0c29a8c49086201cc8e091e320520b7485382ad0c1247943a7819f25ba09e44bd833908920c5423788e901b1067e02e876f08920c7c23283e2831f1a0c11e8049009a45442b290a723ba40a406d8f9d199a00344bc4151a3b6006421891c70d0605448e08073055a063c0fc836f07e62e5c00d418f833e44048f285330a12519c11e849b09420124853818f20510546341833b11763e748f282c923b9049656e82fa810312845f3402b8056048200cd1e1003202048e391db1f460b748019150810300648e391db1f460b7422886d90a8214a4299881123ca04941e34019a38e476c7d18451069a429c00c915101021f9a00cd1c71f4611448ed80191f46114420f4019838a14a4299815117fe47948e0831f068a0ab4669849b0031107e21d88dd25f2020427841518a5214cc59a91e480bb054418f82fb0ede286c02e43e5863e0f92200c45104290fd61b7899087e71efc0d943ed867607145ff878d281d0f963a7876e878f23e48e04113854a044a1e1c04907f10ebe0249028873719fc1cd43a98e8a3ad21d0c04918250e7e37e878f0d390e6e024874886c301241b041b38e6a06ac0fc87550e9e06ca1bac53b029d0d863fe83be86af0c4418f872d12d225ac46f9319180e10f2188c1c505f62ffc090831128190d36250804d08710d1e3fe8aee865328d44a384a1100d0c760249296861b0a9411392fa80e74d24039405b8466016a179c44f0a120d32151c0470a5d01ce8e9807323ba0a8c8ed91c7089e223c8f28bc10aca14a48a881f9067e4cb41b7933f0f5e479c33d84ed0f810a8e8ee81d9238d0a468e7910517a247aa0ecc44f03362f02055c4d309f501ce8e081d923a64784039824923c101ce8ee91c70156429c5e0856506e214a4039915084f34b743df831f22a214d40a84277a3ca))))) (q (q (q (ReplayFast.packedGroup 6 0x196c37782a50fd10d4602686c0868322148be4333a61a14cc24d88fc861b235447089ea85e71a1433f907885631e84143d0c9090e3fd2017c02f007909be5a781da84db01dc0ed423589ea30120fbc36f03df0a1405e41c1809a1fb20b2c67901b1055e3938cb682a3411c6bb80a081f74d2416a40b9884a315a041c01923b10196937927324e249ac341870e80571cdc69740238056008c936402b80561ef4097802319ee48aa011c023005601943de812f0105029e06e88a080cb02e4015c02b00ca029c55791db22f249b46c78023044e03ec144866303de21dc95f927324d6291c91340fb851219fc0118d8f1a3e0cd418f8aaf0cc61f8c125855706fe0eb418081f302ae21dc02a81791082069c08c853b24e500ae01580a780ca492a015c065117600ac07d8151025e029a0abc2dd0a9505460329179025e01940158235004503ee01181f70cf2020c93640658046059445d81c1155e45dc2af815100ca495415f8aaf22ee347c6c786a3012614dc07d933d02ae192a0f8c72d12c213da0abc0930d460afc68f8d8f01f64cf455782270d0e0e640ce82ef05e20ba423b86cf095a055c16e859500a216ec0f6c1ef07f221f20abc97b07124e4438393310e1a004c3e1858b0f12228c5b040658382363c1138023155e1a1c68f88bb26ae05940a8864d0fc6092c1cc855706fe0c042e181f10b1a21f4480806502ae13ca0e0c02302ca05444898083249d019645d84d10a6e01946329124837b0b743c14165804605440de81c111762abc2af86871b1e347c15f86a3012607b41378aaf0c96190c0b280fb948209b417482ef05e228cc4dc8a8d05120a1c07d426d8aae20b417a8a3304da298a148c67f250909be0118d8f044e2abc3438d1f11764d5c3f1824b0aae0dfc18085c30b1a07c443e890109a214d42528ae5156907b668f831f155e1a1c15f853303da31743d7872d12d2259c48085210cfe4a0c8be8be1245507b66c782271a3e0c7c557868711764d5c3f1824b0aae0dfc18093f103e21ebc77c88768383363c1138d1f063e2abc34382bf11760e643f182f118ba1b3c3d7849b03da07040f881ef06020a244bd919105ba31d20f6c5330e5a4b044b441bd82a2008c09781bd117607b20dec4f90a6606f4296887f09f224049ab92dd12f60e2402a832b060207c41138221056a103c1d68e8302fd08d6296887f1ae635b4347836f05ba0c0432d830d03e107de45d87e3095e2a820f6c0832509070643b92bf1242460a041c8fb10fe0a242bf81f301060b720a8d1d300462abc8a88535220207049a4815083832abc1cc819d085d06f616e938a836b0e94315412d84da28c2092c5331279044e1139370806f1a141fa402b80324752012c6850141008e01187bd005649bc011802b004a22ec93a92730666089c0dc926c8057008c3de802b003600dc45d9133225e44d43d88599086a0fbc15288f121e500de011802b0226006c3de8eb905ba22ec01b859906f2049409680950a5e4be45729230825b460c2b1917e824b0de42cc88bb11e20cec1a082a5056a088c0928403044e227434d8981251e1dc4944403791764a349498037036a461201bc33b006d00ae01187bd025a00ac45d9133225e44d487985370122185a096c02302261ef475c87bd117600ac0de8431038204b400a8adb03da48b471b928a83db22ec0f687b520c107b629b8e3705421c12096c1c1117600ac0de8b6503ee07b40968537083e3134916412d825a22ec918850912ea49f43f183f30a464a3c56b8307158e21f40f98b63044e09cc981822308c62db20fbcfd31c6e3eca0f6c1ed0a6e1fe41a98509245907b645d923112ea093c93e82b1251d070601585b322d106f68c29293036b38dc9194143809210aa089c02301731ef4016c02523c1008e45d80232496008c0da91211daa00b2032d25d0562499a016d25522ee31ac2849216804722ec011802d1cc612ea01bc22504460a941138794805b008c16e802d02260afc68f8d8f00360cec19a822700ca2b3405c86850b322f1c899803720c102e683192970171019668f833b1b1e089c18f80650286059629a918280cb01942cc82350379044e01184c880cb14cc7ea913517720fc44569290805b008c16e801926a2347c19d823508ae455a011c8bb00ca008c0ce82bf199a015468f8113005a398c8bc80a7a44e49cc0fb926a805b0cd418f82f3014e059434280a120723ffc4769058804722ec0328d8f044e0a441f6802d1cc6008c7e492270f3e49ca011d0f51f3645ac54f84510a3a2054011419b8a76260c75f81ec805b019414880551a3e0cd41f6831f057e22f46c7819b08861a141a887e302ca089c0de8535005a0124137402d863e01540a1802d03da118c0d38ade80cb3ae403281b5038222ec937927522f2489c939853b0c2e2f0418f8f9d24d507060da80651d720702158c7e307e507067e49179038222ec93941c18f3e489a032c8bb00ca3ae414881b505e614d40e084410aca445c1588bbd063e16f49174441a45238dc8954351833614d40e083510aca16242298fb286a348a48958a651f950d3e2298ae685e745ec879918305e645a20e0d27d178248c20dac33b0b7a06d2089c1c50f1a08840898224814f49fc949923305e644d2032c29111760d3c2af88bb0fc60d3c1f98065199a09447ce82a5063e) (ReplayFast.packedGroup 6 0x103c09381fd01ce056c0c1804084d3113c115415b80222b4427a81fd1299033628a813704de14549f580cd024e0b7400f801100ae056c1348d770a0a448400f869521763df485f92ff218109a628a93eb019a049c13782dd037f078c0ae415b8a2a4fac066812705ba004402b8211268a0a5405382690342084400880570a2a4fac0668127268a0a540538269025e09bc16e815b050606fc16483e7003506fe09780f5037e28d4186917a837f13ac84e88bf037e4262141c2110022015c28a93eb019a049c9a28295014e09a4097840f029e0c7c17a843d275a14a404684fb12521d34247415b85ba007c0ad82830a520ab4155841d214a16b4470426f85ba09ba140c7fd05010a0e00f82ff02b60dbc294828319de1072134c6b316320bc417a8206824f00443238a0b061e1b22066c5150022015c522838505fe0cdc28785a50b3e078431680cd03060f6417e83ff07fa0b7410886c527e21a1c5a1826904160a1409381a1803e23e49284127870a0bfc17e83d927e219e43438337148a143c2d281e10c5a060c362859f019a2d0c16e81a101560594093844f1fbd0f9e42e85ad061a44e2164c2fd06020bfc18f88f905920f9c1868fde83430e1417f8337148a143c2d281e10c5a060c36282fd07b24fc42cf80cd0d0e2d0c16e851b22323e2c87781a1223d146e1c282fd06020bfc19b831f22d223e41648fb8829f33040a7451580224fdc0ea44918a1e007c570849086eb48c491683752465143e27e8765031d078600f81e0814f01440088295014e103a21ec01f083a238498c8a35288e16b4852441d887610f420e844f1ca23eca282c011084a4b3227ac40f052a0c8209ac78f026a1bf2279c38305fd13c6007825b13a2025a276c00f04b6025c2308d1b08da1e6c1b288b889cf1e6c4ca44e580aa03040e2899489a711a460244d18dea1eea132cfff04ca4162264c7bb244912fe0248ffe8967013c024901a89632d3460244af88d209ba255cb4d094b11a40ed40eb809203ac60283e70cfe23547c98fdd155a3f92075cf8d1f8e03ac7e1449f97b2415a24ec9c703b51206342913488fb1bf42898b8288f71cdc4c5447392fe415a237c83925dd11b61058d1b0f3600e2234c04920711196212811488bf0b2c0ed429d8c3a17bc14e444d859602f220ad3192452113499d88b71f65062600f8d7705f60c7c0f580b708ae06244e38ad1268a0cb41488c1d082906260c4933a88b342e445b8fc088af19fc61f44318f9610c2115c22b218d113651a90ac8897043c862444780864daa042d27d1fa602148674443852a082a208d2531f82141c20842f184d2261417881468883051c3bb8bda886b01241f344318f0a1e2a04ec2c1013910be3e3868727e21cfc107441f86021182201c04920ad0fce024905e878b0b2c86490cb0a1a3fd210bc6d70432085c18f82a507c10e8633a84d500810d4e024905a86a30134864428185ba0a02088c3e902210d0600f83c482b7056c17d418f803e063a044c05101110ace00f82b28597013473742b780aa504213ec67f074101d60068074810307ac0404023804601b213dc0fb214d08d65ee830c83a30e244a940ef83a203ba0f8cc5700e5067e27c88d3033d062698c830c82bf14ec0af858882eb000c18640f1953e14ec13d406d80da429c07d806d80da02040788137215a024427a90d101b200dc7bf94771fe903c6078817501020b7411a417580da020404840f180da020409b82dd0b8d024600f90b881030204078866306a102060368081026e0d42040c2b70102006c048853b05950246048860282b713ec1ce873a81e32abc03680f1026e056c04088bb22fe460c390918482e30cec17f84ff02ea3212078c0810036056c0788aaf22fd03c634180f082b701b4040817102b614a419e82ff06de26440f84171810201b40b8813704f905c6040801b031214ec94584a1055e05c4942427d9d7202ba0c4c081003606240f8c04d0bd5062625082af1a0e12fa0adc33d05fe13fc0ad91f8810301b400f804d0bc501b6036808121890256731862e8103100c036804d1a6901b6040806d1176433a036c095010201b420184f5120e182a036c0810682020403690cf0cc627f42b7827c80db025429a84030ec6020403686a30d1a0b7496e831f0bc2223c30584f703e211342258505108206245d4406d9c1238342b790cb111e182c4f9892b108611342258505093a01b204ac081012a0d065579094812b0204201834109ea025485c835300860b7473788691efe421c284897518fa431c41e929b1a520fcc3cc43538e4643221a0c0950102100c85c84232192178439182dd1cde34242b690871efe2df44ba90c684fb0b741a94095810215bc13e90c8810322ec04a834108060204026847b0c5d02060408aaf2305020602685350aee02044708903251631045f0927d251e4a6c1cc4353867a0bec1a982fe8683025420188bb009a49548358cae812b0d4404a82b7809a2abc1a04095883e14dc550831f0c06006c1c4897b0602013434380950dde163411385c3056e088220fc403083e2abc3ab441f809a221420f442b8a12448213ec2890a5a06e443f931d044e07cc1108301054a0bf41b7827c883f15dc481940910c614248a04403a15a01340aa43f58d063f3a1f8c52912d90d4e180835287df0a244ad435386de)) (q (ReplayFast.packedGroup 6 0xc01780f5013e003c9fa84a301d503d601784ae81d70ac4863409f83c602aa012ce5f12fe397c017802501fe003c7ff809f0a26134a04fc4f7254e3ffc04f830105f60c7ca23903f047e3dca04fc0f5026a40f411f8f70804b00bc37680030422027c07580250c8e041417e82fb070604541968103081e1b8459e86730b0a1fd208ac24b0692261c206829e81d71bb4075409f805e397c32386ed000604149a28063013e040c20786e1167a19cc3a9844909121c0a082c313190d040e0fd8255190e103a07fc4250dda03ac344811481eb411411f8f7481d7191c5058003005e027c012c3131cbe00bc00f80ff0e9a03ac38187f501ea009423a40eb8c8e1094321830f0626000c0c18581081219bc33a86e1044e03ac20740ff8626397c27d852903260fdc07ac647084a190c72f8003081219d40b9822701d70cc41c18216813f191c505830f06261094031840f04aa1b841058b3d0ce64dd43a9870306e61b449fa84ee8083416c896846f0545009616d800f0c8e118412d809706260a7c276846d167a03d426a40038036000c16d801f0082494c00f804100060094890813d01d6144c02782db001e007c0f582a311f2226c41c885912ce34b408283010a520bf417d8a0b06de0c7c04f92fd19f62f5492f858d0e8e4982075c02f00cf007c8234025804a010600182db0082019c07f9131005e0b6c0278425033223e422780eb02b503fe001804105b648ba033c2db245e44c401782db00ce013c2d6830d01d749ec230825b012e0c040754067809e41fc2d6868506f20c3405e8ad320e50106001800f0082019c07f812702060f9c0278097050a235a093c04f005e23e482e40ff801e03fc0818425023a08d489540ff884a047401785ad061a4162033c0670c722d3c54f4067805e40e2020c003001e00bc07f804100ce040c24080ab089e44aa081c04f03d613841518235090e20e46968301187e282a033c04f0b5a0c343dd90768083013c017846104b6025c1808313050a084c0208067226901061099007009e144c297815d10721124081812b0f36010207fc5ad169a14b2075c28500cf061415180470a7220e4224881b00ce03fa023c04705461b6441c85290209000e00d8003026603ac093804f005e007c1fc8889029e06249ec8317063e0bf499d836f20960e6c92c4189803e494a0a7c04f084a04740d040eb800604cc09e80eb029e007c890414f809e007c28988f90fde493400f8425023a4942075c13d0dda00bc00f84251ed2053c08e80ea829f013c00f8544827b007c90b4133809e000c09e81330c26053a0add07b023a41ca0a7c04f084a053c08e81be829f23e47f483f5019904f602780030266184c7c7804f005e16b428988f9061a04f47b78bdf1fb904f6212811d1f9d04ce02780031f6604cc09e87ed223904f60278425023a44642a0823306aa1de488f413380063ecc027802f003e16b447c83f90a8214bc4708939111220e4099813d020a14a40a7843a820b061427d84ff0a0216340828d950d31053e2298893246d04f6108903f20762e049a98779208504ce21288d9023b191c99e4003803e000c08e91ab003e00bc268411d803e00bc00186f5023a00bc00f813320aa49a418b863905fa227c1b7827d24c504ce00f812722420de4342801f005e1bd40f583f90a5e196c05e888910720aa41558285027a061434c828b090616342cb84ff09fa14a42808635020204140e18133061221aa09ec02f003e41449ec93e3266d049e00f8fc0823b0474017801f0f764154893851317be498a08ec01f0991000e001801a819b0fe444493d90c920c5c18f82fd04320dbc11380bd050a0822012c01f1daa20fa001c025009e000a012c02f003e009437a84c8804b00bc066901b004a469a066c04f0961000e0018c0511f61a140ae84511fcd02a615c807d018d02961e784f4805f0334a3b802e80c70ce4279403fa16242d437c90b6805f109406688b7003e00bc6bb84a3217100be066815b03aa049c14193eb029e084401f80630592029418782f509ea103c134802f03fa039c494848f05d6137c02040a58022282c0c486a880c700fc00d82ab03aa4fac0a7815b05ba03340088057070a1b1417f82fd063e0cdc1ec8ebb0a1e4fc4444859f0b4a19e4343882703c21af43168285091e023403180cb044e02940548b50807f004402b80cd02b607549f5814f0422073c164813d0a5213ec27f87030e9a167c0c1811d091e09a45c9803e8593004417f82fd19aa0cb427a840f04d207f40738929091e137c01e413d839e03340ad81d5024e4fac0a78011059200bc19682f515a100be9f58011003e0bec09e830f09ea103c13481fd01ce00ba164c1cf084a033445b85e102b6075409393eb029e004402b801f0422143c2cf85a50f020d640f0862d1386123c134840d061e0b0c17d86d3063e0b22134c295081e039c04641cf884a033445b85e102b607540938283002a004402b8059003e08441ff838505fe0bf418f8c81066e0f6428793f10b4a1a1c0f082cd0dce060c16482f104d2073a178d09d0a7643b2164c2dd11f243b487586a521bd049e008805727d61094323825b012e4cf4093838505fe0cdc28785a503c218b40c192aa8507109406688b7169e09be25190ac82b703349a280f505d607549a28011003e4fac5228ad109ea) (q (ReplayFast.packedGroup 6 0x7ac03e849d03b6239c22b8d99169d01f6012804127d602c417d832f063e18f43e381d105ba1acc1c2836f000601dc03e80a724da0e6c82b40b1861e02c2086d273023e49ba081c38502190106012804112f6028499e81bc8143001c5054041804a0c4c18780a1008213d41c28103021a06f2092c385066e0bfa086c6870861040e012830f01420c4c02084f5021a4b72020c041025e12ec020812f01420c3c189802504224b741c4810309460f142e9805506920f5c1da4103a5ba003c3df8339081e094c27383208083009442881030602049402088e71ffe25fc8904041803612ec33f92830a160102092c02506260c3c05886870142003c10892dd071207443e587c9081e0d2412985d308da23ac1da80092679040e0818125000602840078100824b02841878313004a1a1c09284f5070a10c2092c00300ee0094428800308e6492a081c103004a4b7400180a1061e0c4c936926f024a13d419c8337023e49ca092d26f20ae100c286410d87b207443208d088207009496e831f000601dc050830f0626084434380b103a21f2c27a840f06920c842e982850d7a4312050c0a1024a0c3c1898025020604bc42880b11aee0b740868540820712ec050c02525ba0c7c0508011061e0c4c10881030cf204bc0e880b10f960a541a4820b0702089c2f0804d1091040e01292dd063e04940508103045213dc11992a7288e49e2092c125138e12ea092c02525ba0c7c20b89c70142040e01292dd063e0044187868703a21f2c14a81ff04150286050810305ba0c3c18980250a8212ec0978851016235dc086c2910cfe0d5493b4103938e028425d40b18d660bd458c40a1804a02c405092dd063e0c3c189810310a204bc08781da82074b7418f810d025e040c087c04908b64162086d2dd063e0e2410886870d6607443e583490ba60b2c4a2897d1aee0a44481896b024902864e380a11ed5040e42488f9046641c44bf925a8203006c302926e816302c4001802525ba0c7c0938fc924e249ac894851321d102c616e800304d90256937840311f101f61fc884900fa08cc47190d280fb238c7c0406f862e0bf49ec864916820a3c3d586251525018e26688c5116900be027804920410096012802f0902018c99b822727b20c7c02b8011097e2122031c057002212fc18b81f705f900be01285dd004a01f418b80630a12015c9ec82fd063e0f340379337044e0d7401792ed0c7500be00790631ed643a482c810305ba00ba037c025062e0bf41b7828500de012472f80bc80df009418b807d05fa4f641e683a507160a141b7831f00ae003c002800304220bcc7b5844d21d241640379011038a351c3cd80c080df015c0078f6b27b20c5c17e83cd020e1f9c16c806f208d018e0018403012a4cdc1138062812b000c18b82fd06de398c0f7407d80fa177481c407d862e0bf41b7839b245501be74587dd0229009604a806f00fa004401291f113e2397c29688710aee43442cc89570035025603e806f004a2d349178003222e004421181af09f24d749c88387215901f603e83f3095602c4317407d804a12ac037877d0d0a0e5a037c02500fa004404a89f100de4484898848109f2234c3e08bcb089211448958f8f0c8e096c0878e57210d01be012807d012a27c4001814f1daa494c7808f0524ae0164624930708fa148429687c10a52176c2b385990b1e01bc41c89310aee112426590b9123218644778867091a2c4c1828191020204ac1f187b7021a3f020a7c095004a01f44f880591cbe048c09ec1db0c16125402682dd251e14a429a90cd03ca4602091c1231e823cf4099c62f18924c1c3e088b5009e14c429585b90fa5048e342847d0dfa3124983860b0f8220d448e85310a56163c265844f1dfa1f7c48b891926c623bc2468b130f1e0c0c3104095800600945a69217222e48bc28581af0a5a182c24a935d0aee48c42948535215a07948b4407d812a01f425f84810c5d01f609180b100fa494a091c025012a27c4091906311364a1a091c68515861bf443884950f8220d448e85930b1e132c2b38efd0fbe246447781db0092411c132848d047e2c4c20f8f6a812b2d342348c05242d00960018123084600940088095009a0b749c890c4812b049c0018094824f000c91341238006398c0128011244e492c93891290a2608fc3e08fc90892113c935864704b6395c22540ff861e34e207ac647061e096410640a98806076a031c00320ae18ec9538df3043100be1d4801a804b000c2018122800700bc0018105004a0e24a0d85a927f22f0c6ad8062804b007c0128ed5015103ae02490468153007c01784f90786411a04fc64709d9018e02a817c804b1094012864926d2000c012831727b219240318105005e144418b82fd0706192416d93d900ae041400f842502de4b0c133840f0206146437093370ce64dd423a861f09b22ddc3684025805e0094058807d87e63012031c063098e018c18b809f000604140178e5f02de1aa40a6807c80c7027c012806301d61a242324063804a02c404f800301d604140319345081e191c12a86e10ce61124055407d862e0bf400f82db08ee0db49ec810500c64d14207849302de099c6b585010a321ccc39884ff0b4e2c2420986e301521b1c2f3849b00fa13a2054c4ad015103ae01783f302ea49ea04fcb4d005e134a012c0251cbe) (ReplayFast.packedGroup 6 0x17482e40b1a50e00dc82d40af87e60d4c5db84be8153395c267842880e708bc186887f126d01a6001806b00d201cc8ed910109f2240413d850903b6125476d8dc104ee0b72039c00304f6084421281f102ca3e8c96780a880d3000c035806923b63acc75791df23c6141c0398763026501ce00191e3047a141c091910080d301ac0018503125a13e440e80190d4603ec13d8211084a036403991df1f46193445b902906ae121c4cd8068812b08bc562827e80d701ac90b80af215901d600191da80d7025404b9217006a084491380cd246648c429984d300d648b41ba9169055a03e42108831063e006c24d85c517fe102c260857d01ba156416285ef0706250a035c4d300a2489c0669231006a48cc03592cf01b601d4199801b01c607140588e19128605ec19682b91115038e91880e322d101ae7d9822d00d502c605882fe80eb06c403a80530b55033601a800301ea033491682ad0e5206cc91440cd835607e41d18035067e040406680fc820307e41b78143207103d69139169020603f407a810306de0404082c00109ee089c95f88c31cad040e01a9233006e40e2066c0510199040632d894f13e503d617f80b7863e02da058ca1b0161038e19280b6819b036c05840b789ee08a495f92a7044e086c72b82a5089230aa058c0cd016204ec05b40cd85822d1a05bc38b081e0ae470c40b188f217141c540a9875e3012050c36d084a22dc0288279038a2874294854d0a86052420985c501be0c7c2058697018101761b6805500b9027e234815480bb06dc0e285a700ba026e20980e315f9025604a8425116e025c90b809b1f65025e00191c6812b000c23480950ff6471a04ac55d2049021600183af009209c482c407d8022015c32482951b4613d203bc3d50f71016e14a83210589014e02980db096a072a02bc2570631010631f9320804b014458b40078022110a001c02500fa01043238025000e000c07f80a90082000c0128007025e12ec23083130c8e03fc3df8a4509ea13b2001c05b004a0104003812f00ae000c002801100ee174c22f4077804a084425d93eb25ba25ec1c483b5061e0f5c1a4400380ae009402080f5000604949f580a7081d000e02080f500ae0094003812f0006084429684f9263224040ed804305ba4b7418f834907ae086c1ff826b055a16348978ae52459015e02b805b80820b7401280070f05015e0208025000e04bc001810525ba25ec1c487bf063e0c0402b800500220ed40d381db009211a425f8bd920221ea47b54057804a01040018007025e4b741978105148a103c12a86470ec6082c14a81db00920fcc2348447208e377c5ec8de30265001e323811d013e001c050808501ea02c404b4003800600940208095016e0c5c4c482dd00ee084402b93d905fa4fac0088385022a09e4207825500b502de18b8647029a2cc44d380a110a622cc3b940a9812e096c0078647014e0f9427893e7211e03a41d04095800601dc04a80110151025601293eb008203d404a809f0006029c20781250219029e323825504160bb41f2409f823a001c07a93eb013e040c207409f8c8e095459e86e1135619ca04ac025148a025402080970c8e03fc05b82dd00060a1403b8295013e029c0fc40b78006010404b828508c20c4c32380ff04b6003c03b802525ba291418f829500e21af43cd84e5218902c6323842f070a2bb414a84c50931025600180950022100c0128041010a23e49374095804a010404280030c8e025408040a786de0a0204ac0f50c8e0094001810525ba0ce4207825504160a5404a40858c8e047434387c70012001c05093f101ea4fac1c282f5081e4cfc39c82550dc215ec33993870d950106012804100fb262416e83170c92028499e812f0199016e99b87eb050a15c4100404180fa009402093eb0c7a016c09780a70975016e03e8003008218fc058805b010a02dc473812a816f000c020863f00fa02c404289f103d6043c16e81db016e0a440ab87f91772112429484451aed043e020807d0006009431f80b1010a27c402d800f03d625ec3ed83011a12043c05b8457052217844a48e8f12621bea087c4a3050e22d2042c1eb169e2a5c88b826f24622424285860b0a52349490b405b80b6000c020863f016227c40f5808505ba076c4e387ef08ad021602d8003004a010431f807d016227c40f592dd12f60c7c1029391010a043c4e380b7165a115a087c4a310be1f0202dc07d0006010431f80b103d62d3c7d98a97245209bc918805b095e485c00891f0816301dc938926b24da44a491385130946119c19190c51f9222dc82b40a7a5ba0e249fd81d080fb010431f807d025e029c058811f021e04ae898912d047a128c7ff8127916e421a087c12f021e12ea08fc63f245a48ac13782ad06c222dc81c410f801e000c2918025042225ec1c487db04060b1c1378509021e0ab447c8c9f04e6336a087c4a3219502c6053800f00fa0104001926f04921f6c4b190c4814f01f409784bb000600943b1804100fa04bc05380b125ba25ec1c4831f0602076c087863f0a5a13e42908229082a240449882330e9649ea058cfcf1b763f2c7c78dbf1fa23ecc15684f90a1604cc56b8410814f49ac9368fc924de2414913407d804a4fac359838501620bec197840f00fa094c007820705c2110203ec025008218f43e381d105ba)))) (q (q (ReplayFast.packedGroup 6 0x38440b380f311160e9424786f1011a42b4165813c80c704ec316812a807f017c550833500da19248668647155e22ec09783e906020c4c10281fd081e08841728995007e033a02fc06d117604bc1f482930272433402f83010626018c01f8ac1019f425c7bc909321422ae42459098807f433401f90db1f0e044484884cd0615018e1238d17024e4f6a01fd0cd007e434c858898d1f060c2c845403f812e43343858521099a2064498878f007d017e04b805f050a01b409c90cd117604bc1f48aa1066a0cec14a90ad019e018c7f6823d2135018e04b806315ae3fec873893f0ad1033e86690d5118a033a031c0971b91017e0368139219a0a4c45d83e9041e082400885230482091c076875b00c6089417b877f10e6103c3788493074e42b4266805f1fe9018e04b806d048e089c09c831f029213343068062827b04ec09e84450892050a0a4c097219a044438790b08287025c26687c0827b025c29190cd0a5215e423584550b9a13343c7805f156e3d8a09dcc7b282a0d0209cc8bb07d20c5c12f813306f61c547458e2682672ecc6a68444825f434403cd0c5210e01e409790cc80f3108c03683171aaa4cbc9ac813302720cf403c4139862e192417e83c927b104ce324831726b2183c12393db130e4fac9ba412f812e142c27c849511a614a42228449196642b2095c7971bae12f430e838f18f5049e31583e48247025c317411fa18242448708aad216d03e607c8f7a822301b408890b6823b025c27b411581f2223a087c0970c15043602480b0820b025c28e40fd812e13e207dc0970fc9024604b8091117603f2048c097012203ec07e810386ee01b207dc0fb020242a207dc091003e01b41f480fb048e191c072c3e501c60ee40c184e308e9038e74681a50eb9024608090a900da03ec866809101c618cc07286c7012e03643e085131eed039604b81012152038c03686330122077c8588f7b069e0fc407240e3812e024408090a901f6433418f833b067a038c85890930fee42da071c097020242a407d8035067a007c27b8961257e147449d806d066a0cec18f8091219a0fa406c80e3048a003c08190e32132438486e81ad0a760f2c396878f0892185c24d87af0d4200f486f8ff901d22c1c0034103812e040485480fb067a13dc95f80910a3a4b9c866844f155a040c0d6909082070404854833b2101024604b8101215203ec8668035003e42ac86190bb02060c7c19e90c10a3a1a9448e8529012213fc2c686912179040e07d90cd00da007c17d863306023df48428513091622ec8604101812e000207dc097006a03ec07ec001215103ee036825f0c920c5c0ef82fd1ad60a3c38c40f988a2114c858406fa7b20c5c643825f067a01ba07ac33b27b103ae1c2837f131d039685b80972162114c1a785890a52424c0b88ed31909038e7bc8f871efa291c7c140dd812e3012048c09706de0bf417f8301063e1be43b486e4806b024401a90cb026e006c0278d41215900d606e803500da1a1c4d190c681bb03348564035806a42a2066c09703b100d6001803504f502de1228f5c8163025c0ed40a986ca0da410640a18a76061a04bc0a11cbe04bc05485e10f7a35dc0588097004604dc16e8613169d02c672f812f0cf2028405485e11b1e02bc68f835d1bfe145a050c0a1224502be15e93db11b502a6097809300da397c9ab83b2812f025c050c0031cbe00d49a44097a24604bc72f89c7012e008c03686b51b1e067412883990c95025e0978e5f28620af41d9409580aa0312042c62f23ed01d61fe83d507b60f7403b80c31a061cf43a8876c80e7101c17488a080d70ba4131402d881a0b8c1314001805a01ac0008075010a0b5427c809500e63064434407380e63dfa04ac2cb0c5d021603a8001003e076c02690c480eb00b4035800100ea02140398423116e00d47ea8423116e025402c8093012e3e3c27c89011076142477e8ae51b7e22d43e084950b1e164c26585670271025e01a842303721a24058822f02c612a47e54095965e34942248529037601cc7c74085800201d4016806b15b6007c0398fc880eb000403580750c1a142407240758002007c201862f00d501ce11685b680d7000401684a501fa108c68484ba80d3007c913402d80d2000c016406980d2000c13d8001165e11240cf809680d3000400f8074800301ac0348001006a495c039924b02ee128c01b8fc12172411c215852d10fe22d43e0847f11a101ce039842502ee128c22c407381d618ba034c0030002474a02ec04d2171011611380a8800301ac034804500ba147497084f911be00d42518177012a301416e8001044e01cc8438f8f01b6041472b90f30892195c205407380b213e448085091db61f040918449027a01cc72b81e3064e3f4a039d0c7064e433a02ec0e509f2240401a81db0a12012404280011db61f04091822720c2112419383f2808b01ac034851d25c200d40229275225249b4436882f05123f2486281f3060200dc17d80b720ad0116212807301b202ac2db84a30892089c02e80590456301416e80b1015e0c9c6848645000608447e98f7f0142057c02240b1824e3e3a057c163116e43345db835080bb16dc11380ab0892036428e92e1006a084405882890e4607cc16e82cb00920214057830106da3dac322832705fa0bec64387ab079a0c7c961834906e2) (q (ReplayFast.packedGroup 6 0x186c2e48d810ba21e74077874f073a4d340228a0113c603dc539408b8f8a1cea03ec42508463b1a038c425011a0004001804b22be016c90390a9055e108c90084250846190429a8a8314ee48343e686d3163e12e202dc63f0002000c212808d00fa0a5427a80bf00e2265c291910d147a04b4530404b8c7e00040018425011a00240068015020e016c025807d000e0a5427a80bf00e2096c107838d132e0eb43ad8523221a021c51e8a6114622a1c01883bb059e054c4ef404b8002000c212808d00b6012c8548089809a02c2035c78b03024d32025c0db039a014c094804b0afa048202dc00900d6036c02d809d00e3000431f800d052a13d4038820e80b701ac016803b084601ac016899d01b6024c0008003084a023400680590136016c02983dd079e04a41de84a70986135c26d8e5717e2096c0a580892412480422791f6811329ac4d98a6f14be286416f85ed01a9016e31f8001084a023402d406b8002000c212808d084642a404480c30002109431f8009001a01ac068807d000e0a5427a80bf04b6083c1d6808b053a10e404740d1884619041a287cd0e7a1b4c3668b1f0f5902fe000863f001a0a5424b84f4811701ac061800100061094046863f0012003405f807d052a13d410783ad011502fe32083450f9a1cf41f086d3038e02fa035c0c30002000c212808d215218fc3208009132e029427a83ff07ba0f6c03b83450e7a15540688181017e4d343658a7f144a01ac04c874f137603a471840d1884a00240d885ab032e05e2061c0010c7e4fac09284f4814b18fc0008425011a265c0524089859a0222045c17f011502fe2118009001a155425c862709ba135c32840b7884a108c2af818b1372295416980d10782313c414409b884600241ed8485017e17fc0c688250971022e9a6806a8077108c16680db133a002400680c10bfe12dc31684d709b22fc470c803a81130b1c0398085147500b6212808d0012003406d92e301860f6c1628587081600b2042c24d241901ce90084a1241901ae212910d0a462a12025c4250846002406181290bee1562022ca4b141e042c4ea403d884a108c00480db159a030402983df0bf50096212808d058e003401282c301ce0b8c4ca4025884a108c00483d50f9a0f6c03b873d030215ec5e74001812e000404b803d0036109404680252152012c0424025808a00f4004800d004a0ffc0358073087e161c044407381b60024006807280d701ac022802501b600f4004800d05f601cc206840707fe036c212808d0846002472b808b15da0bb497180c1071617fc26c84b7028e03c2045c0db001a2282044c0db0012046c566402581120bec012835f06ba10fa012c3cd001a222c20783a50049022606d8009074602244578b47081d02261b28363087d0116022806a80e30eb4012406b884a023490340538012014a022c03d00360bf417f8425011a108c8e0804503f203c2022c425011a108c900835b063e00248af85350c0642a406d804500a70f541eb80c0808b109404691f706022b3403882dd008a1bba01ec097007a1094046810105aa42a201ec03d0012003406d8e190182014c206808902d201ac3b0408980a6103401e800901b603040e492e3001a0bf4044819709ca1064427808a81130024006817f0112172c4274053807a002406d80c10392003402982fd15ea103c0ca83ab0049014e01e800901b60304006837d02d20a6c012403d807a1034202829b016e1094046840d05860b1402980db15ea0024006808b26ce175c0b4809b027e10fc0eb937c807b02dc212808d001a00f4161840f06fa06543008024807b002400682e301ce0b8401e808b26ce137c69f40f1812e442c8fb92111622480205bc3d509e5023631f80798526008a021c0430245017e04b860c807f01b401f90b900be023403c868b01e203cc32380b681e701b403c868b07d203cc123825f130e0f9468b93db036a0bf2079c08d00f21a2c078805f007e02dc85c40f1807e42e402f853500f2023403680f104be025c27c88df08761b1c07c40f18a6a01b486680f1048e191c1068011012e14d462484ae81e3025c86684f91892237c07c843a80f3023402f8107007e42e403683e9062e0c4c8668aa1066a0cf431b840f014e01e405b40a78c8e029c1f282e71b0903b6316875d077102de7c090d3016e436a067cd17062e045c14c8224816f025c078408d80be041c03683e9001e09140308313132a018c1114079812e148497c8be117ae420a031c3e902da0882030c24507d202dc1118d0518160cd414a405f807e42e4036805f001e040c1228b6f0fd6433417c9097213242842df909280bf025c01f90b900da017c19a806111764e0468b80f5219a018c27b90d521b63e0486990d71246114c778406180be0cd445d806080bf22ec04b805f007e42e403680611a2e03d486680631f02422411f90ae80c7025c29084f925f2234c08f80970a66332c7bb834f2115018604b803f217201b484b8f792142088c12380612131017e04b803f217201b419e833b212e3de4850853300be018c18b90cd12124202031c0970676426c036860f1fda11ec849405f812e191c08a403f80da2a8419a803f00be0fa429382951a09017e02f803f05fa2a8419a831f00da0fa403c88bb0c92191c3ad90cd155e04bc09d81410a46189431687a700c6) (ReplayFast.packedGroup 6 0x40f47db810b22361ec422980f501f6011c0798d528043026c45d809f0ec6056403d8077003e006401b800100a211dc0509243246e3edc31187b10472016c2298817020e0084644849b01963c7c06240a1806e000445d80a1247609d47de40a1851200dc00080b7110a14a429d811502e245a201bc0a1096604241448037068e406a084c0372079028645d80fb08d22214921916d207a14ec150409f813601ec03b810900320284000809e814322ec0888117026e0b740504117a47a491413a8fbe8143221492192371f6e02848b6411186761a3c07d82ff06020dbc0888115809e252c8d18275234104461f792370d7e3eda084c07b00ee0422085d243246e3edc81e916d00920282084c4252642160c066c46907f102061f4800f048a0be460582eb08d901ee03b9239247e0414970807b010200640368df51f72000481f80491109020607e8425063a40fc9908089216501ee08091fc80ef040400480cd021a01ec00c8081084a01dc115407b955e0424085947700f5042e08485dd11761244003c3e90bba22ec008935717aa4fac14a898f000e081c31e89651541042608680cd20b103c6078866c80e3041448d80710cba47943a091e2820f0bec18080c282071bfc621818e81f703ec347833b07da07149928a1b062103ee1c1935481f311442278f6e81ef0ad415d840e81c30a3407040f3a3761d048de407b83c601ea04ac095155e026a04ac09b01e601b415f88bd1b1e347c01884252722015445d83350462067417482ef0026025406084ad056605ac5b040f38062192405586b500dd03c600f8ae1056503be37f81d2817f48ac05f91c681db45348df8d1f11760afc18f819b239d0166742805881d318542ce40e78c3e18b40f040db89c61ba204ec09d0c8e091c1f2908f01da4f9a04ec647013a35fc84783b8813b090c04e40a7848e029a051c3fd014500fe048803e811b109404640818126020206cc0010205019600f806481ab4afc49188610875034616e80dc819f07d411188a90441030e11b8104817f0a240f640bd8d160cf406740b78c46185c43f88208157000c00440a98a6e2ed2052c50900bd005e90b9253249a49549258741002d028e1fd83d7076102766bf8670813704040044099a63a00f204bc0971621022e04b847a8057025c0154085812e119a03fc097073d01f604b858880f7025c0554077812e036203ac0970cb101ce04b87c0802f025c00b4071812e1c22035c0971665016e04b8ace80b3025c54f4057812e125201dc097285d00ce04b8520804b025c2814015812e1aba006c0970be500260049207003e480401991c1004a47dc904844f002a1774907803b001a0572019c009240e00cc9054009801247da01cc0970429009600a91f7004a177490740258c8e442c0049207003e4804905802524261ad4906871f0012481c00f9201001a00ea004c09700724804004800d03b500e601c910a8097025c39b400980123eaa022c097080100f604b852c8077025c7d5823f221500e604b801f0b66481a006c00d0ecd00ce04b91f70066484c09b82dd0e4500ce04b801f2402036401b87231f5640c4006c04d001900c616e80b0805b03ec7a84025812e47dc00f92010a2600941808307238208fc3e08fab089e11849044025a3ee144c09a4015812e07a2006d0a90003000445b4009812e10048854001812e003400a863f084a023400081eb000600241fe834b04ae02a46ac80571a7210fc01c828500f6148c886835b06ce18c485489fb147a294c5168a87009a07741e082d10fc208ec42687ff072602f2004c0010006109404684230c82012c02d80250abe062c01690a900120e441ed8031059a17fc04540318846190453e86d300e500260008003084a023401690a90846012c012818b0abe016c8af863f0012003451081a9007629f40518099148226e405283d514aa04244f08033006229a4106820b15aa01ec03f8a8302f229c421391988077012c0168423001a270c01d84b91e46154201dc423005a270c212804b004a157c04680010006062c510805b22be002432085f10bfa2a2c03583cd14aa04240a289e0805b108c0258425011a000400180250316157c02d80090c8200ec16083dd07b60f3c016803d0be201ac545403d8846012c212808d0002000c012818b0abe457c06d805b00a6295401d83db144204244f082c1005a0fac25b403b81b6016c02980930846012c212808d0002000c012818b0abe016400a92e3148202dc351803a804b016c0258009004a036c02280c1039200f2022c02501b6016c029804b0002108c00482c107ba01d4016873d04b626742538e56804b016c212808d0002000c025915f0c82108c00490a9008a02941ee83db00ee0f54012873d14ee22c420d806b144a06a400d40458002000c212808d2152016c025915f0846011403880850f9a0b3403e4085a152108c3208085059a022e1b584b8810b108c32086d300fb01cc51d4071884a108c00486410c3a1f3c0a289d300e201f41eb8a0d021629045e7806b148501f6212842315d60f82038c3d1079a28340848a38808b108c212808d0002000c320804b00b601141e683d30e721cf42bd855b163e0212022c0010006012c212808d00b2457c02d90a9054e011403885dd221901161db8425001219049f4852300fa022c3a88e530a3e))) (q (ReplayFast.packedGroup 6 0x248c008844f0cba386c03940178016001468b800d002d005622880d5023900467b783bf1fb9001600283e9066a0c4c06b4005800a091c4c38d8f1176097c04e400f80e6017c00e40058676004418f800d07d2002c01381a707ae003c104820f044e090410e8005005222ec118801b004a005200dc007003603f404281e7093d006e003811d1082006c086811920ea14dc832401b800e463455d9187021e006a014c1d317f2187c05d4027802200340058027001f1924005800d001d009e104820f043a0014446400f821a001c24f80fd11a6003c001805f20ad00963de806513e2017a010c00724d9004600883a505f900460068dff053d00361f4801100a20104010820f041a183c14b82bb01461dfc064800d006100861f48031019e004401080510346089407b83ad010e02cc0bc402180820044067820b1bfe014410e80e900424b7c15b80df131e0eb40478b5702fd008602080112642033c1058051001a0eb4043848502f100369908641002247c44c7800d014602bc06f80472739005e08292e7021a003e003849f01f210b2005c00f011a010c00540138002007c00380131176489c918803301fa4be488b801701ea48bc0108ccb0005005e0039117244e45a429b802d245e177406640138026005c8b44013848e097c45d8025013a363c01f804d004e01a40094027848e363c01f804d1176445c91880a9245d009645d83e9048e191c68b8209066a0c4c053840e8043001c29188bb07d204cc918922f2452445c28580750e82047402b82991af2248c4b085370e4a2cfc0899168803f02ac000401d88a2000a000c001000e476a000d1c7003a000c00091de803b02b407e400191f609ec21a9029000244040228fa28037017c001401381ba000e00380030046026a001c151000e492c0258003249a004c7e091210fb2485a001c00300121844990805d01610066044803e802f0cec68b4013802e000c009924d02c2474a00bc0070026002401180190c9202f40308301002d006600380790011004e04d8007002500560808009002a00647e04015803600647e980151f65006e00381011f92002400cc0070002008c605800f01fe091417c8d23132a03dc031821e802b025c7c7401386ee008a006c00700464c8407b80530449001e04d8007154200343358007001a04dc550832b155e22ec212806d1b1e0afc02a9391044e0054081839505fa0c0400980c50da6032c01380190036030c0b28fa2803703f4061881521fe3e8400e914c8027003400388bb155e2a84195806d1b1e0afc2129391002a1bfc0c7816b066a040c17e84190602089c25680b516c2004c666801b0186001c04a91c723ba40a422780708037001c006806d057e2abc45d8aa10656363c2129391002a040c17e8301044e006600f80c323a5004e00388bb155e2a84195800d00da363c15f84252722005437f818f095a0cd408182fd083205ac05a8b610025005602a8b99018212b401382ef0176118ca26400d95420cd40038aaf117603bc00c806d1b1e0afc00680f1018e0bbc00a8035199a38c43688b0b05ae1f52006c007084a4cf400c806d1b1e089c04a801b155e22ec108864b2536094457d855709360c040108051004a013c01486ef001a16b447083cb23c900360068f948053001c37780ec804b0b7437783c68043001c00c806d1b1e2abc04a8425267a192c12882270036007c16e80bf00423f048e9917724a6093c890402180b2416c44290288033001c55788bb00320bf404480911b1e0254075849080332a8419a8007155e22ec18986371b1e008200ac6270c3e16bc0c740078056040400480071176005419a832b004a01b43f1840f190e03440144015866a0cac00388bb004a01b43f1840f005200645578301062a038c28780e70dd2030c11380150cee11c40f085ef0e0500a6014802b9542026a014c09b1176001c04d801f0656009403687e3006e036466682510b760a9402480e3005600a404c803a8093001c3f18048806f026c1958007004a01b43f18037009302e41cc8688808f17c425b403781360cac0718007004a01b43f18aaf006e039c00ac007003e1ba400a8676806f007c003809b0656009403687e3155e0cd4207822704c2039c01b8c870602030c1a64037803e026c0368aaf01de00d466c84b6806b031c0648051017500ae1f280db0ce90096003801f0c8e0ddc123825f01c900560c18474800f0054012801f002a493c0108007003e00ac00a842500024c841a6924d12ee3f02003c01f013600ac00a842524364874003809100024c847d883290699001e00f88bb2446487c90e8093055e01b40698007244900ae04d8015003e00d490f925b24be413c2438049110a00ac04180811f8900d600a801f242e00540338015003e493c070924c804b007c928401580f6005401281c10069009604d88bb002a01ec03b8091055e128409840218112024200ac09b00f601dc21288bb013e1d8c0ac80212642020401b80152476410c88f8fbd0daa0a34229807f008e492403791a4802b01dc03d809b013e22ec3b18159004200dc21293210102007c23b81df24521ec436a806b004a259c667801500b610cc229861728ca37cc7dd405b81a60a9436a87b100fa10dc6a98d4f044e1d0437382ed266e4bec8b84037884a4c84040801f08ee077c45d9243246e) (q (ReplayFast.packedGroup 3 0x2c02f85091f1d003e00380051a2e002c0078fd7014a3e42007c0051a2e004489d800e8023001c0028d17001a04348324003800e007c0008013000a345c006800b0006004400a80171fae41940459294802f001c001811d257e005c0868e51016241b4294853b005e2ffc8094017800e04347b640158026000400f800b001a001468b801100060054227810500724b9c00b8f65179a3e4a00bc11d257e043412e9004802b000c07e80150a122c8c94b401580e6043c2288fe08023001411282a50446089c1f483430006345c006800b002e192418d801108a200540038105021a4b9c8008a7520c9004601e811d263a) (ReplayFast.packedGroup 2 0x4040048001000e008a000c1eb003e006400f80010026000c0028225054a003c005845d0022003452e803922590036008800f0016117400680391ffd0046003800b001e001468f800d002241a436e90668023117411282a514ba0082005c007001e001468f800b00223f6c36e8fd88023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39845 : (runProg 6 (evenMask 217) (s39845,get4 s39845 0) p39845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39845 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3328,(R Z6911 u74 74),(R u1 Z14 1)⟩,⟨Z926,Z4172,(R (R Z7597 u37 37) u101 101),Z926⟩,⟨(R u96 Z1646 96),Z5188,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6120,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z290,Z3498,(R Z7037 u74 74),Z290⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4647,(R (R (R Z7808 u37 37) u101 101) u118 118),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1936,Z5368,Z1936,Z1936⟩,⟨(R u49 Z2692 49),Z6284,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3704,(R (R (R Z7207 u37 37) u74 74) u101 101),(R (R Z481 u2 2) u9 9)⟩,⟨Z1307,Z4862,Z1307,Z1307⟩,⟨Z2136,Z5624,Z2136,Z2136⟩,⟨Z2984,(R (R Z6569 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R Z670 u73 73),Z3870,(R (R Z7374 u37 37) u101 101),(R Z670 u73 73)⟩,⟨Z1502,Z5040,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z5859,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3151,Z6741,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3384,Z6939,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4232,(R Z7738 u98 98),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2475 112),Z6164,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z316,Z3525,Z7066,Z316⟩,⟨(R (R Z1146 u85 85) u118 118),Z4734,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1996,Z5427,Z1996,Z1996⟩,⟨(R Z2759 u50 50),Z6340,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3763,(R (R (R Z7257 u37 37) u74 74) u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨Z1369,Z4907,Z1369,Z1369⟩,⟨(R Z2185 u74 74),Z5712,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,(R (R Z6606 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R Z720 u74 74),Z3976,(R Z7447 u98 98),(R Z720 u74 74)⟩,⟨(R u32 Z1535 32),Z5069,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R Z5934 u118 118),Z2328,Z2328⟩,⟨Z3184,(R Z6796 u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3424,(R Z6998 u98 98),(R Z192 u67 67)⟩,⟨Z1016,Z4400,(R (R Z7760 u98 98) u118 118),Z1016⟩,⟨(R Z1812 u115 115),Z5253,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2516 113),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3616,Z7143,(R Z347 u67 67)⟩,⟨Z1194,Z4760,Z1194,Z1194⟩,⟨(R Z2029 u101 101),Z5487,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2823,Z6385,Z2823,Z2823⟩⟩,⟨⟨(R Z612 u74 74),Z3820,(R (R Z7283 u74 74) u118 118),(R Z612 u74 74)⟩,⟨Z1403,Z4928,Z1403,Z1403⟩,⟨Z2218,Z5752,Z2218,Z2218⟩,⟨Z3054,(R (R Z6627 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z748,Z4051,(R (R Z7493 u37 37) u101 101),Z748⟩,⟨(R u32 Z1577 32),Z5105,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R Z6000 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R (R Z6848 u37 37) u101 101),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3454,(R (R Z7014 u37 37) u101 101),Z262⟩,⟨Z1036,Z4528,(R Z7789 u118 118),Z1036⟩,⟨Z1843,Z5287,Z1843,Z1843⟩,⟨Z2667,Z6240,Z2667,Z2667⟩⟩,⟨⟨Z385,Z3651,Z7161,Z385⟩,⟨(R u96 Z1229 96),Z4780,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z5541,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2873,(R Z6534 u98 98),Z2873,Z2873⟩⟩,⟨⟨(R Z639 u9 9),Z3852,Z7325,(R Z639 u9 9)⟩,⟨(R u96 Z1446 96),Z4981,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z5810,Z2240,Z2240⟩,⟨Z3104,Z6710,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4100,(R (R Z7542 u37 37) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1624,Z5144,Z1624,Z1624⟩,⟨(R u48 Z2405 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6872,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3337,Z6917,(R u65 Z30 65)⟩,⟨(R Z931 u81 81),Z4195,(R (R Z7606 u37 37) u101 101),(R Z931 u81 81)⟩,⟨(R u96 Z1650 96),Z5194,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2460 48),(R (R Z6137 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z295,Z3505,(R Z7046 u74 74),Z295⟩,⟨(R u21 Z1102 21),Z4671,(R (R Z7812 u37 37) u101 101),(R u21 Z1102 21)⟩,⟨Z1944,Z5381,Z1944,Z1944⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),Z6294,(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩⟩,⟨⟨Z518,Z3716,(R (R Z7217 u74 74) u98 98),Z518⟩,⟨(R Z1329 u25 25),Z4867,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2145,Z5652,Z2145,Z2145⟩,⟨Z2988,Z6574,Z2988,Z2988⟩⟩,⟨⟨Z678,Z3875,Z7380,Z678⟩,⟨(R u89 Z1511 89),Z5057,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2287 112),Z5865,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u121 121),(R Z6751 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z180,Z3392,(R (R Z6951 u37 37) u101 101),Z180⟩,⟨Z990,Z4243,(R (R (R Z7742 u37 37) u98 98) u101 101),Z990⟩,⟨(R Z1734 u2 2),Z5222,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2479 112),(R Z6172 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3536,(R (R Z7099 u37 37) u101 101),(R Z323 u3 3)⟩,⟨(R u21 Z1159 21),Z4741,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2009,Z5440,Z2009,Z2009⟩,⟨Z2796,(R Z6362 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3769,(R (R (R Z7265 u37 37) u74 74) u101 101),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1383 u25 25),Z4913,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6611 u37 37) u101 101) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z3992,(R (R Z7453 u37 37) u101 101),Z735⟩,⟨(R u96 Z1549 96),Z5073,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R Z5962 u74 74),Z2340,Z2340⟩,⟨(R Z3206 u118 118),(R Z6808 u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3430,Z7002,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1021,Z4419,(R Z7766 u98 98),Z1021⟩,⟨Z1818,Z5260,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6205 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3620,(R (R (R Z7147 u37 37) u101 101) u118 118),(R Z352 u67 67)⟩,⟨(R Z1198 u85 85),Z4765,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2039 48),Z5501,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,(R Z6409 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R Z617 u74 74),Z3826,(R (R Z7299 u37 37) u101 101),(R Z617 u74 74)⟩,⟨Z1411,Z4932,Z1411,Z1411⟩,⟨Z2226,Z5772,Z2226,Z2226⟩,⟨Z3075,(R Z6633 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z764,Z4059,(R Z7525 u98 98),Z764⟩,⟨(R u32 Z1581 32),Z5116,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6026,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3251,(R (R Z6856 u37 37) u101 101),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3460,Z7018,(R Z270 u2 2)⟩,⟨Z1040,Z4568,Z7795,Z1040⟩,⟨Z1852,Z5304,Z1852,Z1852⟩,⟨Z2672,(R (R Z6261 u37 37) u101 101),Z2672,Z2672⟩⟩,⟨⟨Z392,Z3658,(R Z7166 u118 118),Z392⟩,⟨(R u96 Z1238 96),Z4803,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2079,Z5550,Z2079,Z2079⟩,⟨(R Z2890 u118 118),(R (R (R Z6539 u37 37) u98 98) u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z647,Z3856,(R (R (R Z7354 u37 37) u98 98) u101 101),Z647⟩,⟨(R u96 Z1456 96),Z5001,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z5814,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z6722,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4119,Z7553,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5148,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R Z6082 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6878,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3352,(R (R Z6924 u37 37) u101 101),(R u65 Z67 65)⟩,⟨Z936,Z4207,(R (R Z7610 u37 37) u101 101),Z936⟩,⟨(R u96 Z1654 96),Z5202,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z6148,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z299,Z3512,(R Z7051 u74 74),Z299⟩,⟨Z1114,Z4715,(R (R Z7816 u37 37) u101 101),Z1114⟩,⟨(R (R Z1972 u98 98) u101 101),Z5410,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2744,Z6313,Z2744,Z2744⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3735,(R Z7224 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z4887,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2155,Z5686,Z2155,Z2155⟩,⟨Z2992,(R Z6582 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z695,Z3880,(R Z7390 u118 118),Z695⟩,⟨(R u32 Z1521 32),Z5061,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z5869,Z2305,Z2305⟩,⟨Z3165,(R Z6758 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z184,Z3397,(R (R Z6963 u37 37) u101 101),Z184⟩,⟨Z997,Z4344,(R (R (R Z7746 u37 37) u98 98) u101 101),Z997⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z6180 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z3566,(R Z7131 u98 98),Z330⟩,⟨Z1167,Z4747,Z1167,Z1167⟩,⟨Z2021,Z5464,Z2021,Z2021⟩,⟨(R Z2809 u51 51),(R (R Z6370 u37 37) u101 101),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z574,Z3793,(R (R (R Z7269 u37 37) u74 74) u101 101),Z574⟩,⟨Z1394,Z4919,Z1394,Z1394⟩,⟨Z2200,Z5743,Z2200,Z2200⟩,⟨Z3032,(R (R Z6615 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z739,Z4011,(R (R (R Z7463 u37 37) u101 101) u118 118),Z739⟩,⟨(R u96 Z1559 96),Z5091,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u101 101),Z5974,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3222,(R Z6839 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3437,Z7006,(R u65 Z221 65)⟩,⟨Z1025,Z4487,(R (R Z7772 u37 37) u101 101),Z1025⟩,⟨Z1822,Z5264,Z1822,Z1822⟩,⟨Z2646,(R (R Z6216 u74 74) u118 118),Z2646,Z2646⟩⟩,⟨⟨Z374,Z3637,(R (R Z7151 u37 37) u101 101),Z374⟩,⟨(R u32 Z1206 32),Z4770,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z5506,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2838 u115 115),(R (R Z6418 u37 37) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z622,Z3830,(R (R Z7312 u37 37) u101 101),Z622⟩,⟨(R u32 Z1425 32),Z4936,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z5786,Z2230,Z2230⟩,⟨Z3081,(R Z6656 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z772,Z4067,(R Z7530 u98 98),Z772⟩,⟨(R u96 Z1601 96),Z5133,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z6036 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,(R (R Z6860 u37 37) u101 101),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z277,Z3465,Z7023,Z277⟩,⟨(R u21 Z1046 21),Z4600,(R (R Z7800 u37 37) u101 101),(R u21 Z1046 21)⟩,⟨Z1864,Z5309,Z1864,Z1864⟩,⟨(R Z2676 u115 115),Z6265,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z403,Z3680,(R Z7179 u74 74),Z403⟩,⟨(R u96 Z1245 96),Z4816,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5576,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2959,(R Z6548 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z654,Z3860,(R Z7359 u98 98),Z654⟩,⟨(R u21 Z1474 21),Z5012,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2259 48),Z5835,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3131 u57 57),(R Z6726 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4147,(R Z7560 u118 118),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1634 32),Z5164,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2429 112),Z6092,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3319,Z6887,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3372,Z6931,Z159⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4216,(R Z7734 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5212,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6156,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3519,Z7062,Z309⟩,⟨(R Z1142 u85 85),Z4723,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5417,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2754,(R (R Z6320 u37 37) u101 101),Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3759,(R (R Z7251 u74 74) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1348,Z4903,Z1348,Z1348⟩,⟨Z2165,Z5703,Z2165,Z2165⟩,⟨(R Z2996 u121 121),Z6598,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z707,Z3884,(R Z7413 u98 98),Z707⟩,⟨(R u32 Z1531 32),Z5065,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z5883,Z2314,Z2314⟩,⟨Z3176,(R (R Z6771 u37 37) u101 101),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3417,(R (R (R Z6993 u37 37) u98 98) u101 101),(R Z188 u67 67)⟩,⟨Z1005,Z4376,(R Z7755 u98 98),Z1005⟩,⟨(R (R Z1788 u3 3) u51 51),Z5239,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R (R Z6193 u74 74) u98 98),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z340,Z3596,(R (R Z7137 u37 37) u101 101),Z340⟩,⟨Z1184,Z4753,Z1184,Z1184⟩,⟨(R Z2025 u101 101),Z5478,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2816,Z6378,Z2816,Z2816⟩⟩,⟨⟨Z591,Z3800,(R Z7279 u74 74),Z591⟩,⟨(R u89 Z1399 89),Z4923,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2208,Z5748,Z2208,Z2208⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6620 u37 37) u101 101),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z743,Z4028,(R (R Z7467 u37 37) u101 101),Z743⟩,⟨(R u32 Z1573 32),Z5098,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z5996,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3228,(R Z6844 u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z247,Z3446,(R (R Z7010 u37 37) u101 101),Z247⟩,⟨Z1030,Z4507,(R Z7782 u118 118),Z1030⟩,⟨Z1832,Z5272,Z1832,Z1832⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6228 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3644,Z7155,Z379⟩,⟨(R u32 Z1216 32),Z4775,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z5529,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2862,(R Z6432 u118 118),Z2862,Z2862⟩⟩,⟨⟨Z632,Z3847,Z7319,Z632⟩,⟨(R u32 Z1432 32),Z4957,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z5794,Z2236,Z2236⟩,⟨Z3099,(R Z6680 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z777,Z4080,Z7535,Z777⟩,⟨(R u96 Z1605 96),Z5140,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R Z6061 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3262,(R Z6864 u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z285,Z3491,(R Z7030 u118 118),Z285⟩,⟨(R u21 Z1058 21),Z4619,(R (R Z7804 u37 37) u101 101),(R u21 Z1058 21)⟩,⟨(R Z1868 u98 98),Z5323,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2681,(R Z6274 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z472,Z3697,(R Z7186 u74 74),Z472⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4848,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z5585,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6560 u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u73 73),Z3864,(R (R Z7370 u37 37) u101 101),(R Z665 u73 73)⟩,⟨(R u21 Z1486 21),Z5019,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),Z5851,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3141,Z6732,Z3141,Z3141⟩⟩,⟨⟨Z922,Z4160,(R Z7590 u98 98),Z922⟩,⟨(R u32 Z1642 32),Z5183,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6106,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3331,(R Z6914 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z927,Z4175,Z7598,Z927⟩,⟨(R u96 Z1647 96),Z5189,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R Z6129 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z291,Z3500,(R (R Z7043 u74 74) u98 98),Z291⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4652,(R (R (R Z7809 u37 37) u101 101) u118 118),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1941,Z5371,Z1941,Z1941⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6288,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3706,(R Z7211 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨Z1323,Z4863,Z1323,Z1323⟩,⟨Z2138,Z5643,Z2138,Z2138⟩,⟨Z2985,(R (R Z6570 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z671,Z3872,(R (R Z7375 u37 37) u101 101),Z671⟩,⟨(R u89 Z1504 89),Z5052,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2281 112),Z5862,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3152 u121 121),Z6742,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3385,Z6945,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4235,(R Z7739 u98 98),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5217,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),Z6166,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z320,Z3527,(R (R Z7074 u37 37) u101 101),Z320⟩,⟨(R Z1147 u118 118),Z4736,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1998 u37 37),Z5429,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2787,Z6348,Z2787,Z2787⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3764,(R Z7262 u74 74),(R (R Z560 u67 67) u73 73)⟩,⟨Z1378,Z4908,Z1378,Z1378⟩,⟨(R (R Z2186 u74 74) u98 98),Z5720,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3009,(R (R Z6608 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z721,Z3980,(R (R Z7448 u98 98) u118 118),Z721⟩,⟨(R u96 Z1546 96),Z5070,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2331,Z5951,Z2331,Z2331⟩,⟨Z3190,(R (R Z6798 u37 37) u101 101),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z194,Z3425,(R Z6999 u98 98),Z194⟩,⟨Z1017,Z4404,(R (R Z7761 u98 98) u118 118),Z1017⟩,⟨(R (R Z1814 u67 67) u115 115),Z5257,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R Z6202 u37 37) u74 74) u101 101),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨(R Z348 u67 67),Z3617,Z7144,(R Z348 u67 67)⟩,⟨(R Z1195 u85 85),Z4761,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨Z2827,Z6386,Z2827,Z2827⟩⟩,⟨⟨(R Z613 u74 74),Z3821,(R (R Z7284 u74 74) u118 118),(R Z613 u74 74)⟩,⟨Z1404,Z4929,Z1404,Z1404⟩,⟨Z2219,Z5760,Z2219,Z2219⟩,⟨Z3055,(R (R Z6628 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨Z749,Z4052,Z7499,Z749⟩,⟨(R u32 Z1578 32),Z5106,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6008,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R Z6851 u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z263,Z3455,(R (R Z7015 u37 37) u101 101),Z263⟩,⟨Z1037,Z4532,(R Z7790 u118 118),Z1037⟩,⟨Z1844,Z5293,Z1844,Z1844⟩,⟨Z2669,Z6242,Z2669,Z2669⟩⟩,⟨⟨Z386,Z3653,Z7162,Z386⟩,⟨(R u96 Z1232 96),Z4782,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z5543,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2876,(R Z6536 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z643 u9 9),Z3853,Z7328,(R Z643 u9 9)⟩,⟨(R u96 Z1450 96),Z4984,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z5811,Z2241,Z2241⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4104,(R (R Z7543 u37 37) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z5145,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),(R (R Z6071 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6873,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3339,Z6918,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z932 u81 81),Z4196,(R (R (R Z7607 u37 37) u101 101) u118 118),(R Z932 u81 81)⟩,⟨(R u96 Z1651 96),Z5197,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R (R Z6138 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z296,Z3506,(R Z7047 u74 74),Z296⟩,⟨(R u21 Z1103 21),Z4676,(R (R Z7813 u37 37) u101 101),(R u21 Z1103 21)⟩,⟨(R Z1945 u37 37),Z5386,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2736,Z6298,Z2736,Z2736⟩⟩,⟨⟨Z519,Z3719,(R (R (R Z7219 u37 37) u74 74) u101 101),Z519⟩,⟨(R Z1330 u25 25),Z4868,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨Z2989,Z6577,Z2989,Z2989⟩⟩,⟨⟨Z679,Z3877,Z7384,Z679⟩,⟨(R Z1516 u85 85),Z5058,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2292,Z5866,Z2292,Z2292⟩,⟨(R Z3157 u121 121),(R (R Z6754 u74 74) u98 98),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z181,Z3393,Z6955,Z181⟩,⟨Z991,Z4247,(R (R (R (R Z7743 u37 37) u98 98) u101 101) u118 118),Z991⟩,⟨(R (R Z1735 u2 2) u50 50),Z5224,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6174 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3540,(R Z7128 u98 98),(R Z326 u3 3)⟩,⟨(R u21 Z1160 21),Z4743,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2010,Z5441,Z2010,Z2010⟩,⟨Z2797,Z6365,Z2797,Z2797⟩⟩,⟨⟨Z565,Z3771,(R (R (R Z7266 u37 37) u74 74) u101 101),Z565⟩,⟨(R u89 Z1388 89),Z4915,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2191,Z5734,Z2191,Z2191⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6612 u37 37) u101 101) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z3996,Z7460,Z736⟩,⟨(R u96 Z1556 96),Z5077,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u101 101),(R Z5964 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3208 u118 118),(R (R Z6810 u37 37) u101 101),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3433,Z7003,(R u1 Z205 1)⟩,⟨Z1022,Z4448,(R (R Z7769 u37 37) u101 101),Z1022⟩,⟨Z1819,Z5261,Z1819,Z1819⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6208 u74 74),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z353,Z3632,(R (R Z7148 u37 37) u101 101),Z353⟩,⟨Z1199,Z4767,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z5503,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2834 u115 115),(R Z6410 u98 98),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z618,Z3827,Z7307,Z618⟩,⟨Z1413,Z4933,Z1413,Z1413⟩,⟨Z2227,Z5776,Z2227,Z2227⟩,⟨Z3077,Z6641,Z3077,Z3077⟩⟩,⟨⟨Z765,Z4060,(R Z7527 u98 98),Z765⟩,⟨(R u32 Z1582 32),Z5122,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6029,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3252,(R (R Z6857 u37 37) u101 101),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3462,Z7019,(R Z272 u2 2)⟩,⟨Z1041,Z4576,(R (R Z7797 u37 37) u101 101),Z1041⟩,⟨Z1853,Z5305,Z1853,Z1853⟩,⟨Z2673,(R (R Z6262 u37 37) u101 101),Z2673,Z2673⟩⟩,⟨⟨Z398,Z3660,Z7167,Z398⟩,⟨(R u96 Z1241 96),Z4805,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨(R Z2892 u118 118),(R (R (R Z6540 u37 37) u98 98) u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z648,Z3857,(R Z7355 u98 98),Z648⟩,⟨(R u96 Z1457 96),Z5002,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z5815,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R (R Z6723 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z883,Z4123,Z7555,Z883⟩,⟨(R u32 Z1631 32),Z5152,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),(R Z6084 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6882,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3355,Z6925,(R (R Z87 u74 74) u98 98)⟩,⟨Z941,Z4211,(R (R Z7611 u37 37) u101 101),Z941⟩,⟨(R u96 Z1655 96),Z5203,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R Z6149 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z300,Z3514,(R Z7058 u98 98),Z300⟩,⟨Z1121,Z4716,(R (R Z7817 u37 37) u101 101),Z1121⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5411,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨Z2748,(R (R Z6317 u37 37) u101 101),Z2748,Z2748⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3739,(R Z7226 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z4899,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,Z5687,Z2156,Z2156⟩,⟨(R Z2993 u121 121),(R Z6584 u118 118),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z697,Z3881,Z7392,Z697⟩,⟨(R u32 Z1522 32),Z5062,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,Z5870,Z2307,Z2307⟩,⟨Z3166,(R (R Z6759 u74 74) u118 118),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z185,Z3399,Z6965,Z185⟩,⟨Z999,Z4348,(R (R (R Z7747 u37 37) u98 98) u101 101),Z999⟩,⟨Z1770,Z5230,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z6182 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z334,Z3572,(R Z7133 u98 98),Z334⟩,⟨Z1173,Z4749,Z1173,Z1173⟩,⟨Z2022,Z5469,Z2022,Z2022⟩,⟨(R Z2810 u51 51),(R (R Z6371 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z579,Z3794,(R (R (R Z7270 u37 37) u74 74) u101 101),Z579⟩,⟨Z1395,Z4920,Z1395,Z1395⟩,⟨Z2203,Z5744,Z2203,Z2203⟩,⟨Z3035,(R (R Z6616 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z740,Z4012,(R (R Z7464 u37 37) u101 101),Z740⟩,⟨(R u96 Z1560 96),Z5092,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u101 101),(R Z5990 u98 98),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3223,(R (R (R Z6840 u37 37) u98 98) u101 101),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3439,Z7007,(R u65 Z225 65)⟩,⟨Z1027,Z4488,(R (R Z7773 u37 37) u101 101),Z1027⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨Z2647,(R Z6218 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z375,Z3639,Z7152,Z375⟩,⟨(R u32 Z1209 32),Z4771,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z5508,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2839 u115 115),(R (R Z6420 u37 37) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z626,Z3831,Z7314,Z626⟩,⟨(R u32 Z1426 32),Z4942,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z5787,Z2231,Z2231⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩,⟨⟨Z773,Z4068,(R (R Z7531 u37 37) u101 101),Z773⟩,⟨(R u96 Z1602 96),Z5137,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6045,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3259,(R (R Z6861 u37 37) u101 101),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z281,Z3467,Z7024,Z281⟩,⟨(R u21 Z1050 21),Z4604,(R (R Z7801 u37 37) u101 101),(R u21 Z1050 21)⟩,⟨(R Z1865 u98 98),Z5310,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2677 u115 115),Z6269,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z404,Z3683,(R (R (R Z7180 u37 37) u74 74) u101 101),Z404⟩,⟨(R u96 Z1247 96),Z4817,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5577,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2962,(R (R Z6550 u98 98) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z658,Z3861,(R Z7360 u98 98),Z658⟩,⟨Z1476,Z5014,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z5837,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3133,Z6727,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4148,Z7563,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5167,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),(R Z6102 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3320,(R Z6891 u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3375,(R Z6936 u98 98),Z161⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4219,(R Z7735 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1659,Z5213,Z1659,Z1659⟩,⟨(R u112 Z2472 112),Z6158,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3521,(R Z7063 u118 118),Z310⟩,⟨(R (R Z1143 u85 85) u118 118),Z4731,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1977,Z5422,Z1977,Z1977⟩,⟨(R Z2755 u50 50),Z6322,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z544,Z3760,(R (R (R Z7252 u74 74) u98 98) u118 118),Z544⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨Z2168,Z5704,Z2168,Z2168⟩,⟨(R Z2997 u121 121),(R (R Z6601 u37 37) u101 101),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z717,Z3885,(R (R Z7415 u37 37) u101 101),Z717⟩,⟨(R u32 Z1532 32),Z5066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u37 37),(R Z5887 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3180,Z6772,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3418,(R Z6995 u98 98),(R Z189 u67 67)⟩,⟨Z1010,Z4392,(R Z7757 u98 98),Z1010⟩,⟨(R (R Z1789 u3 3) u51 51),Z5241,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6194 u74 74) u98 98),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z341,Z3613,Z7139,Z341⟩,⟨Z1191,Z4754,Z1191,Z1191⟩,⟨(R Z2026 u101 101),Z5480,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2817,Z6380,Z2817,Z2817⟩⟩,⟨⟨Z599,Z3810,(R Z7280 u74 74),Z599⟩,⟨(R u89 Z1400 89),Z4924,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2209,Z5749,Z2209,Z2209⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z6624 u37 37) u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z745,Z4032,(R Z7480 u118 118),Z745⟩,⟨(R u32 Z1574 32),Z5100,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R (R Z5997 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3229,(R Z6845 u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z256,Z3447,(R (R (R Z7011 u37 37) u101 101) u118 118),Z256⟩,⟨Z1031,Z4511,Z7783,Z1031⟩,⟨Z1833,Z5277,Z1833,Z1833⟩,⟨(R (R Z2651 u50 50) u51 51),Z6236,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3645,Z7156,Z380⟩,⟨(R u32 Z1218 32),Z4777,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z5535,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2864,Z6436,Z2864,Z2864⟩⟩,⟨⟨Z633,Z3848,(R Z7322 u98 98),Z633⟩,⟨(R u96 Z1440 96),Z4962,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z5803,Z2237,Z2237⟩,⟨Z3100,(R Z6686 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4083,(R (R Z7539 u37 37) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5141,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z6062 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,Z6865,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z287,Z3493,Z7031,Z287⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4620,(R (R Z7805 u37 37) u101 101),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1869,Z5342,Z1869,Z1869⟩,⟨(R u49 Z2682 49),(R Z6276 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,Z3699,(R (R (R Z7194 u37 37) u74 74) u101 101),Z475⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4854,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5586,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6562 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z666 u73 73),Z3866,(R (R Z7371 u37 37) u101 101),(R Z666 u73 73)⟩,⟨(R Z1489 u25 25),Z5020,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2274 112),Z5852,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3145,(R Z6738 u98 98),Z3145,Z3145⟩⟩,⟨⟨Z923,Z4164,(R Z7591 u98 98),Z923⟩,⟨(R u96 Z1643 96),Z5184,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6110,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R Z6915 u74 74),(R u65 Z20 65)⟩,⟨Z929,Z4183,Z7603,Z929⟩,⟨(R u96 Z1648 96),Z5192,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),Z6133,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3501,(R Z7044 u74 74),Z292⟩,⟨Z1095,Z4656,(R (R (R Z7810 u37 37) u101 101) u118 118),Z1095⟩,⟨Z1942,Z5372,Z1942,Z1942⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6290,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3708,(R Z7213 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨Z1326,Z4865,Z1326,Z1326⟩,⟨Z2141,Z5648,Z2141,Z2141⟩,⟨Z2986,(R (R Z6571 u37 37) u101 101),Z2986,Z2986⟩⟩,⟨⟨Z676,Z3873,(R (R Z7376 u37 37) u101 101),Z676⟩,⟨(R u89 Z1505 89),Z5053,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2285 112),Z5863,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3153 u121 121),(R Z6743 u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z178,Z3386,(R Z6949 u98 98),Z178⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4236,(R Z7740 u98 98),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),Z6168,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3528,Z7078,(R Z321 u3 3)⟩,⟨Z1148,Z4737,Z1148,Z1148⟩,⟨(R Z2001 u37 37),Z5430,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2789,Z6350,Z2789,Z2789⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3765,(R Z7263 u74 74),(R (R Z562 u67 67) u73 73)⟩,⟨Z1380,Z4910,Z1380,Z1380⟩,⟨(R (R Z2187 u74 74) u98 98),Z5724,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3018,(R (R (R Z6609 u37 37) u101 101) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z723 u74 74),Z3983,(R Z7451 u98 98),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5071,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z5954,Z2333,Z2333⟩,⟨Z3191,Z6802,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3427,(R Z7000 u98 98),(R u1 Z195 1)⟩,⟨Z1018,Z4407,(R (R Z7762 u98 98) u118 118),Z1018⟩,⟨(R (R Z1815 u67 67) u115 115),Z5258,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2550 113),(R (R (R Z6203 u37 37) u74 74) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3618,(R (R Z7145 u37 37) u101 101),(R Z349 u67 67)⟩,⟨(R Z1196 u85 85),Z4762,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),Z5492,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,Z6392,Z2828,Z2828⟩⟩,⟨⟨(R Z614 u74 74),Z3823,(R Z7287 u74 74),(R Z614 u74 74)⟩,⟨Z1405,Z4930,Z1405,Z1405⟩,⟨Z2223,Z5764,Z2223,Z2223⟩,⟨Z3056,Z6629,Z3056,Z3056⟩⟩,⟨⟨Z761,Z4055,(R Z7522 u98 98),Z761⟩,⟨(R u32 Z1579 32),Z5107,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R Z6012 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,Z6852,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z267,Z3456,Z7016,Z267⟩,⟨Z1038,Z4535,Z7793,Z1038⟩,⟨Z1850,Z5298,Z1850,Z1850⟩,⟨Z2670,(R Z6254 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z389,Z3654,(R Z7163 u118 118),Z389⟩,⟨(R u96 Z1235 96),Z4789,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z5547,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2885,(R (R (R Z6537 u37 37) u98 98) u101 101),Z2885,Z2885⟩⟩,⟨⟨(R Z644 u9 9),Z3854,Z7330,(R Z644 u9 9)⟩,⟨(R u96 Z1451 96),Z4992,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z5812,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,(R Z6714 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4107,(R (R Z7544 u37 37) u101 101),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5146,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6875 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3341,(R Z6922 u98 98),(R u65 Z62 65)⟩,⟨(R Z933 u81 81),Z4200,(R (R Z7608 u37 37) u101 101),(R Z933 u81 81)⟩,⟨(R u96 Z1652 96),Z5198,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),(R (R Z6139 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z297,Z3508,(R (R Z7048 u74 74) u118 118),Z297⟩,⟨(R u21 Z1105 21),Z4680,(R (R Z7814 u37 37) u101 101),(R u21 Z1105 21)⟩,⟨(R Z1948 u37 37),Z5388,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2742,Z6300,Z2742,Z2742⟩⟩,⟨⟨Z522,Z3724,(R Z7220 u74 74),Z522⟩,⟨Z1333,Z4869,Z1333,Z1333⟩,⟨Z2153,Z5671,Z2153,Z2153⟩,⟨Z2990,Z6580,Z2990,Z2990⟩⟩,⟨⟨Z680,Z3878,Z7386,Z680⟩,⟨Z1519,Z5059,Z1519,Z1519⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨Z3158,(R Z6755 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z182,Z3394,Z6958,Z182⟩,⟨Z992,Z4288,(R (R (R Z7744 u37 37) u98 98) u101 101),Z992⟩,⟨(R (R Z1736 u2 2) u50 50),Z5225,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6176 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z328,Z3542,(R (R (R Z7129 u37 37) u98 98) u101 101),Z328⟩,⟨(R u21 Z1161 21),Z4745,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2013,Z5450,Z2013,Z2013⟩,⟨Z2807,Z6366,Z2807,Z2807⟩⟩,⟨⟨Z567,Z3773,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z567⟩,⟨(R u89 Z1389 89),Z4916,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6613 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4003,(R (R Z7461 u37 37) u101 101),Z737⟩,⟨(R u96 Z1557 96),Z5078,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u101 101),Z5966,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R Z3210 u118 118),Z6812,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3434,(R Z7004 u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1023,Z4471,(R (R Z7770 u37 37) u101 101),Z1023⟩,⟨Z1820,Z5262,Z1820,Z1820⟩,⟨Z2628,(R Z6212 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3633,(R (R Z7149 u37 37) u101 101),Z354⟩,⟨(R Z1200 u85 85),Z4768,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2044 48),Z5504,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2835 u115 115),Z6413,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z620,Z3828,(R Z7310 u98 98),Z620⟩,⟨(R u32 Z1419 32),Z4934,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z5784,Z2228,Z2228⟩,⟨Z3078,Z6646,Z3078,Z3078⟩⟩,⟨⟨Z767,Z4063,(R Z7528 u98 98),Z767⟩,⟨(R u96 Z1599 96),Z5127,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6030,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3255,(R (R (R Z6858 u37 37) u101 101) u118 118),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z275,Z3463,Z7020,Z275⟩,⟨(R u21 Z1044 21),Z4587,(R (R (R Z7798 u37 37) u101 101) u118 118),(R u21 Z1044 21)⟩,⟨Z1854,Z5306,Z1854,Z1854⟩,⟨Z2674,(R (R Z6263 u37 37) u101 101),Z2674,Z2674⟩⟩,⟨⟨Z400,Z3672,Z7168,Z400⟩,⟨(R u96 Z1242 96),Z4809,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z5564,Z2084,Z2084⟩,⟨Z2946,(R Z6541 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z652,Z3858,(R (R Z7357 u98 98) u118 118),Z652⟩,⟨(R u96 Z1458 96),Z5005,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z5816,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z6724,Z3121,Z3121⟩⟩,⟨⟨Z894,Z4124,Z7556,Z894⟩,⟨(R u32 Z1632 32),Z5158,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),Z6085,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3357,Z6929,Z141⟩,⟨(R (R Z958 u17 17) u51 51),Z4212,Z7615,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5208,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R Z6150 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z302,Z3515,(R (R Z7060 u37 37) u101 101),Z302⟩,⟨Z1133,Z4719,(R Z7818 u118 118),Z1133⟩,⟨(R (R Z1974 u101 101) u118 118),Z5413,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2749,(R (R Z6318 u37 37) u101 101),Z2749,Z2749⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3756,(R (R Z7248 u74 74) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z4900,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2158,Z5692,Z2158,Z2158⟩,⟨(R Z2994 u121 121),Z6594,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z705,Z3882,Z7396,Z705⟩,⟨(R u32 Z1523 32),Z5063,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z5871,Z2308,Z2308⟩,⟨Z3167,Z6765,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z186,Z3412,Z6968,Z186⟩,⟨Z1001,Z4367,(R (R Z7749 u98 98) u118 118),Z1001⟩,⟨(R Z1786 u51 51),Z5236,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2485 112),(R Z6183 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z335,Z3578,(R Z7134 u98 98),Z335⟩,⟨Z1180,Z4751,Z1180,Z1180⟩,⟨Z2023,Z5473,Z2023,Z2023⟩,⟨(R Z2813 u51 51),(R (R Z6372 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z588,Z3797,(R (R (R Z7271 u37 37) u74 74) u101 101),Z588⟩,⟨(R u89 Z1397 89),Z4921,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,Z5745,Z2204,Z2204⟩,⟨Z3044,(R (R Z6617 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z741,Z4015,(R (R Z7465 u37 37) u101 101),Z741⟩,⟨(R u96 Z1561 96),Z5093,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,(R Z5992 u98 98),Z2348,Z2348⟩,⟨Z3224,(R Z6842 u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3443,Z7008,(R u65 Z231 65)⟩,⟨Z1028,Z4492,(R (R Z7774 u37 37) u101 101),Z1028⟩,⟨Z1830,Z5266,Z1830,Z1830⟩,⟨Z2648,(R Z6221 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z377,Z3641,(R Z7153 u118 118),Z377⟩,⟨(R u32 Z1210 32),Z4773,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z5511,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2841,Z6426,Z2841,Z2841⟩⟩,⟨⟨Z627,Z3832,Z7316,Z627⟩,⟨(R u32 Z1430 32),Z4952,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,Z5788,Z2234,Z2234⟩,⟨Z3087,Z6670,Z3087,Z3087⟩⟩,⟨⟨Z774,Z4072,Z7532,Z774⟩,⟨(R u96 Z1603 96),Z5138,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6046,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,(R (R Z6862 u37 37) u101 101),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z282,Z3488,Z7025,Z282⟩,⟨(R u21 Z1052 21),Z4607,(R (R Z7802 u37 37) u101 101),(R u21 Z1052 21)⟩,⟨(R Z1866 u98 98),Z5312,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2678 u115 115),Z6270,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z405,Z3684,(R Z7181 u74 74),Z405⟩,⟨(R u89 Z1281 89),Z4828,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5582,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2965,(R (R Z6552 u98 98) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z660,Z3862,(R Z7361 u98 98),Z660⟩,⟨(R u21 Z1480 21),Z5016,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2261 48),Z5848,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3139,Z6730,Z3139,Z3139⟩⟩,⟨⟨Z920,Z4152,Z7564,Z920⟩,⟨(R u32 Z1637 32),Z5173,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),(R Z6104 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3321,(R (R Z6893 u37 37) u101 101),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3378,Z6937,(R (R Z162 u2 2) u3 3)⟩,⟨Z967,Z4220,(R (R Z7736 u98 98) u118 118),Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5214,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2473 112),Z6160,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z314,Z3522,Z7064,Z314⟩,⟨(R (R Z1144 u85 85) u118 118),Z4732,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1994,Z5423,Z1994,Z1994⟩,⟨(R Z2756 u50 50),Z6328,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z548,Z3761,(R (R Z7253 u74 74) u98 98),Z548⟩,⟨(R Z1359 u74 74),Z4905,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2183 u98 98),Z5706,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2999,(R (R Z6602 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨(R Z718 u74 74),Z3886,(R Z7444 u98 98),(R Z718 u74 74)⟩,⟨(R u32 Z1533 32),Z5067,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u37 37),(R (R Z5922 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3181,(R Z6783 u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3420,(R (R Z6996 u98 98) u118 118),(R Z190 u67 67)⟩,⟨Z1014,Z4396,(R Z7758 u98 98),Z1014⟩,⟨(R (R Z1791 u3 3) u51 51),Z5242,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2507 113),(R (R Z6196 u74 74) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z342,Z3614,(R Z7140 u118 118),Z342⟩,⟨Z1192,Z4757,Z1192,Z1192⟩,⟨(R Z2027 u101 101),Z5484,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2821,(R Z6381 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z600,Z3813,(R Z7281 u74 74),Z600⟩,⟨(R u89 Z1401 89),Z4926,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z6625 u37 37) u101 101),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z746,Z4039,(R Z7481 u118 118),Z746⟩,⟨(R u32 Z1575 32),Z5101,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R (R Z5998 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3232,(R Z6846 u98 98),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z257,Z3451,(R (R Z7012 u37 37) u101 101),Z257⟩,⟨Z1034,Z4512,Z7785,Z1034⟩,⟨Z1834,Z5280,Z1834,Z1834⟩,⟨(R (R Z2652 u50 50) u51 51),Z6237,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3647,(R Z7158 u118 118),Z382⟩,⟨(R u32 Z1219 32),Z4778,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z5537,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2865,Z6440,Z2865,Z2865⟩⟩,⟨⟨Z634,Z3849,Z7323,Z634⟩,⟨(R u96 Z1444 96),Z4964,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨Z3101,Z6698,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4088,(R (R Z7540 u37 37) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5142,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6065,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6869 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3495,Z7034,Z288⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4628,(R (R Z7806 u37 37) u101 101),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1870 u98 98),Z5362,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2686 49),Z6278,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z478,Z3701,(R Z7202 u74 74),Z478⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4859,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5603,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6564 u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z3868,(R (R (R Z7372 u37 37) u101 101) u118 118),(R Z667 u73 73)⟩,⟨(R u89 Z1498 89),Z5028,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2275 112),Z5853,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3146,Z6739,Z3146,Z3146⟩⟩,⟨⟨Z924,Z4168,(R Z7593 u98 98),Z924⟩,⟨(R u96 Z1644 96),Z5185,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6114,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,(R Z6901 u74 74),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R Z6916 u74 74),(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z4187,(R (R Z7605 u37 37) u101 101),(R Z930 u81 81)⟩,⟨(R u96 Z1649 96),Z5193,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z6134,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z294,Z3503,(R (R (R Z7045 u37 37) u74 74) u101 101),Z294⟩,⟨(R u21 Z1101 21),Z4664,(R (R (R Z7811 u37 37) u101 101) u118 118),(R u21 Z1101 21)⟩,⟨Z1943,Z5375,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z6293,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z3715,(R Z7214 u74 74),Z512⟩,⟨Z1327,Z4866,Z1327,Z1327⟩,⟨Z2144,Z5649,Z2144,Z2144⟩,⟨Z2987,(R (R Z6572 u37 37) u101 101),Z2987,Z2987⟩⟩,⟨⟨Z677,Z3874,Z7377,Z677⟩,⟨Z1508,Z5056,Z1508,Z1508⟩,⟨(R u112 Z2286 112),Z5864,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3154 u121 121),Z6746,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z179,Z3388,Z6950,Z179⟩,⟨Z989,Z4239,(R (R (R Z7741 u37 37) u98 98) u101 101),Z989⟩,⟨Z1723,Z5220,Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R Z6170 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3531,(R (R Z7087 u37 37) u101 101),(R Z322 u3 3)⟩,⟨(R u21 Z1151 21),Z4740,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2002,Z5436,Z2002,Z2002⟩,⟨Z2795,(R Z6361 u98 98),Z2795,Z2795⟩⟩,⟨⟨(R Z563 u67 67),Z3767,(R Z7264 u74 74),(R Z563 u67 67)⟩,⟨(R Z1381 u25 25),Z4911,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5727,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6610 u37 37) u101 101) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z3984,(R Z7452 u98 98),Z724⟩,⟨(R u96 Z1548 96),Z5072,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z5958,Z2334,Z2334⟩,⟨(R Z3205 u118 118),Z6804,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3428,(R (R Z7001 u37 37) u101 101),(R u1 Z199 1)⟩,⟨Z1019,Z4411,(R Z7764 u98 98),Z1019⟩,⟨(R (R Z1817 u67 67) u115 115),Z5259,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2552 113),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3619,(R (R Z7146 u37 37) u101 101),(R Z351 u67 67)⟩,⟨(R Z1197 u85 85),Z4763,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2038 48),Z5499,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2829,Z6394,Z2829,Z2829⟩⟩,⟨⟨Z616,Z3825,(R Z7291 u74 74),Z616⟩,⟨Z1406,Z4931,Z1406,Z1406⟩,⟨Z2224,Z5767,Z2224,Z2224⟩,⟨Z3067,Z6632,Z3067,Z3067⟩⟩,⟨⟨Z762,Z4056,(R (R (R Z7523 u37 37) u98 98) u101 101),Z762⟩,⟨(R u32 Z1580 32),Z5110,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6020,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z6853,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3458,(R Z7017 u118 118),(R Z268 u2 2)⟩,⟨Z1039,Z4536,Z7794,Z1039⟩,⟨Z1851,Z5303,Z1851,Z1851⟩,⟨Z2671,Z6257,Z2671,Z2671⟩⟩,⟨⟨Z391,Z3656,(R Z7165 u118 118),Z391⟩,⟨(R u96 Z1236 96),Z4799,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z5548,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2888 u118 118),(R (R (R Z6538 u37 37) u98 98) u101 101),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z646,Z3855,Z7331,Z646⟩,⟨(R u96 Z1452 96),Z4996,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z5813,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,(R Z6721 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4116,(R (R Z7545 u37 37) u101 101),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5147,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6081 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6877 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3351,Z6923,(R u65 Z64 65)⟩,⟨(R Z934 u81 81),Z4204,(R (R Z7609 u37 37) u101 101),(R Z934 u81 81)⟩,⟨(R u96 Z1653 96),Z5200,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2464 48),(R (R Z6140 u37 37) u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z298,Z3510,(R Z7050 u74 74),Z298⟩,⟨Z1113,Z4711,(R (R Z7815 u37 37) u101 101),Z1113⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5389,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨Z2743,(R Z6310 u98 98),Z2743,Z2743⟩⟩,⟨⟨Z531,Z3733,(R Z7223 u74 74),Z531⟩,⟨(R u89 Z1335 89),Z4875,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2154,Z5679,Z2154,Z2154⟩,⟨Z2991,(R Z6581 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z693,Z3879,Z7387,Z693⟩,⟨(R u32 Z1520 32),Z5060,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2301,Z5868,Z2301,Z2301⟩,⟨Z3163,(R (R (R Z6756 u37 37) u74 74) u101 101),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z183,Z3395,(R Z6961 u98 98),Z183⟩,⟨Z993,Z4316,(R (R (R Z7745 u37 37) u98 98) u101 101),Z993⟩,⟨(R (R Z1737 u2 2) u50 50),Z5226,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6178 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z3564,(R Z7130 u98 98),Z329⟩,⟨(R u21 Z1164 21),Z4746,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2020,Z5459,Z2020,Z2020⟩,⟨(R Z2808 u51 51),(R (R Z6369 u37 37) u101 101),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z573,Z3774,(R (R (R Z7268 u37 37) u74 74) u101 101),Z573⟩,⟨(R u89 Z1390 89),Z4917,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2199,Z5739,Z2199,Z2199⟩,⟨Z3031,(R (R Z6614 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z738,Z4008,(R (R Z7462 u37 37) u101 101),Z738⟩,⟨(R u96 Z1558 96),Z5083,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u101 101),Z5970,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3211,Z6815,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3436,Z7005,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1024,Z4483,(R (R (R Z7771 u37 37) u101 101) u118 118),Z1024⟩,⟨Z1821,Z5263,Z1821,Z1821⟩,⟨Z2645,(R (R Z6214 u74 74) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z372,Z3635,(R (R Z7150 u37 37) u101 101),Z372⟩,⟨(R u32 Z1203 32),Z4769,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z5505,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2836 u115 115),(R (R Z6417 u37 37) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z621,Z3829,Z7311,Z621⟩,⟨(R u32 Z1420 32),Z4935,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z5785,Z2229,Z2229⟩,⟨Z3080,Z6649,Z3080,Z3080⟩⟩,⟨⟨Z771,Z4064,(R Z7529 u98 98),Z771⟩,⟨(R u96 Z1600 96),Z5128,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z6034 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3256,(R (R Z6859 u37 37) u101 101),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z276,Z3464,(R Z7022 u118 118),Z276⟩,⟨(R u21 Z1045 21),Z4588,(R (R Z7799 u37 37) u101 101),(R u21 Z1045 21)⟩,⟨Z1863,Z5308,Z1863,Z1863⟩,⟨(R Z2675 u115 115),(R (R Z6264 u37 37) u101 101),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z401,Z3675,(R (R Z7178 u74 74) u98 98),Z401⟩,⟨(R u96 Z1244 96),Z4812,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2105 u9 9),Z5574,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2958,(R Z6544 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z653,Z3859,(R Z7358 u98 98),Z653⟩,⟨Z1466,Z5007,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z5833,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3130 u57 57),Z6725,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4131,(R Z7557 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5160,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z6090,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,Z6886,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3359,Z6930,Z158⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4215,(R (R (R Z7733 u37 37) u98 98) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5211,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),(R Z6152 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3517,Z7061,Z308⟩,⟨Z1138,Z4720,(R Z7824 u118 118),Z1138⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5414,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨Z2750,(R (R Z6319 u37 37) u101 101),Z2750,Z2750⟩⟩,⟨⟨(R Z537 u3 3),Z3758,(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),(R Z537 u3 3)⟩,⟨(R u89 Z1342 89),Z4901,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2162,Z5698,Z2162,Z2162⟩,⟨(R Z2995 u121 121),Z6597,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z706,Z3883,(R (R Z7403 u37 37) u101 101),Z706⟩,⟨(R u32 Z1530 32),Z5064,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z5872,Z2311,Z2311⟩,⟨Z3175,(R Z6769 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z187,Z3413,(R Z6992 u98 98),Z187⟩,⟨Z1002,Z4375,(R (R Z7754 u98 98) u118 118),Z1002⟩,⟨(R Z1787 u3 3),Z5237,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2487 112),(R Z6184 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z336,Z3589,(R Z7135 u98 98),Z336⟩,⟨Z1181,Z4752,Z1181,Z1181⟩,⟨(R Z2024 u101 101),Z5477,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2815,Z6373,Z2815,Z2815⟩⟩,⟨⟨Z590,Z3799,(R (R Z7273 u74 74) u118 118),Z590⟩,⟨(R u89 Z1398 89),Z4922,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2205,Z5746,Z2205,Z2205⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z6618 u37 37) u101 101),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z742,Z4019,(R (R Z7466 u37 37) u101 101),Z742⟩,⟨Z1572,Z5097,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z5994,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3226,(R (R Z6843 u98 98) u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3445,(R (R Z7009 u37 37) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1029,Z4503,(R (R Z7775 u37 37) u101 101),Z1029⟩,⟨Z1831,Z5267,Z1831,Z1831⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6224 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3642,Z7154,Z378⟩,⟨(R u32 Z1215 32),Z4774,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z5526,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2843,(R Z6429 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z628,Z3842,Z7318,Z628⟩,⟨(R u32 Z1431 32),Z4956,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,Z5792,Z2235,Z2235⟩,⟨Z3093,(R Z6673 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z775,Z4075,(R Z7534 u118 118),Z775⟩,⟨(R u96 Z1604 96),Z5139,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z6048,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3261,Z6863,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z284,Z3489,Z7026,Z284⟩,⟨(R u21 Z1057 21),Z4615,(R (R (R Z7803 u37 37) u101 101) u118 118),(R u21 Z1057 21)⟩,⟨(R Z1867 u98 98),Z5322,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2679 u115 115),Z6272,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z471,Z3686,(R Z7185 u74 74),Z471⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4839,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2110,Z5583,Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6557 u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z664,Z3863,(R (R Z7362 u37 37) u101 101),Z664⟩,⟨Z1482,Z5017,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z5849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3140,(R Z6731 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z921,Z4155,(R (R (R Z7589 u37 37) u98 98) u101 101),Z921⟩,⟨(R u32 Z1639 32),Z5178,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),Z6105,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3380,(R (R Z6938 u37 37) u101 101),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z984 u81 81) u115 115),Z4228,(R Z7737 u98 98),(R (R Z984 u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5215,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2474 112),Z6162,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z315,Z3524,Z7065,Z315⟩,⟨(R (R Z1145 u85 85) u118 118),Z4733,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1995,Z5424,Z1995,Z1995⟩,⟨(R Z2757 u50 50),Z6336,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z557,Z3762,(R (R Z7255 u74 74) u98 98),Z557⟩,⟨Z1360,Z4906,Z1360,Z1360⟩,⟨(R (R Z2184 u74 74) u98 98),Z5707,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3005,(R (R Z6604 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R Z719 u74 74),Z3975,(R (R (R Z7445 u37 37) u98 98) u101 101),(R Z719 u74 74)⟩,⟨(R u32 Z1534 32),Z5068,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z5930,Z2327,Z2327⟩,⟨Z3182,(R (R Z6785 u37 37) u101 101),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3422,(R Z6997 u98 98),(R Z191 u67 67)⟩,⟨Z1015,Z4399,(R (R Z7759 u98 98) u118 118),Z1015⟩,⟨Z1796,Z5247,Z1796,Z1796⟩,⟨(R u113 Z2509 113),(R Z6198 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z346,Z3615,Z7142,Z346⟩,⟨Z1193,Z4758,Z1193,Z1193⟩,⟨Z2028,Z5486,Z2028,Z2028⟩,⟨Z2822,(R Z6384 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z611,Z3816,(R Z7282 u74 74),Z611⟩,⟨(R u89 Z1402 89),Z4927,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨Z3052,(R (R Z6626 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z747,Z4047,(R Z7491 u98 98),Z747⟩,⟨(R u32 Z1576 32),Z5104,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R Z5999 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R Z6847 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z261,Z3452,(R (R Z7013 u37 37) u101 101),Z261⟩,⟨Z1035,Z4516,(R Z7787 u118 118),Z1035⟩,⟨Z1839,Z5284,Z1839,Z1839⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨Z383,Z3649,Z7159,Z383⟩,⟨(R u32 Z1221 32),Z4779,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z5540,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2866,Z6446,Z2866,Z2866⟩⟩,⟨⟨Z638,Z3850,(R (R Z7324 u37 37) u101 101),Z638⟩,⟨(R u96 Z1445 96),Z4978,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,⟨Z3103,Z6706,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4096,(R (R (R Z7541 u37 37) u101 101) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5143,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R (R Z6069 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6870,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3496,Z7035,Z289⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4632,(R (R Z7807 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1924,Z5363,Z1924,Z1924⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6282,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3703,(R (R Z7205 u74 74) u98 98),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4861,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5621,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2983,(R Z6566 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R Z669 u73 73),Z3869,(R (R Z7373 u37 37) u101 101),(R Z669 u73 73)⟩,⟨(R u89 Z1499 89),Z5030,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2279 112),Z5858,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R Z6740 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z925,Z4171,(R Z7594 u98 98),Z925⟩,⟨(R u96 Z1645 96),Z5186,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6116,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3327,(R (R (R Z6909 u37 37) u74 74) u101 101),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39845 ok39845)
