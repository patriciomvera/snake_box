import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14476 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 1107993268392067122) (lf 1335429) (lf 1335429)) (lf 178126521434181) (lf 3227941) (lf 107756703268872)) (node (lf 50031738724379) (lf 16443416787) (lf 3211639) (lf 76969169731596)) (node (lf 11812577420) (lf 15638241477) (lf 774711505823563816) (lf 137448886583316)) (node (lf 16711622825) (lf 1144050111280234678) (lf 1135026963804553306) (lf 1098989367538040868))) (node (node (node (lf 42333143965709) (lf 115461874925636) (lf 42333143965709) (lf 42333143965709)) (lf 13490503876) (lf 3350935) (lf 1107993268392067080)) (node (lf 10537361557) (lf 5973401673) (lf 3506557) (lf 9002677718788222386190)) (node (lf 7583703057) (lf 7449960491) (lf 1116987276527599660) (lf 10335109146)) (node (lf 137451705688218) (lf 13946306040904549089338) (lf 693631310173929480) (lf 134148203560998))) (node (node (node (lf 113261375783055) (lf 130855440597066) (lf 113261375783055) (lf 113261375783055)) (lf 13758980237) (lf 3391821) (lf 14093533192)) (node (lf 270353) (lf 16846119115) (lf 774708756306296856) (lf 9224281842053018107918)) (node (lf 29140480991253) (lf 1080995317913600174) (lf 1116991674574110772) (lf 111061009776666)) (node (lf 16980091061) (lf 140204511772862) (lf 81366679191560) (lf 945866977925742630))) (node (node (lf 810733705035423876) (lf 50033618231379) (lf 3539297) (lf 693631310845132812)) (node (lf 57727112224777) (lf 6376087639) (lf 918823944650850332) (lf 81366679339028)) (node (lf 1515577) (lf 1675405039931916340) (lf 981894680869027912) (lf 344100)) (node (lf 17114325151) (lf 3277077) (lf 111055640756232) (lf 409642)))) (node (node (node (node (lf 13221666949) (lf 13556596786) (lf 13221666949) (lf 13221666949)) (lf 8412670170696942895236) (lf 3211559) (lf 127550328487944)) (node (lf 120409073901723) (lf 16443416773) (lf 3449251) (lf 9395650572)) (node (lf 25841409253391) (lf 62129453998121) (lf 954855490918711336) (lf 882790193923653658)) (node (lf 67624193450035) (lf 113643749955257345633878072) (lf 1144052854756982908) (lf 1098993765584617508))) (node (node (node (lf 112711552868493) (lf 9224444001326417690692) (lf 112711552868493) (lf 112711552868493)) (lf 1486246156383649867) (lf 3473729) (lf 1044943972181000200)) (node (lf 12684861589) (lf 8120901705) (lf 734170311808974864) (lf 909805195020779534)) (node (lf 11879686313) (lf 16846282987) (lf 837765199141748782) (lf 945840589646479386)) (node (lf 4094124061) (lf 9372081034555501134010) (lf 882782497342062600) (lf 111055640870950))) (node (node (node (lf 97316511015053) (lf 9076897073632771997770) (lf 97316511015053) (lf 97316511015053)) (lf 131405532717255) (lf 3227987) (lf 1071984262045827080)) (node (lf 160532187676709) (lf 138003407790235) (lf 918823944382414872) (lf 137448483930126)) (node (lf 134702591025301) (lf 111225898279995991730552880) (lf 918834390481076278) (lf 9224317877447106904090)) (node (lf 4228341807) (lf 1056889) (lf 909808493555515400) (lf 1126010965704917030))) (node (node (lf 14429708441) (lf 981902380739748034) (lf 3260771) (lf 84671790792716)) (node (lf 32438747504683) (lf 8523604055) (lf 981874339434151964) (lf 1125981278890672148)) (node (lf 3825639465) (lf 9298276040563618513108) (lf 1080976071694614604) (lf 409636)) (node (lf 1564849) (lf 3277083) (lf 137447141048328) (lf 13288128554)))) (node (node (node (node (lf 319503) (lf 16375513138) (lf 319503) (lf 319503)) (lf 117661167575234) (lf 3326251) (lf 108856349179912)) (node (lf 119859250970779) (lf 12617996333166656897094) (lf 3277179) (lf 108861046964236)) (node (lf 104465417232526) (lf 136904835670185) (lf 810742501865848876) (lf 1098962979258662938)) (node (lf 67623924949035) (lf 136905574121656) (lf 84671052791834) (lf 1126030756914511908))) (node (node (node (lf 1171471) (lf 9224281872839343685702) (lf 1171471) (lf 1171471)) (lf 1053962173263995074) (lf 3178821) (lf 945866977925742600)) (node (lf 86441664369572614550798350) (lf 67626341195859) (lf 810737552788455440) (lf 9529802766)) (node (lf 16174686377) (lf 69826572574767) (lf 819754099167117364) (lf 7453367395972985421850)) (node (lf 4094009373) (lf 1711438235534524476) (lf 1044912086343319560) (lf 1044942872669356070))) (node (node (node (lf 1220629) (lf 137454926381166) (lf 1220629) (lf 1220629)) (lf 130855776895174) (lf 3391829) (lf 1126035154961088520)) (node (lf 3691372583) (lf 1794205) (lf 734173611149213724) (lf 84672327663636)) (node (lf 134153036538004) (lf 16846332147) (lf 927843788759089210) (lf 2818883620)) (node (lf 12819325111) (lf 3318163) (lf 1098959680723648520) (lf 1071984262045827110))) (node (node (lf 14362787998) (lf 1744981) (lf 3285391) (lf 9395535884)) (node (lf 1417261) (lf 2900074) (lf 1144003926019784732) (lf 1125981278890704916)) (node (lf 8120639513) (lf 66528440148023) (lf 981897979403911246) (lf 945863679390810148)) (node (lf 104466222612656) (lf 3391773) (lf 111055640772616) (lf 1126010965704917034)))) (node (node (node (node (lf 22541666230281) (lf 7748542345840383574084) (lf 22541666230281) (lf 22541666230281)) (lf 48933166948361) (lf 3277107) (lf 137447141163016)) (node (lf 10478020867438799962132) (lf 16577650899) (lf 3391869) (lf 134149814779916)) (node (lf 7583703087) (lf 1117020815994978472) (lf 954857689941966892) (lf 10335076378)) (node (lf 138001394393243) (lf 68727732002875) (lf 1056806) (lf 115454224187430))) (node (node (node (lf 113810124972175) (lf 115462277578826) (lf 113810124972175) (lf 113810124972175)) (lf 42336231399437) (lf 3162443) (lf 1098989367538040840)) (node (lf 104464276209806) (lf 67626072629275) (lf 981874338628845584) (lf 107761669537806)) (node (lf 168229171789875) (lf 132507191861423) (lf 954862087988478004) (lf 7453376403172240179226)) (node (lf 12685107373) (lf 2089087) (lf 9529573384) (lf 1126007667169984550))) (node (node (lf 1243039680132481045) (lf 5436465225) (lf 3318163) (lf 666609713080860684)) (node (lf 31338833174565) (lf 2072781) (lf 810737553593761820) (lf 945837291111481364)) (node (lf 65425170161715) (lf 2007157) (lf 1080966176089964602) (lf 130849265991716)) (node (lf 12819292335) (lf 3514795) (lf 2550431752) (lf 16509747238))) (node (node (lf 12349284500) (lf 64327135158293) (lf 3506545) (lf 891789696731234316)) (node (lf 26941055082509) (lf 1925283) (lf 878304192522305566) (lf 8560199058696801173524)) (node (lf 12416622761) (lf 140204444672183) (lf 981902377450422358) (lf 13288128548)) (node (lf 1728707) (lf 3522845) (lf 130849265991688) (lf 16375513130))))) (node (node (node (node (node (lf 13020446852) (lf 1126007667169984562) (lf 13020446852) (lf 13020446852)) (lf 178126521466949) (lf 3260709) (lf 108856349114376)) (node (lf 50031738740763) (lf 14295916693) (lf 3252619) (lf 9395585036)) (node (lf 12617883788) (lf 16443547845) (lf 810740302842593320) (lf 9224443974938138624020)) (node (lf 16711622809) (lf 66528440393833) (lf 1144034163059310682) (lf 1107996566926999588))) (node (node (node (lf 42334217707533) (lf 9224317900536851087428) (lf 42334217707533) (lf 42334217707533)) (lf 15570903236) (lf 3375425) (lf 1126007667169984520)) (node (lf 10537361549) (lf 5973401625) (lf 3539325) (lf 909805195020763150)) (node (lf 11879702701) (lf 8255266891) (lf 1135001675037114412) (lf 1098962979258712090)) (node (lf 1548349) (lf 140204713140411) (lf 76968364179464) (lf 135247849406502))) (node (node (node (lf 113261375897743) (lf 134153975529546) (lf 113261375897743) (lf 113261375897743)) (lf 13758931085) (lf 3359055) (lf 1108000964973576200)) (node (lf 29140078370853) (lf 14698504347) (lf 810737553325326360) (lf 130851414065166)) (node (lf 64324987412517) (lf 1974385) (lf 1135006073083625524) (lf 9002920919765170602010)) (node (lf 16980091053) (lf 140204511707326) (lf 81367216062472) (lf 13556596774))) (node (node (lf 954848893111279748) (lf 185823237144659) (lf 3162467) (lf 693631311784656908)) (node (lf 12349472937) (lf 6376087631) (lf 927831143905607708) (lf 882786895388786708)) (node (lf 3825655861) (lf 1675407238955171892) (lf 1135017068199903304) (lf 137447141097508)) (node (lf 96718788214909369626001440) (lf 3293461) (lf 294920) (lf 13153894442)))) (node (node (node (node (lf 122889) (lf 1126010965704917042) (lf 122889) (lf 122889)) (lf 8412670172895966150788) (lf 3326247) (lf 344072)) (node (lf 102265185861787) (lf 14295802005) (lf 3187075) (lf 1098955282677383180)) (node (lf 61026049810471) (lf 1621361844068098120) (lf 981877088682983464) (lf 909811792090529818)) (node (lf 34638576050203) (lf 136905775554793) (lf 8657387528) (lf 1126015363751493668))) (node (node (node (lf 774704907479523460) (lf 7748542346939895201862) (lf 774704907479523460) (lf 774704907479523460)) (lf 1486246157188956235) (lf 3506497) (lf 13288128520)) (node (lf 12684861581) (lf 8120901657) (lf 734172510832263184) (lf 1044913185855160334)) (node (lf 11879686289) (lf 16040943819) (lf 918829992434565166) (lf 10335174682)) (node (lf 8389107771) (lf 9298289549712696230074) (lf 891789696731021320) (lf 115454224252966))) (node (node (node (lf 96766755192972) (lf 9224480033421971603530) (lf 96766755192972) (lf 96766755192972)) (lf 113813078204559) (lf 3277139) (lf 1126027458379579400)) (node (lf 30239724216359) (lf 1794261) (lf 954852741401444376) (lf 693635708891643924)) (node (lf 103366442524820) (lf 13577380161131920359472) (lf 981884785264377910) (lf 134150754304026)) (node (lf 8523341883) (lf 1056881) (lf 945837291111350280) (lf 14093533222))) (node (node (lf 14429905049) (lf 1089988771796639938) (lf 3309923) (lf 9224065668171392303116)) (node (lf 1342130966160048171) (lf 6376054815) (lf 1080953531236483100) (lf 81367216242708)) (node (lf 8120639541) (lf 9298276040563618513076) (lf 1117004868713644108) (lf 134148203626532)) (node (lf 1548473) (lf 3293467) (lf 2818883592) (lf 1126008766681628714)))) (node (node (node (node (lf 581671) (lf 16778215474) (lf 581671) (lf 581671)) (lf 117661570228418) (lf 3457325) (lf 111055640870920)) (node (lf 1286173) (lf 12618104422856315822150) (lf 3309947) (lf 8560199054298754662412)) (node (lf 130854635831471) (lf 1117024664621449416) (lf 837764099630121004) (lf 1125984577425539098)) (node (lf 67623924949019) (lf 2056315) (lf 1125984577425514522) (lf 1126034055449444388))) (node (node (node (lf 25840603766799) (lf 9224317901636362715206) (lf 25840603766799) (lf 25840603766799)) (lf 1053962173398212802) (lf 3260741) (lf 1044946171204288520)) (node (lf 10551960982613844549646) (lf 67626072694859) (lf 837759150552727568) (lf 9529868302)) (node (lf 16174686353) (lf 62129856700463) (lf 837768497676632116) (lf 7748515301152875118618)) (node (lf 8389107757) (lf 16980599029) (lf 9395339272) (lf 13153894438))) (node (node (node (lf 29139004497941) (lf 137455329034356) (lf 29139004497941) (lf 29139004497941)) (lf 113813011087502) (lf 3424597) (lf 639588115450806284)) (node (lf 1324087980348211239) (lf 1745101) (lf 756694358065217564) (lf 9224065672569438814228)) (node (lf 1499191) (lf 16443662547) (lf 954865386523361338) (lf 107756703236132)) (node (lf 12819325103) (lf 3350935) (lf 1107966880112607240) (lf 1126027458379579430))) (node (node (lf 10330573028833030774804) (lf 48933972369477) (lf 3408241) (lf 1098955282677268492)) (node (lf 26941055131685) (lf 1990885) (lf 774708756708950046) (lf 9932521492)) (node (lf 12416639157) (lf 69826975031351) (lf 1135020366734786638) (lf 1044942872669356068)) (node (lf 1614019) (lf 3440925) (lf 115454224154632) (lf 14093533226)))) (node (node (node (node (lf 40134926016521) (lf 8560199085085080240196) (lf 40134926016521) (lf 40134926016521)) (lf 57729259970569) (lf 3309875) (lf 891820483057057800)) (node (lf 10478020867438799962124) (lf 16577650887) (lf 3416479) (lf 137448349712396)) (node (lf 3288703017) (lf 1925227) (lf 963864889196724268) (lf 1125984577425555482)) (node (lf 104466222637210) (lf 68727731871803) (lf 344097) (lf 127550328487974))) (node (node (node (lf 113811198713999) (lf 8781596046065551425610) (lf 113811198713999) (lf 113811198713999)) (lf 44535388872717) (lf 3244363) (lf 1107996566926999560)) (node (lf 270367) (lf 14698569931) (lf 1134996725959720976) (lf 111060204470286)) (node (lf 168229171806259) (lf 140203773255855) (lf 963869287243235380) (lf 7748524308352129875994)) (node (lf 16980091067) (lf 69827243729007) (lf 1125977980355592200) (lf 909835981346619430))) (node (node (lf 1243039680132513813) (lf 7583965261) (lf 3408225) (lf 7453151215494289850380)) (node (lf 22542605918217) (lf 1679517) (lf 819744752848519196) (lf 9932406804)) (node (lf 65424633258023) (lf 68727597867093) (lf 1116994973108994106) (lf 134148203528228)) (node (lf 12819292319) (lf 3547567) (lf 2818867208) (lf 16778215462))) (node (node (lf 1269787) (lf 64327135043605) (lf 3178869) (lf 1044912086343532556)) (node (lf 11068316686594672508940) (lf 1990819) (lf 918823944785068062) (lf 111060607123476)) (node (lf 12416622745) (lf 136905775308983) (lf 1135024764781297750) (lf 945866977925742628)) (node (lf 46734412161093) (lf 3359007) (lf 134148203528200) (lf 16778215466))))) (node (node (node (node (node (lf 10000375941) (lf 909835981346619442) (lf 10000375941) (lf 10000375941)) (lf 117111747289221) (lf 3309861) (lf 111055640805384)) (node (lf 1270064576834273307) (lf 134704470319301) (lf 3408249) (lf 1098955282677317644)) (node (lf 1433647) (lf 1908841) (lf 837761900606865448) (lf 84665214205978)) (node (lf 1531963) (lf 113643749955258445950812216) (lf 1135039058432458864) (lf 1126010965704917028))) (node (node (node (lf 42334217805837) (lf 134153572876356) (lf 42334217805837) (lf 42334217805837)) (lf 1663051) (lf 3408193) (lf 909835981346619400)) (node (lf 12684861595) (lf 8120901717) (lf 3359103) (lf 9529753614)) (node (lf 11879702697) (lf 8255266859) (lf 1144008874291871788) (lf 1125984577425588250)) (node (lf 4094124085) (lf 140204578660539) (lf 76968632614920) (lf 137447141097510))) (node (node (node (lf 82208726765350394861289480) (lf 137452510462026) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1695823) (lf 3539279) (lf 1126015363751493640)) (node (lf 160531650773029) (lf 16846119067) (lf 837759151089598488) (lf 134149948997646)) (node (lf 64324987412501) (lf 13577380161132323209264) (lf 1144013272338382900) (lf 115459056353306)) (node (lf 1564735) (lf 1056895) (lf 882786895388639240) (lf 1071967769371164710))) (node (node (lf 954862087519248516) (lf 185823505580115) (lf 3195235) (lf 7231817308207136849932)) (node (lf 15570698409) (lf 6376087583) (lf 954852741669879836) (lf 891794094777745428)) (node (lf 3825655849) (lf 139104933028021) (lf 954875282128011340) (lf 107756703334436)) (node (lf 1564861) (lf 3408153) (lf 134148203511816) (lf 1126007667169984554)))) (node (node (node (node (lf 319497) (lf 14093533234) (lf 319497) (lf 319497)) (lf 118211393167559) (lf 3244331) (lf 130849266024456)) (node (lf 119857371906203) (lf 16443416725) (lf 3219847) (lf 1125976880844259340)) (node (lf 91277957943850287122169870) (lf 136905372803241) (lf 1134999476013858856) (lf 945840589646364698)) (node (lf 67624193450027) (lf 136905708437688) (lf 9396297740) (lf 16375513124))) (node (node (node (lf 918820095555379332) (lf 8560199086184591867974) (lf 918820095555379332) (lf 918820095555379332)) (lf 1486246157188972619) (lf 3522881) (lf 1107994367903711240)) (node (lf 1302559) (lf 1794139) (lf 756694357259911184) (lf 9529769998)) (node (lf 16174686381) (lf 16846250187) (lf 981880387217866798) (lf 1098962979258777626)) (node (lf 4094074909) (lf 14020102025499227619388) (lf 909804095508938760) (lf 409638))) (node (node (node (lf 11812348046) (lf 134154512400466) (lf 11812348046) (lf 11812348046)) (lf 131405532717199) (lf 3293523) (lf 16778215432)) (node (lf 3154452519) (lf 1794253) (lf 981874339165716504) (lf 693635709294297108)) (node (lf 134153036562613) (lf 16175186096) (lf 1135007172595253302) (lf 137449289236506)) (node (lf 4228309039) (lf 3187075) (lf 1044916484389896200) (lf 1126015363751493670))) (node (node (lf 14362591384) (lf 1089990970819895490) (lf 3342691) (lf 76969169682444)) (node (lf 1342130966965354539) (lf 8523603999) (lf 1116982328255512604) (lf 909808493555695636)) (node (lf 3825541145) (lf 9298262528114529304756) (lf 1135019267223158860) (lf 137447141163044)) (node (lf 1548465) (lf 3326235) (lf 3355754504) (lf 13556596778)))) (node (node (node (node (lf 4899151881) (lf 1126030756914511922) (lf 4899151881) (lf 4899151881)) (lf 1646665) (lf 3359023) (lf 409608)) (node (lf 15944730714125) (lf 135804116164807) (lf 3342715) (lf 111060070252556)) (node (lf 1450033) (lf 1117024664621449384) (lf 918828892922937388) (lf 909811792090546202)) (node (lf 67623924883483) (lf 69827377979483) (lf 1125984577896005658) (lf 107756703268902))) (node (node (node (lf 43433863553039) (lf 130855172161606) (lf 43433863553039) (lf 43433863553039)) (lf 1679437) (lf 3293509) (lf 13556596744)) (node (lf 10671579279) (lf 50033349713947) (lf 918823943845543952) (lf 1098956382189010958)) (node (lf 32439284441139) (lf 140203907735759) (lf 918833290969448500) (lf 107762474844186)) (node (lf 8389107741) (lf 16980549821) (lf 1107962482066030600) (lf 1071964470836232230))) (node (node (node (lf 46731190542357) (lf 9224480053213180903534) (lf 46731190542357) (lf 46731190542357)) (lf 130855776895118) (lf 3359063) (lf 78074720927756)) (node (lf 1384489) (lf 2072789) (lf 774708756574732316) (lf 882786895388770324)) (node (lf 31339772796967) (lf 16577880275) (lf 963872585778118714) (lf 111055640772644)) (node (lf 12819325087) (lf 3449251) (lf 1125981278890524680) (lf 15972810790))) (node (node (lf 10330573028833030774792) (lf 64327135158341) (lf 3457393) (lf 76968632827916)) (node (lf 26941055131661) (lf 1876131) (lf 810737553727979550) (lf 1098959680723894292)) (node (lf 12416639129) (lf 1684415537923154006) (lf 981901277938794580) (lf 13153894436)) (node (lf 1630403) (lf 3473693) (lf 127550328455176) (lf 1126015363751493674)))) (node (node (node (node (lf 1155085) (lf 111063828348996) (lf 1155085) (lf 1155085)) (lf 128106595147973) (lf 3326259) (lf 909834881834975240)) (node (lf 10478020867438799912972) (lf 135254360342726) (lf 3441021) (lf 666610813532012558)) (node (lf 3288702993) (lf 8255299691) (lf 981879287706239020) (lf 882790193923702810)) (node (lf 137451705696443) (lf 69827243499579) (lf 137447141163041) (lf 344102))) (node (node (node (lf 95668115996815) (lf 9076743951245441122378) (lf 95668115996815) (lf 95668115996815)) (lf 1495239061920104460) (lf 3293515) (lf 1126010965704917000)) (node (lf 270365) (lf 16846119123) (lf 734172511369134104) (lf 9002920913168100835342)) (node (lf 1482805) (lf 1144046262788374734) (lf 981883685752750132) (lf 108861986488346)) (node (lf 12685058221) (lf 115457138711704186634616894) (lf 81366276538376) (lf 13288128550))) (node (node (lf 99516339658901) (lf 5436448785) (lf 3440993) (lf 81373255860236)) (node (lf 57727112241189) (lf 2072733) (lf 837759151358033948) (lf 1098959680723779604)) (node (lf 65425170161703) (lf 68727597867061) (lf 1135009371618508858) (lf 137447141064740)) (node (lf 17114325175) (lf 3457297) (lf 3355738120) (lf 1126030756914511910))) (node (node (lf 32437673631771) (lf 12544308436063486623764) (lf 3277173) (lf 9395552268)) (node (lf 103365905588364) (lf 1089999767986520226) (lf 981874339568369694) (lf 115458653700116)) (node (lf 16711622837) (lf 140204310192311) (lf 1080983768276009050) (lf 13556596772)) (node (lf 1459212463857270853) (lf 3178789) (lf 137447141064712) (lf 13153894450))))) (node (node (node (node (node (lf 13221601413) (lf 1126008766681628722) (lf 13221601413) (lf 13221601413)) (lf 8412670172896167502018) (lf 3326245) (lf 115454224187400)) (node (lf 1270064576834289691) (lf 117112149942421) (lf 3424633) (lf 1125976880844193804)) (node (lf 34637770743847) (lf 66528037642281) (lf 918826693899681832) (lf 84665751076890)) (node (lf 34638576115755) (lf 113643749955258445145505848) (lf 1135043456478969976) (lf 14093533220))) (node (node (node (lf 86321394720901) (lf 137452107808836) (lf 86321394720901) (lf 86321394720901)) (lf 50033081294923) (lf 3440961) (lf 945864778902454280)) (node (lf 10537312397) (lf 5973385241) (lf 3383707) (lf 78068144455694)) (node (lf 11879702673) (lf 7181262891) (lf 810743601377476654) (lf 909811792090644506)) (node (lf 4094124077) (lf 9372081034555501134042) (lf 76969169485832) (lf 108856349179942))) (node (node (node (lf 82209907429036952849072140) (lf 9076870052035007725642) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100949364644900102929465358) (lf 3162451) (lf 15570108424)) (node (lf 160532187643941) (lf 138003407855771) (lf 878304192119652376) (lf 135249460641806)) (node (lf 64324987297813) (lf 13577380161132323012656) (lf 837769597188259894) (lf 9002956948562189631514)) (node (lf 4228341815) (lf 1056893) (lf 891794094777597960) (lf 1098989367538040870))) (node (node (lf 12282224793) (lf 185823505596499) (lf 3228003) (lf 7748326142271943819276)) (node (lf 15570763945) (lf 6376054863) (lf 963859940924637212) (lf 9932423188)) (node (lf 8120639543) (lf 136905641074869) (lf 981896879892283468) (lf 111055640870948)) (node (lf 1564857) (lf 3424537) (lf 135247849357320) (lf 909835981346619434)))) (node (node (node (node (lf 581641) (lf 1126015363751493682) (lf 581641) (lf 581641)) (lf 113263121064130) (lf 3260715) (lf 137447141097480)) (node (lf 119859250954395) (lf 1761367) (lf 3244411) (lf 107761535320076)) (node (lf 131404458745999) (lf 132506789159081) (lf 783720904101576748) (lf 10335059994)) (node (lf 32439015923739) (lf 136905708339384) (lf 81366410862612) (lf 16778215460))) (node (node (node (lf 918828892453707908) (lf 9076707920249398837318) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053955576194228418) (lf 3547567) (lf 1126008766681628680)) (node (lf 10551960982613844549658) (lf 52232909905995) (lf 774708755769425936) (lf 1125977980355788814)) (node (lf 11879653521) (lf 1957999) (lf 1135002774548742190) (lf 1125984577425653786)) (node (lf 8389107765) (lf 1711438235534573628) (lf 945832893064773640) (lf 134148203626534))) (node (node (node (lf 11812348044) (lf 135254024044626) (lf 11812348044) (lf 11812348044)) (lf 131405532684431) (lf 3342675) (lf 1126030756914511880)) (node (lf 3691323431) (lf 2072795) (lf 1134996726496591896) (lf 693635709831168020)) (node (lf 134152768102548) (lf 16175136944) (lf 918836589504331834) (lf 9224470999834437779482)) (node (lf 8523341855) (lf 3252619) (lf 9932275720) (lf 15570108454))) (node (node (lf 14362787992) (lf 1089990970954113218) (lf 3211625) (lf 882782497342259212)) (node (lf 1342130966965370923) (lf 12987084340326780502048) (lf 1134996726765027356) (lf 9932455956)) (node (lf 8120639529) (lf 2023543) (lf 1144026466477916236) (lf 909834881834975268)) (node (lf 1515697) (lf 3375389) (lf 107756703236104) (lf 1098989367538040874)))) (node (node (node (node (lf 4899282953) (lf 1126034055449444402) (lf 4899282953) (lf 4899282953)) (lf 44535120437257) (lf 3162419) (lf 134148203626504)) (node (lf 85835946946058649289785356) (lf 14430134471) (lf 3375485) (lf 115458116829196)) (node (lf 3288719405) (lf 1080992018976014504) (lf 927836092177694764) (lf 945840589646381082)) (node (lf 94905178124558541550600218) (lf 69827377979451) (lf 311329) (lf 108856349114406))) (node (node (node (lf 96217938927759) (lf 137452242026566) (lf 96217938927759) (lf 96217938927759)) (lf 44535388921925) (lf 3342661) (lf 1071967769371164680)) (node (lf 12819095707) (lf 67626072694811) (lf 954852740864573456) (lf 7453367389375915655182)) (node (lf 168228903354419) (lf 140203907735727) (lf 927840490224205876) (lf 9224254827052323602458)) (node (lf 12685107381) (lf 139105000128700) (lf 1125976880843948040) (lf 1107993268392067110))) (node (node (lf 46732801187861) (lf 5436465229) (lf 3539287) (lf 5682263784414951669772)) (node (lf 26940786663461) (lf 1745053) (lf 783715955829489692) (lf 909808493555646484)) (node (lf 34638307680295) (lf 16846315731) (lf 981886984287633466) (lf 311332)) (node (lf 17114325179) (lf 3482023) (lf 10334978056) (lf 16375513126))) (node (node (lf 84628054252200188107194376) (lf 46734814781461) (lf 3482023) (lf 882782497342275596)) (node (lf 24741897609229) (lf 1990891) (lf 837759151492251678) (lf 107762072190996)) (node (lf 16711622839) (lf 140204444672215) (lf 1135023665269669972) (lf 1098986069003108388)) (node (lf 1663171) (lf 3490077) (lf 311304) (lf 15972810794)))) (node (node (node (node (lf 24740957921293) (lf 9224281871739832057924) (lf 24740957921293) (lf 24740957921293)) (lf 127556839325892) (lf 3359035) (lf 1044942872669356040)) (node (lf 86322065875085) (lf 5973401685) (lf 3473789) (lf 7453151216593801478158)) (node (lf 7583703085) (lf 7449960523) (lf 1080958479508570156) (lf 945840589646413850)) (node (lf 137451571470490) (lf 13946297033705294348346) (lf 1108000964973576225) (lf 130849266024486))) (node (node (node (lf 113260302041231) (lf 9076843030437243453514) (lf 113260302041231) (lf 113260302041231)) (lf 13758980293) (lf 3342667) (lf 1044950569250865160)) (node (lf 270361) (lf 14698569883) (lf 756694357796782104) (lf 9076707889463073259534)) (node (lf 31339638579221) (lf 1144046262788374702) (lf 1080962877555081268) (lf 9224263834251578359834)) (node (lf 12685058205) (lf 115457138711704186097745982) (lf 81366410756104) (lf 1126008766681628710))) (node (node (lf 117110136316053) (lf 7583965201) (lf 3514795) (lf 9224038646573628030988)) (node (lf 57727112241161) (lf 1135026967093543068) (lf 900809546141335580) (lf 1125981278890655764)) (node (lf 135252682408119) (lf 68727329169461) (lf 1144016570873266234) (lf 3355787300)) (node (lf 12819226783) (lf 3490065) (lf 107756703219720) (lf 107756703334442))) (node (node (lf 50029859676187) (lf 14295916741) (lf 3309941) (lf 1125976880844161036)) (node (lf 12617908397) (lf 16443580645) (lf 1134996726899245086) (lf 134150351650836)) (node (lf 12416524441) (lf 1117028513516011702) (lf 1117012565295038554) (lf 1071967769371164708)) (node (lf 178125984563269) (lf 3195173) (lf 3355787272) (lf 1071964470836232242))))))
set_option maxRecDepth 524288 in
private def p14476 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x118a46ec147018d225e10a88d4879f0f3c07643df912e0f7c02340278116009c01e44318862080246dc19110dd2366159826688d30acc234487390e604da46bc29b1131235614d821090b3042c42c48c781ee231a45bc18f116d0ca624c8894858f0b1c19448d3836e066a2d8c00d0b611846006861091a3056c06948b182b604da431c2b508ce0bc4200888508e1215e1318215051e084224dc297057a0ca20bbc1770719122612281cc87070a0c136430b87060c2a224c2150911111e14281f886530d5c13741fd84c61124223840110c608a424d81fc846b0ca417e420f843a22cc107824510ae0c0414782351162081a465c27904c50bf61a882fc9177087410748b782b603ba459c21d042122c6138847c915b0c04178886b110a08a411a88ad040d22be0a1813688fb11f417848ad84e2098a434c2b510d1121624284990759122e121820a89131224107447188e208b4147848a914b0ad41078211048a0a3c116848308e1222e442840490f3093c107449b842a0914107448d86a20ecc1d5437590f204da1a1c1f306a222da19ec215041d0c2e1ba830b07720d0c19e448b848a2262244c245045111f6442826288f7120c11544779116098a21cc229087207f2238c2b504cd025e05e809688df0f1c45643dd817e0f72213c2a7084d11461e3845088cb02f42324459854e22ea08cc3cb02310d7e1e3835e885f0f244524421879622ca1e2c0bd11610e261e48388870f0f241c3409b817a026a04cc0bd0131027605e809c877b0f141de43bf878a0efa022c0c100890e161e48384868b0f2c1a24077817e01da039c0bf00e50eb61e383ac87630f1c1d843af878e0eba1a3c3cb068d0fe621783f8883b108420e43ed88420fb21f5c45907d50f8e22c83e2882711dc20944538912114a220c49b088111ae238847c87d311c41f443e188e20f82230c48d08dd1176245847a85e311ac17842ef88c20bba22dc45d05dd10ae22d82ee83c710ac0f1486783e6219a057c0bb015d02c605d80b0816702ec05948a7863a232a023c0c1008d225e1e588a6911f07cc457442d83e6225a135c1f3111d08be0fb822e841707cc10541f983f209aa134c1f904d1081e0f98206842307d4108420f83ea083a136c1f904d909be0fc826e846707dc119423183ee08c21edc1e305de0f6c2164615801a1852211c42303c5233e0f1842f0859106600886a481df04ec077840f881e1062109c1f5049e084a062c0eb019a0312466c323064a1fb2465c3210ff5232615984a7845a120c1334415894e1052463c3fd0189227e18f886488ff0ab4432443d874211fc21e4091816a0242248c47109210ff6178889f07f9123e18e83bb091d231619182b910c9217e19182b90459123e1d0885f091d230e07b80ec918302d4038446988d2099a45fc32510c111b623682f0917b0c9c42b48bb817a01540b68076884b04ac025411982320d1a1afc1b5075d058e0d783c7022e058c212835e835302f40d48081013111e605e81b1003e02721afc3c706be0ec21eec17105560bbc1ee807288bf041c1a4442780aa109a1efc47908be0f7a023c12104be011a17ec2ff05f90f6605e81b507b222c244ec0bd113922e625083f788be0fda212c499084922de18182fc90bb07d417e442983ea0d4c42e434b88520d2a1f8c0bd00ee0fc404c48ad836a0eb44518384884f02fc456407583c601d421383e789120f9a45ac42703c5224e05e807f05ca224c04d48b382320d2a458c1b5013922961ae88a487bb0f9c244845c87af0f5c1ee43fb894e0fea457c009041522b603b83f101391206246848091030acc44042038406228645080c6915710c4101446388c60bc242bc2f110ae08a21f8c3f109360f9223ac3d708e922a60028002914f048412f834a914b06bc1d848a3890a126624d849888a30d6c152838904fa114424243cd85e20f3423148a1880a10d622c843488630bc4218889f8916118a44ec1b501320f661fb83d909420ec2440c1911101226e05a808c839b0a5c44c4163839a058c0f1489983ea084a44bc2cb059a082a44ac42503c52166178885901d508260f98208890f07d400143db87b611821eac3d5090d224e17783f10936116a04bc493012d114624d8450894b129c25248918f160ad43c2468183261a02447c30104110c461888390911b06f40a6449387ee078c1ec842a881f11c420744838802112223fc459092511960da8464883f129c20f4465878e078c04e842508ab126c1f8434987960d24214c1e308ea11dc214444d894e1152221c4a708850f46226836307a211fa21dc46505e11046122886487a70f4c208440b87a6102a206c29700e11006241843a879f103406283cf0801101e1e98406879b0f341fe80c89117080c444c863088d221e004800290ff04e443f8264910b1164226446985e211a4225c4710895220e10e83129103099c09d887f889a116420d487d82b621be178886f0275016e04a805a90f711a417848798192105c43bc48b07f921d6438887390de0bc2438c1430271215e42b843a90df11a4436c4710831216e42d80ec90cb2194116486b88b210f2434c8650455219e003800290cb217c21d44398872218e245843090c30bc442c80ee90bf0f3c233c46705e1217614b826e90b70bc442cc40d10af120c2334409891a102210fc20d043d) (q (ReplayFast.packedGroup 6 0x23c1af81b7072606720acc1b1017a15b42c084cf004a1a542c6868f0d2e19c434c86890ef608dc15783d108aa0a8c21540bf85f20b54169800105ae00bc165890704e204f41ac828d050202fc0d181b7091a023c0ac83070ada16042ae8025010219a2183c3b109420fdc3bd80250ace153c155c70b0736057607b87fa82b3023c27484ef09ba1c2c1cd87010ff61a6c02d874c817f0d9c146835905aa0b5c0a5816102f205ec0b982ab09de13b426984bd09b60f1c0d983b1023602fc24e84a3119e0f5442c815d02b21eb2155c28d029605cc0bc817105020d9c1ac82f905aa0b4c00082d7005e0b2c4838271027a06c43bf83b109420fdc3bd80250ace15ac1558507060a0c1c1a785688eff15b4286854d004a033c33e42ab8296079c0b0817b09920aac2428393073606742a7477b8d2a1a5c344868310fe026a39fc1a90132144c03d81d511a5185e05a806c8bcb0a5c13745dd9086050c3be45bd8b8617742f281450b79170e39f8617028e170a39fc14302821742137c1f9059609ba026c039017207a4026473b8e9206443944739863e21a2399c0b5118201b40ba80788e6317f4007800b0f7e1abc14b82130fba09fc0fc826905ee0ab40e6889d048a227c3e446bf8646232221bc1410d7d0816102826c87330c8c43a426b843a09aa075c32701d50d8e21b8433086a107423582f102720e641b143b7876e0b3c08c4717832a0644383406f83b601ba263c4c70e721dfc41544c7898e20cc15c873a898f0ad4159873e898b1314263800289f313dc27c80028827228c1c441198502250a07dc11f082611d407d810b02311c363868717056a0adc40f471790460ae440c470d8e6e1ccc15987308e171c5c389870d05661c2a38bc89105720adc3bd47158e2a1f3438b82b90f811c5649582b705661c52495c92b0e35250e1a9826c845708e4115494183aa067249fc0a705bd24f60a8819d03aa023249dc20b059a09b2164c24b059104861e5812087b30f1c1ec4939801a1892139c23704e524de0fb8002906b003c2fb4831801a18aa164c32d0591107e1908834832f107c0cb4319863204c41a647e9864a1fa240ac2b50fe11e163c28831064e1faa3c2c32506461f9a3bfc2b7106112563c2831d0efd11c618f83231029113e15a844f087e11c21d0c495074110461918410926b0e9c1d581d7033510f6190843c926708e433e4931863a183a482c141026e10744824851864a0c8442848cd8c8a23343fd4841908224be191831f10a12106422831d108119161928327108911a606d864488230acc20884688907120c3e14641801a1902364c0110d9124b6006863492570ad43e448e18256244a35fc8e11239123e0ca848e87b7092c44c427384e60f6a127c847049e1afa494c00d0c0d249e147821286570db41b4817d071d08be195822e8ec7063c0c98762924b0a6c109491f880e2412471c32711c5241613b885691731a9c127879e89070ad4116848304c910e645c835e83fb07f4147821111320854122843890af113c21b885691c709dc21882151209227647d824b113921c6009871888a7247c2364043848a010a207c40f10e110c613b843084fb114c13e447b856a11ec13a88e29247051c408492184ee09d437f441b84ee1f8a1f5c08707d6106a48fc40712390b261648232923b050406348a782821bba3fbc8a710a20c943fb491b863a24621fec32107f924660c98874892b107424a491784f62132224c83506421fa20ffc43510d611240ff4915886a221442bc8570401244e0de80fe872305f41c8491182f6018a487c0a700c524360c788748d6b063c09c46a1814e019234ec69d0d42050435a490b818e238647084028d3b050c0a3869c90ff0ad40c7887e8913122442f4905920a0842484c405018d241e16582d304612416147847c916f21dc20b88708d77091446b42498d920c8c35d422f849208bc44ec2cd04650a86078802e80eb02fc03a41218182048212cc25905410f761e483dc888f0d4c223437d83660df2073c3c71139039607381ef01c9216615588fc888307841e0434b824604420b8c1ef03da052a03ac2ab02e201d2090c12104be0d2a11ec42b088208f21e8c14307a2098a1f0c32110b10e2e12683e0862b0bfc1c58314877f0bb41df4485890a0e2236ec8cf09460ec221ec10b116d0eee18f81930572217c1dd843c85df0b3424642e785ce1b7413b877685cf09d413c86d485430a8417382ee9207040428a448b800e122a132c27704c90f86195823280b703dc02d80c907c2100a480c21d06020c5a01fc24b007d23fe04c80af07f60fba058c2ed039e02c2133c1b5075900561f1843500b200541004103856e099a080c10103da040a47ec1710709222613a82631112080247dc24b045d23e60f080b88077049c01d804a91ef08e40ff48f5843607fa1f6c3ed087d23ce09481b903e123c613d820091df003c00985f091b70c9446d48ed86f605da475c29906aa07e2188c18106210df6012809b11720eba0eec1dd06fa0f02474c18300f104ce099804e83430b34169826c833f06440ca86ce82a3067c0f281a0829f05440f5814e917f064445f48a1914208021dfc1cf077d239e0a2887288230a3c208889881df064407748e587fa031a471c2b504c923864368136813f001404f806491bf088c108445d88ba) (ReplayFast.packedGroup 6 0xe542af83770aaa09843a240b785f60ab413680010102017c1cd80930e3609d439b826b047e004c2634083855a023c17c82fb075609b4000806309de139426e839b0e9a020c268806901c6139c26982610f9a11a43c540298076053c000806302f605340db82ad011e014400c8029016e13b4277835b09c902de01d8019036e010417c82fb055a0eac13681a303da079400d80bd010206a41f983f707aa01d429185870aee0f24152874d073a16241e0836f012609842bd81dd0a9a059c0e381e3070e047c182834f0b09024e39d871e80eb0e6c3a640418aba156c1ad8552805300ec0a7800100c605ec0a681b7055a023c17c82fb00320eac16f81a303da079400d80290482010402f85130aba156c2a983c7054a01d42af839510a501d617c82ad04660f0c1268335009602e42ac84b309ee097c00f889280bf02043a7872303221cb2020c2f905f60ab41d5805e80530ab404782f905f60eac136800100c61c2c38a80410052017e27784dd0736214a014c051000201fc04084f900d2019c071802880831d0c3a382b30e9d00a62ae855b0aa615542a3850504c2059c06e8450803300ec00081c105ba00640a789110299006616782f905b208c417d803b04da0b740e0801b027a0d641b283b30032052c02880290082017c04681d5011d017e0f488cd000200bc0a8870b0e2a01d402c805f09ba020c26880e303b6077c26984db0196135a02fc1b10102153c2ad8553004a0a9402f809c80eb01d426a404789ca07ec270404185f600ec167826d00020b641d9801b03820b741ac83650032052c028806300520be4118819d011e1c5438581f1022a2334017813d008e135427684e509ba01641e482a5034e020c02084d100ce01a426d84e706fe059c0e3826106e2167c45a4047808e01d628c85210a260a940d4805f80820fca023c0470102016633480f70e4101061ea804111c9011e0d8854f0ab6154c01282a5013a0fcc1fa83d5008214140978131024a12cc2ac852904ba03ea020c16f01ba0e22014c51d0afe15d42b384e903620a9401280bd013a0fcc1fa83f707aa11d4020819d0052155a020c3c9038a07a4071850b023605bc0f1402983e20454014816f0a1604bc0988125097203942be852d04ba0c1421040298792078c1c281c706de057c2a54019800200bc17c823105f609b40f381ef02c205e40bd81730292067404780190a3a13342ba856709d20154012865c80330004017870b0e2a006426a84ed09a612f426d84dd0792046c06d81c7034e01d200cc04f0e2a1c2c00c84af096a12dc25484ad0362009406d842680330bd4000820b0e1a1c543858035005201042a984cb0a12020400c85a08083015413b84bf01b616ba01ac01f00421452014c65b0cbe0ae432b401b8052006c16c82dd047500a60de803b0002053c44681ef02f6243c07e401b837a00ec17d82f506d205f40a58047055a006c49f81008037244c0148093007606f417d82f506d205f40a5804700a2098c09581230252040417a848b017a0bec156826d06b20be41ec85770b0a12ec29783cb04be017c2bd801b00b20d042b98041006a0ccc361401b8a1a12ec2c282f50ac60c5c00d83090c8d016610f8585060a0c541ef829d006a08342b9402985b6024c27584ef078e00ec27281bd05f60bd41b4817d029600040318047055a01441ac81011226122c014824103d2048c09484ab02b2135c26980c104be017c27380b709be09f418a815f09b601a4065808d00b109f626b84ab05f60be41c7821f06f60ddc271804109b60e9c01a80cb0d5d02de26984ab09d60bd410a801b06120c5c2fa806b0196136a049c12d1225011e023809305b60b342744093837a0bec01d82f506d205f40a58101014e02da023c1bd05f600ec17a836902fa052c02883590126011c2c082cd0475011e0498263037a0f141fa83f70202244c1eb84a1016e07a40958123025a099c16684b90a5a15f41c98047033a00c4019808f017213f2131c01d0201017e1708261053e09f422d405985f6068417c819b05de1c5201dc05900be0074080803a847702dc080419987260e6c385871501b614120acc3930736067426e40bf8672044a02fc2d705a602dc080805f017e135205bc001005a2384017405f8596017c16b82d505f2241c1388101017e148c0da80b680bf0bec1c18119029d0166144828b029d00ee05f82d709aa0b4c28a8021095e0b2c28e8001005e016411c82270f661f8c28b803b0a1e042435c803909e6023403f873480b30be448382d3017e145410182cb0a3a09c409e881d04760324202840307c610d4442886d08d6080402c814f10860144141805f107213041b083dd05c2098a02cc2f905aa241c40487c305ae02fc26a8523036a09c409e8359051a0d9c1d886fb0a42127402c82a911620f5447e40bf85ae0b4c16582d505f2241c13880bf029e0a2c141805f029e0144000802f027a056427484e1097a0c1c34a868f0d2e1a24341887f046e0abc159866907ba1a6c04784ed033205f40a64307840603dc151c7ed04721f8a101c77504721df20acc14f00a20004017813d0362056405b80250ace132410187870efa0ad415984390131080e01281b101ee1e743f687e30fe6080c15a80d901b611dc15183f0816f04f434a86970d121a0c3bd887f07ee19a4250808d016e))) (q (ReplayFast.packedGroup 6 0x1fb40c982c30e4102ce059881310120654161872a816706440c7874d05862112058c2c1058a022c151818f0e6a08e43a0408b8ffa08e440440898036006401a8523005213540da80330a2600ec28c82f5000200bc17d802306d205f41ac80470726099c25083f7013a014402a8079098101f6025868d031e19aa025c1950322198a01ac033003600640008029005e00ec16f803509de15b42ae80250095016602c86608097011c04582c5007d00d6019801b000200a4017802306b204f40d9808909c2153c01a83b1008e018c251804b032203dc3b4404b817a06cc1e3879d0ec21f8407c8189119e03640aa890a806b00cc044854f0052138409e803b0032008c1ac8001003600bc16f82ad00960e4c15e82c1058a099c24b8415007e01f427d88f90062022c01a84b5006e14ac074811703921fb43f987390219022e344818f0d05022617a801b00320004014802f00760b7c105813d01120af416082c5060e010633486890d06063c020408980460d6409e803b003200a4000801b005e0bd416f82ad0066012c1dc820b0106022426e80250d121a0c09c8325074102260238307058600fc03bc193032a1f82025c1b305f60be41d4804b015a01dc1d884a107ee020c04484f10abe0094023408983660e5c26e802501361a241f581388107018c34d802509b901de2a7856f072e018e023815d0f1d017607b878e8097022c02584e10a9e15bc27d839700fa1d32025c08b036600fc1d88497094a0fec02584f109a2137417681cb072e0efc1de87db102610f43fd404b804a011c33e855f09ee0bb40e78011016500ce17a801b00320004014802f00760b7c10581b700ba05440ce82bf058602240e281d703a2074c031803309de139427084f109b6134426b83c703660bb405d8117060e1a3c344867d0d2a1a5c0aa82728067018c0db805d033a074c0eb81e9003200ec01482df02a2022403d82fb05ea008c1b4817d02960144000801b005e0d640d8809907de0fec073858909fe14bc05880310066012c25d4063836e01740ce81d7038a006401d802905be0544044807b05f60bd4011836902fa052c028801b0a46135429284f3036a0bb447f405d836e006c00c803b00520b7c011835907260e94162819b03d207540e9805d0a46135429284f30a1e099c24b84a5077e0cbc198834d0a3d01760db8019007600a416f82c5033607a4160800105ea006c017820b00ba0c1c2708035016d017600c803b00520b7c16282c1057a061400d8001005e04f4020c03f0d121a0c33e86950d2e0c9c00981390d221074227402985f6006401d82f500460da40be801b027a0be40df82db05a2052c05080a70052066c0a881d7074d00a617c823105ea000410582fb075600a42ab85130a9e00fc183869505721a6a014c2f50002082c014852300c6011a014c2f905ea08c446682fb04da00041058029008e0c1c155856680530be411882fb04da14741e6870a8047006400d803b05f60be40a78051004606fc16d82d10142029c02e814d04da08c40f3816102fa05e40cd83ab0052148c28e84c10a32144c29085010e2a1c2c1cd82a703560d6c06e848480530be417d83ab046209b417a80010416010402380630052127418383e70aca159c26485070e2a1c2c15380db00ed018e17c8231060e15b2020c2f50002082c2a78041060e1a62014c2f90462069c0238307075e0e6c2b34023829e006400d803b05f6000417c806302f605340db802907560b3401780230a4615dc041856c8047000400d82f90076053c031817b029a06dc17d801900520eac166802f004607b402880cb09420fdc1e2803501820452065c02907260d7c0114029804600a401d814f0002018c0bd814d036e07b400d82f5019610b4245851d0aae013c25c801f008d032e01180bd005200ec0a7800100c605ec0a681b7034607b40f280510032006c17d80cb03420b342c0808f0a3a15d42ab83c702360074015809d07f2047427e807d01261d2c13a8734823b02e401c8069113215c42bc822104b2158208dc051009e12e400f811d08f20fdc250811b023e01f427e806701c6152c28581c702ca119208fc66504ea199a08dc3ad0d0a064434540cb8036000401780230076053c031817b029a06dc0f680cb0a2a144c0238021022b013c2574111904e1f8c0c887fc8197006c00c8001005e00ec011814f00c605ec0a681b703da032c2a78553004a1a64347804104ea0e3447586968197011c00f80c1804a02de02784b4808f1a6c34481910d05008e014803b029e0004031817b029a06dc0f681e500360bd426a84e909ca1374166842d005e13840418023007e0afc1618046804701ec011408380020bd421682bd0582011e18386990d1e09d434b403f80b21c3a011c4e1007e011c26f8023060e1a6c0c98688807f209c0c987fc8047138417c808309a2013c11084ab007e008c08886550066135a041c0b911f60882014c03b029e0004031817b029a06dc156808f05f20bec00c83ab05be07b40148083016e15dc2a98075810201d205bc17b071a0be40a681b705f6006415683ab007609b405b855d0102024c3a68261073a15ec1bb8588816f05ec1c6839105f205340db82fb00320ab41d5803b04da07b40f28001016e030403f84f9017201a403380e30702151c28283c30716033c38a40c18e9a) (q (ReplayFast.packedGroup 6 0x2fc2a882e304ae089c12340498316063439740358596023c17c89070032136426e84e90282051c1cd880b0e5e205c15a8281101d00a617c82fb075600640e28101003a00a401a83c70092136426e84e9035e05040a3839b0b3a1b72024c3c7003202f40da8895093211541d8835f0136051c0ca8532806b023c00c854309de15742c081ad028202f404085910926026a014c08f05f20bec1d580190052150c277855d0b0206b404080970b2a06442c84029811e00641e3846509b2137427481af07360ebc25188cf0b3a063c2c94023803200040328023005200d429c81430de500d601480190002019437980290046006417d82f506da006c0a1854309b2140c0da835b0a82033c29888ed02ee0de429d836f0a8a0a7c174814306ea004c07b8293013a0fe422b4029804600640008065028e150c01a84d88047006c00c80230052140c26980570a1100a600c80d701b200a4024854300ae15da024c0bd00320f1c0da83b1092e128c22688cf038a01240a081570a7214c402a84c300d605d403380130a76057c27a82eb053e0dbc149404985f60bd41b688108077048c089402981b60064000806505f60bd41b685c309b1008e00c800100ca0bec17a836d00361bd400f80db0ba1007e28684d300b20f6403d818f003a03dc28285010372066c0f480fc8037006400d801f028e150c26c803b04e20b2c014853d00f6016c04080230a6500ee0288019006b14e41ad80550a8223a426140298032150c17d82f905a60b2c29e803500520b2c169801909b206e4080801d004602340158940806b00040178511006703dc33e402b803214d42a181b507260df41af8511094204041fb801d0135007e00d801f005605043d6402b8032150c26c81b5076212841fb809b003a03dc080851080530eac299808f07361c6a00fc01b00320bec17a807b003e05040c784d90a660254011836d0fad008e0a882fb00020be416982cb074e075c0cd81b9005e19f200fc05100320bec17a82f90f5e0db41b58281120e0b2c3d587a9056a13a429e805311d2133200dc01f0036006400082f90f5a1b9c0a18065050609c448387cb10fe1f0a00fc01b003e040400c867d01ee14440a187ac803f0064000801d0e321eb4373809f003e0b4c150401f8032050c2a184d9036a02741fb84a106be0644192840f01d9006e00c80010dce1f5c14680648033013401a803305f2008c00f82ef030a04f400c867d0d1204e420b8877018e036c2d94019803600a417d803305f2008c00f82ef036e006401d82f506d205f416683a703ae07c4026819b00f6052c0288359000200ac024812f00b201cc03bc6ad001617da039c0db00c700442dc40598a1a039c269404d8eae00d40148033059a0be4011801f05de06dc00c82fb074e075c01d82f506d205f40f8801b000219c40158049083100d601482fb0032008c01982f9003e0bbc0db82cd074e075c0cd8035009a03dc3ab808d016a1062026c79d011a004405a86b0803f013400f807700660b3401480590112023c01a805d803a00fa00fc02900660b3401a808900b201cc02e8063003a023c26e801f096600fc2ab801d00020be403f84f911f2078401b8039078604cc1a04063811e13c42c1855f01020e6c03e405d80e600a401982cd011201341cb83950aad013601a8059005200cc1668089011e0bec0d0800100fa018c2ab84dd003e01fc25984f900ba0be43fa82b5009a08cc3f84063803a018a039c059005200cc1668089011e00d400c84ef0aba160404080730b120e7403ec72501ee1c4a039c019007615dc01982cd0b0200a4044808f05f606842ae84ef0102024c130857b006a016400f84bb003a0bd4011836906ee0f040f4804e80b300a401982cd0112023c01a82fb0342006401d82f500460da402c84ef0aee15742c081b10102026c049807307de0ac4130839d07f615ec2c48377078211040e280af09fd01660148033059a022401d807d00b2154c2ba8081073601ca03ec02900660b34044808f05f6068426e84e9073601cc03e8241016220543fa40b1831e204a039c02900660b34044808f0e990166011835900b201441ec4059816200d40d9802900660b34044808f05f6068400c803b05ea008c1b4817d000205c405980590482038c03983e508aa026c04e80c1016d01ce05d839b099a01cc28540c18102064c0ca84cd00aa1baa05dc0010aae1314282819908b101660d9800101760fcc1f380e300b2012c262850500e70154153816d00e502ee000809b013a012c05bc055098902ce17d801900760bd4011836902fa01e2025c04b0d0102c601a81b3005200cc166808905f6068400c803b05ea008c1b4817d06b2099c24b84a1089a0fdc04d809d00a201540588079099901f603e868681630004040807f098a13e4034855505c2098414f829100261f3201ac033059a0bec0d0802900460d6400c801b0076148c28c803500360064291802909aa06d401982cd0a3a0bec01d82f500460da40be835905f20e4c17783a704ce06dc0eb84a10296066c1fb80510e7e023201ac0350a2602260db893c806b147426a818501020e6c04782670e5e1d2439284970942061c13083fb07ee146c0d48055098201a427982e5015d00ce0148019003600ec00082f504160b7c01980350a2a144c04480b1022208e405987e10ff6) (ReplayFast.packedGroup 6 0xdc29c800100ca0bec17a8029003e0db42a1801b0a2203dc02381a10092213434c86ff04ee122c41240498a72000417a835b0a820c44104804d04f609e4410404780020bd4105802f0d1e1a6413d865c806f00a400f8019006a150c0da801b01aa000417c890705a60b2c29a853d008e06140108511005e03dc0798049006e1a6434a82270a6e01441fa83f708ea12841af839305660e5449e86970a8a079413f83c30d1e0cbc19a8237068e14fa028c09d116e2372024c2f9120e09c40da835905020ec425083f70ef5011e29e854305f60be429983ab011e01d2010c2fb05f206e449e83a703ae008201ac0010032011c0308029003e006c17d82f505f200d4022890705a60dac1448181009200ac0a08056808f00a400f801b00320bec17a82f9008e01641b6828d0512241c169805100af1bdc37d80570cb90166014801f0036006417c8035008a241c169828b00a200ac0a185dd104a1a6402bc0f70472240a028c17f00020126017812901c5011e00d817f00a201e2015c68901ee022c48140298036006426c802b005213bc0248305061a0c3c27684df0552011a024c0e50035011e0b5842f06ba104a015c01909b200a400d803505a600ac0f6803983d6038a01ac2fb00020bd41b68065008900ae00c84d9005213bc0d784eb00360004015806100ca0a340bf82cb09d200d449e84dd0736204c0a18852806b138412d84ef05f6000417c839307560e9c1d781d7006a127a015c4eb09c2096c00c84d9005213bc0d7801b05f6000417a82f9008a0d641b6836b07620b2c0c0849f00560eac1d381d7006b23cc0f8802f09aa049407b84d701f619f2015c2cb05f2241c49e808f006a00aa014c01909b20bec00082f505f20b3c16a82d904da08c4274806509ca082c0238045076a24f4047870d0056050413b880c804700342de401b80320bec00082f900360b3c16a82d904da08c4032801f09b2134c2748047018605a426a81c3127a023c26e8715034a0374011802909d6048401884aa8053070c09680fe8047061c024401f85ea000416a82d90416006403282fb059e09b401c85390a7a007c0f481ed00520ecc011819b074602342a2804d00aa130c03380690a6214ec1c0837304c2213a026c6f712421bf2011c2cf003214f416a853905ea000416c820b00ca023c2998081004500a616780190a7a0b5429c82f500020b64105806505f208c417d826d127a023c299870d010200a201cc01900020b5403282cf008e00e40dd893c8073006400082d500ca011c167808f0071011e1d98045808a050449140458de6050c37f403985aa0b6417c82cf046200ac0a0805710261cac0ca855280571b4437d87010572067c2ab401f85ea000416a82d90416006403282f9059e08c417d826d0a7214f400f808f0a660204011870d00531cec13b86d080470ecc3a5873504f61b4200fc01905aa14e4000806505f60b3c13682d9037624f41d980ff005e144407b865d0d3209e434b401b8032000417c801b0046241c16982cb0052007c2a184d90a0614d429e81b5017a035c06c80db01ba00ac0238151127a01ec04681b9005e144407b86950136089c1fa80110a6e0f5c0228655007212c2023c0190a860f1c17d82f907260e9c1d781d7093e128c23a88cf020e149c089832f066e0d1429f402b803213640f481ed127a00860cd807b0055007e014802305960b4c17c89070036007c06b80d901ba030c01d852309aa145428e83c7035e02f402681d7008e07b449e819b072601ec1d784a109460fdc467809b020e00842878127095d013628e852305f60be429283a7072a0544409807b0282050c0734047835e0f1c0eb8047065e013428f8337066a143c28b8109020e0b8c12b8227119e1114123404d865e06bc12d8345069211cc08384990a1e0ec419d81430a2e089c4044047869a044c28f850f04b6042c22f403b800206e4080802d006304ac07f401f85f60be428684d3035e007c0188037037224f41c983a7075e075c250819b07ee01ec04d4037800200bc3444031803a03dc08085008053008c165801b00320bec17c83ab011e00a4281850d09a61414285808107361cbc00fc1410286007a014c2cb011e0be417d83ab05a6006400080d701b200a401780310186148c26a85130a3a0164040839b02821cba018c5330a2203dc023402981b2035c1658019006200a42a184d90a6606d40268187007500a601882d30596035c06c8029011e0be417d83ab120e01642ae84dd0aae153c0d7805b028600dc36787270e5e0a0c1598728806f1374000807f09f202e401b80cd0a5100de0008037005a040202dc0bd078e00041d883d901ce128c00e802100fe233c25984f9020e109401b852880b30b2c04782f905f60eac0d2803b0286063c0c8874f051a1b4a01dc08f05f20bec1d5804900760f1c02684e907360ebc2ce8328809b0f1c05e8895093211541af8195013100ee2778581017a02040d48591092500c616580d701b200a404782f905f60eac48380190062150c277855d0b0205040a380810e4e1cbc02f82b305021ca2018c0d901ae0b2c04782d300320f1c01a80bd036a00c4299853d01020e6c1af872f0946061c4674031878e037406c80d70282051c1d88497093e128c2218475119e041c02485570a9e14a401d834b02460cbc01883450ab2)))) (q (q (ReplayFast.packedGroup 6 0x192201cc355007101361428942809724c430640498026180a023c303050a0d4c10382050411011617981f8808307dc0fa8624807f0c9c305403b815a0a3c0384039852a09ba01bc2cb03f100d613a88890286080442b8433083a11ac09b837106c100c61968342805f0b6c046402d88ba0d82015c299052e20ba014c27f005609a4122820d0052122c136888f05ee0d5c1a9835504620944129802d0062043c017889b012202940ce4031841a094412980310266013c19f81e9078100c6106803d016a00be438873c805b00b400988ef001e1cc42fd85ed006a1762016c02d005e00c201ac193073100c640288c5100d00be49c802f087e217c006862e805f1074006862d0b7a22c2016c7bb0dca1e9c33c87bf012a064c15c885f07da0212014c27f005100ae103802985e609b2012c301110624040c0838c80430a5c134401f852e241c134401b8fa203843ac401980de02e2000c0010036006416982d505ae0084014802f003e00942b680350a45007e17c801905a60084014800105ae00bc483801f003613843b4867104060a24145878d028a1b6a012c01b0ec200ac01282f90032241c138801f00361d5c3b4877d0f1a0c9c0a286db05160a0c10187750f0e004c0fe87788057006c3b4801b0ec20064146802505120d6400f81af05f20b4c010802900020b5c01789070036080c1d88903094603d436d801905a6006c3ab8025017a007c0d783c705ae0b2c09f8053012a1c3c264808d119e0064169806702ae1522012c01905a60084014800105ae00bc00d86708043006416a82cb00360bec17c83ab004a00ac016803100420ae43af87630aad00c600c82cb02320a0c17c8907003e006c3b386d7028a1e02016c0190596009408c828305f60be416a83ab003e006c3b686df028a1e4a015c0190596009408c828305ae023c00f801b0e0e1c440a286ca8053006416b82d30075009617c8019120e0b5c16a82cb00360bec04783ab0062155c02280390ebe064c38240198036006417d800105ea00ac16c82cf05ba082c1368065005a0104012851900520402012c02b05b2006c17a80010416006416e806505f60b3c136802d0082159427280f1004a00bc024402d85f600ac167826d05f20b6411882dd00360ecc1da8029127a0404047870b09d2159c28e8557004a00fc02580828057006c17d801905ea0db43c68019000200ac032801f00361b6c0a2876880570bec00c82f506da007c00d800105f20b6c168820b046209b401587710eca1ddc3b781450daa00b4050866f0e120ad4101856680570bec168826d05ea000416d820b00320db400d8037005601042b285750472011c024c0490ce5011e17c82d105b608c400d82fb0156028c0234049803e006c32c81450cd900ae0158037064e0bec168826d05f20b6c11882f50002082c00c836d003600b405087870f1a19c4387820308f500de17c82d105b608c400d877c8057006c3b0401f806e00ac00f40378036006417d800105ea0be416c82cf05aa0b7410582310a7a09b429c806500820ecc1da870b127a023a015c01b00320bec00082f505f200ac1b68539006e0b6c168820b046214f41368041014202a4023c9350e1500de00c802b0a720bec17a836d003600040328037008e012421682bd008101260158037008e0e4c00c800100ca136429c82fb05ea0db42a1801b0a7a09b416f80410486040428886db00aa130c024808d09ea01fc02e86608093006c00c806700f214c40b081830a820d6c152846f0eb6056c3b5404780320004032853905f60bd41b68151008e24f40f580190002019426c8539003601e426180550db5011e00d800105ea10b415f8040806f0064000802b00ca14e417d82f506da006c2998037085a010415e82bf008b1c5c01c404185ce1dc43c4827b0db100e63b687630e2500de00c853309b2150c00d82fb05f214f404783ab01020e6c389402b8036006417d82f905960b5c01b85330056023c1d5818f03221c4a01bc01905ae136416985350036000401d8511005e00d6012867080630bec17c808f07561c2a016c01900021a82015c53309b2150c17d82f90a7a023c1d5808107361cba010c2b9004100a600082dd005e00b40e18030804306542ab401b8036007c014802b051a0082015c01b0056007a014c01b003e00a4015c8a70fc100a600d801f00320bec00082f500ca0b741b680218fc2050c3fc401f8032000417a82f9003e008403280a705b60b4429a820b04620a8c34140218032007c29c82fb00020bd401087f906da0ecc16c83b50dde0edc105841b0fe5008600c801f0a720bec00082f5004209b449d82bd057e0544299802904f61b3437881930dd500a63ef87e503261c72010c019003e14e43f982790ddd007e00c800105a60b5416b82cb0a6a136400f80210a2200bc0128682803f14f426c854305f60be429983ab011e02041cd87248037006c16d82f905a208c417d82d704da0bd4000820b00320b741b6801f008a028405381010056050c2ee884d0d321d2c07b82b50a39007e00d82db05f20b4411882fb05ae09b417a80010416006416e836d0a7214f400f8029009a248448b402980360b6c17c82d104620bec16b826d0032028405381010a2203dc020401f9042209440e8279056a1bdc05087348037006c00f8129007203fa00fc019006a) (q (ReplayFast.packedGroup 6 0x6c033405d8126009424d801900720a5c109806100ba00340ad862080c30c8c18f882880bb21bc0c9800d0c45014e08580ee804b009414b80190936084c4978020809b118c43d887710da020c014c75d0fa601742fe40258936006401c8297042600a401281cd048a014c049804d0f721ed41dd87b6809b200c3ff8801009a1f7a029c0530e6500a6030801909360a5c109892f11320914040847f0051018614b88de8087218443281050085015e322822f10a1011e03084948083015c3e2831d0f9100960238024803f00e442540198032010400f822f1012007c1178041010a1adc35180a100e61b0414b8211006e027410a86bd0d3e1a7403c40a18082007c1178085065e024c03986a90d82064c0e68039049e092443e409d852e014a042c01f045e0104008800b0be1007e04285e505ee0aec00f408584aa073203fc67501321b8203cc8f104f60d8a039c6a900561a8a020c49b008101be18f832310a9010601b804080c30c7c1918790808300e403b822500c2092436386a50d6621ec436815b115e1b1200cc1cd052e010400c8045010a029c03c4061802201da02cc32706461e92010c2f110d610d414b8211039a08541228201004208b2012c02500c20d340f7838c80af0c8c18f87dc809b0ae42474041852e020415f802880570104037802b0026003402c849b0c5100ae02680a100ae00ac04f80ce809b01bc04f804d00af004c02b849b1061018e06e807e80af01bc0068607001a004c01580dd00ae01bc0208063064e01cc03fc87d087611b420480c501d22342039c0730126190c313807585362354111805b0e6501ce193818f079e03dc2e5862700fa16ba015c07300560274039806f013e0132015c05701ba2474201886d00aa05040378063013e0ff403f801300560b1c03a407f907a20ec0098925105501ce039807f013b004c006849b0c0501fe06f805680eb1ad404940578026015c039c64100df01bc06580c70172003403f85b280df1854058807500e60374037809d064e004c00684530b52186c03e85c4813b02bc037c01300ea02c430a806f064e02ec00685b3106201f42e7406f80e603740588615014a01bc055807d017901ce009861500ea01040588073064e02ec051809d00fa00342e6409d808216c203ac0b1013e027406c80130c2a037404f893900ea01f400685c9028209dc03388a1112e18ea04ec0b10c2a010404f881b013a1a4c03e86330df2036c0a0827700ce228444b883e8163032c05c80c6813b004c416407b864e231a03ac00d0b5901ce006860880d30a3c10a807507fd0136006863080830104050801300d2031c04f8041009a0c9c05d849b019901a6020801300af126c308404d80260d5c00680b28083010402d806301aa010404f804d0026015a026c9290082013400980d500c6027c02bc057001a01fc03480b90b55015e00680690c49013600980410b36027403180d500f6027c1c98057014a01cc006804c80d3087405a82c5005f00bc44d82d7016101362e0858b0c1a0c7c02640578dda18143f380db11660a3c02b80690fdd027602080c1013a01fc00680b90b4d027604f80be8083018c04f80c9001a0104300861d01c601f405c85a880830104009860b0172035a020c6310c0a004c312804100fa16b407b83e10c6e084c43c809d051e0854444863881c7004c30d40d78c5601f42d940c98196031c1938615017600342e7404d8282118c43d887310ee21b40ab8155123a032409c80d70099037e0a08327016d035600988310936035432040c5880e0f4c062405783ea015c18d80bb0dd902361a8808c81ab035406340d9801a187206ac09f012624b4009800d064e218c31540d380fa16d2067c00d0b91033600685c68197003404f8634818f003430540c1801a17fa05fc00d0c2502f600685c0816f11b405b88728177050422980cf10e502e607b832708da231c1e980cd01d502de20380cf018d02ce2f2862481430d5c05040b18602081a01dc153007502be0068600815b087445240ab801a1692054c00d0bc5029e0f380b8813f004c418832d113a018e0068062800b001404f40a5801a180a051c00d0c510166006863e809b069c02c4047808e0132050c2bd070501f600280968003000403e4031800200c202dc00100b5027e0008936813b000411a409b80020d0a04cc0011151025e000848680ff000443340038002000a022c045052e01fa023c21d06020a1402382cd040d01360268446806f0a5c01b409581d2034a049c5d7001a1c62048c27502862454484408f843a2352046c0010119013614a8285009900de1a980370851023617f885c804309c4156802081171fa43f5406d80161ab200cc01900d902260068618810b01e40ba840c8107064c09c4045852e00241438045041501fe166807e81030b34169826880ff0a1c134407d800e24da026c30306a60cac167804c80c308741808060808f0874023405780020bf202ac0dd00cd014602a805700a101d62408461061501ce10e887880e30a3c460406f923e2472035c00d0bb501a646e888b1195008e011887280cf056c21b4065801a1882030c3190625017e0a1805d81c2031a02dc1f3110d01660cb842280af038406d87b080ab014430f80dd0bdd014e15f828304d101462ef877301be1d4a00dc051003617e2028c0db01ba) (ReplayFast.packedGroup 5 0x21a001c00300560024191800d0c9900260048015041e000c0088323064e0034015860e802300440018009001a00ac20886508023000c0068009002a000c008801b02b6007402d801f00a6018c44089270c91007e30480550b810076015864b00c6183a00dc02b082216ea001c7d9002a000c45988bb048a0a3c00d85f70012016435f800911660a3c45d8245043a02b400584a701261abc15680b5005d000e00d85f70012000c005805902820bc4236804d08a621cc4428407012603840a980290d5601c446c401b800605042fb80150012007c13c801b064e239c23e83710059006e00482790016006c45988bb051e11f418f88b88037002c00e831b063e006a00fc0030bee00540048021003e0c9c22980e10f9d008610e88b311760a3c12288ad063602343eb401f803a0c6c04d87a0803b114c070879a80371a9c3cd879f1172017c43c80690425000e00a81f500061b9a00bc3270646183a00ac0150012005c00d800d0056194419182b301760bc42e9886b0456034a00dc00d02b6002448284110056175403e85b70172183a00bc01500ca00540ad802b001a188c46d8600802b1ecc00481f5002a016443182f10126245413b80170016006c0ff82390cea194c33f80b503220acc021401b80b221ec248846d083a0f4c00e809900fe163c37481910566236c45f80ed0272058c1cf401783ea17ac2df801b0132168a00ac7b3003e00242fb801506360c9c04687a30f42024400b8034802b1ecc2fb800903ea0bc400a8021126607fa010c0990dcd007e00f802100461e7419382f1086a009433d88c7002e23da012c32705e210d449988f480471e54028807b0ced00860fa801f004200243ce832700fa0bc43738015828209dc00a40218f2a0144193845301321b8a00fc01f0bd617bc00d85a2803f00240fa80990bd617bc47185be801300643c38009003e006400687ca803f0c9c00c81f50be602e42d780990176172a004c0190f32006449440038012000a00dc239064e0bc445e8435048a0cf447b4019852e00641ed802300361d0400d8021017e006401c82970426006c01b849b004a1e0c42388491236007a012c025001a18dc18e863c804b21f400681930c79008600d87a9006e006c24d8019052e084c3e480410eaa24643e3401b8032126c00d8025052e084c0108323063e0034327401b804a126c00c82970426008c00d84710126119c20084890111006e00d8023803200e414b81f5016a000c30b88c102ea057c0f481d903a200f4013804e8037009424d801900720a5c109805d088e22cc022801b00de00342de80b70bcd006e112815b00460c8c18f80470e06))) (q (ReplayFast.packedGroup 4 0x843e785f70f66086c00280170dcd008600c809f0f9500660108018806f00dc009403d92661eca01dc7cb003300640134023800621ac35d80228017002c49286ac801b003442d4039801a230a01bc00d018900d600680b680670034430402f801a218a016c00d115500ae00688748053003423e4025801a21ea011c00d04510076006886e803700cc3ce4017801a10c200ac00d1219004e006846c801f0bc4006c013001e005c00680130636006c00a841e8037005c006822f004a027c3de4017801a004c18d80170036112400ac89d0016005200dc00d002e006c04f822f0f2d006e00687f7045e022a006c00d00360c9c3ce401b8f8600360068012802f003c009c5f70026027c015803f0bc1004e00b80130bee006c117804880270c942fb801d1082004c0118784803b0c942fb801b045e007200dc04b0642006a011c00d0bd21b24006822f0c7a18644928002800f1e7401387d50046001c04b40238bee235c0fa87b300521c6404c802300d900a619080190f9609140fa800b0d5a026412584830dcd009e41a87bc804b015c192883680470a6c399402180260064418401f865a023200ec013106d005e00b863d064a181200ac0150d61006e192864e80130fa4436844b03260adc08180090275005619086c28023023c03a40098076) (q (ReplayFast.packedGroup 3 0x102c00480350016030c04a801c801700140008007000600d40688135006500260008005006e000a003c61500030004002c0a90ead000e001806b0ea1000e06380018f3a01dc013800900021f0c3d685f70006003c011800b000e004401e40018f5a009c004800103221f6c1648076800300ec00983d3007219f40028000801300643e5800d0f5a1c640048024801b1f6c00b87c3002a1e743d68719004e063c015800d0fae007c00d4015802e1f0c38c80310fae1e7400a87ac802f024c017802680031b9c2fb85990b2e0894012844b00021ecc13b801704ca00b4014821704320b8411e4005800a19f200fc01f013e) (ReplayFast.packedGroup 0 0xa001c00080030026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14476 : (runProg 6 (evenMask 217) (s14476,get4 s14476 0) p14476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h73 h75 h82 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14476 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7695 u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3491,(R (R Z6819 u68 68) u85 85)⟩,⟨Z628,(R u110 Z2168 110),Z3852,(R (R Z6971 u85 85) u89 89)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u113 Z2551 113),Z4254,(R (R Z7286 u54 54) u118 118)⟩,⟨(R u96 Z1457 96),(R Z3051 u115 115),Z4702,(R Z7543 u82 82)⟩⟩,⟨⟨⟨Z262,(R (R Z7749 u54 54) u118 118),Z262,Z262⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),Z3613,(R Z6846 u68 68)⟩,⟨(R u110 Z704 110),(R u48 Z2247 48),Z3878,Z7050⟩,⟨(R u32 Z1221 32),(R u49 Z2694 49),Z4358,(R (R (R Z7429 u54 54) u85 85) u118 118)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z3131 u57 57),(R Z6716 u68 68),(R (R Z7575 u83 83) u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7808 u54 54) u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u110 Z1959 110),Z3672,(R (R (R Z6864 u54 54) u68 68) u118 118)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u110 Z2329 110),Z4062,Z7151⟩,⟨Z1315,(R Z2836 u115 115),Z4458,(R (R Z7463 u54 54) u118 118)⟩,⟨(R u96 Z1558 96),(R (R Z3260 u111 111) u128 128),(R (R Z6752 u68 68) u85 85),(R Z7605 u83 83)⟩⟩,⟨⟨(R Z506 u73 73),Z2084,Z3764,(R Z6932 u82 82)⟩,⟨Z1005,(R u48 Z2402 48),Z4154,(R (R Z7215 u83 83) u85 85)⟩,⟨Z1413,(R (R Z2970 u50 50) u57 57),Z4570,(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1608 96),Z3417,(R (R Z6798 u68 68) u82 82),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1762,Z3500,(R (R Z6823 u68 68) u85 85)⟩,⟨Z660,(R u110 Z2179 110),Z3861,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨Z1160,Z2647,Z4286,(R Z7401 u82 82)⟩,⟨Z1479,Z3078,Z4730,(R Z7549 u82 82)⟩⟩,⟨⟨⟨Z289,Z7765,Z289,Z289⟩,(R (R Z1894 u5 5) u33 33),Z3617,(R Z6850 u68 68)⟩,⟨(R u110 Z716 110),(R u48 Z2259 48),Z3974,(R Z7099 u83 83)⟩,⟨(R u96 Z1238 96),(R u113 Z2718 113),Z4378,(R Z7437 u89 89)⟩,⟨(R u32 Z1522 32),Z3153,(R Z6721 u68 68),(R (R Z7580 u83 83) u89 89)⟩⟩,⟨⟨⟨Z382,Z7815,Z382,Z382⟩,Z2015,Z3701,(R Z6870 u68 68)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2341,Z4086,(R (R Z7166 u54 54) u118 118)⟩,⟨Z1349,Z2865,Z4478,Z7473⟩,⟨(R u32 Z1574 32),(R u48 (R u32 Z3283 32) 48),(R Z6756 u68 68),(R Z7611 u83 83)⟩⟩,⟨⟨(R u75 Z545 75),(R Z2131 u73 73),Z3771,(R (R Z6941 u54 54) u118 118)⟩,⟨Z1044,(R u48 Z2407 48),Z4170,(R Z7226 u83 83)⟩,⟨(R u32 Z1424 32),Z2993,Z4606,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118)⟩,⟨(R u96 Z1645 96),Z3446,(R (R Z6805 u68 68) u82 82),(R (R (R Z7655 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R (R Z1815 u67 67) u115 115),Z3525,(R (R Z6830 u68 68) u89 89)⟩,⟨(R (R Z670 u69 69) u73 73),(R Z2211 u11 11),Z3870,(R (R Z7004 u54 54) u118 118)⟩,⟨(R (R Z1195 u83 83) u85 85),Z2674,Z4318,(R Z7408 u82 82)⟩,⟨Z1484,(R (R Z3104 u108 108) u128 128),(R Z6307 u89 89),(R Z7563 u82 82)⟩⟩,⟨⟨⟨Z300,Z7775,Z300,Z300⟩,(R Z1922 u69 69),Z3632,(R Z6856 u68 68)⟩,⟨Z748,Z2307,Z3998,(R (R (R Z7113 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1245 96),Z2796,Z4422,Z7445⟩,⟨(R u32 Z1533 32),(R (R Z3184 u46 46) u54 54),(R Z6725 u68 68),(R Z7591 u83 83)⟩⟩,⟨⟨⟨Z459,(R (R Z7845 u54 54) u118 118),Z459,Z459⟩,(R (R Z2024 u104 104) u111 111),Z3708,(R Z6883 u68 68)⟩,⟨(R u3 Z953 3),(R u112 (R u110 Z2378 110) 112),Z4122,(R (R Z7197 u54 54) u118 118)⟩,⟨(R (R Z1358 u82 82) u89 89),(R u113 Z2924 113),Z4522,(R (R (R Z7489 u82 82) u83 83) u85 85)⟩,⟨(R u96 Z1599 96),Z3326,(R Z6761 u68 68),(R Z7619 u83 83)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2136,Z3823,(R (R (R Z6954 u54 54) u82 82) u118 118)⟩,⟨Z1095,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4186,(R Z7237 u85 85)⟩,⟨(R u32 Z1432 32),Z3009,Z4630,(R Z7524 u82 82)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3452,(R (R Z6810 u68 68) u83 83),(R Z7666 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z158,Z7741,Z158,Z158⟩,Z1833,Z3559,(R (R Z6838 u68 68) u89 89)⟩,⟨(R Z694 u46 46),(R u75 Z2231 75),Z3874,(R (R Z7028 u54 54) u118 118)⟩,⟨(R u32 Z1210 32),(R Z2678 u115 115),Z4342,(R (R (R Z7418 u54 54) u83 83) u118 118)⟩,⟨Z1502,Z3114,(R (R (R Z6431 u54 54) u83 83) u118 118),(R (R Z7571 u83 83) u85 85)⟩⟩,⟨⟨⟨Z335,(R (R Z7798 u54 54) u118 118),Z335,Z335⟩,Z1931,Z3661,(R Z6860 u68 68)⟩,⟨(R (R Z774 u80 80) u111 111),Z2315,Z4030,(R (R Z7132 u54 54) u118 118)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2823,Z4442,Z7453⟩,⟨(R u96 Z1547 96),Z3211,(R (R (R Z6743 u54 54) u68 68) u118 118),(R Z7596 u83 83)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R u48 Z2035 48),Z3756,(R Z6903 u82 82)⟩,⟨Z991,(R u112 (R u110 Z2388 110) 112),Z4138,(R Z7208 u82 82)⟩,⟨Z1373,Z2946,Z4538,(R (R Z7497 u82 82) u83 83)⟩,⟨(R u96 Z1603 96),Z3337,(R (R (R Z6793 u68 68) u82 82) u83 83),(R (R (R Z7625 u54 54) u83 83) u118 118)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z2146,Z3831,(R Z6962 u83 83)⟩,⟨Z1107,(R u113 Z2517 113),Z4212,Z7266⟩,⟨(R u96 Z1450 96),Z3032,Z4674,(R (R (R Z7534 u54 54) u82 82) u118 118)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3458,(R (R Z6814 u68 68) u83 83),(R (R (R Z7679 u54 54) u85 85) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z7696 u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3493,(R (R Z6820 u68 68) u85 85)⟩,⟨Z634,(R u110 Z2169 110),Z3854,(R (R (R Z6977 u54 54) u85 85) u118 118)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u113 Z2556 113),Z4262,Z7289⟩,⟨(R u96 Z1458 96),Z3054,Z4706,(R Z7544 u82 82)⟩⟩,⟨⟨⟨Z263,Z7753,Z263,Z263⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),Z3614,(R Z6847 u68 68)⟩,⟨(R u110 Z706 110),(R u48 Z2249 48),Z3879,(R Z7087 u82 82)⟩,⟨(R u96 Z1229 96),(R u49 Z2698 49),Z4362,(R Z7431 u85 85)⟩,⟨Z1519,Z3135,(R (R Z6718 u68 68) u83 83),(R (R Z7576 u83 83) u85 85)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7809 u54 54) u118 118),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u110 Z1968 110),Z3680,(R Z6867 u68 68)⟩,⟨Z894,(R u110 Z2330 110),Z4070,(R (R Z7163 u54 54) u118 118)⟩,⟨Z1316,Z2840,Z4462,Z7465⟩,⟨(R u96 Z1560 96),(R (R Z3261 u111 111) u128 128),(R (R Z6753 u68 68) u89 89),(R (R (R Z7607 u54 54) u83 83) u118 118)⟩⟩,⟨⟨(R Z507 u73 73),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3765,(R Z6935 u89 89)⟩,⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R u48 Z2403 48),Z4158,(R Z7217 u83 83)⟩,⟨(R u32 Z1414 32),(R (R Z2971 u50 50) u57 57),Z4582,(R (R Z7511 u82 82) u85 85)⟩,⟨(R u32 Z1642 32),Z3418,(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118),(R (R (R Z7647 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z7711 u89 89),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1763,Z3506,(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118)⟩,⟨(R (R Z665 u69 69) u73 73),(R u110 Z2180 110),Z3866,(R Z6989 u89 89)⟩,⟨Z1161,(R (R Z2649 u50 50) u51 51),Z4294,(R Z7403 u82 82)⟩,⟨Z1480,Z3080,(R (R Z5983 u68 68) u85 85),(R Z7551 u82 82)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7769,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1896 u5 5) u33 33),Z3618,(R (R (R Z6851 u54 54) u68 68) u118 118)⟩,⟨(R u110 Z717 110),(R u48 Z2261 48),Z3978,(R Z7101 u83 83)⟩,⟨(R u96 Z1241 96),(R u113 Z2719 113),Z4386,(R (R (R Z7439 u54 54) u89 89) u118 118)⟩,⟨(R u32 Z1523 32),Z3156,(R Z6722 u68 68),(R (R Z7581 u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z7817,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z2016,Z3703,(R Z6873 u68 68)⟩,⟨Z941,(R u112 (R u110 Z2375 110) 112),Z4094,(R Z7188 u82 82)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z2866 u54 54),Z4494,(R (R Z7480 u54 54) u118 118)⟩,⟨(R u32 Z1576 32),(R u48 (R u32 Z3284 32) 48),(R Z6757 u68 68),(R (R (R Z7613 u54 54) u83 83) u118 118)⟩⟩,⟨⟨(R u75 Z548 75),(R Z2133 u73 73),Z3773,Z6945⟩,⟨(R (R Z1065 u5 5) u17 17),(R u48 Z2408 48),Z4174,(R (R Z7227 u85 85) u89 89)⟩,⟨(R u32 Z1426 32),Z2994,Z4610,(R (R Z7519 u82 82) u89 89)⟩,⟨(R u96 Z1648 96),Z3447,(R (R (R Z6806 u68 68) u83 83) u85 85),(R Z7659 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R (R Z1817 u67 67) u115 115),Z3531,(R (R Z6831 u68 68) u89 89)⟩,⟨Z671,(R Z2214 u11 11),Z3871,Z7010⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z2675 u115 115),Z4326,(R Z7410 u82 82)⟩,⟨Z1485,Z3105,Z6345,(R Z7565 u82 82)⟩⟩,⟨⟨⟨Z308,Z7781,Z308,Z308⟩,(R Z1923 u69 69),Z3637,(R Z6857 u68 68)⟩,⟨(R Z749 u11 11),Z2312,Z4006,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩,⟨(R u96 Z1247 96),Z2797,Z4426,Z7446⟩,⟨(R u32 Z1534 32),(R u110 Z3190 110),(R (R (R Z6726 u54 54) u68 68) u118 118),(R (R (R Z7592 u54 54) u83 83) u118 118)⟩⟩,⟨⟨⟨Z471,(R (R Z7847 u54 54) u118 118),Z471,Z471⟩,(R (R Z2025 u104 104) u111 111),Z3710,(R Z6888 u83 83)⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 (R u110 Z2385 110) 112),Z4126,Z7201⟩,⟨Z1360,(R u113 Z2927 113),Z4526,(R (R Z7491 u82 82) u83 83)⟩,⟨(R u96 Z1600 96),Z3328,(R Z6762 u68 68),(R Z7622 u83 83)⟩⟩,⟨⟨(R Z588 u11 11),Z2138,Z3827,(R Z6956 u82 82)⟩,⟨Z1096,(R u113 Z2508 113),Z4194,(R (R (R Z7243 u54 54) u89 89) u118 118)⟩,⟨(R u96 Z1440 96),Z3018,Z4642,(R Z7525 u82 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3454,(R (R Z6811 u68 68) u83 83),(R (R (R Z7668 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z160,Z7742,Z160,Z160⟩,Z1834,Z3560,(R Z6839 u68 68)⟩,⟨(R Z695 u46 46),(R u75 Z2235 75),Z3875,(R (R Z7030 u54 54) u118 118)⟩,⟨(R u32 Z1212 32),Z2681,Z4346,(R Z7422 u83 83)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3115,(R (R (R Z6473 u54 54) u85 85) u118 118),(R (R Z7572 u83 83) u85 85)⟩⟩,⟨⟨⟨Z336,Z7799,Z336,Z336⟩,Z1937,Z3665,(R Z6861 u68 68)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u110 Z2326 110),Z4042,(R (R Z7147 u54 54) u118 118)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2833,Z4446,Z7454⟩,⟨(R u96 Z1549 96),Z3222,(R Z6747 u68 68),(R Z7597 u83 83)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u48 Z2044 48),Z3759,Z6909⟩,⟨Z992,(R u112 (R u110 Z2389 110) 112),Z4142,(R (R (R Z7210 u54 54) u82 82) u118 118)⟩,⟨Z1375,Z2958,Z4542,(R (R Z7498 u82 82) u83 83)⟩,⟨(R u96 Z1604 96),Z3339,(R (R (R Z6794 u68 68) u82 82) u85 85),(R (R (R Z7626 u54 54) u83 83) u118 118)⟩⟩,⟨⟨Z618,Z2156,Z3842,(R Z6965 u83 83)⟩,⟨(R Z1119 u54 54),(R u113 Z2519 113),Z4218,(R (R Z7267 u54 54) u118 118)⟩,⟨(R u96 Z1451 96),Z3035,Z4686,(R Z7539 u82 82)⟩,⟨Z1723,Z3460,(R (R Z6815 u68 68) u83 83),(R (R (R Z7681 u54 54) u85 85) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),(R Z7697 u89 89),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1756,Z3495,(R (R Z6821 u68 68) u85 85)⟩,⟨(R (R Z643 u5 5) u9 9),Z2170,Z3859,(R Z6979 u85 85)⟩,⟨Z1148,Z2628,Z4270,(R (R Z7399 u82 82) u85 85)⟩,⟨Z1466,Z3075,Z4714,(R Z7545 u82 82)⟩⟩,⟨⟨⟨Z267,(R (R Z7760 u54 54) u118 118),Z267,Z267⟩,Z1871,Z3615,(R Z6848 u68 68)⟩,⟨(R u110 Z707 110),(R u48 Z2254 48),Z3880,(R (R (R Z7090 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1232 96),(R u49 Z2699 49),Z4366,(R Z7433 u85 85)⟩,⟨(R u32 Z1520 32),Z3147,(R (R Z6719 u68 68) u85 85),(R (R Z7577 u83 83) u85 85)⟩⟩,⟨⟨⟨Z374,(R (R Z7811 u54 54) u118 118),Z374,Z374⟩,Z1977,Z3688,(R Z6868 u68 68)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u110 Z2331 110),Z4078,(R (R Z7164 u54 54) u118 118)⟩,⟨Z1317,(R Z2862 u54 54),Z4466,(R (R Z7469 u54 54) u118 118)⟩,⟨Z1572,(R u48 (R u32 Z3274 32) 48),(R Z6754 u68 68),(R Z7608 u83 83)⟩⟩,⟨⟨(R Z510 u73 73),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3767,Z6936⟩,⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R u48 Z2405 48),Z4162,(R Z7218 u83 83)⟩,⟨(R u32 Z1418 32),Z2985,Z4594,(R (R Z7512 u82 82) u89 89)⟩,⟨(R u96 Z1643 96),Z3433,(R (R Z6803 u68 68) u82 82),(R Z7651 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1796,Z3521,(R (R Z6825 u68 68) u85 85)⟩,⟨(R (R Z666 u69 69) u73 73),(R u110 Z2181 110),Z3868,(R Z6991 u89 89)⟩,⟨Z1172,Z2672,Z4306,(R Z7404 u82 82)⟩,⟨Z1481,(R (R Z3101 u108 108) u128 128),(R (R Z6083 u54 54) u118 118),(R (R (R Z7558 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7770,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1897 u5 5) u33 33),Z3619,(R Z6854 u68 68)⟩,⟨Z724,Z2295,Z3986,(R (R (R Z7102 u54 54) u83 83) u118 118)⟩,⟨(R u96 Z1242 96),(R u113 Z2724 113),Z4402,(R Z7441 u89 89)⟩,⟨(R u32 Z1531 32),(R Z3181 u46 46),(R Z6723 u68 68),(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R (R Z7824 u54 54) u118 118),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,Z2019,Z3704,(R (R (R Z6877 u54 54) u68 68) u118 118)⟩,⟨(R u3 Z942 3),(R u112 (R u110 Z2376 110) 112),Z4102,(R Z7190 u85 85)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z2890 u104 104) u118 118) u128 128),Z4506,(R (R Z7482 u54 54) u118 118)⟩,⟨(R u32 Z1577 32),Z3318,(R Z6758 u68 68),(R Z7617 u83 83)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z2134 u73 73),Z3774,(R (R Z6948 u82 82) u89 89)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u48 Z2411 48),Z4178,(R Z7230 u85 85)⟩,⟨(R u32 Z1430 32),Z2997,Z4614,(R (R Z7521 u82 82) u89 89)⟩,⟨(R u96 Z1649 96),Z3449,(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R (R Z7662 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R Z7729 u89 89),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1818,Z3536,(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118)⟩,⟨Z676,Z2229,Z3872,(R (R Z7011 u54 54) u118 118)⟩,⟨Z1201,(R Z2676 u115 115),Z4334,(R Z7415 u83 83)⟩,⟨Z1486,Z3108,Z6347,(R (R Z7568 u83 83) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z7787 u54 54) u118 118),Z310,Z310⟩,Z1924,Z3639,(R (R (R Z6858 u54 54) u68 68) u118 118)⟩,⟨(R u75 Z761 75),Z2313,Z4014,(R Z7125 u89 89)⟩,⟨Z1255,Z2821,Z4434,(R (R Z7448 u54 54) u118 118)⟩,⟨(R u32 Z1535 32),(R u110 Z3203 110),(R Z6729 u68 68),(R Z7593 u83 83)⟩⟩,⟨⟨⟨Z472,Z7851,Z472,Z472⟩,(R (R Z2027 u104 104) u111 111),Z3716,(R (R Z6896 u54 54) u118 118)⟩,⟨Z989,(R u112 (R u110 Z2386 110) 112),Z4130,(R Z7205 u82 82)⟩,⟨Z1362,(R u113 Z2933 113),Z4530,(R (R Z7493 u82 82) u83 83)⟩,⟨(R u96 Z1601 96),Z3333,(R Z6763 u68 68),(R (R (R Z7623 u54 54) u83 83) u118 118)⟩⟩,⟨⟨(R Z590 u11 11),Z2144,Z3829,(R (R Z6959 u83 83) u85 85)⟩,⟨Z1098,(R u113 Z2510 113),Z4202,(R Z7245 u89 89)⟩,⟨(R u96 Z1445 96),(R (R Z3020 u51 51) u57 57),Z4654,(R (R (R Z7526 u54 54) u82 82) u118 118)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3455,(R (R Z6812 u68 68) u83 83),(R Z7672 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7743 u54 54) u118 118),Z247,Z247⟩,Z1847,Z3561,(R Z6840 u68 68)⟩,⟨(R Z697 u46 46),(R (R Z2236 u108 108) u111 111),Z3876,(R Z7042 u89 89)⟩,⟨(R u32 Z1215 32),(R u49 Z2692 49),Z4350,(R Z7424 u85 85)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3121,(R Z6529 u89 89),(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7801,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1948 u46 46) u54 54),Z3668,(R Z6862 u68 68)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u110 Z2327 110),Z4050,Z7149⟩,⟨Z1307,(R Z2834 u115 115),Z4450,(R (R Z7456 u54 54) u118 118)⟩,⟨(R u96 Z1556 96),Z3234,(R (R Z6750 u68 68) u82 82),(R (R (R Z7600 u54 54) u83 83) u118 118)⟩⟩,⟨⟨Z497,(R u48 Z2045 48),Z3760,(R (R Z6912 u54 54) u118 118)⟩,⟨Z993,(R u112 (R u110 Z2390 110) 112),Z4146,(R Z7212 u82 82)⟩,⟨Z1378,Z2959,Z4546,(R (R Z7500 u82 82) u83 83)⟩,⟨(R u96 Z1605 96),Z3395,(R (R (R Z6795 u68 68) u82 82) u89 89),(R Z7629 u83 83)⟩⟩,⟨⟨Z621,(R Z2159 u46 46),Z3847,(R (R (R Z6966 u54 54) u83 83) u118 118)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R u113 Z2521 113) u115 115),Z4234,(R (R Z7273 u54 54) u118 118)⟩,⟨(R u96 Z1452 96),Z3044,Z4694,(R (R (R Z7541 u54 54) u82 82) u118 118)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3488,(R (R Z6817 u68 68) u83 83),(R (R (R Z7692 u54 54) u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z68 65),(R Z7704 u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1759,Z3496,(R (R Z6822 u68 68) u85 85)⟩,⟨(R (R Z644 u5 5) u9 9),Z2171,Z3860,(R Z6981 u85 85)⟩,⟨Z1159,Z2646,Z4278,(R (R Z7400 u82 82) u89 89)⟩,⟨Z1477,Z3077,Z4722,(R (R (R Z7547 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨Z284,(R (R Z7762 u54 54) u118 118),Z284,Z284⟩,Z1873,Z3616,(R Z6849 u68 68)⟩,⟨(R u110 Z715 110),(R u48 Z2255 48),Z3881,(R (R Z7095 u83 83) u85 85)⟩,⟨(R u96 Z1235 96),(R u49 Z2700 49),Z4370,(R Z7436 u89 89)⟩,⟨(R u32 Z1521 32),Z3152,(R (R Z6720 u68 68) u89 89),(R (R Z7579 u83 83) u89 89)⟩⟩,⟨⟨⟨Z377,Z7813,Z377,Z377⟩,Z2001,Z3697,(R (R (R Z6869 u54 54) u68 68) u118 118)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2340,Z4080,(R (R Z7165 u54 54) u118 118)⟩,⟨Z1327,(R Z2864 u54 54),Z4470,Z7471⟩,⟨(R u32 Z1573 32),(R u48 (R u32 Z3280 32) 48),(R Z6755 u68 68),(R Z7609 u83 83)⟩⟩,⟨⟨(R u75 Z544 75),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3769,Z6939⟩,⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R u48 Z2406 48),Z4166,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩,⟨(R u32 Z1420 32),Z2988,Z4602,(R (R Z7514 u82 82) u89 89)⟩,⟨(R u96 Z1644 96),Z3434,(R (R Z6804 u68 68) u82 82),(R Z7652 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7717 u89 89),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R (R Z1814 u67 67) u115 115),Z3522,(R (R Z6828 u68 68) u85 85)⟩,⟨(R (R Z669 u69 69) u73 73),Z2189,Z3869,(R (R Z6996 u54 54) u118 118)⟩,⟨Z1194,Z2673,Z4314,(R (R (R Z7406 u54 54) u82 82) u118 118)⟩,⟨Z1483,(R (R Z3103 u108 108) u128 128),(R Z6181 u83 83),(R (R (R Z7560 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7774,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1920 u69 69),Z3620,(R Z6855 u68 68)⟩,⟨(R Z747 u11 11),Z2306,Z3990,(R Z7106 u83 83)⟩,⟨(R u96 Z1244 96),Z2787,Z4414,(R Z7443 u89 89)⟩,⟨(R u32 Z1532 32),(R (R Z3182 u46 46) u54 54),(R Z6724 u68 68),(R (R Z7585 u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R (R Z7825 u54 54) u118 118),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,Z2022,Z3706,(R Z6880 u68 68)⟩,⟨(R u3 Z944 3),(R u112 (R u110 Z2377 110) 112),Z4114,(R Z7191 u89 89)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R (R Z2892 u104 104) u118 118) u128 128),Z4518,Z7487⟩,⟨(R u32 Z1582 32),Z3322,(R (R (R Z6759 u54 54) u68 68) u118 118),(R (R (R Z7618 u54 54) u83 83) u118 118)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z2135 u73 73),Z3794,(R Z6949 u82 82)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u48 (R Z2471 u46 46) 48),Z4182,(R (R (R Z7233 u54 54) u85 85) u118 118)⟩,⟨(R u32 Z1431 32),Z2999,Z4618,(R Z7523 u82 82)⟩,⟨(R u96 Z1652 96),Z3451,(R (R Z6808 u68 68) u83 83),(R Z7664 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),(R Z7731 u89 89),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1831,Z3553,(R (R Z6836 u68 68) u89 89)⟩,⟨Z692,(R u75 Z2230 75),Z3873,(R (R Z7017 u54 54) u118 118)⟩,⟨(R u32 Z1203 32),(R Z2677 u115 115),Z4338,(R Z7416 u83 83)⟩,⟨Z1490,Z3109,(R (R (R Z6429 u54 54) u83 83) u118 118),(R (R Z7569 u83 83) u85 85)⟩⟩,⟨⟨⟨Z334,(R (R Z7790 u54 54) u118 118),Z334,Z334⟩,Z1925,Z3641,(R Z6859 u68 68)⟩,⟨(R u75 Z762 75),Z2314,Z4022,Z7129⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2822,Z4438,Z7452⟩,⟨(R u96 Z1546 96),(R (R Z3206 u118 118) u128 128),(R Z6730 u68 68),(R Z7595 u83 83)⟩⟩,⟨⟨Z478,(R u48 Z2032 48),Z3724,Z6902⟩,⟨Z990,(R u112 (R u110 Z2387 110) 112),Z4134,(R Z7207 u82 82)⟩,⟨Z1371,(R u113 Z2936 113),Z4534,(R (R (R (R Z7496 u54 54) u82 82) u83 83) u118 118)⟩,⟨(R u96 Z1602 96),Z3335,(R (R (R Z6788 u54 54) u68 68) u118 118),(R (R (R Z7624 u54 54) u83 83) u118 118)⟩⟩,⟨⟨Z591,Z2145,Z3830,(R Z6961 u83 83)⟩,⟨Z1101,(R u113 Z2515 113),Z4210,(R (R Z7252 u54 54) u118 118)⟩,⟨(R u96 Z1446 96),Z3031,Z4666,(R Z7528 u82 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3456,(R (R (R (R Z6813 u54 54) u68 68) u83 83) u118 118),(R (R (R Z7678 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z261,Z7747,Z261,Z261⟩,(R (R Z1865 u104 104) u108 108),Z3589,(R Z6842 u68 68)⟩,⟨Z702,(R u48 Z2243 48),Z3877,Z7045⟩,⟨(R u32 Z1216 32),(R u49 Z2693 49),Z4354,(R Z7427 u85 85)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z3130 u57 57),Z6645,(R (R Z7574 u83 83) u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7806,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u110 Z1955 110),Z3670,(R Z6863 u68 68)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u110 Z2328 110),Z4058,Z7150⟩,⟨Z1310,(R Z2835 u115 115),Z4454,Z7460⟩,⟨(R u96 Z1557 96),Z3235,(R (R Z6751 u68 68) u83 83),(R Z7604 u83 83)⟩⟩,⟨⟨Z501,(R u48 Z2050 48),Z3763,Z6916⟩,⟨Z999,(R u110 Z2399 110),Z4150,(R Z7214 u82 82)⟩,⟨(R (R Z1408 u83 83) u89 89),Z2965,Z4550,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨(R u96 Z1606 96),Z3397,(R (R Z6796 u68 68) u82 82),(R (R Z7633 u85 85) u89 89)⟩⟩,⟨⟨Z622,(R u110 Z2167 110),Z3848,(R Z6970 u83 83)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u113 Z2550 113),Z4246,(R (R Z7284 u54 54) u118 118)⟩,⟨(R u96 Z1456 96),(R Z3049 u115 115),Z4698,(R Z7542 u82 82)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3489,(R (R (R Z6818 u68 68) u85 85) u89 89),(R Z7693 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14476 ok14476)
