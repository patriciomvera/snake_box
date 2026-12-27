import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36499 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3260771) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 6715389547731715719196) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 1157560353694859278) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523472943) (lf 9002704740385986658318) (lf 8523472943) (lf 8523472943))) (node (node (lf 774704907479523460) (lf 711652308504789016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 9150566932148176764958) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157560355171254308) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125068344) (lf 1098989367538040852) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 30238650343447) (lf 1080962874132160564) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 9371864823832450269238) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 891787497707831304) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 9076707896060143026202) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 9371927853336512643088) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 9372063014101892137072) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 747674506507763724) (lf 6375989279) (lf 6375989279)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 12483674284) (lf 8855256896282189807644) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300615) (lf 135250735710228) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 7453376396575170412558) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 819740898585133084) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9372026947921477763116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 909835987185123398) (lf 14832804051) (lf 14832804051)) (node (lf 139105067032763) (lf 747687700647411734) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107194376) (lf 1135019264605519939) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 9372062982216054931510) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 9076491713382424199176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 9002902910864219226148) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 7895918115857467949080) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757849154) (lf 747672313591545864) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 729121) (lf 7453223273088327909388) (lf 729121) (lf 729121)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 141301337702422) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863572) (lf 108856348950548) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 927837191354318991) (lf 927828389891956766) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682408119) (lf 9371873826633658515502) (lf 135252682408119) (lf 135252682408119)) (node (lf 103366625961301253300994070) (lf 1107996569813041226) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606975708) (lf 1107994367903711254) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50031738707979) (lf 5829855753602429288464) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 9372080998813587701818) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 7748524298456525225992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 9076689888258703278118) (lf 3162391) (lf 3162391))) (node (node (lf 1319065) (lf 7600878297068635340824) (lf 1319065) (lf 1319065)) (node (lf 1477229061658451976) (lf 141296639590412) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 7748542315054057996300) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195211))) (node (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 8043600158137004769310) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1107974029354909722) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 909817289648668692) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697043081) (lf 954857684640227372) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622761) (lf 7822347327737772490804) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951430) (lf 7748263089678137262088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056895) (lf 9002749782979330211866) (lf 1056895) (lf 1056895))) (node (node (lf 981871590655615122) (lf 8043492064049366286352) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 9371909873022863589454) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 7453124193896525578252) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 9002956972751445442630) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 9372080980121890029592) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500821782594) (lf 88520215658510) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 16711753897) (lf 1098956382188765198) (lf 16711753897) (lf 16711753897)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 6862972507520915324956) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 17247158292) (lf 1695823) (lf 1695823)) (node (lf 201219084238894) (lf 7305649321597894688782) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 918828892453707908) (lf 837753098071392280) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557072917) (lf 9372080983420424912926) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 1157536166049300518) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 1108000964973576212) (lf 16712130745) (lf 16712130745))) (node (node (lf 1252030385236410391) (lf 1080963973643788342) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1125974681820758024) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 9224317877447106904090) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615939724) (lf 6346382606463792283672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295834757) (lf 88521021857818) (lf 14295834757) (lf 14295834757)) (node (lf 17114587355) (lf 1098955282677153804) (lf 17114587355) (lf 17114587355)) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3228023) (lf 22541666230281) (lf 22541666230281)) (node (lf 1523886) (lf 7896044218846057807900) (lf 1523886) (lf 1523886)) (node (lf 113813078204559) (lf 141297579147286) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 9224263827654508593166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365063) (lf 927827290380328988) (lf 87420906365063) (lf 87420906365063)) (node (lf 7986421815) (lf 9297969756748374245422) (lf 7986421815) (lf 7986421815)) (node (lf 16443482325) (lf 945864784204152902) (lf 16443482325) (lf 16443482325)) (node (lf 1144052860663513274) (lf 1098968476816801814) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 972878685320454280) (lf 1080977167783411779) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 9371864826031473524794) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 7453223270889304653832) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 9002920925262728740900) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187406) (lf 6715371531134182948888) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127008023109831) (lf 909815644542287880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 9224110704167666089996) (lf 1827025) (lf 1827025)) (lf 3473729))) (node (node (node (lf 7379382255801213173892) (lf 3309947) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 8043537107742221467678) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 141303753916438) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 135247849242644) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 26939175854093) (lf 1080950779504255006) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 9372026949020989390894) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1098993768604794962) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609204125884) (lf 1107996566926999574) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10404369013426501148682) (lf 7895891089861657165840) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819292335) (lf 9371909871923351961676) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 9002920909869565952008) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 9076707902657212792870) (lf 3326231) (lf 3326231))) (node (node (lf 1315079681447624741) (lf 7527109335172172431384) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512009) (lf 747686058225090572) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 9002956940865608237068) (lf 2023655) (lf 2023655)) (lf 3440973))) (node (node (node (lf 24740957921293) (lf 756683906732064784) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157712302146) (lf 747687708901818404) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204310323415) (lf 891803990382395412) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7674638256168252850312) (lf 1144008871808360492) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 8043744285419708792884) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 639585915353808904) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 7453232287984164061210) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 7600869285471334072336) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9298276019115222040654) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 76967290503180) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 9224480031222948347974) (lf 3490079) (lf 3490079))) (node (node (lf 161631833538599) (lf 6715326497336932417564) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416455883) (lf 725164211931660302) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354878521512) (lf 738668406630432782) (lf 136354878521512) (lf 136354878521512)) (lf 3490139)))) (node (node (node (node (lf 1122437) (lf 3162479) (lf 1122437) (lf 1122437)) (node (lf 12416524455) (lf 7822230220953321111580) (lf 12416524455) (lf 12416524455)) (node (lf 5302214727) (lf 91270269943828) (lf 5302214727) (lf 5302214727)) (node (lf 140753663295664) (lf 9076536752677232869390) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 25839664226315) (lf 1080947480969371672) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 8043618178033072422952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 1157559255793827878) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 738675003700232214) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 954865381221621818) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 8855401025763917086774) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 909801896485765128) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870935) (lf 7895909108658213191704) (lf 34636696870935) (lf 34636696870935)) (node (lf 13691846788) (lf 1157503178686709768) (lf 13691846788) (lf 13691846788)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111)) (lf 3277107))) (node (node (node (lf 1188972293469110281) (lf 3342711) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3020201997) (lf 9297996768450533867548) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 141298384551958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 9002956941965119864846) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113811198713999) (lf 1080949679992627228) (lf 113811198713999) (lf 113811198713999)) (node (lf 7986405415) (lf 9150404811357684154414) (lf 7986405415) (lf 7986405415)) (node (lf 48934106488855) (lf 1157559257941311558) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 909818389160312854) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 1144030862041055299) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371873833230728282170) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 9224110701968642834440) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457297) (lf 9076743930354720194596) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609742) (lf 7527055291976643887128) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1035941177416278150) (lf 1107974028146950152) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1810641) (lf 9002758782482003574796) (lf 1810641) (lf 1810641)) (lf 3211591))) (node (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105872015) (lf 7895990176750040891422) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 747686059164614682) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 891797393312530452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82208726765350394861289480) (lf 774711499381112872) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7527091336166825705524) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 1126015366369067090) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186634616894) (lf 1126015363751493654) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102814874558611) (lf 6641530507245635469328) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 9372062994310682837068) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 9076743914961557405704) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 9224317884044176670758) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 9298077831044803428376) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712329) (lf 909804099200434188) (lf 1712329) (lf 1712329)) (node (lf 16577781927) (lf 9224479999337111142412) (lf 16577781927) (lf 16577781927)) (lf 3227987))) (node (node (node (lf 9887652997286160605194) (lf 918813493921603600) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879653521) (lf 8043699237328807100446) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 1157533966891794468) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968232630) (lf 1107976775717404692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29139004497941) (lf 1135002771931029550) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254890043) (lf 9372080995515052818484) (lf 8254890043) (lf 8254890043)) (node (lf 5973385241) (lf 7305550239107557474312) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 9224119719063502241818) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 7896026197850478526480) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 9372081013107238862932) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 891789696731086860) (lf 6376087639) (lf 6376087639)) (node (lf 3260709) (lf 9076897073632771997770) (lf 3260709) (lf 3260709))) (node (node (lf 819750800968704134) (lf 8043492070646436053020) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14631420107) (lf 891801246435426318) (lf 14631420107) (lf 14631420107)) (node (lf 7583932461) (lf 1098956382188781582) (lf 7583932461) (lf 7583932461)) (lf 3440993)))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 11342749833) (lf 6863008536317934354460) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 111061479538708) (lf 6375989319) (lf 6375989319)) (node (lf 16846348531) (lf 7748380186566983991310) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863553039) (lf 756690503801831452) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 9371765739143089799212) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 1125991177113255974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702429936701104218) (lf 945840589646282774) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 31337759285257) (lf 981894675969933379) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 9150666024534118629430) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 6125012661583527231496) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260681) (lf 9076545771971115532324) (lf 3260681) (lf 3260681))) (node (node (lf 52231030431771) (lf 6641539518842936737816) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 693629111620550664) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 9076491715581447454732) (lf 778329) (lf 778329)) (lf 3359031))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 12684992677) (lf 9371864809538799108124) (lf 12684992677) (lf 12684992677)) (node (lf 999912930287337614) (lf 141300532297750) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028053) (lf 9224480000436622770190) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113811198828687) (lf 783713201077731358) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9371864819434403758126) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 1157562556476244038) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566525) (lf 1125991174495322134) (lf 8389566525) (lf 8389566525))) (node (node (lf 50031738724379) (lf 1135026961187029059) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 9002758780282980319240) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227925) (lf 9224480012531250675748) (lf 3227925) (lf 3227925))) (node (node (lf 270361) (lf 7600869289869380583448) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 1157503178955145228) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105561) (lf 7748524300655548481548) (lf 2105561) (lf 2105561)) (lf 3342663))) (node (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 7896017198347805163550) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 945844442769276954) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 1107970178647539732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849055752) (lf 810742495423397932) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 999917878962176198) (lf 1157562559697469558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445881521099733975230) (lf 6125057707475405668378) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120407194820755) (lf 6346391609265000529936) (lf 120407194820755) (lf 120407194820755)) (node (lf 499761) (lf 8043744299713359953998) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 5682236762817187397644) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 7748542346939895201862) (lf 3293467) (lf 3293467))) (node (node (lf 94569275629700) (lf 8043744270026546003992) (lf 94569275629700) (lf 94569275629700)) (node (lf 1646729) (lf 1157559254048997388) (lf 1646729) (lf 1646729)) (node (lf 15503794345) (lf 747675606019375118) (lf 15503794345) (lf 15503794345)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 1116971880478695440) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171806260) (lf 8043735266125826129950) (lf 168229171806260) (lf 168229171806260)) (node (lf 133605361377491) (lf 1157536165915082788) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1098987168514752532) (lf 2039929) (lf 2039929))) (node (node (lf 1243022086335823893) (lf 918833285130903604) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107355) (lf 9297996782744185028662) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 74768267247624) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 9076689881661633511450) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 9371864802941729341456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 9298239996915272777818) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1107962482066096140) (lf 6376054863) (lf 6376054863)) (lf 3211559)) (node (node (lf 1035927981531652230) (lf 9371657643955939688476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432139) (lf 945844441963970574) (lf 14027432139) (lf 14027432139)) (node (lf 200119438377004) (lf 6125012664882062114830) (lf 200119438377004) (lf 200119438377004)) (lf 3539297))))) (node (node (node (node (node (lf 17314627594) (lf 3309923) (lf 17314627594) (lf 17314627594)) (node (lf 10920724719606218145800) (lf 6862963500321660567580) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027432077) (lf 1125988427059118094) (lf 14027432077) (lf 14027432077)) (node (lf 201219084517454) (lf 9076491716680959082510) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 918820095555379332) (lf 783709902542848024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825639445) (lf 9298140884738121613342) (lf 3825639445) (lf 3825639445)) (node (lf 1089988771796639890) (lf 891803996489564198) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130805) (lf 1107996566926999572) (lf 16712130805) (lf 16712130805))) (node (node (lf 47830836387863) (lf 1135006070465912884) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 7896134305132256542774) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 909801896485748744) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 9224281848650087874586) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 9372026932528314974224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 680003) (lf 9372081028500401651824) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 891789696731103244) (lf 8523603999) (lf 8523603999)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 12483674284) (lf 9371765730346996776988) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300559) (lf 141303753916436) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 7748524301755060109326) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593097067841052682) (lf 837755297094647836) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 909835985037639750) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578660539) (lf 891802890870751254) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101165808427144) (lf 1144026463994478659) (lf 101165808427144) (lf 101165808427144)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 9224065665972369047560) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 9076689887159191650340) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614550765582) (lf 8043492068447412797464) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 1157516372826439688) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7748371178268217606156) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 9371927859933582409756) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 134151224066070) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 111055640641556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 927837191354310790) (lf 954849988058832926) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135252279746726) (lf 9150548926545760272430) (lf 135252279746726) (lf 135252279746726)) (node (lf 103367511432038939215151126) (lf 1157560357721391178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606975676) (lf 1126008766681628694) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10404224882845128286218) (lf 6420151563962208682000) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 9076689871766028861448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 9224263840848648126502) (lf 3211543) (lf 3211543))) (node (node (lf 1319057) (lf 7896026202248525037592) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 725164211797442572) (lf 14027399367) (lf 14027399367)) (node (lf 2900034) (lf 9002920912068589207564) (lf 2900034) (lf 2900034)) (lf 3244363))) (node (node (node (lf 24740152582155) (lf 684626312694005776) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702701) (lf 9371765731446508404766) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 1157560354500165658) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 945846087204503572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6493974569610265067656) (lf 963864884029186092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 9150512901047276126260) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 9076428662987640897544) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 9076536759274302636058) (lf 1056893) (lf 1056893))) (node (node (lf 981886983952629915) (lf 6420223621556246741008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 9298140911126400680014) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 7748272099076415275020) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 9076743949046417866822) (lf 3490077) (lf 3490077))) (node (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12175202411205714526218) (lf 141296773791758) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136355549855944) (lf 1107963581577723918) (lf 136355549855944) (lf 136355549855944)) (lf 3424599)))) (node (node (node (node (lf 9798992004) (lf 3244397) (lf 9798992004) (lf 9798992004)) (node (lf 92919941079177) (lf 7600842270470639566876) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 88521021014036) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 7453223274187839537166) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582788) (lf 927825091357073432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7852171301) (lf 7379481348182792060968) (lf 7852171301) (lf 7852171301)) (node (lf 48933972369429) (lf 945847192018108454) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114393) (lf 1126015363751493652) (lf 16712114393) (lf 16712114393))) (node (node (lf 1252047977422454807) (lf 1116992771199623222) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124085) (lf 9298086854736732602422) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 693629111150755848) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 9076897047244492931098) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853224588) (lf 6715317487938654404632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14295867525) (lf 141303619682337) (lf 14295867525) (lf 14295867525)) (node (lf 14967070879) (lf 1107962482066112524) (lf 14967070879) (lf 14967070879)) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 90170758299670) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768820) (lf 7748542316153569624078) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 96216999387271) (lf 954848888547205148) (lf 96216999387271) (lf 96216999387271)) (node (lf 4228309031) (lf 9371756733043346669614) (lf 4228309031) (lf 4228309031)) (node (lf 1098999269854716114) (lf 945864782056669254) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052860663316666) (lf 1107975676205760534) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972878685320454280) (lf 1135020364117164099) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 7896134307331279798330) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 7748371176069194350600) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 9076707901557701165092) (lf 3375377) (lf 3375377))) (node (node (lf 999887088878043278) (lf 7895963151853741735960) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 118211393151111) (lf 945844441561317384) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 7305658327697637818380) (lf 2105567) (lf 2105567)) (lf 3506497))) (node (node (node (lf 7379454313395251101828) (lf 3342715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226791) (lf 6862963501421172195358) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 137449758998550) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 137447140933652) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1116979577060089886) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 9298276001523035996206) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1157559258746617938) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089087) (lf 1126010965704917014) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 8043465042451602014224) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 9371927886321861476428) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 9076707886164538376200) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 9224281855247157641254) (lf 3408153) (lf 3408153))) (node (node (lf 160531650773029) (lf 8043618169236979400728) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027399367) (lf 891801246301208588) (lf 14027399367) (lf 14027399367)) (node (lf 1892551) (lf 9076743917160580661260) (lf 1892551) (lf 1892551)) (lf 3457359))) (node (node (node (lf 42333143965709) (lf 774698305241579536) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 9297996769550045495326) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846519874) (lf 891802890870751265) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310323383) (lf 909818389160312852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674638256168252833928) (lf 819750794189783086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 9298122882434240004148) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 5682236760618164142088) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 7748380193164053757978) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 7822230214356251344912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9372062995410194464846) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 693631310173995020) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 9002956974950468698186) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 6862900449926877265948) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593524939) (lf 738678859104550926) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549610152) (lf 747675606019391502) (lf 136355549610152) (lf 136355549610152)) (lf 3318163)))) (node (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 8043591149838238384156) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 141298384551956) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 9224110705267177717774) (lf 16577896691) (lf 16577896691))) (node (node (lf 43431850270731) (lf 1134990677303123992) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025317) (lf 9371864816135868874792) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 1107976778603741222) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827377979451) (lf 747682203089190934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 981886979388497978) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 945830694041600008) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 7453232293481722200100) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915351) (lf 8043483061248158040088) (lf 52228882915351) (lf 52228882915351)) (node (lf 14228717700) (lf 141296371138568) (lf 14228717700) (lf 14228717700)) (node (lf 17114587343) (lf 7453178237092054122508) (lf 17114587343) (lf 17114587343)) (lf 3309875))) (node (node (node (lf 1188989885655154697) (lf 3375481) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11068316686594672459788) (lf 9371783744745506291740) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 936862535504150670) (lf 108856349040662) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641320661) (lf 9076743918260092289038) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 1116978477548462108) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986405399) (lf 8043618181331607306286) (lf 7986405399) (lf 7986405399)) (node (lf 52232641470535) (lf 1107994370789785670) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615733) (lf 945847186716147734) (lf 8389615733) (lf 8389615733))) (node (node (lf 50029859676187) (lf 1080981565829988419) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 8043735281518988918842) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490065) (lf 9224317882944665042980) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 7895990173451506008088) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 1125988426656464904) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105565) (lf 9076545758776975998988) (lf 2105565) (lf 2105565)) (lf 3227975))) (node (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 6715425577628246376478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 1157516374034399258) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 909811792090447892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907356971112272592904) (lf 918826688061136936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 7896026217641687826484) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1157562557281550418) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310257855) (lf 1108019656671526934) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 6715317483540607893520) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9076897037348888281096) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 9076897053841562697766) (lf 3162395) (lf 3162395))) (node (node (lf 95119098552453) (lf 9371864807339775852568) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027399305) (lf 945844441829752844) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 78066802130958) (lf 15503777959) (lf 15503777959)) (lf 3277139))) (node (node (node (lf 9887797121270329483274) (lf 954842291477438480) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 7896134291938117009438) (lf 16174686377) (lf 16174686377)) (node (lf 133605361361107) (lf 909817289648668705) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 1125991174495322132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 819754092724666420) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254906427) (lf 7896044233139708969014) (lf 8254906427) (lf 8254906427)) (node (lf 8120901705) (lf 7453124191697502322696) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 8043600150440423374864) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 9150666042126304673878) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 909804095509004300) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 9224480033421971603530) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981531660455) (lf 8855148809891132719132) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1679437) (lf 1157533965415399438) (lf 1679437) (lf 1679437)) (node (lf 8389238829) (lf 1107963581577740302) (lf 8389238829) (lf 8389238829)) (lf 3473761)))) (node (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 11879653513) (lf 7527091322972686172188) (lf 11879653513) (lf 11879653513)) (node (lf 52232104501263) (lf 141300800765972) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880275) (lf 9002758783581515202574) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 774704902311346204) (lf 25840603750411) (lf 25840603750411)) (node (lf 134153036562613) (lf 8043618180232095678508) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544308438262711230484) (lf 1125991174965772326) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1702428837122097210) (lf 1098962979258581014) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 48929945329673) (lf 1135017065582231619) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107741) (lf 9298239977124063477814) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 7305604282303086018568) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 9224119724561060380708) (lf 3178765) (lf 3178765))) (node (node (lf 52228882882575) (lf 6715326495137909162008) (lf 52228882882575) (lf 52228882882575)) (node (lf 12027664488512367419458) (lf 725164211529007112) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778321) (lf 9224065668171392303116) (lf 778321) (lf 778321)) (lf 3522871))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611185293) (lf 8043744272225569259548) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 111061479538710) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 84664140349460) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 783713206245908614) (lf 810734798842003486) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 7896134300734210031662) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 945866983227408458) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 909835981346619414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673615371) (lf 1135039055815114819) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341879) (lf 9298140900131284402234) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 9076545756577952743432) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277077) (lf 7453376409769309945894) (lf 3277077) (lf 3277077))) (node (node (lf 270353) (lf 7896017195049270280216) (lf 270353) (lf 270353)) (node (lf 1477229061658452038) (lf 88520081440780) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1777825) (lf 9002902897670079692812) (lf 1777825) (lf 1777825)) (lf 3424585))) (node (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 3288702993) (lf 8043591150937750011934) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1157540563290570778) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672243) (lf 1125984577425457172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 79724190736521) (lf 837764093187670060) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7822257255745224917044) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 6051162634893771505672) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153061709118423230) (lf 7305649328194964455450) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073901723) (lf 6715326490739862650896) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056817) (lf 8855401038958056620110) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 6051171644292049518604) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 9002920943954426413126) (lf 3375389) (lf 3375389))) (node (node (lf 98967322140804) (lf 9371909843336049639448) (lf 98967322140804) (lf 98967322140804)) (node (lf 1663051) (lf 1107974028415385612) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 891790796242714638) (lf 16712081609) (lf 16712081609)) (lf 3424597))) (node (node (node (lf 95118293049477) (lf 1134986279256612880) (lf 95118293049477) (lf 95118293049477)) (node (lf 20535754804) (lf 8043744273325080887326) (lf 20535754804) (lf 20535754804)) (node (lf 120410953375891) (lf 945846092506480676) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393817) (lf 1107994367903711252) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1243039678521868309) (lf 927840484519862324) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16845873339) (lf 8043681236124437119030) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 693629111150739464) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 9224263834251578359834) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 9150512881256066826256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 9372026973210245202010) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1125976880844013580) (lf 8523604055) (lf 8523604055)) (lf 3227943)) (node (node (lf 1384489) (lf 6641584557038233780252) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1157540562485264398) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751503) (lf 7305604285601620901902) (lf 8523751503) (lf 8523751503)) (lf 3162467))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218129416) (lf 7895981168451274506268) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14832738445) (lf 1157562552718147598) (lf 14832738445) (lf 14832738445)) (node (lf 201219084517422) (lf 9224065669270903930894) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 918828891648401540) (lf 810731500307120152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094074917) (lf 9371927861033094037534) (lf 4094074917) (lf 4094074917)) (node (lf 1089990970819895442) (lf 1157533967026012198) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775554777) (lf 1126010965704917012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 47832447000599) (lf 1144013269854871604) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 8043708257722201391158) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 945830694041583624) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 9002956948562189631514) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 9372080975723843518480) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295867593) (lf 9372081032898448162936) (lf 14295867593) (lf 14295867593)) (node (lf 14967070935) (lf 909804095509020684) (lf 14967070935) (lf 14967070935)) (lf 3457321))) (node (node (node (lf 891803995215036551) (lf 3342709) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1425580) (lf 7379535384781250838556) (lf 1425580) (lf 1425580)) (node (lf 114912858267791) (lf 137449758998548) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 9002902898769591320590) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593105863934074890) (lf 900805692213452828) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655847) (lf 9372080991117006307372) (lf 3825655847) (lf 3825655847)) (node (lf 16443416787) (lf 1157536168196784198) (lf 16443416787) (lf 16443416787)) (node (lf 138005018534075) (lf 909817289648668694) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118757994471560) (lf 954876376337989699) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 6125057697579801018376) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 9224263839749136498724) (lf 3162383) (lf 3162383))) (node (node (lf 122606218076303) (lf 6420223625954293252120) (lf 122606218076303) (lf 122606218076303)) (node (lf 113812943986823) (lf 891801246032773128) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 9002749775282748817420) (lf 1827037) (lf 1827037)) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243471) (lf 9372026939125384740892) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 141303619682326) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004367540) (lf 115454224023572) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1187857) (lf 963857187447791646) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 9371909855430677545006) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215052822) (lf 1126010968322555978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513900345000124) (lf 945866977925742614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404368998033204142090) (lf 6641512492847125954576) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325087) (lf 9372081006510169096264) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 9224263824355973709832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 7748542329347709157414) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8043600154838469885976) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 738678858970333196) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 9076707888363561631756) (lf 1990887) (lf 1990887)) (lf 3293515))) (node (node (node (lf 24740957888523) (lf 702640711203520528) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 12470404365078758056002) (lf 1125988427864424474) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204310421719) (lf 1107975676205760532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7674566190327676371080) (lf 1080958476085649452) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9298086853637220974644) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 9224002615577585745928) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 9224110711864247484442) (lf 1056889) (lf 1056889))) (node (node (lf 981886983818403986) (lf 6715398548333900709904) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564833) (lf 9371927887421373104206) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 9002650696090946486284) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 9224317901636362715206) (lf 3359007) (lf 3359007))) (node (node (lf 161631296618535) (lf 6420178592157042720796) (lf 161631296618535) (lf 161631296618535)) (node (lf 12175256454401242972170) (lf 88520215674894) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136355549855912) (lf 1125977980355641358) (lf 136355549855912) (lf 136355549855912)) (lf 3473751)))) (node (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 6862999529118679597084) (lf 11342766245) (lf 11342766245)) (node (lf 5436465227) (lf 141297579147284) (lf 5436465227) (lf 5436465227)) (node (lf 925777) (lf 7748371179367729233934) (lf 925777) (lf 925777))) (node (node (lf 1171471) (lf 963853888912908312) (lf 1171471) (lf 1171471)) (node (lf 7852171285) (lf 7822230227550390878248) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045651) (lf 1157540564095877158) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812229816) (lf 1108019656671526932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047979033067543) (lf 1135007169977540662) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 738665108095549448) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 9224470999834437779482) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 1302559) (lf 1302559)) (node (lf 14228750536) (lf 1157502079175065608) (lf 14228750536) (lf 14228750536)) (node (lf 14967038159) (lf 6051225687487578062860) (lf 14967038159) (lf 14967038159)) (lf 3195187))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702989) (lf 8855274910680699322396) (lf 3288702989) (lf 3288702989)) (node (lf 122609439662223) (lf 141298250317846) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 9002920913168100835342) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113809185431687) (lf 963856087936163868) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986470967) (lf 7600878309163263246382) (lf 7986470967) (lf 7986470967)) (node (lf 1761367) (lf 1157540566243360838) (lf 1761367) (lf 1761367)) (node (lf 1135045111048782010) (lf 1125990074983677974) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1269787) (lf 1144027563506122819) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 8043708259921224646714) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 9002749773083725561864) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 9224281854147646013476) (lf 3408145) (lf 3408145))) (node (node (lf 999903581619609754) (lf 8043555118842196099096) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1035945575865450695) (lf 1157540562082611208) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1826977) (lf 7453232280287582666764) (lf 1826977) (lf 1826977)) (lf 3522881))) (node (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419407) (lf 8043555122140730982430) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 141304022384662) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 738675003700232212) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175837705) (lf 1134993975838007326) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 9372062977818008420398) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1108000967859552338) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523833463) (lf 1098993765584617494) (lf 8523833463) (lf 8523833463))) (node (node (lf 102815008792731) (lf 5829873768000938803216) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 9224281838754483224584) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 9002956955159259398182) (lf 3424537) (lf 3424537))) (node (node (lf 160532187643941) (lf 8043681219631762702360) (lf 160532187643941) (lf 160532187643941)) (node (lf 14564270279) (lf 909804095509110796) (lf 14564270279) (lf 14564270279)) (node (lf 1892519) (lf 9224317869750525509644) (lf 1892519) (lf 1892519)) (lf 3162451))) (node (node (node (lf 42334217707533) (lf 783705504496336912) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 9371783745845017919518) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 891802896977936420) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 945847186716147732) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14161240211) (lf 918829986596020270) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 6051171642093026263048) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 9002758790178584969242) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025429) (lf 7896017190651223769104) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 9372081009808703979598) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 738667307118788620) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 9076743951245441122378) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196615) (lf 7822131141761518780444) (lf 96218610196615) (lf 96218610196615)) (node (lf 13826097355) (lf 747686058359308302) (lf 13826097355) (lf 13826097355)) (node (lf 8389533773) (lf 909805195020648462) (lf 8389533773) (lf 8389533773)) (lf 3375457)))) (node (node (node (node (lf 1155205) (lf 3244399) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 9297969746852769595420) (lf 11879653541) (lf 11879653541)) (node (lf 6375989323) (lf 108862456250388) (lf 6375989323) (lf 6375989323)) (node (lf 16846332147) (lf 7305658328797149446158) (lf 16846332147) (lf 16846332147))) (node (node (lf 25840603766799) (lf 1143997876692082712) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 9372026945722454507560) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262711230546) (lf 1157560355305472038) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727731871803) (lf 891797393312530454) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 48929945346069) (lf 1116994970222878778) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107765) (lf 9371909859828724056118) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 1107960283042856968) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 7748380198661611896868) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 6198817661073102192664) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228750468) (lf 88519813021704) (lf 14228750468) (lf 14228750468)) (node (lf 14966972575) (lf 7748326142271943819276) (lf 14966972575) (lf 14966972575)) (lf 3326259))) (node (node (node (lf 1188989886728962057) (lf 3408249) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686309) (lf 8043681221830785957916) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378728590) (lf 108862456250390) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664576213) (lf 9224317870850037137422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124955783) (lf 1134992876326379548) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633159703) (lf 9297996778346138517550) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 1157560357452955718) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389615709) (lf 1098969576328445974) (lf 8389615709) (lf 8389615709))) (node (node (lf 32437539397643) (lf 1135024762163740739) (lf 32437539397643) (lf 32437539397643)) (node (lf 8523341883) (lf 8043744288718243676218) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 7453232278088559411208) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522833) (lf 9076897052742051069988) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 6715425574329711493144) (lf 270367) (lf 270367)) (node (lf 1035945575865442438) (lf 1157562552315494408) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1810593) (lf 9224119711366920847372) (lf 1810593) (lf 1810593)) (lf 3260743))) (node (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 7600869293167915466782) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 891801247240732698) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 945840589646282772) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907429036952849072140) (lf 1134999473396146216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8855256909476329340980) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 1157560360539963508) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061709118619870) (lf 1126034055449444374) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120409073885339) (lf 6862891436130552741904) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 9150539936938691559502) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 9224479997138087886856) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 9224471006431507546150) (lf 3244315) (lf 3244315))) (node (node (lf 810742502202318980) (lf 7896134288639582126104) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1777865) (lf 1157540562351046668) (lf 1777865) (lf 1777865)) (node (lf 16175128777) (lf 693632409685622798) (lf 16175128777) (lf 16175128777)) (lf 3293523))) (node (node (node (lf 9887797121271134789642) (lf 981863889644314640) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16174686353) (lf 9150512888952648220702) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 909817295487451172) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957162926262) (lf 909835981346619412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801155093) (lf 837768491234181172) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873627) (lf 8043618185729653817398) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 9002650693891923230728) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 7748524308352129875994) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 9371765723749927010320) (lf 33537050976269) (lf 33537050976269)) (node (lf 2105529) (lf 9372026971011221946454) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 945832893064839180) (lf 8523604059) (lf 8523604059)) (node (lf 3326245) (lf 9076897078030818508882) (lf 3326245) (lf 3326245))) (node (node (lf 1035923583082487942) (lf 9150296715071022415900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996941) (lf 909815644944941070) (lf 5167996941) (lf 5167996941)) (node (lf 200119438671948) (lf 1125977980355657742) (lf 200119438671948) (lf 200119438671948)) (lf 3490145)))) (node (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 7896026204447548293148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181903) (lf 115459526115348) (lf 5302181903) (lf 5302181903)) (node (lf 16846315731) (lf 9076545759876487626766) (lf 16846315731) (lf 16846315731))) (node (node (lf 43432789794827) (lf 783712101566103580) (lf 43432789794827) (lf 43432789794827)) (node (lf 134152768102564) (lf 9371864818334892130348) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564368595) (lf 1157562554328760358) (lf 14564368595) (lf 14564368595)) (node (lf 1702429936633724986) (lf 1107970178647539734) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107210772) (lf 1144024264971190339) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 9372026953419035902006) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 7453178234893030866952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 7453376408669798318116) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431767) (lf 6862900447727854010392) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468216364308684866) (lf 693629118063001608) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 761945) (lf 6125057699778824273932) (lf 761945) (lf 761945)) (lf 3359035))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684992653) (lf 8855419025868775440412) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 141300800765974) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 90162369576980) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927828394321764486) (lf 819741998096760862) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 104465954168998) (lf 9150512897748741242926) (lf 104465954168998) (lf 104465954168998)) (node (lf 65426780905495) (lf 1098989370558283850) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245789) (lf 945864778902454294) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50029859659787) (lf 1144046255204073539) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228243487) (lf 9371927876426256826426) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 9224119709167897591816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293461) (lf 7748524314949199642662) (lf 3293461) (lf 3293461))) (node (node (lf 1319071) (lf 8043591147639215128600) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039095304) (lf 141296639574028) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 9076689873965052117004) (lf 2105553) (lf 2105553)) (lf 3457353))) (node (node (node (lf 5033385995) (lf 3441023) (lf 5033385995) (lf 5033385995)) (node (lf 3288670225) (lf 7600878300367170224158) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1098966830100152346) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 747687700647411732) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 114908697059469) (lf 918828887084392492) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270019068102) (lf 6124949611188743929864) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061708849987774) (lf 7453223280784909303834) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073868947) (lf 7600770206279531741200) (lf 120409073868947) (lf 120409073868947)) (node (lf 96718788214909369626001440) (lf 9150548944137946316878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 6124958620587021942796) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 9076707920249398837318) (lf 3391773) (lf 3391773))) (node (node (lf 98967590576260) (lf 9371927857734559154200) (lf 98967590576260) (lf 98967590576260)) (node (lf 43435877294091) (lf 1125988426924900364) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712081577) (lf 909805195020632078) (lf 16712081577) (lf 16712081577)) (lf 3539285))) (node (node (node (lf 112710479093893) (lf 1143993478645571600) (lf 112710479093893) (lf 112710479093893)) (node (lf 20535787572) (lf 9371909846634584522782) (lf 20535787572) (lf 20535787572)) (node (lf 133605361344659) (lf 945846090358997028) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 1126008766681628692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243039680132481045) (lf 954862082686738484) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001394393243) (lf 9371846809433940754486) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 738665108095533064) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 7748542322750639390746) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 9371873810140984098832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 9372081016405773746266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 693631310174011404) (lf 6376054815) (lf 6376054815)) (lf 3260711)) (node (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738507) (lf 1098966829294845966) (lf 14832738507) (lf 14832738507)) (node (lf 8523751471) (lf 7453178238191565750286) (lf 8523751471) (lf 8523751471)) (lf 3195235))))) (node (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 8043555121041219354652) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280989769868) (lf 10804707348) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 201218144714798) (lf 6125057700878335901710) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 918828892453732493) (lf 819738699561877528) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074901) (lf 9372026940224896368670) (lf 4094074901) (lf 4094074901)) (node (lf 1089990970954113170) (lf 909818394999078950) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130777) (lf 1098993765584617492) (lf 16712130777) (lf 16712130777))) (node (node (lf 47832447049751) (lf 963870381587324982) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 8855364996966898057270) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 1107960283042840584) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 9076743924857162055706) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224602) (lf 5829873772398985314328) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13758963845) (lf 10805583894) (lf 13758963845) (lf 13758963845)) (node (lf 14967070927) (lf 945832893064855564) (lf 14967070927) (lf 14967070927)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3211639) (lf 1122313) (lf 1122313)) (node (lf 1523884) (lf 7822257242551085383708) (lf 1523884) (lf 1523884)) (node (lf 122609439695047) (lf 88521021014038) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9076689875064563744782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593105864873598986) (lf 918820090991370268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655831) (lf 8043591159733843034158) (lf 3825655831) (lf 3825655831)) (node (lf 16443449557) (lf 945864778902454305) (lf 16443449557) (lf 16443449557)) (node (lf 1144052860663513306) (lf 945846087204503574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 118759605141657) (lf 963883575726948419) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 7305649318299359805448) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 7748542328248197529636) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592731) (lf 6641584554839210524696) (lf 122608365592731) (lf 122608365592731)) (node (lf 118210990497927) (lf 1157533965012746248) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 9076536751577721241612) (lf 1827033) (lf 1827033)) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 3277179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 9372080982320913285148) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 135250735710230) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 134148203397140) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9346855575561) (lf 981871586225709086) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682399910) (lf 9371927869829187059758) (lf 135252682399910) (lf 135252682399910)) (node (lf 103367511432038389123694614) (lf 1157562556744679498) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606779068) (lf 1098989367538040854) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10404369013426366930954) (lf 6715299469142098378768) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325179) (lf 9371900864724097204300) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 7748542312855034740744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 9002920926362240368678) (lf 3293463) (lf 3293463))) (node (node (lf 29140078370853) (lf 9371765728147973521432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646791) (lf 1157515273583230988) (lf 1646791) (lf 1646791)) (node (lf 1982694) (lf 9224281840953506480140) (lf 1982694) (lf 1982694)) (lf 3342667))) (node (node (node (lf 42333143932939) (lf 711647910458277904) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 1522263958689046594) (lf 1157562553523453978) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 135805995245751) (lf 1125990074983677972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252850316) (lf 1135001672419401772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9298113875234985246772) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 639585915219591176) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 7305658335394219212826) (lf 1056881) (lf 1056881))) (node (node (lf 981886983952621714) (lf 7379481334988652527632) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105535) (lf 9372026966613175435342) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 9076437672385918910476) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 9224471024023693590598) (lf 3440927) (lf 3440927))) (node (node (lf 161631833489447) (lf 6641539521041959993372) (lf 161631833489447) (lf 161631833489447)) (node (lf 12175256455500754599946) (lf 141296773808142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131956832010408) (lf 693632409685639182) (lf 131956832010408) (lf 131956832010408)) (lf 3391835)))) (node (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 7600869292068403839004) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 141298250317844) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 9002749776382260445198) (lf 16174948529) (lf 16174948529))) (node (node (lf 17043571204107) (lf 981868287690825752) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 9371765736944066543656) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 1098969579348983846) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1126035154961088532) (lf 2056315) (lf 2056315))) (node (node (lf 1252047979033116695) (lf 1144014369366499382) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124061) (lf 8043744286519220420662) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 747672307484508168) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 9224480007033692536858) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 7526974227183351070744) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391044) (lf 725157614459142152) (lf 116561924391044) (lf 116561924391044)) (node (lf 17114587351) (lf 6125012663782550487052) (lf 17114587351) (lf 17114587351)) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 3309943) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 9150422815860589019164) (lf 4094009381) (lf 4094009381)) (node (lf 999913480378728646) (lf 91270269943830) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1675407238955171892) (lf 9076707889463073259534) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113810124972175) (lf 981870486714081308) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691307031) (lf 7896026214343152943150) (lf 3691307031) (lf 3691307031)) (node (lf 48934106587207) (lf 1098987171535028294) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144052310303523002) (lf 891803990382395414) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 17044376608779) (lf 1135023662652096579) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091037) (lf 9298086856935755857978) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 9076536749378697986056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440913) (lf 9002956954059747770404) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843104910) (lf 7379481339386699038744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963883583378350214) (lf 1157559253780561928) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810649) (lf 7748380185467472363532) (lf 1810649) (lf 1810649)) (lf 3547567))) (node (node (node (lf 7379454317793767399558) (lf 3391869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819226767) (lf 6715398556030482104350) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 738678859909857306) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 747682203089190932) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361882121) (lf 1144001175226966046) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1157560358258262098) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800671) (lf 1108000964973576214) (lf 8523800671) (lf 8523800671))) (node (node (lf 120407194837147) (lf 6420169578360718196752) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 9298276018015710412876) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 9002956938666584981512) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 9076743931454231822374) (lf 3473689) (lf 3473689))) (node (node (lf 160532187676709) (lf 8043699234030272217112) (lf 160532187676709) (lf 160532187676709)) (node (lf 13490512009) (lf 909815644810723340) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 9076897039547911536652) (lf 16577781959) (lf 16577781959)) (lf 3195219))) (node (node (node (lf 42334217805837) (lf 810727102260609040) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 8043681222930297585694) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 891802894830452772) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372063017957968363702) (lf 1098969576328445972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14094123155) (lf 1080959575597277230) (lf 14094123155) (lf 14094123155)) (node (lf 4094124059) (lf 9372026952319524274228) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 6124958618387998687240) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 9076545766473557393434) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069845) (lf 7527091316375616405520) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 9372026969911710318676) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 747674506507747340) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 9224317903835385970762) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 7895918118056491204636) (lf 100617059360903) (lf 100617059360903)) (node (lf 14631403723) (lf 1157516373229092878) (lf 14631403723) (lf 14631403723)) (node (lf 8389533741) (lf 945833992576483342) (lf 8389533741) (lf 8389533741)) (lf 3408225)))) (node (node (node (node (lf 1351813) (lf 3260783) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 9371756723147742019612) (lf 12416524453) (lf 12416524453)) (node (lf 5302214671) (lf 141300532297748) (lf 5302214671) (lf 5302214671)) (node (lf 16443662547) (lf 7453232281387094294542) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789811215) (lf 711654507528044572) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 9372080988917983051816) (lf 103366442524836) (lf 103366442524836)) (node (lf 12544200349672429731860) (lf 1125991174495322145) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827243499579) (lf 909811792090447894) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31337759301641) (lf 1135009369000796218) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 9298140897932261146678) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 6051225685288554807304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915343) (lf 6420178589958019465240) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 141296371154952) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 9002704739286475030540) (lf 17114587295) (lf 17114587295)) (lf 3391797))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686285) (lf 8043699236229295472668) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 108860308766742) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 134706483601589) (lf 9076897040647423164430) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113811198697607) (lf 1144000075715338268) (lf 113811198697607) (lf 113811198697607)) (node (lf 93696104730989123407757334) (lf 9371783754641110941742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1126008769299300422) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566557) (lf 1107976775717404694) (lf 8389566557) (lf 8389566557))) (node (node (lf 50029725442059) (lf 1144031961552699459) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228309039) (lf 8855419042361449857082) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 7748380183268449107976) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 9224471005331995918372) (lf 3178773) (lf 3178773))) (node (node (lf 270365) (lf 6862999526919656341528) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 725157614727577612) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 7453376395475658784780) (lf 1777873) (lf 1777873)) (lf 3293511))) (node (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 3288719377) (lf 7822230222052832739358) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 909815645750247450) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 1098962979258581012) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072136) (lf 783720897659125804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9297978767246163886132) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1126035157578367094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061709118619838) (lf 1126035154961088534) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102815008776339) (lf 8043483056850111528976) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 9298113889528636407886) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 639588114242846732) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 9224480013630762303526) (lf 3277083) (lf 3277083))) (node (node (lf 98967590600869) (lf 8043708241229526974488) (lf 98967590600869) (lf 98967590600869)) (node (lf 14564270217) (lf 1098966829160628236) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 738668406630416398) (lf 16711999689) (lf 16711999689)) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 1080943082922860560) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873589) (lf 9371873817837565493278) (lf 3959873589) (lf 3959873589)) (node (lf 133604958691475) (lf 909817293339967524) (lf 133604958691475) (lf 133604958691475)) (node (lf 9372058511608756486326) (lf 945864778902454292) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46732801187861) (lf 900818886352986164) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751533025091610) (lf 9150422830154240180278) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 9076437670186895654920) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 9002902905366661087258) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 8043618164838932889616) (lf 51129237020685) (lf 51129237020685)) (node (lf 1450145) (lf 9372081014206750490710) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1098955282677137420) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 9224471030620763357266) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981128999046) (lf 9297870667660967264284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249052440094493458444) (lf 1157536164438687758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 200118633070636) (lf 6051225688587089690638) (lf 200118633070636) (lf 200118633070636)) (lf 3514795)))) (node (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 12550791341) (lf 8043600157037493141532) (lf 12550791341) (lf 12550791341)) (node (lf 100948774286038799349235726) (lf 141303619682324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1126035163149394130) (lf 9224119712466432475150) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 43433863536651) (lf 810733699330375708) (lf 43433863536651) (lf 43433863536651)) (node (lf 134153036538020) (lf 9371909854331165917228) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704738771155) (lf 909835981346619425) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067229371) (lf 1125984577425457174) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84628054252200188107210760) (lf 1080976068271767619) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 9298276005921082507318) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 9002704737087451774984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260685) (lf 7748524313849688014884) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762355195970) (lf 747686057956655112) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 7305649320498383061004) (lf 1056857) (lf 1056857)) (lf 3506491))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580074636) (lf 9150566931048665137180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 115459526115350) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 91262015422484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837190414786694) (lf 837756396606275614) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 9298086850338686091310) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151174) (lf 1157559258209747018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067245757) (lf 1098987168514752534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 1144052852273938499) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 9372026955618059157562) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7453376393276635529224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326229) (lf 9002902911963730853926) (lf 3326229) (lf 3326229))) (node (node (lf 1319069) (lf 9297969744653746339864) (lf 1319069) (lf 1319069)) (node (lf 1477229061188665352) (lf 88520081457164) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1712289) (lf 9224263826554996965388) (lf 1712289) (lf 1712289)) (lf 3539273))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 7896026205547059920926) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 1157559254988521498) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 891802890870751252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059465) (lf 927836086473351212) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101254) (lf 7453115184498247565320) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105473) (lf 7748371185964799000602) (lf 2105473) (lf 2105473))) (node (node (lf 837756402579759250) (lf 7895918111459421437968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564861) (lf 9298122896727891165262) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 7305550241306580729868) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 9224281872839343685702) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 9372026936926361485336) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1157562552583929868) (lf 50033081278475) (lf 50033081278475)) (node (lf 16174882985) (lf 945833992576466958) (lf 16174882985) (lf 16174882985)) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 702645109250031640) (lf 112711552966797) (lf 112711552966797)) (node (lf 20535787574) (lf 8855419026968287068190) (lf 20535787574) (lf 20535787574)) (node (lf 1089990970954121427) (lf 1157559255659610148) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 945866977925742612) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1243039680132513813) (lf 963869282075697204) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325083) (lf 7896125297933001785398) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 747672307484491784) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 9002920919765170602010) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 9371909838938003128336) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 738667307118805004) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 1107974028549603342) (lf 13758980237) (lf 13758980237)) (node (lf 7583948847) (lf 7748326143371455447054) (lf 7583948847) (lf 7583948847)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p36499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c82785c0a0ab1204241861d0a8540ae338902b0cde186c00583a709b1414e15989c2a0a3184c337504f878a10c2826c3a5001519c633885c50ce9412e1578e70a0931c443fc4c5f83d60af23a1cc5f0e85411e3858836a08b168c3ae88510fdd410e1ae82330f4a21443c450418fde21443ec47f58e1e1fd42d1503f8b4e10c242cc85b10b140f64218742a0773ccc28b8f2c8eab20ac3aa4bc788c203ba5e2cbc7178a0df281cc1c1205a16e41be50378bc2190281ac6190b8d40ce0e88325053140c62e685c682470704091502f8ad21b22400c8010e8540b60e08128835306f41a281a8a05717442e78025001540a64008778a04f1f0c3e850258fd62122811cf7b0f814086053877b203f20ac394479d90b61e7280ec8510eb9406e3e888459056211280cc3c70759405e11d80808fbf216c3ef48079082201a80acfc903c9404e3be874590321d12808c5ab06f60d9c0ac81ac95731bbc37586e9159e2b242f68ab8a01f16f41bd837900f2039a50dc61b143540363c8839ca0171fac3db47078f0211ac38387d6a013006405e50079f8a1dda802c3e71f3e0e72801c7070f0140063c083a11fff1c1c3dc4ffd8dee0dfc3d883a09ff70e0c611472790861c9a7fcc37f1fef104c7d64ad795ae07a27ebc2b11fae3f2a3c8c7b70fd61dfa37fc7910dfe3fd637e80029fe700440054ff1870612dc611c3a108d624263d8880190861f3a3e1c82b0f8509e637586e904f21aac35386150c32187440046f18de2000a400c2ed06ce077c1ba82bf0dde1ba44008ccf05622422400c2ed1002308c1588cd498470e0c1588fb51845200617688009f2b17bc54c47758e0e1dd2665c01507fe0e52234c38308d12a8e02a8f928e6f0dd41b7829a8de7000c7ca81ce8d4b210439b42798de6143437586e90d4a171435482ed15463fbc665827905621724667490b80aa05ac0a342798b8a1bac3768643050209e43c686f70ef21ec42e4890a960f18042fe8b069217077c1ba8367057e242a7f7c5c50dda1bac1c18fef08d611a425684890c823fc4400c27f0f221bfc40083830b853fc637686e905460ac43388cd49fdf171437686eb0faa1c0c3c9827f04fa0ac414086430b92335263cc3830c4a188c13e8f7f08d12d3e3f587d495470bb463c83831f822a8a565c29b15e12a8e17685b30b5614fc28686ef0dda1bac374827d1fde3fc45bf8b850bfa17ec5658b69043e0fa455185f1169d3fc61c186271fd93fae7f585c29fdf0e0c3148fed8b8611a47f5c8011fcf20643e94c798b9231e27f1c7b10dee3efe3fe85c298f3077c1ba8367057e333c158827f0f1a1bdc3bc87b112171bbc37686e90b7216ac2e584d7195a242c0f381e903f617ac1db839d0bfe180458e46a58de616cc2d5853f03be16e41ba836718f2185430c86a5057e3efc66782b11fce135c48582b11fc53f9e0ef836706f23f9c214825304513f9e1e38fe69fd31bbc37686e916422c642fd8b089fcf16e42d584db07593f961e385e29f7f3efc1c18fe38b861ff437b82290ef23f8612081e89f93170c3bc88430ff93efe1c1850d0562335460786ff0fa611a42488c2298f31bcc37586e90d520bb463c4fb1870611ac13f8f7f8faa1fac3c94cbf848607a263cc1df0dda1ba42dc85ab06ea0d9c15e866f18f2136c5ec890b8dda1ba41c1890b121e241c3268cce8de7077c37586e906ea0d9c30e85350d520bb43798a1b057e31e465f8cc307022f6265fc6ef0dd2242660d827f1212243c3c685fd1efd31e61588fcc98bf210c3c64c29882232d260dc2b117b3170c7d8827e95a300540054a1b8dda1ba41ba8367057a19ba379c61d0a6a1bac37486a905da1bcc7df8c2915a2187429a86eb0dd21aa463c81df0a1a0bb43798fbf06ea0d9c2e482bf0b6616f4203836f06f6062460d8c5f197e2f6460f83f502d6286a60dc28d183630347e48fdf80ba3ee27eec1e715af1de437b878d04fd2b5607a8c1e95a3187429a86eb0dd21aa463c85b30b7a077c17686f31f7e101c1b7837506ce0a6c61482bd0dde1bac5688ad50bda2b5a614c2af0a6a14346148fdd00ba30f27eecc3d17823f6e1fa8fb898f31bb43758c789fb305ac07f4fd783d23f567bd878c9fa709ec7e8c78d1f9f1bdc3bc81e69f9b0abc6244fbf8dda1bac1ba836f002608ec0ee829b18f3129432046f386ea0dbc7df82990de632fc63c85c919aa3f2e158827e98f30e047e04c0f9002170a379c6ef0dd6303c63c828b1f761e2c3c886f30dfe1dac40085c31202240c2f781ce981f0e042e188010dfe1e447da8fbb181d3f261fa8bbc9f8f1e2c7e2c8410ed53f0e7dd8fc19f62170a7dfc6ed0dd60dd41b78fbd852e190a7ddc28b04f91c6e420871a9f730e047d24fb79efa1f0a7dac28d1f67170c13e8fb190023ebe40c87908df320ac37c4acd8ca62b325b5c65116d53eb67c183e69f570f9c7d4c7eb0f893e9e010800a9f4b0f943e186fb1f471be40014f839f061f0a7d0c3a11f3f3e143e04f9d83d23e2e7c587789f37170c4018f998e061c040014f9780063e563b588410de13e4e0b580749f2300640054f8f87423e363d88f8b8dee1bd637a80029f13170c1d08f878ffa3e1642187b09f071bec7c0c7ff0b853dfe37b877903d13df641587fe9ef7210c3bc4f7986fe0e046524c298a7230a2232c38308c9) (ReplayFast.packedGroup 6 0x6c45648095150d053637586e90dde2e0c2d9837b06ea0dbc18d8315062229145778b3f030e41b40a6801f03da2a1c5f18095159142860dc812101b21d3441c872ea13f1bbc37485b90b560dd41b384df058a42765ba81050089426e37786e90b7a0dec1bc83ab003a0e9c5b380e91686260c015809717211e6e37486ef0b7a0de41bd80e9130616ac220844516ce01041ff84308e2320fc15b87110f351e6642d8798a13306dc0998577208b41140bd509589722dd2849c2d70cfa0484847c83d211b1fdc3a85089803e002a622c31b02f925e6648837506ce311415e8978a0ff1d3441c87f0a0d71c343984fcd8b7216ac1bd837506ce40b400c81b09f6f1d940d04f9590b61d9263fc659176b1e34413c843104d2ebe17a8bd897473dfc13d4b8b85660112594c6ed0dd2173c3374a938dde1bac3748a9316522e0a5a8c0eb13052d3626c866c969319445ba4b478dda1bac3748b850ca22dda594c5f115492c8605580ad159e17fc5b64a938dde1ba45494b1d86f20dd41b78367003640e2586c6ef0dda17aa56acfcd19292a4e2f685f31541274e2e28fbc8ef31944624404195aa2a4c31080410dd21bac1b787790dda2d4436f85b90b560dec1ba829715be190c309861707220f1c1ec84d702562d244e984e903721a0441e870f0ea22c3402281050ca204741448c80961b0dd41b382c096030c1c1144ad580821ba43768b5106ea0dbc168829715bd2ae63128ad4953b1a043cb885110692a4e37486eb16a601043768b5106ea0dbc14c8c7f15bd28e61ec8390938f1bbc37685cd042617924bcc2af008920ee38887348ef3005412fc37900821ba43758b530dde2d341b7823f1539010637486eb16a61bbc5a68a9d04760102122c5bd06f60de402180ea80831de41228afd0dd21bb45a886eb16a61bbc2de85b90b660dec1bc8375152617ac0208623168e12ac1ec80eb025625e44e98029174641dc3598bb480831bbc37686e916a22a4c16a85eb15fa0714020424595fa1ba40e286ed16a21bbc3108779152617ac16a80418dd21bac5a9836f0b660dec0c58a39063606dc2dc8375008225e41228027138d091637786e9169a112c12f86df06f20d9c10287830e161cbc3d380d706ba023412282531571010637786e9169a097c3768b510dbe16f41bd837901d6009c020820513a61e1427b870d10761a023bcc6e90ef22b7c3758b530dde2d340e88a9d8bde2a7257ec6ef0dda173410685e48ef31bb437486eb05021bbc5a685bd06f60de41ba83670ef2190c2e286130c2e17942f18219041a03ac15f8979008a06ec13086eb0dda1ba43778b4d16a617bc54e831516a216e42d582771652087c55c906b16920f1c26b47798dda1ba45a886eb16a618944918afd0ef2170a57ec37506ce17342e48c9119aa0afc56cc2b100891de63fe86f70f621de437686e916a21bac5a9862517160c5449186ef169a16f41bd83790bca178c0fd8219041a0edc0758c9112f207940f3826120d60e7c1e38cb08ff71fec2e14a8f8b863edc1f149c78052271a511c75d10a21d2a4e3c12b13a525d6594869516951ef6006823e8f0f20743de40458dde1bac3748b23163a01147ca472d838a0a82022c6e90dde2c743758b23008a424a0cec6ef0dda07442f540458dd21bb45909083138e0b5c0dc804515fa13cc3778b1d088e2c343c3805f00fe01e4511897504c2423c396872f0e621c24385870d0eba1d343d487f3033a047a3c3cb0d0dd21bb459086eb16462c043128ad92106271c16b86ef163a011457e84f3088e0de41b7823f038a07441e08a8f0f7e097c10287110f0d2c0637486ed1642420c4e382d70dde2c740228afd09e6111c3758b230dbe1a042f6883b16021c343de83c1161b1ba484189c7008a2bf4013802b20fe25d254cc21903b1011637486ef163a1bac59180452125298e30b85c6808b1ba43778b1d0dd62c8c2f78a99008a2ebc01386ed16421b7c2dc85b306f60dd41b78385161a188c27785510d0220d438487d9093604ac4e380f32119067637586e916461b7c2d5837b06ce156418d85a302f60d740ce812d035a298a5d7c045212a2eba022c6e90dda2c842dc837b06ea0b5c0229088975f1ba43768b21161a13bc3758b230c461bbc58e85ed160217bc54c86df06f20dbc34088370e161cbc1ec907f175e25d413086490c82423c2e2823f03a21792847c05f00f225d40dd908e808b0b5416b8a8f008a271a84bc4bd1629425637486ef163a1bac5918385212717b4580509184c2423e22580d8a11b288c03f818aa117214442750898256271a83fc5bd06f60de403c80ea98ff189483f8c7ea10f407441a508590821fea841c5b906f60dd4093508186de0d9c13c8306a0ff0a2460f50778c3a41da83ec38100b60f8a83dc41119711f4e23586fd80061f4c40c86fc8e2b210438a50799f9207a283bc6eb0dd21a9c29c82789fff1e047ff839ea0eb0abc56b507381da002a838c28f039d41be37485930b8141b613581d1043941ae27486e505960cdc328835d0cfe411c3d350698b5610da0a8c1510015419e0df8186a08341042d150658b461b4442c87eca0ab415429f50638c2a171a82dc5010955413e227858720b6413c2e083e920c314041ca505f8b5616b41be505d8c320b0282dc55b0aba0e5282cc3e90861415e3d2835ca09f)) (q (ReplayFast.packedGroup 6 0xb0432586670cfa20d4384875d0df62914302800b01da190c06946fb837215640788c448c0b16cc1bd836f030d095640e8784807700ec00a837506de0a5c11d81d880771ba4377814b150e420c4ef837506de0a5c14d81c503a22a8412a8045020200ec18c86050dda1ba482846058dd21bb43778b810b7216ac62484db16910c6637686eb094a185c320403b8dd21bbc0a58a872106277c022810100761bb45c086eb0b7216ac2e285d30ba2190425284d70ef22dd212ac6eb0dd21bbc5c1831902962a1c01d86ed1702420c4ef82d70372017c36f81eb15920cf412a90428b37192c160458186ba047c3d3814d90721d320a5c37506ce0534160803915a21ba437783670b560dec0d6812d0c961bb45c0908313be0b5c27b81b900be1bac5c186df029603b452280d30ab20c6c310817b210e19f20a6c03b0dd21bbc84189df0dda05342e8866f0c26186c069c6eb0dd21bbc5c186ed170216e42d9837506de0a6c25580d2829b011401c814d15a11556522855901e23114511811c888b1e9c1ae414d8dd21bb43778b810b7216ac1bd8367029a19445ba84db01da06b20a6c6e90dde420c4ef85b90b5611140768c4909b60532222c5ab06f60d9c0d6414b8b660dec1b7814b030d0d5e1838b3e866f0bd459f403b802a00e437486ef2106277c1ba836f0076002c19b829b04af1bbc37686eb0dd216e42d5837506ce095c15e8641008a04145ba847109b22ca426d43378dde1bb437586e915de0cdc37586e90dde2e0c3768b810c4a25e219bc64304af1bbc37485b90b560dd41b386130c2e0b1426d909c829b04145ba40d396de2ae457740d1879e012201dc03b015b1bbc37680ab8b963f9201dc6e90dda1bbc5c0908313be0b5c27b81b90dd62e0c36f837506de00ec013811f0ea21c3c41e868101531884312829b15dd00ee1b3803b06f2094c054403b986230e40558241015a00ec009823b03b207ec0f2877b0df6205430240ad811a00e437486ed0dde2e0484189df05ae13dc0dc805f127a009c00680db023e260c02380490e9a07ec1db870b03ca1cbc3bf80d30e0611043db839c81571ba43778ac90152023437486ed0dde2e0484189df05ae13dc0dc805f004e036c08f89830e9a095c385872f01a102a601d823b044900ee5cb8c310dde1ba41bc8375043a30b40ff8a9480731ba4377803b006e008405580ad16ce00e461c8411187a089403c83ec80731ba4377803b2106277c01b80a9150e007c1ba8367181100de37686ef0b7a0dec1bc80e9007200dc2f5403b8dd21bbc1bc836713062a740a680270032007400d803b1686112419b825315910cde37486ef0b560d9c1bd81b1150e1bb45c0908313be0b5c27b81b900be1b7c12b809501b22f9c397909f0e16192c41b867e829b1ba437789832106277c826814d168600ac19b8b91174e1bbc37485bd0b5610dc20e8b66866f1bbc376801f172e427c2e485e2829b2a740a686e90dde260c3768b812106277c16b84f703721bac5c186df0b660dec1ba836f0aaa023400f844516ce110419b8ac901662a1c2c0859b06ae096c550906d15de18940788681148a20cc0c38713025a3eda2cdc6e90dda1bbc5c0908313be0b5c27b81b900be1b7c1ba836701aa1cbc386870b0672166a19bc6e90dda1bbc5c0908313be0b5c27b81b900be1b7c1ba836704ae0354397870d0e160cdc2cdc837008a19fc32582c4888b155400f808d153a1ba4377908313be260c0a686ed17020b5c27b81b900be1bac5c186df016a02dc5438ac9067a095c38680d501a2166c22281130082068c1c2876516de1c4c31188330d011c3637486ed0dde2e0416b84f703721bac5c186df06ea1cbc398870b0e1a20dc3d4868106ba189418c8aef20da2a822aac6e90dde420c4ef8983209a16f43cd9069153a1ba437789830dda2e0484189df09ee06e402f86eb17061b7c5b390a31592026412b8bf301aa1064208873117ee1c341ff87f3008215542d150a386f20d9c84dc1ed04a5413600480050dde1ba437685ab06f60d9c01081b1150e172c84d85e316ea41340818b67012e2f9a54ec6e90dde260c00480052106277c0dc805f152a00a412e8a9d161a428c385872f01b20344220808d16ce41343cd50a384ba00a437486ed0dde2e0416b84f703721b7c3a68783106e047c85182030cfe077c325909ea147002400286ef0dd216ac1bd8367209a00845b38b910362025c5434a9d8dd21bbc4c18a9504ba420c4ef80290dda2e0416b84f70372017c2d5837b06ea0d9c00c801d003606c45438a9d01b21cbc385874d023e302608082bd00892a7637486ef0b7a16ac220843716cd053637486ef1306053454e8445088211240208b6716860014004904d0b7a16ac1ff842e829b1ba437686ef1702420c4ef82d709ee06e436f825704ba096c5648a95154207b40a6812117261d4400e870f181220f484f864b0cfd2a7637486ef130600143768b812106277c16b84f700be1bac5c1837906ea4284013802b00522d0c54a90a3043a05345508085153a188c1c28b6e953b1bac37486ef17060c640e286ed1702420c4ef82d709ee017c36f8681106a1c243c48232829b009c1ba83790dd21bbc0148a95214608740e286ed17020b5c27b86eb17061b7c0a6906d15de189454e8290a1471bbc37485ab06f60d9c00f81ed17c6) (q (ReplayFast.packedGroup 6 0x6c426c8a8716ea040c0a840a98dde1ba42dc837b06ea0d9c8088127150e02a44ef414b8dde1ba40678b7b00760de41ba836f06ce40e44ef814b20222a1c054c101020601145ba82c101a602a20a5c6ef0dd20334096823316de1bb40a585c50bc61bbc37480cd025a08cc5b783150dde1ba4066812d04662dbc0a586ed17020de41b3836f06ea00ec81c89df05ae13dc0678b7b0a6e14ec3758b83063615640db86df022605e43ae8709106a1a0433f86210c96187a119c6e90dda1bbc5c0837906ce0dbc1ba903913be13dc3758b83063615640db862301e605e43af870b0fb6126a0a5c6e90dde0de41b3836f06ea00ec81c89df0b7a0dec01c80eb130603340678b7b0a6e16e42d5814b00160a4418a8029152a41342ec84d904662dd40818a86862b1ba437785bd06f20dec01c80eb13062e34035838504bd0a4637486ef06f20d9c1b783752072277c2de837b007203ac4c185b90b562d0c015904d175a136484a8ba682971ba4377837906ce0dbc1ba903913be16f41bd803901d6260c1c48b4300562e34035829104bd033e37786e9019e15c45ba85b90b5615cc5b3836706f615dc54381b108521364066850d01da052a067c50d019d08ce2d5836706f606c437786ed0dd216e47e68021003e277c26c866d213d052e2d5836706f603340b4816103620fbc1f880b50522002a067c0cd025a0fc40a580390dde1ba42dc837b06ea049c5de80cf13bd052e01d86ef0dd216e42d5837b06ea0dbc09389df01e203cc5778b6f053618dc2e384a501a601140828b7507521362069c37506ce0af42e882c0819b00ec37786eb0dd216ac1bd837506ce06b454380cd16f604cc84189df020201140698c6720ba1a9a069c6eb0dd21bbc5c1836f06ce1a3c34a8356819f1ba437686ef17020b5c27b86eb17060c6c2ac81b700721b7c2de837b06f205e43ae87090e961fbc09085a3004e033c5a840cd8dd21bbc2dc837b06ea054437486ef019a034c5b780f3181903360a580cd04650b460698150846708cc00540d38dd21bbc1b385ab00760dec0d68a870b72040c0808b75008a11b406984da82971ba437783670b560dec0d68a8702622cfc1b783070a6a03ba066c6e90dde0d9c2d5803b06f606b45438191036e1bac5c186ed17021b7c2dc8375002e052c5b7862309de049c06689df004e040407990930b3601120a5c6e90dde0d9c2d5837b035a2a1c37686eb0b7216cc1ba836f024e277c0818b7508da150426d84ab0c323ef2066c6e90dda1bbc5c0837b06ea16e409389df05ae16f41bc803901d6260c3758b83063606dc36f831502961c245de8b930f4a03341ae42918dde1ba4008838707162d0c5b7814b0aa908ce37486ef06ce16ac1bd81ad150e00ec0c7803904662ee40b58be284671bbc374837906ea0dbc1b380190042007c81c89df0206040484f8b75008a034e2e480a98cce171a01dc03917821ba4377803906de0de401d823f154208c4616403b81a600ec38487d90dd61ba43778b830ab21bb45c085b906f60dd4054838516de188c277849b033b03cc0a8c12713bd02a637786e90dd62e0c3768b8106ea0dbc054803b0e12213c3ae86eb0dd21bbc5c1831b0ab21b7c35d81510d1e1bac37486ef17060c6c2ac81b706de0d9c0bd812d060e0cda0a8c6e90dde010449e83f50b861ff437b8813187a0fb4204860281a71ba4377819d161a054457780f101a505460a8800f038a00ec384884f0f121bac37486ef17060c6c2ac80390dbe16f42dc85b306f60dd41b7836703a22a8411980190e6e188435d868f1526097c203800b044a089c183815d024e0fc4058804884671bac37486ef17060c6c01c85bd06f60de4073898300d2096c119419d8dd21bbc3758b8300761c243768b8106361e5c0e2829115de067437586e90dde2e0c18d803b0e1215640a881b70eba05e4096800f03b2082c6099081044d0a4631282d10521054637786e900761c2418a8b6f0b7a0de41bd803901d6260c3ae85b906ea181409589df01e22bbc0a88385008201ac5498b8d03a200a454a41518dd21bbc1bd83750b7204ac4ef80f115de16f41bc803901d6260c5a18b0d02a207440348aa08c0b1ba437785bd06f20dec01c80eb13061bac5c18559036e3114035825f070a2d0c2aac6e90dde16f41bc837b007203ac4c185b906ea04ac5c9802b13bd0c5637486ef0fb21bac5c185590dda2e0431184ef0936052e37786e90b720dec1ba80f30295054637486ef0b7a0de41bd803901d6260c2dc8375171a00ac0a5c12b13bd00ee37586e90dde2e0c0db80390dda2e042de837b06f21d2c41a803b15de420c4ef84f705ae047c08e802701e603ac5b78983005200ac54a8b430296074455083850be601020a5c6df06ea0dbc15086210d0100ee37486ed0dde2e043a5803b01a7420c4ef403b85a206dc27b80f1023900e637586e90dde2e0c3768b8100be420c4ef81b909ee0b5c01d8aef01a6155406980150dd21bbc0a58a870072420c4ef81b90b660dec1b78187025a054418a800b167e21340a983330e262dec3b28577033d0c5637586e90dde2e0c3768b8100762bbc3128315002a00e436f815100162cfc0a98b7b0a9a1a5435d40d38dd61ba43778b830dda2e0401d8aef0c4a00540a58a870072420c4ef82d709ee017c36f837506ce040c0808b75008a) (ReplayFast.packedGroup 6 0xdd41c985e309561724238825f05a10e96203838e85ab09341144291851a2bc2045c08b078e1bb404586ef0b96178a0c3c2d50409054e5b886271595022e0cd86eb0dd20dec2de85b90b660de41ba836f052203a44c2808b0256062c4f08a4702a603c45654153977a2e4c0638be2819f0ffc041408b8dd61ba4067805f0b7a0de41bd829101d226143768b85007216e41ba812b13c200540a98b45030e00a454b808b0ae5061e1488b91074a2e9a0a9c4f7089609840dd802b01b20f0439a87af0f7d033e06786eb0dd2054c005807d00f613bc55241538dd61ba42cd8b450b7a0de41bd829101d226140cd86eb0dd20dec2dc85b30b560dd41b7812b030e27840768153005612ac26c8b7d175a2dc42318b768b37033c14880150aaa15ce5f183a5182d15560cd86eb0dd20dec2dc85b306ea0dbc095818713c2002c076905b05362dc407a8af08117066c37586e906ea0dbc52380f301e22dc4578838505420744045429187b20a42277c6e90dd62d4c2f88038874b1bac37485bd0b5610741d242918dda1bbc2f582130b7a16ac1bc836705210e9621b8b6c819f16ac1b380cf003600742de8379052310dc1298290819f1bac37480cf168a0dec2de85b90b560de41ba836701d226141d28023025206c44f08a8900562e4404a8253159d0e962de8379019e1bbc37685ab06ce17ac21b909b05231bac3748b6d0aaa00e2067c3a50dd21bac0678b6c83df1fdc39940cf8012001437586e900721bb42dc85ab06f20d9c2ff8acf04a62c740f7801b00462784591902b019d066e37586e90dda2e1401c86df0c420a4484189e103720b5c27b8681106e20e4397819b00be13bc01b898504c2112c06c802b00522d1454b83a516da428c2aa43a58b7a16ac1d2843689df066c02f86eb0dd21bb45c286210522420c4f082d70dbe13dc340883710721cbc0dc8039011a0d5c590898486af098422580d483371bac37486ed170a1884148908313c20b5c36f84f70d0220dc41c872f037200e41bd85b306ea0dbc0c58a47066e2614130844b06ae066c046801f01aa035c034806b005600a45528b53168a2a5c83683850c91066e37486eb05220cdc4c2908313c213bc0cd45558bfe2b3a277c4ef018e2f8c0898be689df2ef40898bc083371ba43758291066e26141ab803908960dbc2d9837b0316291c3768b850c42420c4f082d70dbe13dc340883d0fee1d4441b88390fe206e42d5836717222e345c9811f02ee168c0d8819b15110d5e01c82610dbe1bac37486ed170a1884148908313c20b5c27b8681106e20e4225872f03720dec2de85ab06f20d9c013801d0036006406b81b1086e094c5448b6d01422b3a19bc37b0b7a0de4075801901cd0a4631086eb0dd21bb45c286ef0dbe0dec2dc85b30b560dd41b783670522271c2778555079e15cc0c58a472106278416b84f70d0220dc41c872f06ae09142f285c9066d0d5e0db802700721bac374837906de26140238261089608641ab45738dd61ba41bd85b906ea0b4402f8291004e188437586e90dda2e1401c86df03720b5c27b8681106e20e43978573212226122b9c6eb0dd21bb45c284f705ae0a4401381b90c421b7c340883d0fee1d4408f8555079e1bbc1bd85b90b560d9c06d80430362179454485c90206137c5bb455586de0dd414886ef0dda17ac10c86eb13a6178a277c01105210d5e06c8069047e2a92148c357078e1bac374837b06ea16e409589e106320a4224cc6ed0dd2172433642918b7216ac26c86ed0dd20a4412f86130cd9097e37586e906ea0d9c12f43578dd61ba4376837b06ea16e409589e10dde16ac1b385e30b92172c2e68337857e2c8c067c4df019d0c56006800a85a3049c4f0425f8582097a148c6ed0dd61ba42dc85ab09b2034c5918671019d097e0678b2284af184c119c5c90b8d067600883c90721033e37586e9168e033c5bb41798fee1d8a0a8cfb1199d052e30985c6819f0414624403b8076290c519813f13f100ee01d8a6d02662cf2066c6eb0dd202a630a86a8808310a41f8403b827204c454240398dde1ba42d9837b06de00e401d818b148900ee01c86e90dde16f41bd837906ea0dbc1b3803b019a03ac81c898313be02a4020806b171a044c5de40a98b7a00e405485b3080d033605480390b7a16cc0ce8179036e1bac37486ef1706156418d8027019e2dbc0a5815102f6420c4ef86ed170213dc16b80cd01e22bbc01d80390b7a0dec1bc836f00d601bc4c18aa101ce006411f800f03a2002c12b824d03ea034c0f841798dd61ba43778b830ab20c6c01380cf16de052c84189df0dda2e0427b82d702f203320cec40704bd054637586e90dde2e0c2ac831b004e033c5b7814b2106277c3768b8109ee0b5c06681510c4205e6078873715dd05463ae8709106a1ba4377908313be1bb45c084f705ae1b7c34040cd836e03320a5c6ef0dd216e42d5837b06ea0d9c09681ad150e04cc1688b7a819f02a437586e90dde2e0c18d85590dda2e0436f85b90b6616ac1bd837506ce188c27780cf025a06b4543813316f6150c29f868f08c21aec429870b0fb6067424c40cf8dd21bb43778b810dd62e0c18d85590b720dec1ba815109de06dc16b80f3019b048451181788153052c06686ef0dd2033c5bd8537007602a437786e90b7216ac1bd837506ce00440058019003a)))) (q (q (ReplayFast.packedGroup 6 0x16ac2de84372102321464a837f14722a747d04a7794be025c4b84733803a1cca53ac243192925f653b809512f925ee53a809512f5014602c8050953b1bb43748a9d16d6011254ec64d0ca62c2237cc5cd0df12a5e1ff83ec948b006c7f946f981a602341bc836704a6172c37c8a97148a1be4114833701a6023437786ed0dd61ba42de85ab20ee420421b8a951ef228cc5608abf0b9217ac65a8cd919860edc348805b2009291637c8a45152f172464a46f98b961be432580d3011a16f42d5837506ce2a5c21b8a87057e2a4a54bc6f90c9608a419b80d3011a16f42d5837506ce0afc8408437152628cc54ac53707e12a4e55686ed0dd22b043278abc8df3034c37786ed0b9617ac1db8a45190a2a1c1bf86f89473034c2e286eb0dd20dbc1b3830718a61a9c51c80590a1a0f9c6444a458486034a51cc3370b8a1bac37485350d4d214e29a8306905b206441648479032211a3afc53b04f10cde2e583368c6f214c5b043378b9a0cdc069808d06ce0de412985ab0b7a10dc1ba82bf0b72135c37686eb0dd208a41768a390f6e2a4c5228a21083a090c31b8ac1157a2afc3af8cce9473034c046836706f2094c1148305147242045434a93811a0d9c1bc82530b5616f421b85b909ae1edc20e874c944332e45108cd8948b291464a4a398b8a1bac37486a7060a14348408c8514723252543c41d1909291664284b7191928e67f88c8c9467105c20e8ca494471acc6584a21896e334a50dc37f073927e61f4839081a7173406949e1839e1dae2e190850ed5034e2e580d28e5703b429e46a98e561ca437580450e561a4c58b40d38b8a1bb437586e901a61aa4176830504f232141bf8fc104fa0a043218c91051a304a28ec51d0da21fa43fb885e93bf005c0ec47ff8d66170c34d88450ffd274e2fe85fb0e6f0dfc39b49838dd61ba45af8b610d222d6242dc37f201a07a2426c82b1029034e2e480d290270bb45ec47fd86fe3e223d4c40907e10cde37686e90b7216ac42d40d381a61bbc37585b90b560dd41b382bf0f6e0dfc19b84d70f12204c0228b1316221ea436685fb0bfa1cdc64e47a986ce0dd415f804519b23254667884d008a1bbc37686eb048217f41148b1b16320bb43afc6910f510cde3db836706ea0afc2de85b90b560cdc07684df0f121ff4022842f0fb21b343af8cc6909b1a4c56b47d986ce0dd415f8789008a1bac66c8c95198610444c1869316150cde19b82410f6e0d9c1ba82bf0fb21e241bf80450d9a41e464e47d98f1220d23dbc36706ea0afc65c8cb50fb232123c2c0551f351c061bf836706ea0afc3778045106a1b3464e8c6703d21e143bf87eb0f6e1c041d080030bf6015409a8bdf00f6288241accd9192a318c17a8ad6866f0d9c1ba82bf0b8a16f42dc85ab06de0894114830701da137c3c487fd090e10bc0ad80c101860cdc03c884d0b7a16ac21780450dde3fa4583864d1069213637786eb16262c442f68afe906f204c4268cb4902720dc40940d38b7a16ac1bc836717de094c21b80d293071bbc4c140d384520bb406989d28e9b1bbc374874d1575274e3778be7055e260e56b8b07008925e61208ad690b7034c26c867090a72c0c3278b5c909f1bbc3768b730c9e2c42426ccad097630e241bc4b7097a310241acaad1852330a3c4c78918620acc56a4813999e12e462448058d3a406c23547fd8b8a14dc24347d98d9a2b623dfccd919721bbc2dc85ab09be313425e82b316211ea663c8fee8f4b0dfc7c7479b896e1e5e7f5846a8f130ac456a47859fae33623bccfc903cd1d966618ca50dd216e42d58c3d09be12f456247638d9a18223afd07b0ebb32e42dc85ab09be313425e82b3160518de37686e90c6d1d463668b8a8e9b2d842fe8b5a8c6f18dc3a6864f0c9a2aba3a6c6e90dda18dc022865115891d2e42188128e6f40040f44735900a170a399c00f00151cc600c8ff28e571bac0228af50d222be2394c6970d2a022a389c70d16ca1a4c5b1470f802a0e42386c6eb0dd22cb45988691165d1c2e30085ff00711c2601c85ff158d1c0e1db86f98b863e1c1ce4051831e029c00186f90e51013e0288005009d1bee0db80f305a6048231ac6350b8d1bde195818a8dbf09b407346678b121b7231bcab1159a2b0a302c45f04ea03a22ecc32f0d8d166e226905881ab06843b2885b0e561d6c06a835902f515ce22a855d0b81155e22e80e68aab1bac172863b0d19062e0df818a89df18641194499802228e2231c5a50b52101a148c4fb0b1a113c2e0425f837601ac2ab817c833706dc18b806902f9054e16b84f70b4641fc08e412b89fe049a045c08b03361bac37486ed170a0dec2de85b90b660de41ba836f0022005400b818b01d60a840958a47130a2bc44f080f1183e2e4c313802b16e20e245a2408b8116066c37586e906ea0dbc0a9800b003e0a6c4bc829104bd0b467ff81e684bf1ba4375837b06ea022c2dc80190252278400f80ad0dda2e142d58367057a2c8c12f810516ee136426f85c91435097e27b82d703721b7c08e8c310ea20ac43fb883d0cfd054e231819b0dd61ba43768b8506f616e41ba836f05a2307c1ec812b13c2097c0a9446380121bac374837b0b720dd416883d90256278412f8b7101e61554523425f833616e42d984ab08ee11c424c825e85a3066c37586e90dde1bb41bd85b90b66) (ReplayFast.packedGroup 6 0x11421b83ed06f22bf41b78367152a0c1c1228226819b0dd41b382c1007a0dfc2d585bd008a10dc1bd85b906ce137c0d88a930c6e33646008cc318921d9402d80cd0a1a3eb2066c37b0b720dd40698105020e271c094899e808b29d401ec7b7007216f42d5837906de0d9c066803d086e094c54a8b00807b16e42d584df0072033401e8a9506de0d9c183822904821e241b38375057e01147f488350c9a18dc2fd884e807b0d9c066803906de0a6429b83070452089c12080b708fa002c3c48701106a12f401e8c3088fb00dc1cec47d0b8d0a662dc85ab09be033401c83ef006e1bbc376836f06ce0a6418380ed09020e142f1429986ce0dd415f87890d521ca464e4279848208a20a8c37f05a1034e375804516161a4458240cd8b7a16ac21785b909be0d9c1ba82bf0fb21e2431b804508221b346634039806e1bb437485b90b5600e455e80d30b7a16ac0668cad02a209e421b83f10a1a170c40187eb0faa20dc2354151807205440668cb50b7216ac26b80d30b7a10bc53a87c517e5033606985bd0b56033413c843707e214343cd815101a60a641518813006e1bbc376822903d6179214cc2790b5603342de843707e214342dc84d701a618dc558427995860542122c3ff047d03360a88afd0b7216ac26b803901a600dc37786ed0b7a16cc2178a751526091429f8305019a08a4113822b0bc617941db81fb03d618dc66a8c810c9e0e747c2876c848b054401c8a75152616f42d5842f0dd61ba43558305155d05462dc85ab09ae00e42de837506ce0afc0a88cb5190a0ac413c80450f0210bc31b8fe90bf61934427415182a200e41b38375057e16e42d584d701a61bbc41b8789008a2c44122850d0ebe325464685fb1fe1091637586e910261aaa0a8c0390d1e034c01b86ef0dda2a742f185e5076e07ec41b878905a100e637786eb0b7a16ac1ba836f02a232e401c867515fa31c4122843704ae32c414c828b0d66022c57685fb15c9091612286758cea00e60a88cb90dd20dec2de85b90b560d9c65a84d70d9a022c01c870b0e1229d421b8bf307da17bc41b81b1153e2d8453e900f012e25fa384c70b02a232e465a86cd195a1ba42de85b30b5610bc652853d158214545f98b65049a1c22385c7b702a316f42d581510e16091421b870d07da2bf401b86ef0dda1ba42dc85ab06f20dd41b7836709b219c42f28c5f07fe1d3611f82248e1b16cc2d5853d0b7a05443858245086e00dc37786ed0dd216e41ba836709b219c42f185e5076e317c3868cd3189a2a4c25c874c8e1b1bb437485b90b56136433885bd086e034c549870d073a0bb43d888430f1a1d42122cafd006e1bbc37685bd0b560de41b78367049a007c16a8225060e178c122842f047e0ffc568815d07dd091601b801f049a07d455f80bf02ae2b441224751854609fa385c67502a316f42d5837506ce274c21b81510e160b043a88cd9180a10743ae47518b5616f421b85b909ae0dd41b382c1106e2a1c4c1841d18021d445f3470b95261c2c5108cc7154a3012385c5b30b5614f42dc84d70e15274e53a81518b7216ac26b86ef06ea0d9c15f8151193a336451082b1008a274c588415186ce0dd415f85b90b56135c3758789106e011458986cd0d261a440a84ac585da28ce11582268f8b1bac3748ca51466016c31b85c30546200c5ec87eb05da1f14355850d07cd2b0e01b87bf0546034c40982d4958332e465686e90b6616ac652853d146614545b24abf849a007c0614abd8c322d3255dc41d1f112ae628a8c228f3710745fd879b18012ac6667883718452abe2d585b30a7e16e426b837506ce0b0441b863716b2333c661851718c52a762de85ab085e0dfc37586e90b720dd41b38c951912327420882bf0c6e135c30e86a70a1a14e42e18c53100601747d54637953a1bb43748636954b016c3d24aa18d3a40943e247658dd22d843668cc31802016c3b24a93946610445fb49838dd61ba45af8b2b0d262d823b2c37f13060e842868764950f16e42d584d706fe16f41768a75086e0fc42868a870d9a333c600841d18452a1e1bf86e916c210744028bfa94eb00dc1ba836705821efa385c8370e151d967cf83e68e1716f42d5842f130628cc385841117ee330c12686cd0ec91efe126801f03f11ca60228cd9189a1efc25e89d28e270c14114470d8e1a1ca437586e90e2528e67c2878c8ceb00dc37686e90b7216ac1ba8367057a136433a497ba04207a23c0c6eb0dd20c143af86aa8df33e341ce464f8516072201ec36706ea0afc3c48045210209e437686eb106a00f432684bd163e1a4c6264337897a0e82069c37f070632b201bc5cb0b9a00da01ec36706ea0afc37685b90b561e2426f804515e6193457b4037866e034c04685bd0b560de41b3843704a608a401b8a33150e2a54840403781a602341b3837904a608a42d585bd086e0cdc1bd8a3901da2a541828f79007a06c401b403d8b92034c046836706f2094c37c81fb0dd61ba453a8c95198633645608abf03ca016c348878107ce1e843e3403781a60d9c1ba85c9057e02341bc82530df21bbc37686e906f616f45498037043203a401e403786ce0dd42e482bf01a602341bc825315261be437786ed0dd2087401b803d92fa25ec3278b06806f1be4069808d006e00f40054a3986ce0dd42e482bf01a602341bc82530452)) (q (ReplayFast.packedGroup 6 0x17e2618c2b10e6d30b610581d898530a3c0e64bf397e609f25a1c1fb16850c5600e8314984720541d04837906e0fc260fc18f014d305e0c581609827090c0f24c0d803a0eca604d08b0d8d3016244879498031c1c0f44bfba00607a25fbc51508d52dbe4168c0e95570e0c5b74aa9855e2f62553caab154e1a4455447ef80a61fba3dbc0530f6d2fce7bf846897df072c5f3cfcf0ed92f8e7c581e697bf082c00d81f497ab005c1c8426984d218425e0c02303f12ef61a781ae9773140427c83ac975b129c1e2801507252e9e30e8539174703b42424b97876e179a5c9c0c3017a2e4613380ea971b16a426d4b8b897611aa5c0c41107c52dde25b83a096eb04440264b73841a2c740fb81db05b20d241604b718b2610ba5b7c4bb10252db6300865896d713fc8164b678d76422c82b4b658976119a5b1c2a303ed2d8615881e68f3f0ad40f3473d8e7a1e7a5afc53901da2b3a5aec36b06e20a6a5adc2b304fd2d660d680c2964712f45914b53864a098c1be4b5197aa2f4c1be4b4d98b631641be4b49856209ea5a3c505024d2d16137861096870a040ed4b3f85622cbe0f381fb165d2cc6416877c965f2b340ed4b1d8b9a2c72595c45900952ca635c854d06312abe25d8aae96470ad432c4b21896e06ea58fc45107612c7610681f49637085c14981da963312242868468962f11643614b13895a0e82588c02300423862511c3d914452c3635786a7064618da3f5c2df0b791e062098780858f121423f8007095a1faa161c2c706c20b0a3c0c78114352c2e252839296130f1c1c84b07894a0e52582c50d095a2b3a580c2b30f5d2bfe17485bc95fb2b542424af98a4614b42e04af7900e1fea579cfc5150d2bb62528ad989062b560038394959f18742434acd850209ea565c4570c212b262288610958f05840df81810b812b0e2de85ea958312442334abd8566208255cc48908d12ac60118850955f0ad40874aa580220f241c94a9f85ae0c6254ec3c307612a4e2e583c707612a1e0ff81ca94eb3f8c5104a2380220e4a428c5cb10a1288620883a093a70ad40f449c7a07a043a39dc73b06b91d26416874893073e7c1f3497f8e761e7a382c7050da921461e383b2909f0fcc421c4890729210600a8393072213e42b185c0907313f42de48378a1a11aa41ac2ed02bd20ae14581ce90430a2c13d481f876e12241c94803876e200c1c94675865219d23c4c7890b85207620983e31f3e0e8240cc391072a0edc24481bb102b242423348138226202e08687451fe920167cc879304f5200e244846686070b6c16042fd85fa0c0a3fcc27b01ea119a3fbc28d04f50c0e181837c865f15b4197818a8fe71b5c3c547f1880a0e520eac28103a91fbe06380728fdb104c3d247eb87260edc0dd47e9896e12ec75141c983f607223f3c4ad08120ed23f1c51707620ecc20484ad07ce409c3ac47db83f607d23eccb4f0ee51f5619686368f970a243d647c589220a343ddcba308cd1ede06387b19f461b6c03947af85161eb613d87ab9f8e073a3d3c2890de51e8e7df87a1904e195a3cdc2ed0e911e5600b83948f132d3c2334783802e07723c0c3e3076e0fcc1c847699f0a06ea3b2c27b0e8604323afc3c9003a01223aec3f507c51d6628b846a8eaf3ea41f3475188260e823a4c65908d61b2c28686ae8e8f09dc0e7470787061c1a06ac1b701a91cfe1c1880482a706e40a946fb8a9e4262368c4f10df51a0637286808cff1b9433f417b836e05ea0bec1b702f919f637086d0873f1b9433e439b86fe0e6a0ddc37f073d03660dd80d8824306e4090411d8372047208fc1b9023d1aee37186ba87c70e041f143e587020f921f0c38107c10f9e1c083e68e7b1fdc3f4473b8fee1da2001c7a100051ca63d087948e471e843a447218f421cfa38ec7a10e451c5e3f587588e1b1fac3a3470b8fd61cf2384c7eb0e411c1640e87ca8e0320e43f146f790721f6a377c8390f751bb642887e68dd7206441046e990321d5a36fc8190e751b76415880a8db720ac38e46d990861c5a36bc841103d170e40185c28b471fe42d146d58fe6168a364c7f10b451b1e3f785a28d8b1fb42d1435d8f560d72001c7050005147637185750d22153428e44678706119a235c38308d5067e0da819e834306d40d040d78376035a1d0c37f0741068e0da81a280f701ec37b459b8b0e166a333c6e90ccd176637585d88d87070c36f45578386155a067c015019d04ae0e0812a8d83005c1c9435783760d5a354c2e120d91a3600990168ceb1bac817464f85c240ca075c1c301d503960e180e481c7070c07140e9838603a2073c1c301cd06160df8184830706fc0c14189837e06220d8c1bd036106b60de81ac8c231bbc308412583820492093c1c1024d18de37586c88c0b1ba436e45bd8dda1a320d5c1bd035506be0de81ae8b731ba436d45b38dd21b622d5c6e90dad11f637486d488731bac36344338dd61b121bdc6eb0d850de637586c086eb070c302420384060d743d3836f90721e0a1b3c6b10d590c661ae85a320921eb214cc7a306b904a61ae87af0f59034e1bf84b7157100f62e18f7d102900e621c85a9086500de01e80370072033630d85c680a3090c20e8050807b00e401b803d011718742e3404580b63fe201ec039007a32e465a86cd01160c64511403d807a033401c85ab0b7a) (q (ReplayFast.packedGroup 6 0x315c076907582be26a6176907481a3070c0e089a9001a03424d4cc3b038606fc3468c75190e0dcc1bb836503822ea410e81ff057a0abc60c8113135126561f981c3037e1434002801f0032008488e9119044e08a41158241132a315c6438ba900aa2f3c3468af318e926561b981c3037e0ddc02b805d184e2f0c6288b9b18aa1a34208821d189e0f840ff89950f8144661b981c3037a06fc1bb911900ae01746138bc318a22e6c62a80810d1a087c10e8c4f018207fc20489950f820f8288cc1c3037a06fc62b8055179e0204346822b043e03042049118a24b0abc641512385da070c0df8241043e0204890511f9f96311a88ed11f223944865df9075179144762df85b5080d44661b98377043a321c5d48ca1187631d488e9118a23f007c00481bf037a057c00281c301020bb41f9850d043e030420480011922321c5548c3aa23b07fc4ca876c99230004648511b8d662bda88ccc8717522a1c63a5117837a06fc0b08c26a22b053422251138dfe09fa888c2af177d02c622980b0a21f0b8416c81f6a21b1464235510b82be257e2b0818a879f0f3c00e83b089c3257c080894889bb13842d384dca213025419e81a2a20f0b5c1cf51058a3211a2387c3ff0e1d440e28084f9076544062d285b1086943fe21483eca1fb0e8c86e8bd50ac61b0287dc5d1206943e625c8466a13b12f484e50f783ee0d2416c80368aaf006c007855705c6076a620c23b044d155e0238557188143d62af8438a1df08d487750f3844e08a411c823521e3092c14f50b98b9a083417282df2172076a877c2390b9a083410f8b1d03e600141a081db05b20a7a7ebc23b1fad433687585b89faf08941138fd7219943862b490e08163099c05880e6a1db162435185b2a1d70d441a38228a1d3141c28186c0a1cf0d4485750e58d56438e35786150c6d433e00b90cea1c33fcc85a8438a1b7436c1f650df8b0a0df427d84f90d814376148858d0d8213e41be50db802e0e541f78bd50a02161c2ad844f06f92c6658c83eea1b30fb41f883b1076a424e2c29092a19b004c11d8c49218a43340ee50d78d6618ba604cc090d75435628a8468a1a70014867c227044a07640ee90c7063a433a866c31d219943461828164a19f0d0c866c265053d432e2b5818aa193159c0c550c783ba0b840ec471d8bee1c7440750c58476004c62482e103b9430e0048acf090a13e426f5033804640ca860c00f041642f285fc56306f942f60ec832503b542ee10685cd03b242e600281f6a16f008c1da50b58646089a859c31d044d42c62268434a15f164c3024bc18ba62f0201ac113006942b628a9086a157173483150a98a6a2b3a853c229063e0892852c5930b71428e17c815f213f0cac113509d87424094086509b88be09d43085099904e42563668658a12713ec2b95091882e0f9a843c3e7204e11aa842c3050d561abc11386150fa9420e0c58162a1030ff41e2837ca0ff174c01181f505b608a41a09079a0f208a283dc591036108f611e8226a0f3089483bc26b063e0a7a836c20d0b9a17a2834c1f120cb0d04114505d846a0892824c01f2091416e1d18430a0b330ac5ca904f8386070400d904ea0a331440b58c10a09f003c1058046a09b070c0de9049849a02ea821c4b91ff52bce0ff81e50eef2bcc3bb4995837a07047c28f7b0742079c0828107132940e620b907c93ab070c0de81c113aa252404b89a0a067174c1d8502f8b2206aa815c10f0742409639187b8a02f13e4808c58d06f9403e1a2858b02b606b2806c51b07cd40161c08fac97c70abc5f150018656419a7ffc26704492d9e33187ea8b4316742cf85a10d260cd45b34ff98452089418f826d047d3fce19684389fe3142c175902c9fdf09d40754a8d8a16049a4fdc4390baa418c31b49a7934e2a3407989fa9fdb0f542f44fe98a6a0fba7ebc2250686089a7e7c55d0ac61212044c089010609b40744b5384220ae40fb4037806e2d4a420c03710812b1e01b8ac695f300dc57c42fd806e0bf22b9c0370ae50a4601b82908b8300dc827437d806e170214fc03706f90a7614f836905393f3632986088f5314343d44ae785da08a250acccf150526fe57389bf01e6285255bc13314612ad60298f9895672ad455b869115653f1e31784691f832d3c4114fbd839e1f642344fb78812286a7d5c3ff09313e860fd81da94e3160c19f9064932327bc0808990949b27a4081898a946f28dc5388131164d292e076853902c1278e4f18a4d0272292a7cfc0db00913e5e18282269f1f0bb413e4f8d802e002a7c3c0571f070e047cd4f7d802a02223b0c17b06ae41ac3b04f7987ea3e9266cc2af04f533561db8a1a815b3e5c5434037815a00da669c27f0f1a3dec65f4ccf967604c45204c1f80b2307a663c7270149330e7e281cc99731dac0e64cb587023242658c05d07cd00f601e8762995b008c0fb4b6f96de1952652cc0f193b3ebc13d4c95870217ec648cf8307c132361c18fec9913089c1f782ed0a1a1a6a642c241044932061c1879698f33f2465f473f8d9a1cfa638c4bb0f2d319e1bf8f9a98c700648394c5f8a6e0fba536c69114d9316e11f822698a700548394c4d80460eca3f1c05d0fc5312611d801303b1311615187be8f470acc3d14c418036003c105804c985b003c6164c3d871a30e600a84068cab1b3432a4af795ee) (ReplayFast.packedGroup 6 0x24e66a839080cf1434068809300ce05742da85bb08c2122420484ab18b6095c89547079ffa1f3a0aec15d038606fc067806701261024068850d0e0d057604983e90f2a070c0df80cf00ce1024068850d2282001c008815d038606f4824837306ee08740df836d03820a5c7fd84b9185e30ac60391190512269a0aec1bd037e425c0ae815ea283024c1f4839482bb0bb40ae513d8462072a899c1cf200e07a262dc3a112121192383cffb09722efa0aec053072e11842dd85ad09b22f9425c87031f61019e62d809307d21e540339129201226a4011909718b6034429d80930ba6102423085bb0b6a143424484ab08d2005c3e785c700161d2c309815d0e0e2f6c1148bdd04821d8a62dc067225240244b7912900ce40245e280d1212e26a401181bd037e14341448c5b000e057c176827d0f262d3c2359111895a214262dc36d06ee002c0ae8c5a978b0dcc1b6837706ca2f140298beaa013070c0de90489f7b0a247de496f9776014c5f0406781260fa40688373038606f40df836503821434804806712de44cc02a8c552222002405d82bd186a30541209135855e07a43bf877d169e3ebc235846904f603dc5265133838606fc0678bcaa223024c1f4900900ce06f40df800102be0bb45548c3492df070c0df80cf1351019e04983e921fe0ddc1b2825301a20dcc0e181bd037e0704286912904520bb48888bb717ca0af41578fb1149a019c030896ea223014c121911115ad425e84b805300b22f0a84bcbb700aa2fa2804c1c3037e320c87f8bed00a6033c5e44ae785da425a53ec1e904fe29de1208ae68e0f014c8044093838606fc04980cf0e0d276e0de81c1162a29f408089da933f06f40e0899f020a29ca383c0d1038606f4286870701a211842dd85ad06e6070c0de83652266014c5ed84db05822efc25d82b314ed44ce0688bb720132ffc23085bb0b5a0dcc0e181bf06ca136c5f282c109760acc8994707a09244ec80480c1048244d4895836506e60b1423085bb0b5a135c383846b0f9e3e147bd913d19262f6c623870303d144f60e181c1037644f45ca802d005e252289ec1c313a62f245cf8703005a25c289ac36506e60b1423085bb0b5a135c0e181bf179632cc61a8c8309760ad4899470788c216ec2d684d7226a32cc61a8c8309761c1c0f2513586ca0dcc16281c3225611ac3e78f85207a3dec0f28bc9185e2e7c38181bb12e200ac086512b896e12e4623409384ae17242e3850d01a216d42d684610c3215048948092a24718442f342bf8d663f1a049c0930b9206f40df913b22562f5c5df9135224600240af82ed057e3ec2891c3b5095a448a89ac2af225a2f22895c05317ca44ac1578bed225b008c549512b80a62ff489582bf895a4062049c4610b7616b40de82bf157e26a426c809300a62ff45f284b90e0644ae3e28be08e07070c0de81bf03821c0a049c9a9176e2f5c5df805308c216ec2d681c3037a070425c84d913aa448c2708101012629ca891c7c5177526a65e5805317e10afe0e181bd037e0afc5e58c8300a62fc406080bd048200240af89a918690afe23085bb0b5a070c0de81bf03820afc5e4805317da02f4004815f09b230bc17684b90e063ec215fc619057e44ac0298bd7177e448c5dd512b97fa2f945f0912389720abc3e2509789720abc7d8495d838606f404d809f0122257283ac3b703f617a215fc4610b7616b40e181bd037e070406080bd04820014004815f09b20bb489182bf097211ac3e78f7b03d21c0e4c8806109c10afe0008c4b0ffe310a068c5ad038606f40df85b5057e172489a904901a2030405e82410012171c30c861b1916150483a8c3e81a30afc2e4912b06e60db41bb836501a203345a840d181a20fa42049135227644b40008055212e44f4381913f8b7616d4255838ca27b0afc89bc5c9019944d6068913500aa014c8985135a25603445db8059132940260e181bd201144b612b82bea12f44b465442bfa25603442d68373038606f41b6837706ca0afc02c8055176e2d4489d90490a6a2f742d98bc917962f6c2dd85ad06e60d943668bbf058a137c15a9096857f44ac06881c3037a265402991312276412415f853718a2315463085bb0b5a0dcc0e181bf06ca0b1426f8c27056a44d215fcca9199a0dcc1b28c8b057e0ac489b513b838606f489cc021085202f289bcccd0b7616b40e181bf072e135c61f9135897a44ce4b88061143944c65fc853717d129de53b8b0298170a24605512f83ca3142896c53718a944ae0689129838606fc067499586e60db41bb836516a214dc5e140d181a2070c0de81bf132a32ec5fa805300b22f3c62b868d01da31d40af82ed002a070c0df8081045630641448fb38f5609f24cac0d1037a06fc02e805b17d22fe4076815f05da016c02b8bb7038606fc3468beb00022f841448fb281a326542d681c3037a06fc2df80d1085e030405e8abf0482001400480832252321c5e78c3b00aa41d462b5129837a06fc02b805d1786448c0af40d1932a0dcc0e181bd037e0db41bb8365004202ec826824101a2015c02e912917922d445e180ed20ea2efa894c1c3037e447600a8082932b070c0de8995017a02ec2d685bf209a10bc88e80d0a24f0a2413e511d838606f405e840907e614346485119972a07fc61540d1848206f40df8cbb190e30ec0688bcf00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x98452485df14fd066e0de82d30bc229220c3c5bb06e606f443088570cfa192c2de86210c72125a0bec5ad06ca197c3024179837a06fc198833514c2198401d4121837a0ccc09881c312c20c3c08b8373036606fc1b68179149200a412e82d302fa00ec4898a7f0dce112c0cd833114c21984540812121420364078872f14b6411c1b78681030e1884396412185a6097401481bd037e0db41bb805f00d205ac4f18121047e1d3c0e28255030d066e169825d00520d7441f81ef033505f608b82d3038606f4098896104ba00a418781b30b7e0ddc3708335107e0d740b581ef01b2112c24d4179837a0ccc09881c312c2045c06b81b3037e0db42da817d02f20d5416482d7059e29845408a5b0bba29fc22586610076231c325866314f615ec33e885f0fea07ac4fdc63b0c6d231e0de81bf0262198401d81c312c2112c18785bb036615543f581eb15061aac3108cd70d76215436787f48cc316b41b286610c0905e60de81bf02f20cd43eec03b0c9e18fe2d683650c7d193e1b685b50f3218da31fc605131a16e20bcc3330262070c0de89610b7e0ddc0bc82610937184453f4179866604c40be81c3037a25841878117036611141ae814d03de097c53781790bc22a0224bc6bb150505e61998131037a05e452d8117038625840d9817d061e11140a6835d03de097c53785df14fe04a43ee885706da16d424b86370c4218fc53c8553093505e60d98333026205f41878445029a045c07881790241126e079849a892f0ccc187813101ae06f40df81eb15061aec31285ef0c42296c32789e284bf00ac2248121033705ac06c417d837a1b9c3728a7f0bba2a020bcc1bd066604c40e18961022e0db42da802b14de05e437386e314fe27ec5414179866606f409888c7022e070c4b0813500061f5c0158a6f01e20c3c0d981bf025211141ae87dd029a05e408e825f146e05f41c28a7882fb097c0e181bd0b7e16d42a9819b02fa017c3db840717c244e424b8c15097211aa41fc02904ba44540904333837e0ccc41f8a40933b438c21c49578c2a1aba41fc5b506da10e431b86150d5e1e662d683650cb7095c3024333837a06fc4f883330386255c08b85bf0622196c51f879909ee0b5c37181bf06e606cc1b68129107e1a0431086250536284a4c6c6190d59244e2df83770c211e6612d8261140e2d1451e465b8d62045c32d86ab01ae06fc0e18957037a27c43cc8a3d0bde281c3de8bb3005600a451a85e113fd1ef648983d903860db41bb81c1009e012410c87bc92270064601818f18951e660df81c312ae07042ee85db13fe013c0148bb28cb71ac42dd85ad06e60d9432d85b30b7a1854356465b8d6206f40df89f1022e035c32d8661143e04043568c4a81af16b41b2868f0b72035a261c6c90e02130a39dc1bd037e29a40998a2e8dab06f40df8ab6856f06f40df81c1131a04cc4ce420386ae05ac08e41eb826215645414117837a06fc0e089a30262264a06bc5b506da1a3c21c81bd037e00ec50a916f14562cec2ac831b14ce160c19f81c11396070c4bb86e10b5a06cc2df83770c222cdc2fe8261089617ec5598b2d03d610bc21a808d04061b54362831920d63e5406b81170345080e27584f5166a0e8c59241eb8b6a0db43478439142a45bc2df83770c222cdc2fd81c312ee09842fe86cd037a299c0df8a2b16760c6c2c1833f0382272c37081b306ca2fec39d825303be080c54881eb15ea040416482990f320ada101c26100520b4c101473b838625dc2df83770c222cdc13081bf14560c6c0e089cb037a299c48981b3011a093439d8735200607a412b8c9297f716d41b6868f087228548b78b2d038625dc2df83770c222cdc13081bd14ce06fc5158b3b0636160c19f81c11396244c37085ad03662ff421b808d049a1cec359873517f6323a39dc10105921cec0d14bfd88521acc5fe818f188528560de81bf0d2e1a4c50a516f837a06fc3488ab7956e29aa8b6c1c3037e0db41bb911d047d45ae62b83f5178545a61ff8015152e0fbc87f85c107212a8602e82f50a3640343668aa08f531ea4234516786a2094c2e88604a2cb098c11f50018ac240028b1c75502894586282902ca2bf09340fa515d8b2206b28adc07f219509b613680eaa2b3016400144a9894e12a41be4fad80b63eb28abc3b3089e0ed28aac325052d454e1f7844d07e145462ae8406a29f04e413e4c0d879230327d6c381082e3eb28a6c5970b65452e2ae86c108aa437a8a4c24f04920a7a3f8c0150fe1451e1ff83eaa28b0a248a1c1cf22832b1413e513584521abc1278604a0370f141c95017889a18747e7861d159e405c2424cd5893a0e4a648c00d1f21316e28a846920361a6a4bfc35f060243ac87240d186660bdc4bf81a080cf14340e083650b6a06fc0de81c306e616b4068846100ce14fc29e8c5b192241243898241057a335402b8c3b190e44d460c4cd5837a06fc0e08bbb177e44d45e44c91837e06f40e18015010602041f9822b060a1a340af8009017a33542048c909ffb172c1e385e69f7b001c0414c5b80ce16d42d680d108c214fc29e8f9702ba070c0df868d0456143466a805b17c22f945f58fbd0f96124415782b317fa2fb462d8bfe99ab306461d8c7505121eb47de82af056612446438cc1197a316e2e8906282bb0574029805b179d05765fa8057176d) (ReplayFast.packedGroup 6 0x6f40df8163007604a462b81170b5a0dcc0e1836d0b7e16d41bb83650c2204dc630860521ca10e463286cd02da317430b8b4d0a2a290c59e8b4b16f62df44c0830f080e156402f8fb900b61d820b6c1bd037e058c01d8c610d9a04a462b8381022e03645c485bb06e6070c31086b3223616f45238b8316fa26145a0830d00d22e14306867b0df504de2df83770c2216b41b9836d0b6a0d9430c86130c3610e463285b918ba2d34359851516f232545be4129837a06fc0b1803b06da16d41f88229044e10241f7824104560fcc094863718ba04dc0b681730c32446c6324173837a06fc0b1803b0b5a0db42da836518c2181401e90e518c905b62d6837306da0ddc1b28383169a186c30e8c610c0a31940a9c6cd0d6624fa09bc1bd037e058c01d83650d5a319485286b3223624e449f8697122d04a611382290b5a070c0df836d0b7e0ddc0948c51049a10dc5f485d3026e0fcc115837306da0ddc1b2823b209e2f0c2e38b9b0c2e2d341c187b682530ddc11482410812089c1b9836d06ca077c129913b18aa04a42e3815302da0edc3608489094a2d342e48c61096e308a0b6c85b056217246304153838606fc1b68377026f033c11f412986e60db41bb83650c26185c6308b4d023b12dc61840d9823a193c06c4117838606fc1f9916b010e1a348b640d9823a045c2d6836501b104861b9836d053504760908117807606f40df81630b5a0d9463281170b72047434a8693150904765368a66822f06f40df8163007631942da836d087216b41b28a8314d61a5c2dc8a8881af09040e181bd0812030406b40d9931a181206bc09917d100ee2d6836502a6196c0a98621026e04740df80d9022e04fc0e181bd0272253448989f30896098437381c1130e225c06b81b306da16d401d90e5066a10e44fb854d06221aec42a88570b9a172c3fa8129193232dc27584f505a60b241684153826e04740df80d9022e04fc0e181bd0272253448989f30896098437381c1130e035c2dd837306da16d431b815313ee00ec2a68311066a05b427b85c90b7a27d209bc11d037e036408b813f038606f409c894d122627cc22582610dce07044c380d70b760dcc1b685b5026e18dc4fb854d0622054c01d833502da13ac27b89ef13ea16f40b8c65d0b8d05b60de81c1037e261c2dd81b30d8a0c6442c82c905ae19f44f489f50c961faa0a9c5b506da18dc31f4137823a06fc06c8117027e070c0de8139129a244c4f9844b04c21b9c0e0898701ae06cc310813713ee153418886bb10aa1fd427884eb09ee27b44f789f50c7a05f44f3803b059e168209bc5b506da418c21c411d81b2045c09f81bf037a04e42d683650ae215d44f7803b0c0a199433485c6822f03640de81bf022e27ac09b88bf1f35045e08e85b506da26740e181bf01b204cc4aa8913145a112c13081bd023a00ec37081170aee0adc06b81b30daa1aac2a685ef1406054c39d82d709ee0c643fa86b9107a1a020a9c1c3037e25543de8bb3005600a451285e113f904861b685b521c904760df80d9026616fc1bb811d0c2228b208ec0d9026606fc0b68a09022e070c4aa8577056e16b41b685b506ca18142dc81210c96186439d84f702a6153451886370c42047488386690cd620cc5148a191f2a041c884416d822e03642bb8133056e16b40df836d0b6a0ddc1b286050b72192c30c81210e7613dc0a9854d146218dc310811d220e19a48b3866b106628a40468a191f2a041c0d1415381b20adc27b82d7038606fc099895508961b9c2bb81b306da16d43fa883d073e188431b86ac824316b41b28605038606fc0998955089609843738577056e06cc1b685b50cc205f450c8a2902020b2427586830c6e310c59486d4823b06fc1b685b50a9a15245188a270c6a18da08bc1bf037a0cfc3ee40d9822e16fc1bb81210382045c4e580d9167213dc16b8179037e28ac0e18977037a299c0d9836d0b6a09842258153199e10e431b861502e60474189831702da05c456e8a9b2142009c0148a9120621aa20b9c1bd14ce06fc19f8799007504760c3844b04c20c641ae816f02e607bc8468357031e04720c3c261030d054e13084f705ae0c6c0a981878332065c0c9835d03de4234101415386361564225826109ee0b5c18c85a3032a064441d835702d6054a06cc179022e07044e581bf1456070c4bb81bd14ce035c2dd837303660db42da81eb01b20b4c16482cf15222bd456e85dd0cc22cdc01d844b0b06061c31b85bd0bc2333c3258b250ab213d453841878382272c0df8a2b037a299c0d986210c7a18ec5998ccf0aa613c46044179822e16fc1bb86e70243184459b40d9822e09540f581210382272c0df8a2b038625dc0de8a6701ae06cc1b685b506ee0d7482b844503de42340c3908b06de2c940cd8a9100521b4459981790c6e333c2ed8205166e071422585ef01b22a6c02f823e8337045c12a81eb0242066a12ac1bd14ce06fc19f83390076198457a41eb837e045c51581bd14ce0db42da831306362b744fd8cce833707044e581bf1456070c4bb81b306ba061c2f08b24830f42340f784f504bd05e63108639199e156435d4121838625dc12e82611522177459b411781ae070c0de81b3037e045c1998131061e258409085990b3e167427884eb09ea13dc53c8a7b14de2a040bc817d0076061c0cd812904ba)) (q (ReplayFast.packedGroup 6 0x3b47314b839c762df60768e4496f701746334b798f8e2e025bac7090ee52d9e80589fa96c73e3c6204b53845609048994b4da00e073a53ed0030e5229f2503ca07017d2a360c78a8c969701646ca4b418b2a06b259ec6db00e92cee1fe8b0c9673014c6fb4b37846241c2501c37f140524264fd890921f12cd6352878a8307060c190909e96670154633472f8e5e2cb61578b298efe1e4c53e4b2780a6319a592c49121f120ae118882a95ef12447ec4af580aa3e6256ecfd504f52b4e39380a2956f052438b879295671e4c13e4a9f8a6a0fc254dc4bd056640aa548cbe7150901461bf8050951b12f4087465f8cbe1cd24dac28b13692a2629d83f0950b0a240e64a83855e19ea540cbe7039929fe0fd8b7494f30a244da43678dd60bb428683670c5d29c60f48a6f84821c4a536c7930ee645120eac72903f6075413e4a6b85b219ca16dc1f905b607d2397c4b920162d3c3978a148eb71e343ad8792938f271c3c64a0986fe10745044a6986fe299e02c8f9a8e9f12e41bf874e94b70dfc5294a59857207e2529c00314931ee43eb873a948f1dd43949142946f0a2c51b4a4386fe170a520c24d044920763ba881c947f1f3c7d8903d0276043a51ec2b318fd28de607864f0ff528d68058a148beb1b742fa4a3185123292517c28d01f9056600483e902b202f2516c261086d28ae17a8fc290971ca44254a2984c20fbc2988436944f3e643d84a2589fe0492168c0db0012001c2b282d1009528662d285b1085d285625c83a094270e0c504c4b91f111c1e25c870721f1281e05e834f0359280e37e90f888cb145c3c087d708c927fe28b89fd88223fea4fdc4b903751d6e7c2875a93ef16942d784d893eb0204042856b20cd27ce2c683f0846f08dc11349ef853e417c2dd84d887f70fec1be842107d909d61378275010927b61f883ed0b0a15742a049eb884e0fea4f4c43707d9279e0df81c301012796375862e93c71b5c3fd49d187da161c2a049cf841e0a7a15fc515057d272e19290b293931acc34d49bb839e17e436e876e936b09ec3d6878d04563dec7f0822493633dfc233499d8812125a4c7c7b9037526361a8866e8c770d0414f43fb87f618ea4c2c32120cd1f6e3ba82410fb607324c0c3f122a640424bbc01b03ed25d65698a53020626d24aacdfd082237ea489c8c714b204044dd48c7820e04144cc486188222a8242fc34f0361099e13380e890b7073442ccc9d0ee1215e1a885b890ab157c1bc483f8b1a10da41ec28b10651fce3f9862e90770c8c1bd48378ee61e4c419c1cd03f62d8c13d481d8e52451240ac213009920267d48cb08feb01747cd47ed8e6a1dd40ff8a870daa40523eec4b70bb11ef629383ee8f631dcc0e647998ab6158c1f747898f021f5c3ac478180ba000a3b0c28b16911d6e5a7873a8e9f303c2e18fe720161cee1d0872f881220da396c1ff150e079436ac22b19091b4629a8fe9202e0fc235dd02908cd1aa681e810c8d47145c34bc05d1f491a061458cd88cf709ec0ff8cc30f1519ae18286ae8ccb166439a46638eea1ca48a28ddc8cc31454646465fa0062f6432dca7703d1193e7e28faf228518fe11587ca8c7710041be46358a8200ea306c2f50a322fca2eed09307e1176e02d878081b306e406c45d987061e220c3c1b9030d168e02d87ec8b43008486141b5836a29c22abc20b0aad167e1e190808b3b016c40e4261889a098212fc61704bd16661bf80028b03092c8344577a0fe2f022bac24720b915960068f9e866f0dfc19b419989ee06620bec5c902f905e62e481788aa7007c8af454787aa3352093c2dd024d15162e48b5289eb0174806419b868e066a278c34b22b9126e195915a892f174c85b43cf8b960f3a1cfc35322990dbe2e98c4c86bb13f45b3435788be3fba1aac2eb15190cd61a390ec866715a47f9407b8ace01ea189c56d0bb10c4659084b710290b5e28684ad090d081e0fb81f90412081c87842d380920b461738126859f0cb42b284388593174c2e342b785160a246f04261889e0e4212fc4a509060976003839284ab10741218736840b151c2d285448407124464641ef897a06ea0f5c3230d3e10ca0d9c3f90722068e22783ec83371a8c2c485b883330b5c33f419383be06f40df837706ca0234121825313c9061e27b82d70b0105ce7ec86a50de105b62e885c6826f1ab43558619215d04a62049004822f186c269848681b313dc54f40d7820604044b840478a9a1a5428f403b946604dc0de81bf02c600ec0948c57022e03640e18173189e1a345e18057008e05b463286ad0d6217e4404880d1ef61c247d483e300e610240de809701ae2fa455f912e82db06f40df8163007604a408b8c5707022bdc347816d037a06fc0b1803b0252045c2d683650b72061a023c03b037a06fc0b1812918ae070c3468bc300ae05b409b8381022e03642d6836d0b6a0ddc0e087b1008e27244e7898f0aee064c1878c6501a24394356808d012a18dc4d8916720c5011e0238029001e2e6a0cbc2f70f3a1d6a0c9c36d0b6a0704347869508722742023c1fb038607040148b9b008e002400c801d222e2fa462a81031039061e4ba86910d262c9a0bec6830bc505e634185e482e707140b6916d044d05b62da81290b7e06fc20380150386020411581bd02c600ec3468c4f18ae0e0460589e0826f) (q (ReplayFast.packedGroup 6 0x183240bc7630d9a205a489c91312e9453e8a78468a3eb40ec7728edf0a2a3b7281dd03b0a36146479351f388a225dc21751f18fd212e479151ef8ba2174c26e51ed802e076a8ecc79923b147ae2288268a3d315741f48542a3cf15742a148178d3a211c40b4541840a15042ae83ec968302ec5a080be859b0c2c166456d803e07c20c4c56d0311419e2b39066a3cb0cac11142cd859a0a628f1c6170012120c00291d0a3c3185c24251df84f61e347c281eea3bb185c2528482a3b717141f78485090e158c8ecc4f91301156e2ad84f90b0a0df28e8d1d10725475e28a8698a3ab454c83783f0a3a7424c1fe829107e147461ca90930909473e2c68434a17f0e4c1c884f9217d2c7e1e58b1f0bc547361ff8390a3971464823477784c61dda8e4c053231119ae3358a88a38f173c0a551c588ba09b28e1cddb00a635c203ec07d219545ce2e49172985b006c61651bb87021cd28bac37f1f311e061c087808fa70e0c3e946f986fe1be22d0c61d0b4106d637081b48693006c1a4514b8b9645d240ac01b1029155e1b8855695db452c3ca42518ba209422b2c0190ac91d7e008875e93d7185c576404b8b963032006c00d01b60064025477782ce0d3c12943fb87f614cc4f541e383fe470c13f82ed0452089c120822b0eee078a897c50d05da06340b351178a1a059a1fdc9eb0a520fea826c4b914a53f4e0ee8fd303b10c0e3df855305aa29641a0830294b3174400f824d209a29648dd4fa18b9e171a51fc013225d273e22d8b44938f17342a9801f209a094410889ce827b12e41578fa1147e050409e89c69f430abc25c8ff50fa63e8484749778046445a109c5cd042625da83bc01f0b9a41da8e1c1ff0f1a1e2c7bd8fc503c61b5454351c19fe61dfc3c98a7793a629dc5ad51bf8432003c0ed51bd85123a028ddc553049a094483c51b9851a39d28dbc055211d212e13e884b0d354036010900c972f46345cb51b58f6a1ee47d791b3a0062cfa3cec4b70f392e5e7c28f7b14362e5c0f251ab828211aa8d0cfc5054646840e55077a09a093416a8553044a0c041089076a18312dc53ec2b114fa2922616d0c1209e082c6168235235546c653e87b89f431d1409f810e947f12e451f846a9363191c32082810cf209ec5da86568f3b26c423387cf0fae3dec3948fa116910bde3ce82f6a35f19e42f44b2f855e2cba7d0c28104ee3e824d8c4b713623f2a128c2bb04a207e28d6c457234d46ae2c0829ea35317a48d3c2730c21469625b8466a2e312dc1589170963b173458e51a38c261a0c32051079f5e211c883827c96e717345b951a183f607c2883d1070d35467e309816c93fb12e428a89fc93ff12dc4ff40d38822034a333d0eb0ccd19ae33587129fe73fcc7cc5199897646628cec5171961466e2c7847ca3330ad480851979002119a8cac2b114f140a68148226972f07ec5cb4fd3850207ec7e9465b8cb63f2a7f9c4bb1fe5464e1a986049fe71c345a78ff28cdb0ac460d866d0e69464625d82b31fea1f4c3a28faf021e04fc5ad518f856612ec3dd518d8c16181a8c5c2b1197d46267c58cbea023145484a901108d5461e089810c96e700240038b72a30b3e6455947438e8609ea8c1cb3501f9460602d8dd8a2ff1f7c262463586ca16d41b683070c691836146860ca2130acc884517d855e0acc7a7485990b22a128bdc28b1d0d45e674480ed1cb13fce7f98aaea2ef01640c7916b1fe91cf639e82f6a2eb0f3434585e28e8f1d1c0f4504780b2063c8238ff4a2e71a0c0be85e904e62b2235dc9d309761aea8b8c46722df2d3c594516b8e8a043a8b3cc0f22bf20b484a4fd797da3f5c6ae515d80ae363a8adc30700750d268278348a29b016c02b8d5ca17b002400390bca287184c34186448bbb44ec21485dd21fd02260c08088a21f08ec0ee466da006196a321c6830cd90b3e34181dd0c8a0b3c32150bd841a2f7e58e81f703b6076485e83650b7e0dcc14d8b4502f20b021a4d0c117be082c61681f703b6098c1a4910f053d43de14690d69f433e840f34b1d963a08340ed90f703b144ce8878036a22b3f2488a4347868e1812897cfd70476279a88bd04d049a15da88ac2af194a2d0c0f3511385622ca2884ce9d055e3bba883c6b10502191a878c2af1f3943b679880ed1dc5439e2e79034a1cb3a540768ebca1c70a3479050c384563e5a85bc2ed04fd19de2dc8676a15f0abc40250a1863a0a6a620c23b2052310284fc0f30211423e1579112a11b0a34652508b822603f2840c0db13e910b6216842506f941fe2c880bc956f2adc13f42d385a6012a835c53b07dd19ae873853b0cd541a602a8d60a0bf1dfc0f3505d820e09fa823c6e9029140a611282ed12f140465a7882e93d70fc44f583eea01b10a489d90d8a00f12ec2ec4ffb855e32fa7cfc3f11f3e0fb27f9c13d08d53fbe1a2915c9f3f0fa48199093092d3e2615990949eff13341d94e4584621eda66cc49b02c533561f98b80999f12442344cc3883a382a64ec34503590f7e25c83de992b0abc7cc8b28991f3a9c0768e9087bf0dfc2e1900b169e285423583df1f3531fe28b8c8c98bb145c627c05d08224012626c4910bb130c6118817a981704b407747c98dde1f224e3c9c704fd2ff673680ed1c9d2fee087813f04fd2f9e0db81b901f106660cc908f023d2e2625c8a20970b) (ReplayFast.packedGroup 6 0x4bc0768c2695b706f452b81bf14222b6c098c131184e32c6076815e992716841834c01851a301a5e1c03b17370bb4146918497170edc360496b8b6a18842dd84610956301c24881c3037e0a34508896b246e309c5cd8c2b171606f40df806700c200ec0b08bbf05da001c4f3822b1f652e6e60384910b6a18842dd846109560a340df8a11038625ac5c58061171f1a345df4b8b851a12441c186fd070611a4286803b05da4612573cb9f19160e0c90c4a7797ca016c61d48098b9620241d9800520c616ec2da9239011612aa52fd08f223d20262e585bb0b5a202252ec887101516862d080190386070400883d9009126ae182853b00751cde61a895312f21cda4d0c28b10b516862d080211337172c2dd85ad10a22026277808b09b51d7602b875c8b4313bc2d0475780aa263a367c1c3037a41241b983650579168640481c3037a41242dd85ad09be16843bf8793105e1d5c367898b855e0acc649497188121e92367c7570d1e070c0de904906e60d94162808d037e09fc1768229048207a464984bd0cb209ec52f8a1d0d9e0c2c09880d08eaf070c0de9049188e30bc32d81c3037a41244a945a1838606f48248757201616844b883a10376102405e800912a60dfc1b981c3037a06fc1bb81c109c22644015802d134226ac10e8f990d1a019c030812f24a22f0a4b8c953097a0abc6494953988e0ac461745a1a016070c0de904906e60d9416285a1038607044b889c3005606ea2d0d00b038606f4824837306ca0b141bf85ad037e25e4525895b12a6286c20480bd249216824bcd12b245a30fa4adcc27097a31824a9c37f037a06fc0e089531316266c0978f9892a70dfc0e181bd037e00ac7cc8953025e256a404c1c3037a41242d68c83186a0abc404803b05da0c1462a84ef19662d6c56b8793048202ec2d08ca907063fca404c80909de32ca404c8090efe2d3c0338a5d0a1a30d429a8b8b195120260338c35038606f48248c830b7616b427784df1966274c53b82410f2602ec7cc8009070648748548ca88eaf2e540de81bf0eae292c5cd81c320922e7c2d685bf055e25e4286853517522b9c5d28809085e0302404c1c3037a41245cf824103d21dfc2088808962716b40e181bd0b7e4832573c1c3037a008405e80bb081209040f49023196125e65ca81c3037a41245cf82af0eae00ec176827f0f1a3e147bd8ae7174a00844bc80ba95cf070c0de81e9048202ec060800908122c4c5674757972a070c0de9049173e0dcc1b281c117561d5c01d82ed060a0af45cd82af04fe1ca45738ba922762e9425c8a4895cf09fc3c98b4f00ba145c3ac8ab7020627123abc1c3037a41245cf8b950a1a019c573853b175248840048b8f0eae2cb2573c50d1756070c0de9049173e2e542d685b50a7e44ec5d28ae7172a44ec5d284b9038606f48248b9f0a1a08a41208c01055e2e52932c3f317a9498e0e181bf019e4872930c7150de1497e0ff81cc80e31b540384f8b86fe3e2c0f2525d882e467292dcbdd0a2a2f4a0c9c193151731544d2cc1502d62f2a4b1ca8b12c600ac4d24965838606f44b252598fa62fe292bc90b0eaa3e8a915d22b194149565f88c830b5a070c0de85bf06ee0d94129843704862592912d225190d494e21b83f08ed31da43c64859851221625f5cbe117d6491c42c5251837a06fc0b0498f86fe263a927c1bd037e0db41b2806700760584242861d060d493620e87a4a4970e2c242524980ce3e62923cbe105122faa922c1c3037e16fc2da8bd50d1a101a4d3c373037e0ddc0e081df03fe08744d3524383fe289a37fc6ff1f75490681a8634a16f1f4c7cc850d0f2642dc01d523f8a1a00ea91ed049086d282e59480552305253e25b841d1845064e64185ad038606fc2df837706ca2fc421b82530486064c4a78097141548ee8248be0a4730f1c1c95237837a06fc5088a57026604c45f95235838606fc063816b12a148ce0fd8c28a463418c31ac5ad0c69263e001898ea45f0e041fa8a8e997b30641468cbca45b12e425e8ccc96072ea40898c1894e716b42df8431037a2ab44ea8b03020229ca915cfad17e148a625e87a4a44f104c5ff522588262fb2556c41d244a32824a1c02f005a250a4cbc105020e265a52ed21d1f31293e1c883b70df125965568965012e293a4cfc1bd133e29727dec1c3037e3ef2912c411082e2fc25c7c1c3037a102420b80bd171d488e2098a1aa44316b40de81bf0b6a05840af83050a79487e1c18381197548761bf8381194109161b683770489486e1f986a387061a8a12ac2b5097a095290ccbed0f6e2f2290bc2b717d548561578beea4270db41bb823ea42316b42df85cb086d44c609680ed226226543db8baaa41f16b40e181bd0b7e007c906c42f01791c4628682ed007519fe388867e82570b9c095520b8a0a0492904c5630955481e2c684daa40b1a948455025a04a06ea84ec1132139480e1bd90f5067a10e2093c505024d480613880ea83a3074432351ff8d8e3d9428d8ef48d8f145c28a8efa8a3f1b1c376851ea3fb185c323418b8b62062a03bc45900ee15ac20351fb857a0b042e881f4a3f30af452c82c0a3ef08ec110505f956a417a39cc6db0e71159e2b384aa89470c9c0c5433d894647820d0c33d034118ee16c863aa3070e0c7cc505da0ba1f4a4bac491051a460c3fb460d8922)))) (q (q (ReplayFast.packedGroup 6 0x70441a8087037a07044cb49b78b96171a4d9c5a117d1214e2d0909689eb104427a41938a2a0f92066c193136603344df8853136e27061bf81bf0386033c043836d06ca1684183803b044e08a42868067045609044ed89c121e231424edc08721e22f224e0c37f06e60d9415e8087138243c482849c186fe3e8c3aa86db010e06f40df81c1028a01d41f983ed08121e940838a4c936f06fc0e180cf06e60d9415e8087190631545e582af134a01544508c9490a7214c4db49bf8c363e82429c37706ca094c2d6836d0b7e0e5c21b822910a60fc24dbc37306ca0af4043912524a9064e4d986350c3206fc0e180cf06ca03342d685bf06ee171c2d085cf086e094c1f882290a1a0bb40c99097010e0dfc4db8c51208e2fb24dbc37f211e021a4d9c37306ca033415e80870b7616b489b921f0c6a168481a85cf09b225f45f68be917e204f45fc49a7800e492a066c5d1019a49024cfc4d3092d26662a1915a92fb2ab42d685bf086a021c0e0899f14e6041c08189c092f32fcc5d54909891224224b6c28d122525ae24490f892d3044c7fa86df01f1254e0078a9892a31b344ed494582023ec241aca51020226ca098c0871fea1ba40984803838606fc041473789721e92388c1bd037e292c9104131831e050c38881308e5714547d24697843e02ea33fc4bb0fa5096e654818718a905ce1bb83652276094a098c18f22c63e8a097c1bd037e143428a816101da322a08dc5ad037a06fc2da803b0e56057a08cc6cd1629021e08d83f3010e001c08c8c43025e2c1c077412f82360fcc0438007026203b461f8383072a12247fa8fe708d2143401d83ef060a30ec0978c4a810f05cc61d811b07e6070c0df808722da0fd45c7408782360fcc0e181bf010e0fd45df4173a2522efc08d83f30232310c1b9836d06ca05cc25281871fd2301c3ca8c27060e30ac14b816b0512096a0b9c173026230fc1c18ff51fce171c08d83f31632046c1f9837306da1e541ca8c2b0022301c14b8b950b9a0a244d38c2e82e7046462181bd037e17143098617246205840af850d05da30fc1c185ad0b76136c0988f990fa61e4c4bc8a5f186a2ac4617413182360fcc0e181bf223a019c08d83f3177e015c1f78c3a8237046462181c3037a06fc0988c3b02e62efc08d806700a601541f88be5184e41242048429030e058461780090176090412b87368593200c590411b82362f940b98bbf0232310c2d681c30b7e0ddc1b282c90482090c61782250456467c3029213038a416430880c70f6e21dc2fe887c8593046c5f2811918860b2461a837f083a1e9400184ad0f72286c12b83b70cfd0b2608d8be502e62efc08c8c430b7616b40e1837706ca070434b8fa3203e1d7c5ca80c70f6e02941158409044a094c164919f092e185c26d469797ca046462181c306ee0d940e08383187e185c3af82c9172a094c063886c8237070c0de9049026230ec89d8c3502363e643bf8c2f0232310c0e181bd0d2e1024060824103d2095c4a946978232310c37c87a5076e12b412b867f84be25e20b9c131225230ea098c13117ca05cc61a841320fa1f1c1ed8a770702000a0b9c38102e61434097803b18960bb408c8c430c2a418c16485cf185e306c623417387b604c453b811918860f943e0874b02e60c5e2e5906282e7312c5f283db0232310c2d685bf06ca10d42dc91c7082e311c0e181bd0d9a25f43b141318232310c0e181bd0b42312c0978131004202f405d840904820f843e0874b0ec6095c62341318b42312c097838107b62c4c09880671f4904c61c0800924a21a5c613412f8a1a146c28a8c27187e03b492841218702105c5474119823218840904119838606fc603811917ca04bc5df80150262020c4f38c2b07e608ac14785a118961acc4dd412f92d630fc097805700aa30ec0c38c26825f04645f2812f12d630fc2d685b502e60c5c01d8475067216842a14339837a06fc0af4317980e04645f2811b173505ce6008c0702322f9408d812f091225ac61f818702e6309a12dc1bf0076283429a82f51895061e076853724a1046e1bf8381186a44ec61d4119980e0a340468999025e12244b58c3f180e2e1c2d681c3037a06fc2df81c102322e543af8c3506fe046c5df80cf026230ec2188c2b08261bcc52a89b912d2283c3788805062e096c19c86d7030e18b208dc1bd037e1bc47cc86a50f263f6413e8c2705da32c208ccc07011a26644b58c3f038606f40df8119177e031c91a886f184e3e640768793106a09f208ccc07004e02344cc812f091225ac61f81c3037e033c61d83810de220147cc86a51f8a1b5c3c98a2f04fa046408d82ed066200ec2368131185630a43169119005219fc328896c826306fc0e1868c825f25ac61f8c07025e04c41468be514ae26645e18a23172a26fc4db8945018e2efc00a9238928b070c0df81c1128a03cc4a849bf838606fc0678537177e48d461349b7986a2f942d681bf0b7e070461d8431082626e40798a0e93332f940e181bf00a629dc0678bbe826304bc4b58c3f180e18840de81bf03820a3452b8adb137e03cc4cc8131136d26fe2d681bf06da16d41b281c1141a168462584330b7226fc3498a1695b70db41b28b9b249e03b46494a57837e070444f8a1181e62212097c96b187e06f40df8c0111fa284452b8adb05da09f43c98f99249e) (ReplayFast.packedGroup 6 0x264c636853b0f060ccc3ca458382020e74066812d010e04142c1825b0706000c40287d708d203d460a458382020e740438105194248740018f99182a1f5c3e3879302261fdc5d28caf002215662ac83f307c915661ca8b07091211a46544473838606fc00a92630d1a02046368c1504561e9a232c5cb20310e76256833f10a203340df84ad037a001400481610b960f1c4fc83ac867f03340de81bf22220014004922102c2172c91c84730b8d046e0108850820303340808187037e070c067808703820e743af913b08ca046c92c87d30ab22f4c063858302260cfa2c1c08703860704431880a8ab30a8c0668101030e0e7489d846524b207040e1875f023606fc06780870fa60acc1578bd3199a322c06385cf195a07ec2ac811310c64984018455982020e7423280cd030e0cfa232d13b037e070c067806700760bb44b784650a7e3ec423582a30fae2f04394821f04fa0a041448783178914fe0668187037e070c0678bf900a62f4a232d13b037e070c06780cd00ce25bc1f783f300760bb40e0875f030e021c1b9836502e60af4112822b15ce0abc50f80f113890e7608080cd030e06fc0e180cf010e0dcc1b6837706ca27bc5e5839d0e06019c4d49009057a2c3a080c0cd037a04040df8a4b060a00ec03387110012266c1cec7d319510cfe3e98c1c82633e643c98b5a825300c40fd8cac82371f4c5d54101820248ac06680d501da021c1b981c306ca07043af925100ce046c1c08b03111a134c66082c10566297208dc08701aa0334076925100ce265c08d82ed1f321e4c0948b5b04fa330465e84d323b904a606680ed24a2019c7d187c30382070c3af8067010e3e643c983e7081204a45ad908f1762267c5cf412980ce021c0898813225a021c157853f17da134c4ea4101819a03540768087038606f40e0925100ce0404098875f00422c0c09480bc8263021c60a81130e622e92080c0cd01aa03b49288067010e040490e920f19060abc405410181aa008442880cd01da494423c89b681ab033409685bb0b5a0dcc0e181bd037e0db42df85b506ee0d940e0853d00760bb408084d90262268c4c9894b073a02340109251017a02ec00383a3043e16e44e68081135a277422483a500d20cfc2c180d509122f3c5ee8b510ab2316a1cec1310382070c2d685b50a7a0dcc0df839d24b2057400a868d13ce455492389bc873b070c0e0894b037a268c2d685bf012e10d44eb41318382070c2d685bb020213643af85b50a7a00ec1768087037a06fc5818131022603c45d5894513e104c604381c3037a307409887d3055e016c91d8c1081e3021c08980f101e625e2080c5ad0b6a14f401d82ed010e0dcc0de81bf06da0d940e089d914f628ec0808b0f057a04c408980f101e62ba44bc904f052d04c67d88c1c819b16b41b685b506ca04c40668998858b264450e40cd819a06fc0e180cf058a2f6c6308055073a32cc1bf897d037a41244e042c5837e070c0678465058a03342dd85ad073a137c04381bd037e0704545887f112e040c45642c5858a0e740df81c3019e11943c28bca88cb319c098836d06ca019c8ad42c5837e070c06785ad06ca033409885b30b760e7426f808706e606f46328c5512b6119484b9049058a2542232c39d18ce3152098c0cd073a070c0df8131019e214c2328c5512b616744b88a9e8b3b04c40668465073a31544ad837f037e070c067885314a63162232c5a1037e070c09880cf073a021c0de8465031e16744018809134a225a404c131037e070c067885308ca16744048803810e1fd61bf84bd056645da2cec1bf038604c40678853019a0e74659837f12f9119604381bf038604c40678853019a0e745f88bff06fe12f400187a508122a7c5248bf882630e7490e8465002a200c1f985a10b3a04c43fa8bf4826316741ce921d019a45643e38131198232cc209907c8263021c1ce921d0b3a016437a903d1f321e4c09891590f8e1ee42d685bf086203342dd84df131632841f2813916b5262e04381c3037a070454684bd03de0cdc15a84e10b4627541db922500562ea400d80488b3b0e74066808718c2315462b8be9097a1672232c39d019a021c429846518c2315462b84bd0f4a104c4d9446590a60e7490e80cd010e262c37a8f850b4211944becbdb17fe30840b5813088cb07bc1db92451316021c25e85a110a60e7490e84650dea3e144be84a5019a16ec2d684df06e606f41b6836503820a841608913197a1d4490b498b90a60e7490e85a110111196429897d09120e7490e80cd010e262c6598ca918aa328425d846493170334043922d073a487437a8ff51f0a3f9c4c584670ea216845fc498b88ce32ea4bec0cd0b7616b41ce84df141e285c1b983650b420b0484b897d1315285e30e847e941f0e7490e80cd0b7616b426f80870b7e16d40339055000e0e941db85a110121bd47c281ef1436489c6604809873a3154545813117e10e761ce8017002a0d941b68809060e28361149165044d2026002899a873b0db41b2839d00760c1c1e38808931703340438bff17d22fe41c191908a7f262c043439d8b5a16d41ce85430a7e276e30e89b6873b172c1ce85ad0b76033429a84db0b8e18541e3913f07d20eb231ac0ef00150e761b2836d060e18d489d83770452094c2e98023073a002a4cbcbe11f5a306241ac087037a)) (q (ReplayFast.packedGroup 6 0x1c033806307e6018409681c30382024412d875f22722eac0788bf9018e218c37a87b71c8a1b641158c7b006207ec0ec4091819a06f40df808f0a1a0584030838300061f5c1f88091000e024c2568467091248e2049c00910a102460de81bf019a023c286816305da018404385ad038616fc847923d1905019e03080cd010e070c0de81bf0122061c0768bcf02be0e04033409180c2021c5e9809101262f3c5e980cd037a06fc286851502c60c145ee4093819a2f4c1c1808700c206f40df8093011e2f2c2868f9902c61e4c1768b5b04fa2eec5ed828d0b9e052c5eb409397a601961c1808700c24132031c0cd025a018c032808f0202024c06b899481270194047837f019a018c0308087038606f40df8bcf012648840af806780ce0bb45db9049211e2f22049c063179e01940478397019a00240768b1301262eda080c065011e018c06681bd037e058407680d717a5019603180cd037a06fc286816302c20fbc18280ed24b62f3a031c0cd00ca018c047850d24a20cfc0804063838606f4032904900c60184043837f072e040428680d7192a322a080c0cd24a20fbc1bb40d7810e12e403087d280cb018c030808700ca2fe404880cd037a06fc286816307de0c145fa851518050196066806300c2021c0e181bd037e070403283811f321bd43c986d90126023c286816305da0c1406b8515184a32dc5ad875f19ae423c13f8bb30b9e326415180c7022604a206bc0cd037a06fc047850d02c60c141768063070201840438c1d19a22d6c13e908f199a0a34097919f1991024e06680610702000c3dc83db2442001c209809280cb0334030808700ca0c14835803b19761434048c7d30972023a032c0cd00c2021c0de81bf00ca023c286816307de0bb490f8f990f2609f48478b5b197a321c8cf8cc080cb03340308087037a06fc1bf80030fae0194286816107de001c65d896b072901961cb85ad0b7e27a40438cbb09720352031c0cd00c206f40df818701da49440af850d05da023c1bf8f9900ca1e4c0318067183209f465e8289094a1e5463a4067819a03b4928850d011e0dfc0308ff680cb070c0de9049010e033407692510a1a023c1bf81bf02be0bb40c3806100ca423c643406580c2033407692510a1a023c1bf8fa30f860f9c06692510a1a10440474063819a03b4928850d011e0dfc0c380611ef22fd2030c1bd037e0334033816100c23ef40b9800907de2c4c0ae40618b5a03340de81bf00ce058407685bb02e613640048163010e070c04880bb043e1b3c06b855900ca018c0308a05020a280206bc091037a06fc066806702c200240e180bb049a0e741ff824102c60bb4890409182e603340de81bf00ce058400385ad038616fc048808101ad02462d680cd037a06fc033816101da16ec0b984d902c60bb404381c30382087c08083ff0a7e26a425c836504fe1c0c270883501222eda1b2c08709721d6a080c1bd037e03340338163060a0ccc10f817302c2002400385ad06e60db42df8365020210c40ae823b052e160c15182c123f60af40fd8beb0b72016c4ae919f197a2a9a2c1c0cd037a06fc033816106e60db414b85ad01da16ec0b984d9010e0704489924712ba20d44b240d7a4a60572032c5590b5a03340de81bf00ce058407685bb02e6136404381c301ae070c0de81bf129a01944ac45598b5a03340de81bf00ce058407685bb02e6136404381c3038215644a48947020e25022acc1bf0382018c0308988873b05cc0de81bf019a019c0b0837780122c4a0b9c0cd037a06fc03381610012001c0b181c30b7e16d40b980bd017610a410f8081080e0cfe0038b0882e703340de81bf00ce058400485ad0b7e05cc21a8a9282e716fc0b98b4500ce03340de81bf02c203b400485bb0b5a0fc4908833e82e7019c06681bd037e05840768009000e16ec2d681c30b7e0ddc040815d044a18440b985d3067f0f1c42885c70bc60ce632e84da820303341828cc500b6015c06681c3037a06fc1828bdd18061a5c04040f1819a03b404380f11839023e080833900ce00ec1768559011e09fa078c1131755023e080833900ce156406681bd037e0584076800700760bb4256808706e6070c1b281c10f261ca47d4839d0ebe023c08189f112c2298403080f1057a2eec24b80cf0106102458183f307c1023e0e181c100ce252c0de89a3011e06fc4c98061067e070c0df80cf22762eda2acc087037a0704083810513450e760438101019a06f40df833900ce05840768ca9097632cc60a87d708d2124412b8cae867304041ce855900060ce22acc0cd025a0e0c12d921c867304041ce87d7182a167465087c7095a16842d9868d195212446578339000e156219cc101073a16cc60a84ad0b421a342ce8583019a16b40df85b503820ce407b89930e2214f219cc101073a167490e8f990f26033413e82ed06711a3660a80cd010e0dcc0de836d06ca0704076848323ba186c657829b058225b22d9c101073a30542ce921d1fea1b7c2c184ad019a28bc2348caf195203b48ee45a182020e7460a859d243a3fd436f8583091228bc2348caf094a32a22cec101073a0334096825b08d204041ce8087019a04b412d84bb19660e0c60a8491195e1674857919f19051676080839d010e0334096825b097632cc2488caf0c2612242c181bf03820a0407b82890c8e) (q (ReplayFast.packedGroup 6 0x21253bc7950d8229ce22a840694cb185c25287950d82190428380f094c303fc0b4816494bf005c91c46458b8a191252ec44f08ba02f252dc39302fa115c19f4a5788460fb252ac3b30762294e13089d894a30ecc90383b09497165405c885e947b115c27049a7894a185c1c689a7072528ee076852f101128e60fd91ec943f12ec8cb8aae943b158c0664a198e2a1d02507c723106128162e28bde84a3007c1284a018566477a4fcc5b7207d27c602d917493df016c84849e980a6031c56986f493cf15b40d8439d863a0e720dcc57909d606e421e83990fbf1b143ef84c093c708d4875809293bb09941b88363038127662c684e0879f00440258a23033a0f3c27c85630b1a098406649d787b20132321c5c90c85275613d830b01a11bf637e8466939b0cfc1c2853107dd270613d8b352115021e1ec8011010e288a4dec3810df926ce00b878303b20a040fd908b006a26b62448b8a93570cdc51c8b5a9353186c24284830a42132c06649a58a6e0ffc1fc83fd093a03344cf89a38b2a2a524cfc16702c20c8486543a78a6e0fec4cf800b13460e141d3848093470fe41fe8393093a033426784270759267e1fe8005070e0ecc26484309337146c7dc4999809a2d1c36042718ba632b2071c27101c5265e4bf813690bb1c0442e4245a0660dbc2268244932b08c44dd483582c220d40b2407b974e14e47cb830500f60592032c23100c9264e29d90d093233c7c1458f6093171024544462d93c618b24c4cec91303134c75d497d8a6a12124bcc3ff07dd25c61c180551fe925be19b84bd0f6a20b47c4496d87020fd488d490f85ce0872475c5b709fa0dbc21b435184861b34475890f06a216aa4b5c58708692596183834304491a5e33286971c7d0dee420837a92c3185c57e495d85120a34770495b80ba146c802495983fe25461588a90929b12844a5838d07460fbc50c494b95aa12024a4d2391fca3ff400282e9107221424a3c5890a79251618f89418602024a463c3d50725214e02d9004883f0e6420f4841865a42d241ac3450361205622a80cc80cf116403342eb8a160bac2de48098c36134424348038b2a42c23fcc31d0686024a34dcfaf1fce211c13e84690c521a6a3f7c49d019904de544853b060a04da3e9cccb07ce451a3d3c3ed01af035c1f7479187fe04ba3c2c37f1fc62c823adc2b5097a0432216c4a508591c4622992008e07015459c46d1817208a485383068d9f28f45ad46c3889e033234bc2b320951a3615982af1a75199615782b11c9118ee7578eb7096e3aca1eec3811f7e3e1433283dd143517060ff8f8a8b7f3b841468e4c8b77274c0c790208b6b171424145b3855e16b60f49013021d16863c687cf0ff10b2625b80070f1a1e4c7c28b4f0591167e1e883908b3b185c252803a8b070e44094c403025115de28a90048ae7016c20990ac807700ec241455b801202fa2acc1e50f220e8201dc03b23a114fe01d913289c300ec85f44a980764762239c03b23a910c601d8980885b00ec8f143fb8076476a1f3c03b0ab50e7601d863a873700ec8e9437d80760fea1bbc03b16390dce01d8f9e86db00ec216436580761b4219fc03b0951081e01d8206867700ec8b442fd807643ca14fc03b22910a4601d909284b700ec5764245807643f2109c03b21dd070e01d9016838300ec83c41bf8076437a0dec03b21a5069601d90dc830f00ec86741738076167a0aec03b21b1056601d8576825f00ec86d4037807600da094c03b1081049e01d8af8820300ec17e40f1807615ca073c03b0521035e01d85c081ab00ec83740cd80760df2049c03b053d02461fc83ec811f00ec01083af0ab60fc2043c213024e2052040c6e106761112033c07904d9018e0d28b9280c3039c3618ffe807716fc0df81bd038616b42dd80cd00c2018c00a808307e600ec0768ac70a1a023c1bf80030f8e0f9403180cd038606fc00a80cf010206f401d80610b7e16b42dd80ed158e1434047837f1f321e4c0af82ed047630648938c748077019c0df81c300c60054040823b010e024404982af007630441448c68812706fc0e18063019e487c0308f990f26019c04390b704fe12e4176923f011d00ee06681bf0386018c0678015010201840de82a304ee00ec04784730a1a2f0410f8162812306fc0e18063019e0054040921f00c23e643c9806706e608ec8aa8087037a0704402827d118e0bb491f87d280cf06fc0e18063019e487c00a8081047608ac0308c1d0f4e31ea032c1cf16ea1fba031c0630b7e16d4032840680770e5c2d680cd08c216ec26c8087097201841bf8f990f2606f40df81c100760c1406a8a03216e09f44c880f718321454612403b80c2021c0de803b14ca143482e4065810e019c030837f1f321e4c3bf806307e603340e181bd037e061c03282ed0076057c286800702b2035c113822b048a44c4597904f191501960668187010e019c030837f012201948478c8a80cb0194033409180c603340c3808700ce01841bf8f990f260fcc048919f01262d6c6664093819a061c043922d00c2296a048c0cd1356061c043806106fe000c3dc8f99101a1e4c2dd81bd037e16d404884b901ae14340b083f1000e1024255839b076e0e4a048ccd119921acc7dd827d0bf231ec140822b0f05019e03185bf0b6a101c06681bd037e023c286816101da) (ReplayFast.packedGroup 6 0xedc0c1831103060c2c2e48da700aa166437c87d70f51253e0c1838306162ec400383930912282c561894f1b3e196c2e48f23056247224a7c3831616253c02c8009000e17242e68da71e3230540b58af50486107436f86f901f61dfc0f2811103f600bc0268d2e9617253c2e48e64958738242e487dd1c21282e0c1830b17622b0c2e48b0b1e460ac45058d9e98472bd45944b0b800e0e4c2448ac30b92060c0d9830b18462c2c8b88da6961712241c180550b323fd43eb86df234a11a47ec850d051a0fc45858f349847060c00383930912306461d8409184612dc7324c3b87e214348b7846898330ac47324b0b88560cfa561c1831762196c0038393091217242e687dd1e3129f62e48eaa92bb332c3878a970f321404383c42b0199060e0c187070b9a3c52383c6671762060c32d830b06fe001c2e485cd1e3239747508d9d056612f402a8af5131e1e4c1db87f70726129478b465b8b9a3c420c1c30b025a2ec40ef865b1e3e17247918e5f05860ac43338b291b3e060c57a816b1141196e185837f0e0e0ac432d8b292016257457a8da292bb1c3c54b83b71f6d196e32d870716c207ec2e4830b0b8a001c0d9895d072a0e4c1fe839b08fe14ac4ebc3d50199257600381b3056204b42e284a508ea127425083f107de035458683ff070a40a45f98b4515851c1e2e4865b06fe0c2c7988eab055e07a4120822905da199c8db8da68ccf332c1ff847507dd196e801837f0e690c2e5d880070616323c33385c90b9a03b48768ed91db6393415a865b0efe1df48058faf03de09ec1db8b0b12b9196e15a84bd0b42274c3c68f85104e2db419b430b97620c2c76d85c90b9a3b8c76c84b714920b2480185a18562196a185cbb10012001c2e485cd06163c8c78c8eab1cca12e41578a490e46400c086918703ce044469781fb13ad0c2e5d887e90b9a17241858f111cbe3a8c15885c50cd62ca4792870d1f12043441385a086172ec43f485cd14fa3a8472e82b314920b24391827f04f63064086830b0b4203d44138c230e0e3e2420c80d094fb2ec43f48a7c8ccf17145d88c8f1e3e3b7c11985cd09ba43b478a84bd056a0b0c3358f3312de1b342048b150cce0fc224fc49f099611fa4b1c96305aa102417689aa986b168408646fb8df603ea425c2f50d66146c4254c2f855e0acc78c44ff9f5e1fda1d2c5af09fe15941d24c2b9bf2017470b47d998521f645604c27880a0e3a612ce9b01da3b32610c3fd0f7930761c0805b1f3530061588c00983312ec159810e8ff31fe41134c1580a63fd2608c76b1509301e3a58606980701747c14c019fa220825ffd14f01fd19ee145867a97f315a43564bf59fea1b7c84549af80b63e62103c2b9040d1e5e28a879692cf17a48d685e292c70fc455f900f05a9250e8d485e28053258c4a18967005226ba5f9c37106d208fc4b2822697e3148406644cd899a0eb22dcc5b90c3218125f6c34b03592fae2ae84630a850d6e2c6905a86b306dc1ad835920892fa6086901303d12f9635987f297c3098454e49998022266217bd10905ed01ee29c807a95770dfc55d499b80ba266a475c50711d5278e11c89e29293172c4a445bb80b216ea20fc579083d023e214808e80c716a40314bdf8706472a5eec383238104f61bf813c8f130e043c44bdb86fe303a1d3c0ed074d269607689a48c87184c3214961894a25821a4c011069125f630e897c97af161c8f4432786460c9a5e9c59723252f3e34186130c820ca48a14bcb8ce6163c33746fd87061bf25d8c009000e02ce2e580b294bb0e442e48a5b02fa1a0c2d491a88187002400380c3017a29745d88b9097932b1c1f34bc59f0a2f140dd4b9389fa033252ec00914ba2e4a5e2cf7b207a043401781e697870e0c7f54bbf8b9a42f25ddc231150d1cae1c183f500ae1caa5dbc45108691f8626680cc83330abc15881988ddb1bb43f04bb3855e362a5d8c459072118ee31d8bb11e8212e47a74bb1897612f479e4bab85623b4a5d4c2b11d9d0bde74982b11d390a6617b8298974b2e94144828b1cf12e968718e5e973f0e0c1c08f6c959f049c56746c5a2fe1b120d7c58b068a056c0d743478b1e0d1a5cdc53107e12e568758604949b0acc4d849878aba161406642c5858a29340838105130d2e3e1c18c708a4f161c293842101992e2e2e784d307591fce3f9827c8f570a2c11887ab1f752e1e5478b758a5e03320d2c12f07f20ff40df81a507e1260e208898314410aee28b8fac85730aec15c809296bb14d41f54b5185161fcc7dd46318ad210cc31885c6968f002400389d907652ce622b8b44966b186c2434b1d8932288c1ec8953237e086403c8b19809e2c4e1718b469607140c4634afd85ce048a57cc0230ba607d2576c01722292ba62e583c70bc6452c34385031291295635e8406869f089c35585690fa902ce1e38a54808b1454022407b80f60c14389800b02ce02cc1a7907a95cf0dbc1614adb96ba075a56ad17b1cc50c9e35090f480fb0c9c03e4129852216140944ad389f6115426891a30ad20332563c5a90b6e1362557cfd90c5e1c844124583802a160a556c3f90199273654b91cd1996113c4e64aa787061fea383c41d0e0d2a6625291e0812310840484a8f890e1214546c4cf151712840664a7b80aa495a042c3fd07f2109c0b985cf1efe0332041c0832002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20bc3869186908300ac43e4711878e160a1d8c1fb01520e041c1837f095a3dbc7ac83cf1a8e21047b6919b0d9a0ec438880150166008c7628a811e891c465ab80e310f90ec61e3891d079e2ec42e5802115a20ec4388842510fa0d1c0158ff1112921061c1838106fe3d641e78d47078e172c0548f6f1d8a39fc0958113118200841d880b322e6109400b8f6b068e3c9c359828f0d12224c42082a1110923061c0837f07063d641e384d50b060f3c6a38b5701c62302465cbe109c123061c083831d8a39fc0958b68917300540088b568bbb16c42db88c08153177445c81910152172c1a383c710720dc417491229173439c0c845dd832222e42e785dd0b6e16c405488c1895619a245cc5dd0b6e2e3243cc18f1179188e43c862310f5219e465862311991f860c788c110ce026445c466987860e4c1c68005089a2a722eec61d136e0642075c0910042010421485dd011e161429d8a97154a03aa291c4d50fc10d1e2e583c712850cd604884fd019a16142184191866a0d1c30e86690a46064435385691fd1064633483470c3a148c2d785a5066a0e041c1837f1cea12845d384851de6001c3f883951d76137c6db85690ad6192c0b586ab116e22bc45a8c9d0a3a064444b4669868e187419a80a9161a0d1c29a846d04b602a423d85390c3a00ec1cfc37f07023c747798f5b002a36dc73a8185051e05ac14e889e868f02a41c0838306fe3d647b08347002a005c6dc8e771e3e08c459b828f0ee61c5c5c8839f0a1a14ec77a818502d6242c44f889b05da28321cfc0a917220cd4586861909b90d1e1bf838307023d641a381a51e3d0d1e1bf838307023d6419a80a900020d1c3b987090cd236e41188b9109ba18641cf8b0d1dea16145e484d916a92e461c0837f070630847ac4b5d872a0a441c94b55871e0fcc4e6cf931ced19a61c0837f07063d6454b83ff0f7a039c1c8434787020dfc1c18f59068e2a5c1ff83ef0f7a18160738bc9071d0d1e1bf838301520d1c7b043358cd20cd426e43479b722cdc73b43358cd2163c19a800708e2137c27d8392866b19a42c78335174e14e427c84a1019a26441a3860517a60d7c841433586ca19a42c7833509f211b425080cd13222d545e989cc96ab0dfc1c08ef31cea19a46db818502d622bc09f834711450cd61b2837f07023bcc30e8e7501523d6c33484850076148c19a825b002a3c746db818504620a3c0b5889f113628361928b58939b13e425080cd122a264600a859f8806167a48ac37f07023bcc73a8db7030a201e0b588968d872ab42508b5d0d860e42334c66920691d0e1c1837f13211afe42086368d7b244448b86231229135e1e389a6815318542e380a90cd2163c5ca431da30e0a243a140a98152135c30a838107060dfc256842d094a005483989cd0fe22c1c1c983f3080604a427d80cd09a2133c5858ebb149a0acc35886bf063a2d6c17686ae863b0dfc1c08ef31cea1e343c5903d100e461c08785f91a7e063c11590811c4102a626b861516aa1af435384d7094a18545aa86bd0c82191c172858514ca02a418e82968d7b129435e86bf14e6096c1938a0c96b345941144a7392c229cc4d34b5589ae14d44f9c9610736269a26bc38107060dfc18b8f5909ae273600a89cc89af185418b838106fe0e0c7ac90631b72281c4f98b5504ae135a4f9c38106fe0e0c7ac8aad0b0a27ca503c37f070613ec27e84f9071a190432286c107e61ac414089951e3d03ae50380eb17220d8c5ac4aad87fa2ab2293c3ed0a4e0fba60ac3ed07de108456a4bf1a08212525bfccdf1ac236b4121802896d3044c431406996d201a403588dc96d3229c036889a96af0e041c18dc11a8e031c7154b558b0a16341f541a383460e32251c93101ea03cc48284a3116d2cee366816b116d283e4498691112904360868a0f0cad2cc63668894962f152428f4b0b9eda133c7ae47858bb2207c3c24ae389220a347e34801a30e200456043cd8b96455c1e683b295c3126c1134ad58a562fc2561c98707e12a0615a879f16621962371c05300b235aa1e6c3cd0199189e37386e30dca2dfa312c62515c22b8c3118ae48c4b189c3128b548c4f189c3148b688c4b18945ab4a7d872648241c84a0b93f6207c87c47f98c420a3456a40378492093c01b87f8935f01646ae494f80ba016c6ac4947870226ba3efc05b08261be20c4c31320d606223d4c2b515011dc625b8a488eaf1dcc3bf872c8cb70054201838e8087010c8e2407980f22c5a22ec32d22c90e662bc839909ce1f7a01fc03f08ba03aa2d6c45901c9158654b842312b9136627d84d8813f1dc47d785cd0b923cf45a48f62813b0dfc04e85ad021e40ac3a2809f1fe902761bf85610f720e84050809d1f3915868018599013607a21cfd06b0a762cea188c411066d06ce1cf815f02ce15844a34183800e06cc0c1870f07fe2a5c4ae80d683072ec41858183129e0c4424487a90922196c1db85c90b9a0f6450584b913f61d5c3da8da71b3a336c3a282b5230d282e5d8830b0306253c18884890f52124432d85cd076e29f41c184b705922c8452487570f6a36747f3800323563f2a32dcd9f0cb63c842e485d70c8a3c8c14089711f5e2d223d4cbb11cbe253c1db81830b92173472e8c191cca46c4590431183060e0c1858bb10622367c32d85c91e460ac46114311929e) (ReplayFast.packedGroup 6 0xdfc1d583ff1eb23d7c4d3847101c20de47ad8ebb001a1acc710892b119a025c0c7887b1de601dc0b043ab810a158c1c589d907ce0fc42034265864610e2042c3f301520e041c1837f0d82097404283ab0726001400a8c39152645446db8e750ad615a47ac8f1d1ebe08c4132833d0d663d6a1fbc00509c10eae1fe83ab07ee2b5421843f7806213f42f58269168a08921d5c3ff010a1b041f9803101520e0c1bf8393000a2a4c73b8f651e3e36e41188ac309fa3fb414485c5140e26ec3598f60810b1b041c1837f0b1a02141d58aad09fa0fdc1a38f1e87ef163455683ff09fa00c4054838306fe3fb42f583a90b922ce47b28db91ec6466c11886cd11d10eae042858d0d820fcc018838107060dfc7938f5907520eac4658e7f002a37041188289039e1dbc36e85f70c163ff2132c8b5125e03dc4dd40858b1a097436080a9070202141fe8b910aba15ac2b48fcf067a186c2708011053a28941e9826507ee07941188dc287ef08c46b943d387023cb47528d291e522d5c73042658702099407191bd110909961c081e51c862c0474141e5851e227c50888fc810b021461c8a52810b163406684fd04ba00c41f483fb1fd900c6018808503ca163413283b107a60ff41f48aad01ce13f412e83fb12850f4e04281e50b1a09941d88031071a13ec0738ad512990ec627c8a8a84cb0794227844d071a07942268031010a11b41f741c1838208948538363047d07960f284f9006202142db84fb07e22d7423c85370fa6004436080a920622fcc10e836304ca07020f2c03103ca0fe456143a590ea00ac48c436d908224720f2c3ed006107462f688e4839713242678aad0396133c2648aad08420e8c546838c8397024456a83ea810b00c40e58091234e02141f683f115d2261a042c031039602448d3858d010a2ba426d408587460eac0488523010a1e641c641cb806206941bf838309ba00c478f81cb03a236e43d582571ec107464fb83ff002a2a5c30283ee83970dfc1c18f1f09ba02a47b281fb05da089c114822b0482072c3b68f7b03ca3cf48f781ed233e092c7b0837b0a7e1acc3a1890282570b0c085c6b3121901f65648acb07d900d649f85ed124500c601885af0b6e13ec27c8c3d006213e44634031876200c42d884a1006a134c03e825d071a469c7e786171291037e43388c280fb0f1c01ac3b1006212842d885a501be07ec1c0837f1a7e3aec26f8a811b6e01f478e913d0eda1b6430d84a107020dfc73a8035076e09747e7838c80fb0e041bf80a91ebe005c36087950f921acc5698f5a8063037c03e83b103f60e041c1837f095a0db40e88d3f1d7600c408586c10f2a0edc2018a8109a221f4585410b806201f41c0837f0762037c0e88ebb1a7e02a47af812b03f63c745b4838107060dfc1d2881480630e041bf83b100fa037c1b681d11d7634fc09581fb015212b46db8a771e3a44f43b686d9207a0f4c06683f7085a39d408980350062042c1db80c5031a0e3422680bc87ef0e041bf8b691ebd0f4e1c0838306fe0e96268875f16150db606f807d076202a425280e103a30db408ac021152503861c0837f077a3aea06fc12b00fa037c070801109f613e41d240e180fa04ac06f83b101c2128454680cd09a20452070c38106fe2a9475d80e10229037e008801907a6037c02440e187020dfc0708db701523d7c00883b103f6074478e913d04621dcc38483f71eb61acc3e443f78c360e04000837f160e00ec1f98e7501da3e4c77941d18762186c1c0837f01523d7c070801104163cec3e486b10d663d6c15781d11fa504561c0837f01c236dc42c84df100e3c74231879481c301f400c812b0762159408a80e101b613ec26f858d20fd01f603e83b107ee11bc4db4873800a0e42311c6b31d950fde03e83c707ed1786311887287ef01f41d88393071a001426790b11525038e7638d4902263a0203ec939144624e41c0837f07ee36dc71080a91ebe0ec469f80e3018e21cc506887b0d663d6c30b86470c8239d47f885e110c60e4c1c680f300fa2192506c87301520e041bf831310ca39d407b80f310de218c1708b6a92730e041bf83f71b6e38840548f5f076212942508f5b06f21acc4038d3f01c62306063887a900f0f64008838106fe02a47af83b1094a3d6c3598e75072208641f98f1d04620a3c4dd47c987020dfc6db861b072a0e4c01d8e7508aa101c07685690ad63bcc0b588b48a97063c40343f7876202a41c0837f1182134c26884cb1302205408a83bd15020f4432d43bd86fe0e0469f8f5f1eb61acc250920b06f22d5473a411587020dfc1d884d301523d7c26884cb102a3d6c359898100be009c511846d094203341bc8e75025610ec20183d31272224c490891b022a152c1de87c907ed205600a84a5160e286440a839291830ec41c0837f141a23045ca80e11e3a21661bf83811eba07ec75d875f87020dfc73a82b310b1038626484cf07922e4406680e102561d7a5caca0d043223061d8838106fe230469f4b91802a12846134a8194320332506c3b103f602a41c0837f141a3d7c7ae801514322a041c98e750256129475d811306f23d6c5c6c6b311252a061bf8381095a0edc5408eba96d30de47ad8e7516af1acc5aac11311252a061c0837f10fb0acc43e8e74943312843f84a0d87622306267871090fb461c50c8034905f)) (q (ReplayFast.packedGroup 6 0x55410f831f060e0d841b18345053608fc36090e923da0f5c02180c1010905560aa88a284cb299430b8647045b2fcc8aa41559222245c1bf814511ea272c14e829b21d20b8c35e888901e639e20a2c0f70c5239e206fc329087102163b680850a16178406f80970c490206115806106da027c54f8a9507f20ffc1bf83f1030e089c870850d15aa0bb4271849d12ca0c2419089cb010235c46df8d9f051223f4481889f01e61acc4428dbb0a12097a040c38306fe08b41188f251db631ac72f816b121622d4455889f0eaa1c5c35986b5092a0a0c3c788490dee09fc040869c813f0ffc1c1837f1b720d4c04f838306fe05140aa8e770a662ab4271853b07fe36e41fc806106da0fcc00082ef101a203c384872900ea01cc86683ff06fe0e0c6dc8177013e05142998aad09c614ec8708f651956329c1fc806106da099416f846f08820e0c1bf857f0d921b3438084bf12662ce447142df886223a2132c4e307060dfc6558ca704ca24fc3598f61067e0b7a132c38306fe17ec49586b306160992177c38306fe3d946558ca7000217e42fb86b30d6a3d8419f90cd05be065413287930e1201cc22585fb124e24942bd8bf082ab055457042df870624c449b892d092a15e421f904084cb1a4c13e80f70bf624920cac8a90bf622da0a2c38306fe027c28683ff1b7232ac65383fd00c20db41f980011dea06547b28531155a138c13286e91f5e39dc0c2816b1f26242c45488ad028a1c241778579101a17e42fb843f05be154435b88ab0617129c7b042df87060dfc60486c90fee1c0408384c084cb00041c1837f04c906561c1837f1dea14346dc83f300020654132c71f1399065617a838306fe1ba44858e7682a71b7c07f409f87e201861ff809f085616542c985a70ade169432683e906da0e0c1bf8061133e06140a98db91c4639dc77a816b112e22dc45688af031e065409f88a304ca1a3c22383230c6e0c2c325853f0ca6155431c88a1113e22ac16f80f5144640b443f430b87060dfc263426582d6225c457813f114622dc1c1837f1eca1b34132851c82a70db41f4864d013e16941ff80610b2a267c0c2842b0b260b748548b3506f2054c185850a85a70a3417a8be482a70dfc73e8e7b02a639e2030c3ff013e10ac2ca85930b4e15bc2d2864d07d211341b6838306fe0eac71183bb025a4394842806121c23d94169838514460e0c1bf8e771a82049423b42d386fe0e0c09690e51cee0024003825d05a63504905847782261d0a1ddc38306fe39dc6dc8ef5030a05ac44b88b7115a22bc0c78195027e228c1dd868f088e0c8c34f86370b8e11dc263c4c710ba19f223bc0070a7e18e42eb8392888f05ac45688b70d4e147430c86150a7e194c3f588a087770e0c1bf8ef502d622dc7b286cd21c214721d5c3ff013e10ac2ca85930b4a19341f4836d06fe04340c282dd088e11dc58685c706f2152c73e8e791bb60eec1d5454b8a161724185451d82d60e041c18897116e22bc45a81950a39142e1bf8e291abe37ec712816b0d6622d2223c18506fe285c23f83790c360c2c7148d5f1c4e376c59d8dfa86170dfc1858dbd1cf63be42a58ec086170dfc18583bb088e3bec0a98ef6888f0dfc0c78d8316763b0a1ddce41031e3942185c37f119e225c366875f1cf90b76252861708fd02be2b58984813f0db422683e90c9a2ab42fa83d505ba00445118505086e0064057809f001502be05780b500910b761b683e90c9a0ffc55685f507060dfc1ea8e77061636e420483f31a820b740c680a31c4602e475e81130776111c2858afd0bd5111e44888950bfa220a1ddcb390449028e000838306fe031c05187250e3601cc1a9c22b0462061c78f42dd955a0f541b683e90c9a0ffc1fe85f5013e0eec4cf82dc813f0ff41ff825d094e027a16ec38306fe350473b81131b723bd40c2816b115a225c43f810702460b74450430b8c9a0ffc1bf838306da0fa41fe8aad0bea36e418583531d7a39dc4cf8ef5030a05ac45688970206041c0c7887f1142388c16e873102450efe0b58e7687770dfc1c18db909c60f5473b899f1dea06140b588ad115e22942b884c10fca1e1c1df83bb004e111c22488b106ae21921a9c35317a616e4119430b86da0fa41ff83fd155a17d43b784a7013e0d4c5e984ef2149027e326837f07063d8473b85050a061404244836d0f5604b4872828d013e223451788810e16041c3c987f6813f0dfc1c1864d21ca002400381131a8201340fd8967013e0864542830a8f570dfc1c18e770a0a36e477a818502d621fc456889702063af23b7c007118d17d61ea85f48edb0dfc6b88e791a02376c06385e08ebf36fc0b58efa8e87283c44746dd855e2702251c4a311291b3e4288347000a2c0a326c42706da05cc32683930d230014428464d884e2ab42268503068d18163c190c7214117d624e856584ba120229fc8ad116e1934459446f91be2ce44944431967224f21aac3550c810eae35988cc874b1b34367436d87f20ff400680e705220fc2086c3ff01da267a042c37f1d7e3bdc3f08e24801b02142b184f9019a163c1c589d907ce0fcc01880a9095a00345469033079e172c7fe85230bd2182c84d867907e20e041c18f6f1e8a351c7b68ec5056a043432b83a506da20a434885f4801b02142b184f9019a16441c589d907ce00c405483810706) (q (ReplayFast.packedGroup 6 0x1dc29780bc812f01dc2978097017b0e1c2a380f0812f0e04021837f00ee03b48ee8f5b005a166c7108e750fee0a343c586d7015e1b0414e88fb11760e4c04b8015002216b443740af80860dfc1c080770a723d7c24490d681430e0c360829d11f623fc47b88fd087a124c1cc407780860e041bf80bd015e01dc1c28ef3005a38840008e7501423d7c17a80c51eb6185c16e850d0aba150c2c58ebb031e2adc45f88c5020a0c9c1aa8880818b010c1c0837f017a02bc03b83851de602847af82f5005a3884000828d05a609f43c687930f1e40f438b88451392143423f861b1d763d740c782b3213e050a050c077070a03540578043070200b41bf80bd1c42031450b852d13f20f5c2848d3f1d7606ac08980a080ef0354057838100860dfc05e8ef3005a388412f8f5b1cea01dc2b2848905a6158c0958f5f0c3a3aec0c780f30b2e06a435740f386fe0e047ad8e75051a245409988ba80ef02bc12f80d5017a010c079858b0a5a010c1bf83811ebe00b42cd8f5b1de638846518c9f070639d442a86b3123624d449588cd087a025c0c7839910f605bc03b88b4820711d412e40f38aba04ac12e905481ab02f41c0804306fe100c6db8459089a16a42d88ef3005a388473a818502d622a44328097013224545de889c815f010c1c0802d06fe02f471080a901aa3d7c057800d0b6216a420184590a8629cc1bc8f5b0d6621ec4958097205e2332057c04306fe02f41c080a91ebe3bcc0168e2108aa13ec14883d9015e34fc54c8f5b0d6603cc20285691b6e039446040f386fe0e040548f5f1eb61acc06683790b2223340c78eba817b0f1c05e8031001a03a622b8ffc81ab00b4021844d06b6003205ec02d0086119422680bd12d6186c2e7844d022e11fc1c28b46817b010c232844d005a0e041e3885100962ec42e58ab104be0014085896b10060e4c2a380d50386482c57383470b7a0d841b8836905d2094c074863120ce179c59c89f516fe02f46ee8dfd1bda05ac16240bd870202f47808e830a3a3712050c02d111622040a280a110c603cc44140bd858602f408382b5117a241c0818886820f0e0477482b310f102f616183811d963ac41588350805b02f4016844d00860e041bf811502f212241c58385093a129409589d91cea3d6c2ca828d020e00640438f3b1d760abc3fb878d0f263dec38581e714fe28ba083c38106fe39d42448d3f1d76049408989c1111a041c440417994460e04021837f022a34fc05e802d089a10bc5b885a70b1a161c062847f1ebe39d430d8ebb024a3d740898b30822b00b42268021078e0452095c5630fdd02f6021838307020dfc7ac8021017a00b42268115801a214205ec04307020e0c1bf83c71eb100b6021802d07020e0c1bf8f590042010c1c0838306fe2a4c7ac402d808600b408a80bd0716158c1c2849d094a04ac2018179159e3e44070417987020dfc7ad8e75051a3aec1688d3f2416044c4428133947e0a72095c38106fe12947ad8e75051a122475d8ca3193e02346db812b026603b423a8ef3030a05ac55788a9115a2294457857909ce10f420f854d0e0904ce146813307020dfc0bc82af02db05b479d4179851a0e041bf89c11f2234fa095c37f070204ac75d413387020dfc30d812b9eba0acc4e0827b1a7e1e4c116870b1fb23bca05ec04306fe0e0408a8ebb005a02f412e825f0d82120c7ad8f1d0b8a186c1458f5d05660a7442d88f303f6154c16140bd80860dfc08a8381005a11541ea80c51ebe0f641db8ebb026603c405e8009003e10b42418f3b1eb6215430d82af025502f61c0837f0a5e3bcc0628f5f1a7e3aec73a8125022602f47ad8855171904ce021838106fe34fc75d82dd1eb639d4092828d0d66044c0998884818b049c50b40bd87020dfc30b82dd0a1a049c2c58f5f017a0bd406291070e3200ca099c6751125037e2e2864501be1902085c55d0ac61202016c04307020dfc01681151d7500b608a80af0152010c1c0838306fe3d7c1338133005a00341418265003e10b42d284d11e760b0c7ad837916160ac4085402d806216a42db8457005a05e426f4283815e003413283d915a2018a016c04307020dfc2d8845508b200b41168d3e84cf00c4054804307160e1425283bd001a0064595413380860dfc05483811ebe02bc1c181330b4a13442c2846316162a6456882b31eb60de400f812a826702a40218265001a196c2db8beb0265099614884fb0267121430d84de815f02a4021838106fe11ec238825d01da13ec1e383d91de634fc7af8e751d76049417a8113111e2224057887f02663fbc440402d86fe0e040548f5f00623d6c1bc86b310f6246c01688d4845b0044631419580420eba0a2c881012e222a079c45904cd018600e83ae808701841b684650085030e24e8ad4813f01042c580c31f4d0216199843906521e0a040ce350d9a38ca021c3fd07f20ffc03083f306fe027c54a8a9f010206141f890e10a562b5424e804305da089c1328155010a433445b84a3127e24c428481450d8208b4482408586fe055400086cb010a22d43498efb1b7e065438e8f92810b0dfc0aa875f010a1a4c4e5829b125e0b8c079889282ab39f417a8e50810b0dfc3af8693125e03dc4814043893a2a7c54a837f0086238444d88db11ce25944e588d923fa0512021c49d07e214ac54f8a9504ca) (ReplayFast.packedGroup 6 0x34082811102160a744f58b07085a00c400a8db704621eb415181f11e760abc1588988822301bc01a838106fe3c741448e74821701bc016800d120217fc2fe88fb120a2dc41e8838c820b00d4000806f005a00341bf84a1094a0a745d2809591f224042f686bf120500d60068bd507a201bc04a8191000200345ea87950a022b3c037838106fe003400080351cea005c5838f5b051a3aec3ca848909322efc69f86dd1e7502561c0806f06fe00040068017160e00d47ad879509422f540168f5f06f21acc49d85ff0bfa24ac49f844f16e1010e2118706806b0034097400180de00341c0838306fe3d6401a812f000100d6021806f06fe0e0c1c08f59020a09040068e2307da08a42c3819b035e10dc22980950bfa00d2000c06f07060dfc78f82410002007c00c8f3d1a823af40ff822504564852000c06f07020e0c1bf8f59001a295c78f80430a1a0904000810b1e7a08a4112895d05da08ac7fc80bb031a056c77a81490ea63f1454384991a81042e037838107060dfc7ac800d07da10ac52b8f1f008614340168105048200044ae8db90462041c11490a71ff20bb411f80bb06c609ac0c6815b13ce3bd41518ab6820f003447381d111b9010e037837f07060e040218f58820b01bc1c0838306fe3d64120800d07de0c9c114406f805a03cc7fe406980d221c4432806f10d502560168877012a2322079c00d01d300c406ac6911611026600e8c14805b003401680310bbe026443988508133003401685df013209041c0837f01aa3cec1218e2101d2114422f8873017d03a68d3802c81ab003401685df17aa09cc04c838306fe0fb41f7849908a2161c1c6890f043a0cfc06182e11ec2350478f8e77051e3af40898884805b026400680e9000a0054008801706ae035422d838901e60414016810b00ca041c073852b1295042e1c1837f1a823c7c79e837f070636e4120800d03fe0fbc4698869214e01ac4af8898820f02640748005002200541ab80f301aa116c082800d00ca275a082c24107020dfc79d82431c4202fc08280ba81ab0354079c0e9000a2a4c0798ac881ab03a4008801506ae001404c824107020dfc06a8f3b0486388405f80bb08a204162ca842e81ab0354564802c81ab00341c680e9002e004400a800701320dc4137860f01aa1294250849d018603341fd88090b7a250a074c00d01d20e42079c26f190903a61e385d5001a0e541c0838306fe03a47ac808b09320e041bf83831eb2129407040e9801a0e5422d8099139e184424c89df04ea035406183ee81ab0e0c1bf8f3d1b72350478f823103fe234204cc241001a03540188af901d203cc22d839507ce17540fa801f013220fc1f540f381d200341c840e984820354018810481ab090406a810504820354074800d01e60e4400f87a6820b001407440f3801a090406a8af907020e0c1bf8f5901e60e5400280070b6a07d2079c24115f20264074c5cd03e902661c0837f1cea007c00d8e21007234fc1ba8ebb2416044c445809910c5035600685df17aa09041088391002a0702062c5a50b4e12aa05ec00d00ca27ac07383ec812f001c1c840778f4e0e42032c521129a0faa021c00d07dd00b600683ec803b12741e2838c801b0e041c1837f008600b400e8f591c5600345588f450486010c1c0838306fe00747ac800d10a2001491c856300ca119401684350b4e164c03b8b9f0c8612aa03bc00d00860e041c1837f003a3d642328065005a10d42c9896b10a2001491c85631d8a2ac47a284091c56274c2dd877b1dfa21343b190851edd0196006804307020e0c1bf801d01aa3d62006c04307020e0c1bf801d001a3d6200ec065078e019400e800d8062003200ec09700ca01dc076804323ba042c05e836f07161274074800b003a049406240e981da186c5c5844d170d03161c08f471ee20ac416180e3110d025e0328077012e031407440978062025a074c62100ca01dc076804307022d7c08580bd09120e2c24e80e902562e1c29788090b8a30341d68ae7241616540b38161133e0bb40f5807f0c0a0f4c14e828b16a2244c31140e980ca03562268464818b03b40858455070a0f145ba8480817b03b40858481090614bc2e28669019a30e480d409780ca003607483c700190196021837f0702025c018807701da019454c8f5b017a010c1c0837f05020a2c8f68f1c817b010c1bf8381012e02a47af807701da019454c8f5b0d6600c4016837b12060a7451f89df08c6126c41a40a18c5e1fcc41182ed0e16298204bc38100860dfc03b80ed00ca2a647ad8e75051a12042448b5f1ebe1acc3f982ed044e126c0b2406580860e04016837f1c4201dc07683f3012e3d6c30b91dd094a04a401d825b1b6e39d40088f1d0512019469f409780860dfc1c080770a723d7c1f98097052211b400686c10d66100c78e8db70516265204bc09700ee0dfc021838101da0284241861b015f3d741598eba8143188404b804306fe0e0403b85391ebe14bc016859b19460e0c2448385025639d4201828d10aa36dc05786b31046246c49a892b0e1628bc07f810502ee06e204bc09700860e041bf829108da003436084031e3a36dc11887cb1ce9025e021838106fe01dc016859b1946327c07691dd1eb6025c0c6814f017a39d43fb828d0f1a1e2c81e86d7015e1b040508f1d053a042408881e4817b)))) (q (q (ReplayFast.packedGroup 6 0x45a0a4c0011949042e0008f01022e05242568efd021640c20adc61b2061052615181170b9a12b40798ef30f7e2aec6fe4133979e0a5c8a1411781e63bcc77484ad022e3bfc0a4814f1e02394c3fb878d1f0a3dec4138132829f44dc77e4149855e3a5a0a2cf851ef606ec83a81e682530004316411781e63bcc77e8617022e172478084a51446394c68e81451dba096c094414581d234720a1d1951ca504ce32c83a10c0207a2094c2c70f6a3a5c3a281130eb5045e5318efc822b00048c441118aa637f2079cefd01e63b7452f8017137e0f3c24484a5016634747298eff00460a3417b89c11d2d03ce77e80f3095a134c74b8f0105660f3c68e831d1ca5042e30e91671e05041e8c38e5281e703cc77e403d800200f43ed873481e7012c68e8ab1137e3ba478080e983fe0ac45488e5281cb19cc1a68b1b057903862af8542817b000460740498a0a140402440b78c3a101c252849d08e62c32058c44d143902be15882af1d9102a62c28b92814707fc68a40a18002405204ad10b02cd01b61588f0e80d7164c23e40699c06104c7804035891231fa018c61b090a12a459a402d80023e6a014c0010d36303a00ec3f309120f9481390d4801b0a2c4254001806a0e0400e837f005200b400680311ebe187403480010b8e01ac1c84001805a00740c88b5f000212942508029073d01ae034802d006a000425284a10baa0a7404a4069870200a400e837f005a00d40188f5f03222d7c7798001094a3d6c73a84a1091200345ea8a3f011636dc0c28aaf02d61ac42ea80bc806b0e0400e837f005200b400084a523723d6a018c02d000212943478381003a0dfc0148f5b0d6639d4244800d0c5e208c412870b0eea03fc0b480311e3a2f541ec80e080630e0400e837f005200b400084a51eb639d400681cf166e08ac7be8db68003000400e802d001a064430e8ad880030074014838106fe00343ca8f1d00623d6c145802d1ebe1acc000806b12950006014838106fe00747ad828b1ebe00047ae84ad006a09ec84c878c806b00741bf8029070200040574031803a00a41c0837f001a1e5478e80011eba00b44f58b07085a00c400a8e751b6e08c43e582a305623cec2e681f680030074016802900020e041bf861b006a12b4054803113023d7c0348f3b0b660abc0c681e915ae1df417682f51f5e3bcc13d80ed02be059c140831308da47b478e828b021501a62e8801d00520e041bf8035005a132c2688031001a01a4252842d102a1e540fb8db71cea3c7415182310f9501a6014838106fe007473a801d00520e041bf803501523d7c7ad86b3005a0a3403482f51de603b4036848908da0282036c02d070200a400e837f006a02a47af806905ea3bcc0768f5b051a1acc30d800d0f2a1214035c29d10aa240a034c381003a0dfc0148f5b051a02a47af86b3001a1fcc2448795053a240c41d88f4806b00b430d801d005200341c0837f13d63d6c73a8ebb02da000415781e909fe1df200ec00d005a00740838035151a0f1c1c64035806a0f0c0068391000a2a4a01ac00d01aa00d4006802d09420e8c1c64035801a00b400e80f3020e133c06684511ff900b60148381070600341bf8f5901d20e040148383006a00b41bf8f590002003403483751612001445c8a9323d621b2034c02907020e0c1bf8ffd1eb100d6014838107060dfc0888f58805b00a41c0838306fe3d640108001005a21445498031081246347fe402d90223f14014838107060dfc7ac8021001a0f1c5d8885115262f541c68ad10b1a39fc2128f27067e370459b8f6a805301a4016806d043e00a401a837f070601ac1318db9001a0fb41f7812f0812161c8f580b1047e0cac0728ef50a5202dc003801102be35040c680b91c46031c051887b0bda21da05bc00d04c2033405b9061012d02de016800b02be02dc42f40e580d600a401a837f070600b400683ed23d601a4131806d025e08fc19580bd077e36e205ec00d114e22c42f688b480d700b4034826300da0034196812f047d01a601a802906fe0e0c0368db900d601a4197802d001a02f48f583ec80d30034034406b805a01b400680b107d900b6112800d09320004036802d10da003401a837f070600a403680011b7223b4035889d0656062c5a288ef0bda0624478402d805a09b2036c06d002a098454b406d801a0fbc014800d00da257421b8a9680db161c1f64029801a43fc048811100520cec0724029801a0fb40068029000a2c22014c851022200340488383006a0004018833b07463ff41a391eb168a3fc4476886d0052235c0368ce0822300340ce4107801a035201ac00d013200d2082c36b04a5039e30d89a90a56121201ac00d07da0fbc2908035019f12944f580e7071900d600683ef07da00d42288ad507aa030c1c640bd801a041c05e85ef0be6247a05ec00d124217c449d4035801a04bc01a406f85ea09f201ac00d07de14841bf829d022d00b622983ec8003000400680bd160e041401a802d04820fb41f790a7044a317c29083950186419c0378453019e044404a406f801a000405e8b07006a01bc1bf8ba4817b02f408a806f0002041401a802d001a0dfc0328117974a025205ec1050002003425280bd0719045600a803504820894088c32505420dc411f4095801a0252085c6471eb50416037803507020dfc78e80010482) (ReplayFast.packedGroup 6 0x30421f4c0011f910f9e0008bf487cb000453d43d3800225a21e1c00114550efe0008aec877b00043ff43bb800227a2098c00102610ece0008c78875b000440243ab80021bfa1d1c00115e90e7e000905e8733000455a438b800232521c1c00121e10e0600090ae86ff000432f437b80022aa21bac00123910db6000916686b700048474355800244521a9c00114cd0d460008e44869b0004846434980022eba199c0010de50cae00091588653000488d432780022f8a192c0010f450c8e0008b6e86430004405431f8002204a18ec0010de90c4e00086f0861700047d1430980023fd2175c0010e690b2e00087fa858b00047c042738002170a133c0011f7d000e000800284cb00043db426380022782130c0011f6907de0008bd883cf000460d4199800228da074c74b172d01361018e4e805700ac777804d1a320f3c5118ee7091203a43ee8eea81d30004015804d1a32288c24483d91db2022c1748e4f1dda0a3c09487350cf21dd491985e8809b00ac777809b009a3bac0748ef10222034c773411180020f1c60786611fce12241398005247103a676c90631dda0a2c00082f7194901360158ed91dde022c0268ee701d23bb40178e9281d3290c80582e9076e0992026c0010056022c16f8eed1c9e0bdc846402b822200ac7718f0f01360134783851501d234845118489191903a600081ff04cd0136000804d1e160a2c0748d211446122472c81290e6a4234165872101fa13dc0cc40e9800207fc65c404d894a288c72c815f1a4100ae08881f7009a1184102809b005603a40fc84b703cd07e6000879683cf079c0e88d1a83cf07fc0f384b703f22fda0f3c9511ca103a677d82b1096e098c6918a23091203a472d402b879e079c0158cfb05122d243c98b4f17ee12ec685402b8a2a07fc015801504ea48e2015c02b000a2144256846b03f31f3c7bd8b6080570f1c1e7923901662c24905802105620b0c2d68973138a00ac57d41e784c6348a0e8c275144501360fb81110002098402681d11e09013602683d905890136000873520060b1400884990a8e0ac40f381fb0bd20bac2de804d009e0d841b4801900f20c1c0fc42ef83f646ba130c00114c60982174c4a5134e097c1c6858523cd098e0ff826285bf0f1c21684a509ae2a4c5eb838c83ef04440fb8ee501360b7c0698eda85bf0ac41e78bb11a2e393416f805b00ae37dc6c682e180422b4216fcaab1d210a0e77082031c99088e7fe8fe515d22bfa0fbc0010562088c5318ede82230a0c0fb808b1e0e418c78582df1df202f47f381111a42288c24490f91d39044600087350eea044216fc3cf1a420a2c5418e9c85a7000492141f7850607dc16f906305a6288c24481e50fba3bda16fc3cf05a7418c162c1e501e6347a150c0010fd907de045906303ed0a0e1418ee2852f1f14726428380020ac465290630b7d09d6244866084e70ecc2568bf684df00048bc82f71461099e39a8775150a3962132c1ef1d25098e4a88e5a84c30ac45188e5484b70c445c1424580ae45d2111cee1211a393210fc0011f3108760008fc283f33f8411141f783ca3c120fac4b703e3000453a41c1838202f20f5c0010cd9079615889b483a3303c7d7876083833ebc41041118516497a079c1ff0562042a04dc09b022207442e883491a3a03cc0e08ef303ca3bfc0f582a31d2e12e44008e5283d7026c088820d000203cc04d811103a217441a48d1d03823bcc00b89df03ee08ac74b801f097237f440c83f30f6e08ec6c941e58136467c0e8cf0103823bcc0798111002e066a0e1c24517a9070604d81110046005c07984610c6906e625d819c8223000476e81111dfe06e47798c0f1fce3a5c0798b251ca506e604d80871a3a03cc55884ad1d2e394c1478ac1092206be90287cc8223026c8cf81108357174433786731796215c0fc8ac709b20fda0c5c6830c2617440118ab103222c7c2a284d5041e062c19f8bce833712dc3c2411180023c040cd8ef301e612dc76e809b0b9a1cd47cd87850eea00546c9913d00a607ec08841a9a2be1ed20cec82f2129066e76e80010136008c05980151b2606440fd876b227906460118a9315f247ac7fe418b8ba20ae4049898d1781045e5b38a42813703cc729809b1e06045c77f818989222a9c36b90f6813713bc04d41858002446c35983f3108618ba0bcc5cf000e00241d98be109aa138208bc2570137026c08b80f31dd23c040b783cf1de503a614487ba813703cc7808ee901d205bc04d8ef282df005c8da816e8137005c77480f314be02cc24480211d2e1aec50f8dfd0976026c37e416f802e1e744d68b2081d33ba468e8f0101d23b720b6c41d048615620a7c0010ed62eea0a2c6790289042e0008778820f08d404940e58d06039432140f3829e042c0798efd237e288c589816c81e73c0408580f31de634740838ee91d2e0acc25e8e53230e40f4106878d159a47b2083c10b002e347478080f31de60ac474b84bd178a1e34597877f0e1a041a0b6c21909320f6458e84630256116402740f185ba097c4f586430b1203c2085c14f0215057e00081ff1821042e08b80871dba3c040858eff01e63bcc68e8e97005f0a2c15984bd157a280442d878d005e1aa2085c10b01e63bcc77e825f1ca60edc1448a011d2d050e30b9030822f3c0476e81431dd1042e77e810b02b6)) (q (ReplayFast.packedGroup 6 0x369a27fc54d01b603ac6cf84ff1d4512ae28184aa8aab173c806454d81ae15322a9c02d0aa3015402c8d5a8a9b036c2a683531ab5153606d812d0e0600b22a5ca430a8b2d3c80584b70e750cde2e5900c83cb060c2e340db866e15840f2404981b601220f2c1e5066d150e76682571d9d14fe6a782571aa1149e6f882571be507960f28397002a0ffc5148a96866f079427b8527066e13bc6bc8bb314f10cde15891132052402c115853f0a6a0fc420483370f9635a229fc7cb1ae914b602183f08a4f13dc0f2852109de0f746bc452189961dc425b82b122261ca413f8b4f23551476144850b85620eb2282d11320162d3c2804333843e1e4c14583331f7514068d2881f164102de1fc85630a6a02da271c58f1619079628081e509ab13542714501866a079227fc05507150cd62db85af068e0cd436744e3955a149a075c0410a6210a487f802101d605cc1d741e583ca035c234c01507fe11a20f2c4ef09c6418c01680551b7607946de44f780aa00b2278c70b15ed1396157837e88d3295c23444e389c600b402a84e488d30fbc3de83910a62275a20fc41f08d1139605e82eb1f5e1dd48a28d7081af1c3c00a83ff01ae2a5a271c5c91f56135e1508d43056205241448d0089ab109c5cd44d380b20452265c21f2225131e4f982dc893f0d941cdcfe922a60ff405b825d073611fa242c2b1029111c6158837483c307fc0f08c1288bf015c8024441856a274c3be83898b8a3f9c3a4432d817a0e24131425b84b645e2160c81d237509be15891dd153212942568b5d205226c400a832d0d422d62034c3f3076e025a015c02b013617342e485cb04de01a47778ee703ea3baa034c09b005617142e685c90b9609bc03485c905820b2c05e8fc51f5e451472c42c18b92172c160809b04e6099c8058f7b144212dc15881e90482089431f8e5485830b0477c40699db23b8c76f8edb00d212dc51087b51f5e3f9c41682b10f363f2a217c2b106990a5e121876284df00ac2e6809b052e09bc72783dd85960a2432780bc87133ebc8a0426f813600ac14b84610b9617242e681eb1df239640af826f04e634844f880111f22380a16dd1dd093e2a62160d1951ca10a5e2e485cb1db63b8c139900b06223a42128c05707f500be208847280570a5c16d802b005e0eac04d825105820f74238845b00b6132a128c5530f7e07ec151842f04a20e241ee885b05163a6c4fe8f0487bb0f74784438993423bda128c24d003e09445a089c7010e2f3c077908915a20e241ab817c885f3b9476f842f1db50eae043802303162ac40598a930bba005429183ab22010b6e89b802e8357184c0d5406989a63b8a017c2970136131c26a802f090a026c77c8f0f1e0e145403442c1a3fe1102017c4d50136117c26b84d5098e00ac14b802e807b0b6c83282c0805f021c04d8267058a02f47c287c31f5e138c272803d000a176c0178e00807b026c05e8faf09ca099c7c2803d08ea104c19b8e3a89cb3a5455e8ef689c7099c7c2842d08ea138a01ece051c02255401e44e381360ba41db8dd52446394226bc4d5098e026c7718edb1bee016c20992291d211356181802a898f00ac043829700462ac41e380b3152600542c683ab086a12a42db82df14a112162638e95090a3bd2269cee51db6034c76f44cb9bce0f7c6ff44c784ce3e142088a21066e12dc74c43ab8aa61efc212920109e2412214bc4ef097e0a5c015809b0116418c83b83aa805f380c6f38dfb005e33aa1d5c4c70516132c00284d31c06016c1d58333958a0cca269cc1d1bfe066c6fd44cb88b2131e7858f051dee128c70044c18566052225fc02b052e25dc04d8c1d004611d46ea44a98046088c5588a9308a2473a14bc02b01360a5c52c8c1d1bed0a5e77190631dc2022c76f8e91056612ec14b44a3896e168a0d5c6830355127e256850d1305125615981f68927015c856448d803e2b42242c6c7171d11f625e836c80d3026c701806910a511ee10f883688ef14547d64475851211ba239c7a5160a4012238cc1d1bfd11be05e82eb1f5e1dd4419445f983a380a22cc2eb0eea02f47d7883c807b0a2c01e44419f5a37ea218c7a104cd03a64f88a42809b0a0c188402b813600ac074844108be3bc42188eed0a2a0132218cef108b23b9c2188a4288b32ec412b8eed08b214544de8ccf1c9d117e074802b226e3baa22dc4110aed116602d80571bf20b846c74441a06a00aa205c33f0c810f7677d83df1d3d0a0e7c2826683a3186c2d785a70a86127a088c24301410076511801d093103a6220802b013640d41418257022203a428a81d10cc202f42448faf1fce2fdc272845905160874101848d10420bc417982a51ca212cc20583f3071a0edc1ee440b954e3f1428a8cb5081607340ff81fd173a2e6418c44599dee12e474d40e9822203a477d444b84560cca088c3cf08960abc0888f0d0cf6348a074ce5b05120fac208826701d20522227c21f15650a0e220802b206a11848fa82570505112e0888e9e888f008405944418056110489b82571e0a02f47d786811d31110689b8ede887f0a240a44431858a2d3c422866117ee122425691a30c861ac436591d6885f27f474844239fce2ae4883441f9fce0c22201c28904f50fee2cc8b7883c3087c3bf40e983c203a2056c0e904cd000600080ac87ef000451343eb8002) (q (ReplayFast.packedGroup 6 0xe242d0828905a63542079cf6d01e6351a1c4c5a11d110516681813da32a352a025c0db0056300c02540a78b96029a025c0db005600040258145027a1cc42778ec9056240a411587af17de07fc6a44145827a18541198ec90e620ac4814822b17de07fc688404b8002036c0258055071200841e7885115a2337c2568d73028a07fc3ec43898afe36dc3258c9109ad012e06d840100020e241e7804a88270ac43e244018c42000406d840100aa051400a8fa70afe2f7475d440181b6000430a89b707131cc41c4439988020bac3ba9003073110061cd827d05120a8468143c185d62074721439b9f5e02f21ccc2ed044e08a411582410e8d012e199804b1a910e260258d3e828b0e6c6db40a7878e1f8a052c3d900222972025d1830ead000600080db009600ac05280ed014e377c6f78289055e1c4c27782411c662b744e940a7814a000406d804b0056002400380b3028a376c053858e813b13bc724400181b6012c01580a5000203b41c4805b1cfe13bc8ca8f6c8003036c025802b014a0024003800100b602cc04e857b0afd0e2610f87930efe03b41998b2d0b42150a000c0db009600ac04e800108950c562778d42814b0c5405280db009600ac0a2838900f615921c4c2b105d6400c538414581b6012c0158399028a0f7c2778df2828b12dc15881e704ce02f421882ed071205121ccc3050e263e5c2778241045638bc15884b703d21ebc3be8e2d0712418a18ac0db014a012c01583150b1e172c1cc82af1f2e40d4831822b0f5e38da1ccc5cb206a37ca18ac0a7033e376c0ff8317180237820cfcce7079e376a053c2b1051209ec3c68f7b14e1029606d804b0056164c04e80a5014e016c2d184ad16be13bc389824107063b3a053c0db009600ac0ef84ef062a3db2052c2b1014a251c2ca40a5856229c4158877d1f5e09ec1448400813b0e6404e841b00b6104c3ef89470b460c743bf84af09661c9c53785c103d2029c05282ab033e11241e0441b89de3b221ccc68f096e168c2af900b169e0e645908b770a024694235843d08360054276854917a22f3428f45958efe29c22afc77f0abd164e2c9800180b6036c025802b128e1dfc2af8595079e172c1998001206a418c6a9459580b6000c3e3800109de350c24c83f32071164e06d804b0056036c2bd857f079e172c81a8d4b20c63dc41458a831d9115ee2af877d1f5e2d243b082891cea172c83191bc8897087c3bf844b051613bc2af8f5d062e3dc22afc2b114e114e60c691168897112c7cb44698512430c0e7440183be0c5473f40019f2e08ac00043158a72078618287130eee3e5a0dac6d7059501ee03d8b5e80a33004740404b9806036c0da804b00a23774277857a80a313bc028404b8096276c710404b80b2087c3bf851d03c23fec75d8d111312012a0dac31501b61004234805d036a000c62e855e8b17000c3e3841123391626244825c88d306d47158ddd05120b242778e2e85930b245a441b58b12016434784690369162602c821f0f261dfc3b984ef0b4245147414401862a036c20085890b1607fc5d8805d043e1dfc5b0858f89de389a2c5cbb11c4600d46784589862a036c2008bb100ba000c3e3894724ba1e4c3bf84ef0b423d8a01ac035144510060048007080202cc710440180b20784200457f89de3d72200c0590012001c10f800306261e4c3eb86a501663d6469f8a230912100473a457ba32a38ba017c05d005d15e680187290b4111a620982b100b2090c56b897b08d204fc3e089ee8a3b0c747bd918a80a30164028851c8adf0a241d6451d9c861474764456b897a0ad4815456589de38ca0c7c18f1535157e8dd8e2a836b168c3ef84e7063a1c9c2cc881b0f8e104c12183fb13de029c30484430a2206d2234c24308263e147bd874b0ea23f3465f4315862a11a406d8b7b0cc60baa234ca69062b0d4c23480db18060c522aec05d0ab90c567108317062a38b4679828b150637b22aec9bd18fe1d6424484ad0d2248e2234c0db075200b2200c28917fd0ea602e805920d10e6e18b8dc281b7036c29a8979093e036a11bc61d0a6a0e6a0a7c58d075210da06dc40108d2053c06d81df080208dc76f8e0d00b2036c0a781151d4d100606d814f026e3b7c27b8da281b7157403f84010aba036c0a783650c3a14d402083f1085610240ef84ef05ee44d453c82ed1ca238ec4d591788803036c0a7840080ff14ec8358a8900fe04da2aec0d7026e036c0a7855d093f187429a849e8abb36546ff80530666132c78282571e0d045615781148803395427791951e0d01fe18287131f2e02e403f8162813b12e4157809c846f41ac200853b060a1c4c4bf823704a5140e835899300fe3e5a0a7c14f09ff158406b414f826e140c0a784ff218213bc77145598cf219c21e0c3c10dde1d9a281c13709fe053c2818edb0aaa07ac7714503826e13fc0a78df708ba36320a7c13709fe15642818bc7029e0f746b5414f8e6213bc0a790c11a41156627f850301d60f747284503826e156428184ff218213bc6cc4559826e140c27f90c10ab2014c2778e028ab3087c86084ef14da3962281c4ff026e140a2a6cb3d0615140e2818521866a1352281cd911bf6014c26583331df2095c77b4137a0d60ff429d87131f2e25fc09b445d80a600b209bc45d026d13fe2a6856109fe036c29084f709de) (ReplayFast.packedGroup 6 0x163421e843515d202ac2ee85258d06294228fc3331e99125e1e780611a6e008c2e983cf00c211d4682447b8f263e3a23cc057077614e48024441851239b2218c28908f51096789842187ba39aa200d18b204640e20fcc4ad03f10f4e1448b48879b15dc3f38bf6876b0a7c11443a787ba35ba1cfc05b00ae358a1b6c39f16860eb21a1c28d1cd50cf639491b285df45f45d48eb280c326fc03042df82d60f4a169d16b06110b1e75c831f1ce50ad615a836c851f0bac80182b50f3e0bbc21842638026443a030c9db00c100f6126803d0f7d072e17587291c7e0a2413e8ac504c501860308021079a172c06783c710a2072c147833d08f2269a147c2df0397018401083cd0b96072a137c5250512150a0e5c0cf084a2a4a035d19b00d60ed2082c50701bd03561578348819f00841634099844a089c1a1810512c901864df8061002e147a030c061074e072c04c89bf0881028e2a98df680c3018406a8e0b137e0f3c1698e2f19e638b46f68ddd051e100470b81ff0f5101860678061137e16241f48eaa80c3033c13789bf00c2139405140618132072c0488011079201841c98427025509be0678421137e03541e7826e88431624067c421019e15fc0e58099137e125c78c457f81aa26fc79540cf8842033c1d381cb01320ffc24b855f1e363b642bf8ea0819f192c21080d5019e3c4a210c4210b260e9c0e58099092e26fc1a98eee8b27108406a89bf019e3d22210c64b08420e9c0e5809908830ffc2af82df0881125e1b78497084e05ca2afc2372151108632580d5019e157c75843cb88420f2c819458f88ea37722c4c2b1076515fe02c82f502610d6e02c82f506b515ee144806e87370e6c13e40a384860ecc05082b1014515be25684808acb382c78983e91d49157e15983b302920a2473545499c7a000471f4543851a3c5a292ce5d051639ba28fc0b3085a11020f3c2f503cd0fa61f48ffa8a17142c5b08281147114761588dd0864f0c9c0fd81db05020e0228bc05b0a39132602b8d5a88a3015c1c044418882088c236846508a210921e6c5af0b4e13241e64511a14e1d3226bc3db09ad140603d8c2a836b19440da862a89db005c05944d780b630aa267cf8300ae016c7eb44c38e360c4a242c49d0d850b3e30982ce81b31b9406c444183961102236c5b70d9d02de1ff80b68447172c11141a387f2068a226c5cb163d02162b48084821b14dc086444b8b4e23aa032c3fd00c9112602b894e888711b45e443a7874e317a000c1c500010cf6076833c81ab0f6c06a8441937e172c1698223099e10f2169c5cb085a0b4a21ec43d000a2edc549443d878e28f458440d5976226fc42891dd08ca0354002844d0a8e10962e58223068e2b241b885bc88370acc2b74401937e033a1ccc2b306910e2681c8fa904e50cf65c38525151d033e01185d3019d0c56076852506790b4e4288a93094a133c3348434819f2ac454984cf220242c421a8451019e088a164c4ad19010b1e2128a9c80930024003804884b71ed47c287451869049e53786ba81a30a1c068407b81da01ea08bcc911a0103ce10f8a6c813b12e408b81270bb1000600084ef01e6036c04e82c704b60b240158b8301da1c4c7cb828917522d4a12dc2c7013a000427780f301b60abc169802b0e263e5c120822b03d21dfc5a6900b0512096a164c4ef00ba0c7410f83131ef61e4c35285a11c920a245f3805d0b32206c3dc841107f6288480286f9088615c428884e709861b9c3708602858f027400084ef01e6036c5d882c7059200ac169c05d07150b2607687131f2e3d8c73b82410456274c1448b4c858f2ec4720828909de1214760409d800203cc06d82c718ba00ac3898241058213bc33284011652418c124900b17120272163c0f3058200045d884ef01b60b1c0158e411cf60c143898f97055e12ec120822b08821ebc8318e78858f300c079404980920b42034c0030f721f1c2088b8100d2286a0a2c51700ba401209ecc7f0912486c1ca4127876e1622079c0db01e613bc09380af14f23a0a093c2b1232a40a411587af1d0103ce06d813d09de03cc0578e83152207fc0a28d4a81e70b2406d800109de04f430a8009000e0ac4594900b0e160b4c07984a50a8e097416383d1024d0b4e51183d90912129473f8289152229fc07e42c981b60c5c2bf82b114f239d20a2ca23094a02947b6413d8002036c09e906309de0514124826f8542352a124c2c922e20a0424486450bae09720a2c4ef01b604f4511848922e20f74741413d862e0b4c18b84ef1eba288c2448e75051200be8c78eba800300bc7cb822b0e26090403d814509de0c542778001005e3e5c389824901b605141c4839904560904137813c880319940f4877f0efa402c7d788211c8e0c4474643998042172c5498ac9044504f61cc8af302790e665798d02871313bc7cb822b0e26090403d8317073209bc18ac31515e646546a8431595e63412137c26f05820c5208ec41102390c5657981f51a0d09be1ee82a11a010516398800080a31044056404b84ae136c27e8346805f036c01580010e62012c4ed8315005e13bc06d814503fe01440578a9080a3187406d8e8304de01420a2c0010e62036c0a2431585a6017410f877f0f2616843ab831485a715fc73a89591a7d012e00087310096036c01584ef01e6017410f87930efe))))) (q (q (q (ReplayFast.packedGroup 6 0xacc08782c3036647d41028b0e83670b0c09d84b903663cb478d8411208615ac89789aa83670acc1cb84dd0d9a0e8458a82ed036504ee79c89fd1e55043e087832f05aa0bb41d089ab08223cb2087c41d12de0f7c796407181a60f8c06d844500e23cc478a8edf12c61fd47064071888a036c25c8a490e461ca40388c2f1e323b64087813b04fd01c625c8a49088a152c7718071003e0cac708413b97f604ec33f43e381a60f8c617845108d33ccc7988f15097a42542bc883088a330bc25c8a4920061ca413f82ed045209040f4854b1e310f8e1f18f331e6225bc4b1841d1c190f8e181854b09722aec70843038b9a0c0a069c0d307c61144237802b08d23cc478a8f2700ba132a237c3e31d4e3aac3898241023b3a8408e8ea488a3034c75383e308a200ac234ceab13fe3a9220dc41b096e3174795441ba0ee106a228c3e3060a0b547538eab1d4a128c6f4441b88a2106c2648e0a88a349343d284111c1505ae02a800280e3291456884511a56368c731805502d60c2c36d90771c1a10740638071061911462a58b331b4d1116281813687cf0f9c75340d387c63a9c7558ead01a63a92197c32f1c15106e2d180531b410f8e1f18ea6880b014c6d343e79d56430475043e38a963aaa14bd0310b9a0a5c30f43cd87da0fc42998aac8763036c87d8f14875710444ad43a59d4a218475543a1897a0e921c0cde91c2625bc708435d87a20ec2197c0d31c25039e11580e6863f0174034430d818e331c18e42e1a03e1c9c3d987c10bb50ab625b8b6d0741018e0218062829b0bd40a6419d85660672154c41d00a61cda14bc5b707aa1a2c4a1428f81da14dc54c4275892243da138c70f19960edc48440a58b9200441ec8499014a259c3438a7c8423107414b420f9cca3b8c1f28da683230154184414d8a320f9208fc537152a317c20489a50ade0e82051c409083a2a5c05140e787e60ca2044c4a50346039a025c015080a0222002c11f0096000401e814d03fe058402d8191000a008491c82751c71064602b8bb110a22b442568dd11af22fdc1448b4f0f61058600187d70f8e06440028b0924720fcc244816083230f1c4288a93095a10240c8414d97620f3c0a6805b00ae33dc1708ce2829b0f3c68382890702345208fc04b0562000401e8c1d023e07fc5b08a91005a1dfc02b8b4f029a0014010923909122d9486a8df4829b2ec44288ad1095a2fdc6bd411f807a012c60e82b1078e172c00083cf005a015c08f802119d212ec147411f9762214456884ad20223392025c11f029a00f4025800500422c2491c8e1d07e61224138416188ce0f8c256820e8097047c1ed83cf029a34ec5d885cb007a01844288a930166029c73884090b1a005401582891b66015c0b08e1d019e3adc02583e709223d4a0b0c94708f611e20a6c0230422047c60e89771bc5047e01e811f029a0014011802124721224156803d24721224154866102c10ab6144918f061a37aa154c2a923021bf2154c4bb0a9109c602d80030dfa1f1c256907d041f1024232414d816600544288a930b1a102425683c70b96083c08f803d04e20aa4156851517ee42b410187d100ae45343e18db1019e0f8419f814c861b251c53642ad807a21442568a93081202cc00a82a91b6a015c0358eb8855339cc2498d6e84e3084413841b9856606e2138cc1d041e00f44bb8de50a2a2e3c6e9420f8582083c1ed82711f0601740158f9704561a5c3d74271841e0c5c73742118512174c237420f87b6125a08fc3cf023e008c0108cef1a1e016c20d8cfe8323119c1f18489029b0fcc1c6410197620644108820f020205940b3832f17a61aaa08fc35d007a0f3c13980bd05961c2c7d78fc5063e0a241f58be7029209f40e781fb05460acc15482ad04b20c341388ba11a7a415c222866100de40740a6848f0916047c61880f8863f00f41e783ab00b60c7a1d5c273169e33fc68485d307990d761ed83cf05963f14016805b00ba00ac234831f99fe25dc67341619c3e016c75c82b309760b1a035c2b3155500f60358061007a05847988bb104ae3a9c7978c1d1c1a008456887f908a2368a0b0c06100d600f45d885171c1a00845688da300ae132a01ec06107b60f3c0358d2b1e2a174c0118bb115622a4c73184ad0b1a1c446d18057007a0eac0b08ea71c1a311418f403d80c201ac78a802315262ac42c687111b4610241ed84971e662ec42e983cf1a563cc4550802b02c200f4706416188120f6c0468fad077611e4880850d031a02ae17c8c1681032ed413d406b80d60a8405e8faf00d60f3c0308d05051209ec1578d1280d701840b08b11152602cc204801500d636bc02b80810156095c28f40ab80c2172c05980151526214425683c71e9e02ac1c6910314a102ae7a88daf00ae10241f983e30f82209c7c48eb28103172c0308317206a3d34111860b058a087442682ed04f2181a035c851152616341e385cb07b6018424b806b0f7e033c8f9834715d214941ae406b90a22a4c2c683c70b9601846ef90b1087a10d4144838d0156177431e86830c7201ac0408af115be17b457744978b9641dc87d8317095105862a18417092e016c5d883c707b601840018313200a1f1c352850d20fa0fcc584838d002a39b42448daf05120eec07f8fd9031a05a40b0802a8a8702341e385cb07b601840118ab12066) (ReplayFast.packedGroup 6 0x99436a830c820700a40818f1109ca3a8a081c4ff0205023e1e48aa50122023a08cc02301220f1c5d88ab115260d1c213844b09b60334556818b0a520e342b38834821f015c917404d8c2e0132082c11f1f05034e12980d28207093408c851080a312f47c4404d81120412014c02900a2013430e8232809b00a4026807b017e00ac02e8411063e11ca026c02900f602fc0158f2b009a0cbc705818f1d490136014807b017e00ac7958ea5097a0acc08180071cc2013402a8da120ee3c4c594854720161c340f79187076e0b44694404d87160b4c3d2804d1e25040e05f807b00563a9415984bd0e6234a408180551b420054246859d1e263ca45e2878d0fee3982081c38b20ee3c4a05fc3650cce08da044c4a5098e171c03281a3011202fc0814051821e01420abc61b002a03b401d849d02ae2cd4297859f1501055e268835d0b0501fe73380d502390146028807f1f06104402d8380827738447078dd7085e381a08fc05b099101fe1ed807f00560c0c02e8411200a146c79c84cb1e3501fe0148303045a01fa08cc2d505fe0934112837104d647e42b6407f81da104403f8c2f023225bc732834d1e6a10b416d8ad100ae369a08ccf391a624274733407f9d5638f47508ead056201fc1a684ad23ba3aa2028c051021f44dc01440d59e360abc756403181da14dc018405181aa01447968f2b065e25bc7524051872e00a40868051020b0e5c2528617098e047c032825d0346171c05fc52b020a0332028c10f00a20e0405f8a691dc502fe4b780be821f3ce47728ead0fea384a086c537152a317c8a984371346043206ac029021e03547968f2b056211f475240d5823207ac79c8ee301aa3aaa08fc4a50c2e2a648ee80650b8e14ac26f84fd01bd04761a68f36823303b4141811e821f00a40878f2d1e56046401582f507420e9208cc0291cc208b46948ea5097a0672087c3031e363c640878ed905ea0e84750410f952a3a84204896e817f29a474840bb8aa21c0c6c64097896e2aea03fc1a914410136204818d157d00fe25e82b4805300a401f807f012e3c9c277804d063e323a04bc07f013a025a051c957069d025e04b8c5d1cc213bc79584b7189a3ca483185cd04923c4a04bce3d00561c4c12084ef1d5612dc08e8c4d0b9a418c754407f9816028c793841100fe04ec63e802b170a09cc805870b0e1a3ea44f88a2114361d7470684b1076e368c52c825d012e012478a848907e634ac157908b07c2044c1dc82870df60422051c09d00ff01fc6478f272076313a03fc0071d5a3a9420880ac807f00a401f807f01b60ec487d809d1d4101fe00380a300ee0ffc03f8da3164e3832051c03f0ac2296403f8da31e2a09cc27283a3191d01fe3a7803f00fe184c0f2407f9c7a3ab40c48ea8807f001c01f807f00e201dc1ff80a31b46117470640a3807e01fc038810f014501c62b0807080ff036c0038f1503363c62038c07f0012093416a82251ff2429c05d80bf060208fc21589dd17da279a01fc071007e043c7988f331c1a10744b7410f9412001c0cd8e10807f0e5c03884dd0ac200fc6178469058630bc25c8a4920061ca413f82ed0452090412781e90b563c6408c8f1a81a702648b2823f04520d8c18340a3800e066c7554071800e01c403b83ff1bd211746bf40718ac20f9c01fc009049a0b547fc80bb0ab6055c1a286d0805300fc01480711c1a03a47934071807e00a4706845d01ae368a014c03f005201c4051832f1425028e06984450146284a069c0d3142610742728e0681a7467c5098051881210741f683f11c26383c1f9850d021d00fe014807109de00fc52c84e51e2900fe398874f007e410c81d91f5142a1ed47d790430a1a12e4046805101a627f42898f1b055e40ac4ea827e81a734a40698f12807f102420887311a5212e42e480d31e260934246801f2112271c3df80bf06d60a8c7308357007e20040be8f2881a712e41578bc504cd014612689c705f247940b240458b92179a014c02900e213bc0288ea71d5a37a40228ea4815b145465a884f191901467538ea51d5a14540568ea10b92095c75483bd05da09e402840ad891a1cac6bf402980e213bc75380710052034c6f48ea1083a090c2e480ac84a70d7c1b58253214d091e1568247021e0ef405e86b307e60bb44238b591911091e6988e131b52091c78d42ad9c1e3c5c6d28d2d048f090c0d9c0530619043e1de8ac50651034e756810f1d22095c069410f9d5a00a4750810f0ffa12b40d9850d0a66433412b8ea9017a1acc1de86eb06fe09dc15182058ab218aa0d9c3ef07e20ff42158043219a0dfc15186870ce104fe30986850815043e20483f10a1a02f47f38e3d199e095c7544029a33e00a47488ead01a73aa43068e3c8053034c8cf8ead1d522aec256810f0a1a14cc866813f05da00a209fca590452091c125885f2146024c15c86890ce1043e1f783ff04e635fc029917481a729646f4407181a601c4087813f009b3cc40268f26827f04fc1ef8f2a827f12e434782b3040a104420c840f065e31dc6398731036634a47898579178a1ee43eb88310f1a27ec15690f908d6195c5ad84f30b6604fc58b4205a0862a6c4d5813f05da0814015432f8822330a102d0430a722a6a0d9c24d091a1c4c20d802a821f043c09dcf331e623c9c208896e821f0e5c26e84b90276)) (q (ReplayFast.packedGroup 6 0x6a05dc05522e902e66038266814f40948c340998b9a0a5c038c5b70d0e00c61ea89428037006c0308029006201c478880db1e3a187403d8edb00ba132c1198f2280e300a400d8061006202fc78e8071183a3822038c061017e3c7403d8edb00ba0b5452c82ed1e4604c4751403586ca158411b401b81320f3c01480990062006c78e80351c12021c0388f10806b3c7c0538f11006a288c2778edb1d4612240938f22814f004478f82d5060a04f476d4071893213bc1f984011e45006e04c8011005200c406d8f110036002c038807707fe0bac09b80bb0005026604c80d5017200c4053803d062e13bc067813a814f026406a80310172029a06ac0b9013200c406885cb0a420c5c7058e611e523c4c81a828d1e56462c7ea8b4881a3148424b40cf80b60582053c0230ba600f41ed83c715622a4c05384ad0b1a1c44204802b087a10d408f90870bc617742868683020102e6018809901a225dc05c83db0042172c18b89b7014e033c30c84bf044609a438940d192ee02e40758e6112ee03ac78985cb062e046c81a8f29095a104c79540b981ee036c78a409f8172267a04cc03100523c7c04f8e0901323c4406d824301a902660148d271c12397c04c80d11e3a016c75190fb00d63c8a068c53b02f9027e0148f1f1a4e397c6378c6b006241dc78880db1e3a027c76d81450f12017463f840d082a0e2c265848b091e1b1204fc08d1cbe1a3c096871304823a8c157811315ae07a45f4877f0efa12d43868faf0212034413d4033892228ba018c0330062027c01480611c1200a40308098813f00a401980611e4a00c476d82f50206027c78841038052018479282f503ee0a8c3df85d11e460acc7514031805200cc03080311c12012c60e8f1c808300442ce4031806608b4014803300c23c940208f11006238240818edb06b63a8a081c06100523824121804b01ab3c7402d83831d4500c6014803300c23c940208f1100623b6c17a809f86f63a8a018c08d00c200a46938e5f18de31ac09680311e3a3a8c157811323760dec08581490e46400c17982010212461c0f482cd0afa3e540d0403180c200c40f58f2281330d4c76d404b80c20432020c03300c200a469383031c123c940208edb05ea01641848faf00de2e942528617220e143428d817d1e39010601980610052349c1818e091e4a03b40208f1d00723eb420b89470a1a1e4c54c829d174a09f4176869508f205945728d9f030205fc219404180c214dc0be403380960f3c020804b0066026401580f7013e00ac06a8c031c15035615d807f1cc1027e70982bb1e5902660208033013238341a98ede80ff016417a85190656460c18487d70f261ba403f9104813300cc0258041013e026417a833b01aa375c5ef8e3c81ab183406a82f50a32053405d8d9d1b4a132c12b820e81ab0bd428c815906e60cec1208409102e035467e8dd7036635b206ac60d05ea14640a6820f233e369204cc0330096010468b8df701aa026476c822b0486040c1f6840903660cec6c6410387e60ffc1328d8c81ab05641b9833b048210240d98d8c813f3b9470983db033a3c6c06a84d28083012c0198041013e03de01e8f26813f00cc0258041005647d407b82f50042029c081860d1cc10106214804121fe27b42a08195070a332c1c3809e8207008408d80a7095a3ca439f82571e5501fe03f814681ef012c0198f331dca0cdc7968103002a04f203fc0f700dd00ce01983cf009700a479280291cbe3a8c02584e51e21012e78f82cb0dae02f413a882d1e42467c79191f11f1100ce019807f007a041402581150232145408e803d0a2a3eb47038dd71bd2059c1578e11069a095c70741199e3603541d98e12822b0054223404b802a00f42e9802317c2045428a89770096046408ecfad19d9046601e85151f5a059c7088523133a02b208ac977183a384a082c105020600f40fc811a82073e1c6d4407f806600a472f8f1f00523c9403f8f111d4646641578f23069a095c79040c78fe2468c5e7843880ff349c28a8fad031e3822019c07f020600cc7938e0d02323c541f48ea6806701fc08180330aca0cec0638d2519da336c029838b1a19031e0638253012204540b98409084e0474286852921ea033409f824682e7173c1e683c5099904560b98f191c223aac202811482e7059c0b981b9185e39741ba8d6c82e73a842388d7e82cf375c0dc8de8823b109c04883ef02e6432c41a8183168d031e7098e671e3603541ba8da906fa2eb408e4033804606740f28e611a523a9408981b91e5600cc00a80b28067382c6d08053018e0c7436c8033076e40cc0bc840922020eec0c680ab0b0e14f2055c0ab02cd079601185d301220cec0ac815d084e292c0f2850d0a5203341e282c906dd0796213809107de267c0b98b46833b008c2e98e131e5a34c419d815902ba36a41208409036501fe081819d00fe3c9c78a855505de0dfa03fc19d020601fc0f28e611a52079478981ef1d4a044c157897504ae3ca20f7c1e51e5606e475241e5804210a402083cd0a1a0f1416483ae80ff3cb421490ff201a15541e690e100fe171479c84a71d5a12ec526419d92ee040e01481031e39063e52c8f231d461fa40ce41038052349c0818e0902fa14cc0d4818f1b3d06a600a8a2d152d063e014845d1c1105f61f783f107e60ffc2048d9f00a6) (q (ReplayFast.packedGroup 6 0xbb474a82471fb212241c9839508aa101c8a88bf8848f01846c140dd818603720b8c0c3002e018406e835502e1037600b835518ce017402b8d7c814308ec0098c4101ba09dc64280a081fb0a3406ec0bd1f5e2d8a061c01700c20364061802d06aa015c6c140d984c64314090829a8187030c00b8c6706aa015c6c440c3805a015c1468017025a0bac139834d0e421ca48058fa9055609f420881f11436139c1db839107260fcc231812b09120f8421d812901fe03f42b8830f0a9e0d6406c40838276089a03bc01700e20f1c53e40659996127403b806507fe010c8a380c301ba020a11bc0ed013508ce268847e806308b406690e90061006600c8078841f102421b8a1b0b4e083a116c5b707a229f210fcac709b21382062c5cb002e111c1e38a5f161229f406290b11771085600b8166835f12440d78b24841f0edc53e4205a192432c1ca420183f2371a0d1c1f91b7d06460d1819083f31acc4f280bc83ef0e541c983d7155907be28c842280f308644a991bf07b212645118079163107a611b859d0103187411b808112f9079620883fb07e6293a0eac615094a16745838393046e118c22a9151080e295416e85af0c821a0c26f41bd810a0e1432041b39ace05bc6b141b1802e1dfc3c98161167e362a06fc2af0972096c06f8160835b005c2ce41ab800e0d920d4c0570005068e36f8fd882e33b0c6c18ebb02e23a520d0c22b037906761578fdc832b0ea4224809a828f0a7c0a38224831f0abc5d540a185d60754050418d89ca360a0c5c9450769060e18e8f7b0a1506064a289e30a62028a0bfce0302de37fa0bec235042a2b6a068c6cd16450266068809882f3169c21583cc806f00dc112417382e6208200cc21907b200644cc4173854609cc5a786b3077a11ac34c8277095a1b2c102416784ce059c05e417187ea266a0b3cfe71f0a282a0b0c77f0f262cba0aec16f1aaa09946e84159845606120a3c229046a0bfc049414580ae3f6a038c5c900e1022630d8088827f01842ee413b802e1812002c1c5000904de2ab8022826303ac78a4127838a008a075c0eb0045007628a801c824b29f432e869082430be411e40df969e282a054c617094a131c2e381a300ca2b5406f85070152097a08fc28d00dd031e25280c6823b202441a411b9d4e018475140f786be06c2071c4bd0ed22d6a017cfaf17b5008e011802f0051021e25c910c8103128429a855f09c61212017c087005d01661db8a5c8073231c556402f810200bc02c803901da477425681f1004500e6011802f007202048558273201602f4416802d01c60e7c71a8411002a286c1db8a5d1bde014471940e385d60f7c40e8dd2810300bc0a18039005e008c1ee8ddf1bba467c07b4039805e00e402c80810045025e34186170c822f3c901408181da47742568aba807b014c9264039983a008c0178039007a0e5c04b8f6f083a09cc016900b00a6286c6e083b7002a29740404097812e038c1758729072e06ac151841d0806284c72140e3883a284c764403d805e008c1cb802d00a6046c12b80e3007a372a071c39701c600f4133882700a2361a08dc05304ae0e5c13983dd0a8a00f46bc40e3807a373201cd0ab005f00e4017811b00b2008c0718199005a015c6b281f102ae38dc25e8df081c738b40868ddc807330740cc802f0236008c1cb841d007200b40298dc3002a0a748de80e30a8e04944dc402f8046046c08e8199005e38c208ec1990046046c60e8f6b14123b1a08dc10f0332008c1cb8b27007a0f746bb411980d20b6a026c0bf0099043e15b832c821b0bac10e877505da28cc838405980460e5c1ee802d00b23754371803d005501661cb805900ba01546ee803d1aad03de2a58de2813337fc02a8d62805f38b41ef8df08047006c011802f07ba376a017cc1d004600bc07b407787fe317a017c02f004600f61ff8a9707de161c0d4402f88ba008c01783dd238500be10f8a6d1ae1008e017803d013201dc0c580230ba600142c740998046174c03083cb078e2ac454985c71286109c04c8338820312ec7c4403d805e040401180b3002a2ac4549858d095a174c0308077086a095c334844d000a122433c810d007a0c8c7b6410d88ce1f3c3eb88270006014c6e386551b89040601185d300c202441e38ab11526250c21384fd02e2136a079c0150b3901de01185d300c22ac454985dd239d00be00d802f00ee03cc08e827305d6291c14489471ce901de04390ab000e01dc1ff83f301e600242e6810108b23892080c1370202346c1a88d90820304dc02c8431021903ce87d80050ba6418c0798009020103ce004809102ba13541e28b46805f00bc00d40d180a62d2a017c0d1005e03cc6ed810f01ae357a087c289088a37ec1b28e232156046471240f3888a03cc087805901ae42ac1998dba821b046c02c8e5081e70f6c08680f3023504662788a6c805f046408e85cd20c643ec5d28c1d1eb239d47ad8f5d092200ba08ecddb0582388208dc5cd20c60ccc73c41198c3a40c208ac3f50241043e06b8d90821b014c02a8e21088a37ea085c07b1bf5042632c882704cd0416208810e820710443ae410188ea116474040819eb239fc7628f6d05120acc25e80811f1103de1ee8e7481d7007c00d824d04520894176822b01d500f601e8f6e81d70b2c8d081f681ab06b455f40cf87ba) (ReplayFast.packedGroup 6 0x1cc06f80c921820ac40aa8cd31bb503260648d7881bf05c474440cb85ea07ba03fc04700fe00c4033c09100cd01fe0238031002e0304097818700da0fcc1fc822b046a08e424d809900fe010c58d803900b2024c0398129019605fc6fd40cb80a609942658d208133061c11a812f002e2c6c0c0803880ff011c0978187093608e411a83f9006201b4060801700862c6c01c8059012601cc04c8db91abe36fc03f8d90813300c4023806d030e08ac09783f3002e06cc04c850502ba01fc6cc40998132132c6e540c184ae00c2033c9b714be18cc1a3403987f20cfc01c4043830e08e411a80171636024c09783fd07f20a7c02c822900ce0d14060842b00860cfc46340a1830e08e409783f902f2051c19f8aad052643a432440738a66069c17f816280db005c0f480a8808f01cc00b804700d901ce050801700e6011e51f8047006202c6030801714be0f1c58484a708c6296c26d80b108c901664a98219237e288c1ec8b4500b1011e0508046816b104465a82d703e100de58d803680eb0214323404780ea011c00b83551d7501d60238f870319016631e85ea808f011c02c813d016a05bc03a8ec8806f00dc11a89dd03b102d600b80de806f00dc11c818a80b33e1c02c4037806e077202cc04700b205bc03a8411036228d46c54075802e00c458d861314ba1724277868307a20b3c0de8295072a206419f84ad1796190c15186d3020e3f4a02ccd870822005c018816120160c4450d80591b95011e00b8031160e1294231839308aa454420382dd0b5e15a48d184de8063011c0288a3f002e01d4018806c80eb00c400b8072808f028403a8047006239e4097818707e608ac1948e7d03d613bc73d4075808e00c403a80b51d0e1cbc72340b59aee069409780fd09ee395a03ac12f07e6061c115832900ea0ff43ea803102de1cbc7258139016a319c02a8e3a8193341c1328de2816b13bc6bc404f843246fc1ec801905ca0b8c2f5909b009d01de1fc812b03ed01d609783fd030e1f5411583f3034a00c4194807500ee3a2c09c84f71ca901de00b81e901fa13dc72d4075802e35d40f48d7a80e70d5417581a91ad101b61aa8e42808f00c40238e751f0e35c2023c031008e0efc721404780620efc13982451ad100c60508047006201460be807d00c201dc111403180a2011c097818707fa0fcc11587d500da36ec018813902a500c6028806d1b7600c47b38073029a3bda039c05100da36ec023817d00fa030c22e8e2480db011c0c3812f07fa1f5411583f300a200c4248806d051a04ec03984ef027210bc77c40738922011c0c3822b025e0fcc146813b0282011c0be807d01860f6c0c480b480db00c42488051051a068c277842f1b7901460238031025e061c1f9822b00a201b4094872f1d36011c230812f07e6061c115872f21820ff43ea8017045a05f456580c301fe014c2cc831306da1ee4524871b05560a9410784b3095e01d403983cd036e05dc0ba80cb019243a4313831881ff05f40978acb0186149a036c04700621cbc6c440518062011c028812f07e6061c115812900d9030e0c38239025e05e40a38aad042e43a41ea85ea80a3011c24890c107b6062407f80c309de01446cc40c3808e062424883db1b36014602880c281ff011c1ed812d01fd054e0948ef68283062477d413b95461ce47ec40b59c52014c0c1406d87b603fa028c491191a0504130403180da02d47b08dc9008e04bc0c383fd07e608ac3ea81291e0a04e47bb80311eea15e441880511d9900c60c3822b025e0fcc1fe80170c961724052853f006209940bc8e30816b011c89b813b016a13dc0f58f0a827707ac6e740b581da14dc62f8a950096267c05a8f8c813f012c29b8c5f013e2a52036c06d0276011c277812f030e0ff41f9822b0faa054c094813903d63c1a0b8c0990995054e27781eb1b9504ee023812f07e6061c1158329077e3b42036c047093e44dc0d2812f030e0fcc07e822b027604a4194806d069904ee194851d069904e629d8996825301542618aa281fb03b429b89a50901011e050804681bb08ec3c1813b218a08f414d40c3851a0614184844f083e04e40a9404781ba05c407e80dd02f6030c09e801703060154248828d017a0bac1018c4d06aa098409486eb067a15c427480470c5d060e00b832709220a340c88309089e060c20f86df1fce1bac5178ac10c5e13ac2b88047808e1bb4262417b81fa037406180c51b6d03f606180dd01fa0a3409e8491032203fe0c48491051a02f41018c4d069a098436f86eb09660aac07f862f063605ea0c2c491051a16641d6844f083e1f5c41282ab158218bc25986b902f71cf4023413d877e3b1207ec28d1b8212440b782011b8a186405e820306ce098206ec0dd1f0e005c1aa8d8881bb3e1c061801701fa04f406e40fd877e361a06ec4910cc20a3410180bd069a098428786df0dd60aac07f862f0636065c0bd40c381ba030c07e8c41055e3b1a07ec0fd01bb030c06e817080f701ec27b809a82e3005c1aa8ec681bb030c06e807b013613dc00b83551b09037606180dd0136005c146806105d60d543948d8500de01542cc8f5e81bb030c146801701da002c05e84e50dd63b2c00b81a10309030e51f80dd01863e1c00b80611b76365c02e81e481bb030c0b880dd0c3a005c1468061017a0d5436f8faf04fa)))) (q (q (ReplayFast.packedGroup 6 0x143406583ee80f70bd41f24075845604e40c38f1680e704bc78b80611e7e1184064832c80bf035c00a806480771094017c1211b5a00bc02f8f3a805f04846d6802f1e8a00ec735405f80c2017c05880c480df0acc25c8a03075a03d4190403b807601bc7a3403b80be118401d8a2300e612243ee8f48807700ec7a58d3501463c4c00b8eb1037212e47a488190c261a0c0de8a5c80df09cc5a78b251d6100ee18b82571e763d2425b803d000a109401bc017006d00be21281271e92186c03d8f4b002e39ac03a802f1e8e07e4130848905ea08dc01d402f80f6049c7a4861b1cd601d400b8f4b00c23cec2ce80ed013600bc0374075802e0a041468f47094a01d4583412788423c4c0308f3b00f6005c0938f470c2e129458380851d6212f4526412780c23cec03d8f4b024e12241a181f8824f290c80586b3002e0e4c1ca83b707e60ca411581dd050206ec0da814880f701ec090ca3f084901ee03d8dac8207137482941018146033e0148f10816f00c43998d36814f12ec05b4035812a0594297885e800b00d406781030036029c01a80051c2d033e01a84cf1c2d029e01180a7006b00d46ec8017019d00d60808023006a38640908e1f154e1b5c13a8dd88203040470e91c7006a38641338f85017a3f9c70a8a0b1bd5040605e882d0242387c01a8e19020237aa090c0c102421e446ae412180be01fe05c807f0059040e70b8103021f028c085ca3f0035040e70a8d5d229a000c3e38102814f385c01a8e191bb2029c24885c9051a00d470c82bf206a387a053c0351c3237642488e1d014e1f7470a40a78c42049a034c4bd0566029a011c10b0046386c0348e31226e07ac71b410b9be200c470d80691c6201e467a8de10226056c71b80311c3608348f6828100d238c40308e25097a02de159876480d337c403480b7042a389205bc0311c360f1c0a6408b844e42ec1ce81d680d3043c00d403580d244dc70e80351c3e0bac3948df905ea2d6c6f54069809601a46fc80b70116386c090810b0332006a085d0c50536098a05bce17229a00b2045c0691bf203b470b80611c2a2a6407991dd0a1a4534256898280d3300c70b403580d2018401a8e211806042a034c06921f601a4011808b006a104400b827303e2402c7d484ad14362d7c1db839107e62e0451f8194811700d471780690046022c5b981ac811700d46ee8e2d051a13046f64035806a01a630e80690a6a3fa48a9808b07e2053c05b847e80d3016470b815d01da016426b806100d238520aec02d00b20d942804153817e02a20a6c1c301d5051e17182e703b504de2db85a9155a04ba01ac137006a008a09bc1ab0f2207a2007c20b185a003c0ed813705b209342b641458f3212aa0a0c045003504fe0518f1a827b15d4099413b8aea061c09d894505f904ee00b800b21f602fc1048a050cd603ba09cc2311b61036e01880da82670bf417d89408257000400d412987ba011a002c2570009049e2e5813f04460d1c30883710b7a20e4236412585e20a1413e411780a619ac6da41099dda0ca477840df830e04bc11580cb87e604a2060c0a3003502e6835853b15120c143898f9714963362010ceaf0172008427680a31d4102e605c8eb1176201847598deb082e016c80282bb08ee143474981e11d7102e62e5900d067637ac22e8d80816b27441f740a38146011452c8126808b028c02285cf038a052c08440998b9e052c0488061078e26dc1a383350249011605a84210132011405f80ca808b026405a84210146095c03882eb04e61dd4394900b01720f3420480c104fa0bb41148227143647ac11583b70392011205cc0a30b92171c30d80b881970cb414480ff0e9e38fa060c1c504dd02e60e2832d04de0a2405e861301fe393c0658e72816b028c27780a3016a02e479e8f430a2a071417580bd0e521bac42380c102e63cfa060cf4304e62d3c5fb84ad0cc2122430985c9228604cc3418a6a817302d47a1861b07b6071417580b91e7e0a2c1e181f90056122407680df0a1a05146d58015007502e63948775038a39a4144857b039e00ac11880ed01e636aa05ac0b51d7210445098f51192e326c13382eb03e23e143ba8729095a286c1db825f1eaa39cc10e8821185241c419882a70f0209641178298816b02d422d8057018102d612b82731f52099c7c284110eba02d47a68daf051607e400a881f143502d60e282eb0e52186c137827d05da07141ed82731f5213d401580ed05d61dd420881cf0456088412080b50be202e206fc61b1745030620882671f0a14543308cb509120fcc50d83b7071e00541d340a38146071407580c1000a1082060c1c501d6037c060410984de0cb206fc1c501d6028c04c842104e6402c18881ca8147071407580df0182018407f81c507ba0cb414080a304dd041e70e80531b65028e71f900709762e3c24a82b3064a122428682ed021219e41f786cb0c92028c87040df838a03ac06080df07ba152c73440ff88820cb206fc32d051239a4064c1c5051209bc0268e6c81830f74738409987ba39a203fc07f1bf2014c6c7407f80aa26ba039c0110932288c1ec84630ac6296c116840680db045c6ed40598002011e00d8031947e00c4023806700da011c018812f07f20162036c0c1008e01fc0188017013204bc0c3806d07e6126c11582350472010c01c8b1b0126) (q (ReplayFast.packedGroup 6 0x845fe8e5d147e13dc6b74021807a028c02a801b004201dc023807080ef01c403b8a3f09ee337203bc071043202fc624913701be36d402080f100a101c60768d1901da001c0208051051a01c46c7807501023bc404781f9091201da038c04101b9015601e80a302160104028828d004203b400680711db201546ce407180820144146800d022601c41758c6704c21c840504071808203b4633807b007602fc097818707e608ac084402181da018400680ad1cd2394472f80711cf60e6426080211cf902b6030800d01620104028828d226e02b2058cbbf003500861408020815b13047a040a1826a03e2047c08f1ddd00f601e80a1015a03840948bb11e7902b607780e11cda00c45c240a1807a002400383dd016639da01ec0a1007a003407782af025602b45c28e8b03823a1c01f82571d1102b600680a1055e10fc01e801a814300f409880e101fd023e260800c810f184c00385c901c900f60708031007a39b2038c009000e15d403881dd216615d42e8820680e31744073403d977e03bc01e805900a20a3405e86eb000e02e40c381591ea100f602c839701de02e451f812f1b5e02140508005007a095c31d4059807628fc6d78057010d011e5bd803a805f17245d880070c261a0c5e5821f0ce500a68b0902d0a120972010c00703ba076c1358209026500360108bc700b200340518029008e00240038377005e0c7c06240598062011c010802b001a2dec0188047011e3a92010c12d00422df407080c500620f746474021801a011c004800700420164014803106ee00ea02cc00d008e008472180ed000e028c0cd815f1d9202946884021801a03b41cb80210e260164051802900e2093471f84ef006e18ec626805080e300340748009000e0ddc6f54021801a10440768007148602b480581f514363b5c1db8071016100360048007001a00c41bb8020801b006c00480070166011c07580210002003475d8c371866390475e8ec30512001c175814907d602b43308729054a0aac0fe840d082a123c245812506310036023846100c20104076802b02363aec75f8059001a3b0a047c3c1008f035c063808f00c2038c175872901c203b407980f11d72032c02340f39c760bdc3fb40f185ea0d24130869681c7038406b808f08c2010406380511daa063c1a48c24811f023c070cbbf01d5023e0638007011e00c4759802103363ada06dc1790009023e0638007011e00a405180db03360f7472440db818e2ea41bf408f8042031c00d808f07ba1992047c2eb0e52400c00d8cbf03c6100c7208dd3011e33e206bc0db01460384004813b01b602fc0638eb30042152c75b40c789de172406b80c701c200240718575030e039e11c820681c73ae40a5812f030e039c02840e181d63a8206bc0310036031e27f8257018d032e02082eb0eea03b423084ff019638ec6be8b371849032e0cc8ebf16663622063c2eb0eea0f74723882b1ad1031674980ed1d6502c652e8a7c8153066c738407d8aea083403e808b0b9a08342f2821321720bf204dc0451e21025e0288a3f03323c42044d0b90bc901362868fb8808301043478617094a01340a9808904be477416e8ad901da028c00d808501522faa044c09b009a01043478617094a025c04485a50b5216144d380a30036021420380a9a06e312204bc0410d1e13ec04b82e88113022403084de8137013425280610f2a026a026c089008212940308097144602a42528a23012e00c400d808900821a3c02682e900560edc17a80b103fe06740628959005a017472140c587563b22058c2f501620eac6a540b1805a038c02e8d10815300c400d868f015207fc68d81e71a8502a6018801b015239044a88ec081530abc0ce8a9102a9025e0448617094a01840768315051e167454c84830b0a137c2db84fb1879022625280410d1e02240768096811301043478089094a074407891a309a2031c020868f05d202a4070896081530a442b48a728083050c02080a900c23d0c058804d007502c602080a900c23d0c30b84a50162001c00a8a99090636d428684ad00ae260a058c041015201847a1859d01da3bc402e81188153010408780a8815f0a2473440a980c2075400b809b81d60402020c0310256018401880411e4a39f42528a231a8a095c4ac8f688083010405480af094a288c6a64041894a02bc208809b076e269c12e850d008203cc22f8ce481370f6c018842d14361be43dc805d0136314c01540af808e00c4252842d03fe095c05480b1002a41cc583839300560fcc1db80af095a0b742868fdf1d0a25647b940af82a2263c02e80ae81630bac04dc7290136095c058804720061dd40ff8b6117763742058c0311a1235541e98d308137129451140778c3600441ca80770a5608ca043c4110df20c2c1db87c319aa2f5202ac05505bd01fe07e8c5e80f701748ae407382d2126c60280fa80a301cc6d8805100eb3e1c01d4073947e026a028c0731e7e03140288f1680e7031478b80b11a7204bc0c383ff00ea0fcc11a8db104ca001403e80c31dda3ad40398f4d00fe3d540628f17010e3f9c09783ff12e236c2039c07f1eaa031478b8073034a0ffc03a8e6f01fa36c403d8eec80ff01fc05f8f4c80ff13bc7a9807f0a963cfa03fc0c51e2e0cdc51f807e81930fcc09740c587ba39ba058c04f0137011478b407b80f6) (ReplayFast.packedGroup 6 0x4544004800c8043007401d802d00ba01ec51f802a803300840028397003a00ec0168057008636ba003c021000e00cc00380050042007402c4007800e00e4002801d0076162c00c4039800a007401d805d00330f7c74940078072001a00bc01d0076005c20f850d0a2a00347cb8305047200f2003c051000a007401d8007092200643ee8db3009a13bc006404d8a2a1acc571401980a2001c24880a3003a00ec00d823b1f2e19840064007814635bc06c8e5c800b030400c8017088e00140038021003a00ec73682bb1c9e001400e804f0075001e51f801d0076001c00b8447000a0134027cfad08ee1434027800c809b007401d805b00061f1c81c83f50576363a003c021000e36bc00e803b00ae005c22381150009001e010801d007608ec0098007088e001402d83131d661c5435289b2807b081401e40198042007401d8f3d1cd2006400683dd1e2228fc3958daa8033026c0108f3d003a00ec51f8dab00ae0fd400c8ee71f2e0c14034804d0079006600e801880d308ac0b4854c808728fc080402180c200840208039012e36aa010c02100820142010c0610202008430e800d147e186c00e803b0c42020c115896d03e2360425e8db28073007403a4021803a00ec208827320163ea40f88a1b095a0edc021850d24ca0f8200ec10f0042007405f800d00da00e402880bd05961bac7e280691b1e393c59b828d1db2061c00b815880d3008400e80bf001a00e40288c5f07e60ca41158069044901b6010801d00c200e40288273017a3ebc0368d6f017639a2036c021003a02fc08f800c8073010400ec01d004200e46d783ff025e0302003c007016d00d6003803480d7001c0364069800e027a033c0070129018e003811c80bf001c5684055800e4222029c0070155013e00381e08093001c3984047800e2cd2022c0071f21010e00384868017001c005403d800e059201cc01d0042028c09880c909ee3bac097818704562ce4061800504ca013c69b4033814604c200ec021003900be00f8a4103a608e42c08092805308242e68088804301f4075401d88c2030400e809114be0d1c0338144803b030451f8021003a36ac0c38137045608d40278d3304ca001430880c309ee3b9a010c0c90181007600380c1003a1cc403c401d800e030400b800b072e00940608a3f025e061c3a78b391b02030c27b8e9280331a8c01d400d803a3d0c0108f51003200ec006855d1de100860308f43003b003477880470033003400c8f5105d6017c778816b1b69006600684610032332c1ff8799016900660068ef109ee36d2006c019007600347c38db4803300647a8801d1e86172c1e7900d067634f40028db5013239cc0298eb900d63d5a00ec0191ea21d3c75c40198082014400c803b00fe069400d810d1ce500660308f43001a04146da400d947e04fa004c305147e185452a86ac800f00740048007016600f4070802108c200340148051003218ec0178033051a1f140d7868c8067006401780e1007a008400380a8803313bc00c4029803200a4277802f801a00f4070801d0012001c0598d331cd2044c0108461058618ec7a084dd0566029c4e18071028e048a014c021001a1184077802921f2122412e83b7007a03844fd87b9005e0f7c01d402f800e0084006846101de006401490f90912231c1ca84b908d6143430a868f007a0384831807707fa14b42e48005022e000a014c00d004212e400c803d01c21f3c7c28a21142a262c01d401d800e00840068167009e288c24483d90032002400380b3007a0384010800d1e220074028828b231e13bc7a0401d8012001c059803d01c2003452e8f41015e130200cc009000e02cc01e80e1008a00a400c8f11009e34ca00cc0e1007a006402880550042118400680070972007401d802f09320f64511804f07fa29f4137829d06f213e43598aea805f008401e80e1005200640288055001a33fc5928fc104e900760068021097200a4070803d0032014402a857317ee00143e686d7003a09d467f401d80aa011401e80e100420f64511804f003a012402b8d9c80530084006809d01c200f40048007016639a4070803d0032014402a8021001a044c019870b104609d200cc009000e02cc01e80e1004211840068019004e010c58d8029007239a4089802f058618ec0818f40805f0034089802108c2001c58d80ef001202cc0708087005e12b410f89f7158e06fc2c882a3057a461c1a0874102c61c543528073136500e60108461001a0064021800701de009c02a8009007a038425c8bc321f22fdc244803b04e209741ca88c707fa00e41db80852346319c0318005020e014c0348d6e808701140048007016600f407080ce803301140048007016600f407080cf00aa002400380b3007a0384010800d16360064699804313fa00ea021c03d01c2002400380b316360064699807719ba319c029804300090156022803d01c23c6c02a804f1a7901560108461001a020407780e10012001c059803d1e8612e45e190f915821224028839500aa00ec03b80391b6a0aa406d405580aa038401e80451e36015c51f8db480ab038401e8081001a0084004800701663d0c25c8bc315820144230806f058e01547ab408181c200f47394077804209c40064045807a038402240718512006a02ac2a3005d0086010803d89ca0032010c0e10146))) (q (ReplayFast.packedGroup 4 0x2e92006c0030062077c02580d28017000416287c3109a002c0cf8d5704a23772005d0391d0a3a0c1088e748013000c018801b000f099c7bd82cb1f8a000c00080070e5a3422003c2671ef602f441682cb1f8a018400191370e5a341c68080d119f100160038041000600c400d8001001212645118fab000a0fcc24483891d020ca40fc81c7022100260018007011a017c03081df0049001e00180310036010400080071bca008c15b82cb017a07e47e28faf091207343408a2303fe33e2003c0030062006c030801500020124032800700d6342467c8d03007e10444ad8d0702ae00aa003c0030062006c1508002800b090c00a8061006239f4725854713223eac20e8255143203347428e8f14760b8460f802a800700b40608003000e004c62482630502002c0f6800523ed001e0018009000e15d400e8195005e0152004c009000e000c00e836106d2431418382d5032900260038003003a04f41b082091892003c0ca801f148209345a0826d0b52114c06a4007800615d42e6820d1892001c11c82130012024c12581f30696019a004c0292172273c8364007800608342ba808a800b0bb41cd4003828228fc00c8007000a007401d800300ae45346c089fd006e0032001c019000e008400e803b0006005c3e384890f2a1b041f984550326) (q (ReplayFast.packedGroup 2 0x6002800300c200c400d80010012009c022849907e6003400583d90b9212640018001001a288c2b1840708ae179c10d81fb12ce1a24231861b0082018401881df001e004c221801506be0bfc865823f006a088200ac2bd0ced004e031805301ee4322007c061000200c40ca8beb008e0fdc25682b702da) (ReplayFast.packedGroup 1 0x600c400d83dd000600c400d82a109ca001400080a519f1001617580050af2000a002c00309ca3922000c0030062006c0008011000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36499 : (runProg 6 (evenMask 217) (s36499,get4 s36499 0) p36499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u116 (R u113 (R u98 Z2551 98) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36499 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3771,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z995,Z5090,Z995,Z995⟩,⟨Z1959,Z6164,Z1959,Z1959⟩,⟨(R u55 Z2807 55),Z7079,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z294 u69 69),Z4055,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,Z5304,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6396,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3078 u52 52),(R Z7269 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z518,Z4455,Z518,Z518⟩,⟨(R u85 Z1507 85),Z5679,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),(R Z6755 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,Z7466,Z3325,Z3325⟩⟩,⟨⟨Z706,Z4897,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5870,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2410 48),(R Z6919 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5134,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2004,(R Z6226 u74 74),Z2004,Z2004⟩,⟨Z2946,Z7137,Z2946,Z2946⟩⟩,⟨⟨Z320,Z4143,Z320,Z320⟩,⟨(R Z1359 u74 74),Z5505,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2167 98),Z6570,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3141,(R Z7307 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z591,Z4615,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,Z6791,Z2326,Z2326⟩,⟨Z3378,Z7536,Z3378,Z3378⟩⟩,⟨⟨Z748,Z4931,Z748,Z748⟩,⟨(R (R Z1791 u3 3) u51 51),Z5979,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),Z6951,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3613⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z6268 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u114 114),(R (R Z7179 u74 74) u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z350 u69 69),Z4223,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5565,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2211,Z6622,Z2211,Z2211⟩,⟨(R Z3205 u118 118),(R Z7368 u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z638,Z4734,Z638,Z638⟩,⟨(R u96 Z1599 96),Z5752,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6849,Z2344,Z2344⟩,⟨Z3422,Z7603,Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4994,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6040 u75 75),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2487 112),Z7009,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3663⟩⟩,⟨⟨⟨Z249,Z3886,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5253,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z3032,(R Z7207 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z392,Z4343,Z392,Z392⟩,⟨(R u96 Z1450 96),Z5625,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2241 u75 75),Z6724,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7408,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z666 u69 69),Z4779,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1644 96),Z5827,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6893,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,Z7779,Z3455,Z3455⟩⟩,⟨⟨Z941,Z5056,Z941,Z941⟩,⟨(R Z1892 u53 53),(R Z6102 u74 74),(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u116 Z2674 116),(R Z7050 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5104,Z1017,Z1017⟩,⟨Z1977,(R (R Z6172 u74 74) u75 75),Z1977,Z1977⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7086,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u25 Z1315 25),Z5312,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,⟨(R u116 Z3087 116),(R Z7276 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4499,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1519,Z5684,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R Z6763 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7473,Z3331,Z3331⟩⟩,⟨⟨Z721,Z4906,Z721,Z721⟩,⟨(R u98 Z1753 98),Z5895,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2430 112),(R Z6929 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩⟩,⟨⟨⟨Z158,Z3853,Z158,Z158⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5142,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,(R Z6236 u75 75),Z2016,Z2016⟩,⟨Z2965,Z7144,Z2965,Z2965⟩⟩,⟨⟨Z331,Z4159,Z331,Z331⟩,⟨(R u25 Z1364 25),Z5519,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u98 Z2179 98),Z6574,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3153 u117 117),(R Z7317 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4635,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1558 96),Z5724,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,Z6798,Z2330,Z2330⟩,⟨Z3385,Z7543,Z3385,Z3385⟩⟩,⟨⟨(R Z771 u75 75),Z4940,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z6958,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3617⟩⟩,⟨⟨⟨Z189,Z3871,Z189,Z189⟩,⟨(R u85 Z1177 85),Z5203,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2048 48),(R Z6288 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),(R (R Z7186 u74 74) u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z356,Z4239,Z356,Z356⟩,⟨(R u32 Z1419 32),Z5583,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z6642,Z2217,Z2217⟩,⟨(R Z3210 u118 118),(R Z7375 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z4745,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1603 96),Z5806,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6860,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,Z7610,Z3430,Z3430⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5003,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 Z1848 98),Z6050,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7019,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3674⟩⟩,⟨⟨⟨Z261,Z3987,Z261,Z261⟩,⟨(R u96 Z1236 96),Z5265,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6350,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3042,(R Z7218 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z404,Z4367,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5638,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6732 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7415,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z4830,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5835,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R Z6901 u74 74) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,Z7796,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5061,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7054 u75 75),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3818,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1024 116),Z5120,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u55 Z1989 55),(R Z6182 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7093,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z303,Z4107,Z303,Z303⟩,⟨Z1333,Z5368,Z1333,Z1333⟩,⟨Z2146,Z6440,Z2146,Z2146⟩,⟨Z3108,(R Z7293 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z565,Z4527,Z565,Z565⟩,⟨(R u32 Z1523 32),Z5694,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R Z6771 u75 75),Z2304,Z2304⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩,⟨⟨Z736,Z4915,Z736,Z736⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5960,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),Z6937,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3857,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u54 Z1114 54),Z5146,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2025,(R Z6244 u75 75),Z2025,Z2025⟩,⟨Z2973,Z7155,Z2973,Z2973⟩⟩,⟨⟨Z336,Z4175,Z336,Z336⟩,⟨(R u25 Z1375 25),Z5529,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2198,Z6592,Z2198,Z2198⟩,⟨Z3158,(R Z7324 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z621,Z4671,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5731,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z6805,Z2335,Z2335⟩,⟨Z3395,Z7550,Z3395,Z3395⟩⟩,⟨⟨(R Z775 u75 75),Z4970,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1814 u97 97),Z6022,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2478 112),Z6968,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩⟩,⟨⟨⟨Z193,Z3875,Z193,Z193⟩,⟨Z1191,Z5229,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z6298,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R Z7193 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z374,Z4255,Z374,Z374⟩,⟨(R u32 Z1426 32),Z5589,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z6650,Z2227,Z2227⟩,⟨Z3234,(R Z7382 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z650,Z4755,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5815,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z6867,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7617,Z3437,Z3437⟩⟩,⟨⟨Z920,Z5027,Z920,Z920⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6071,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2616 113),Z7036,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4015,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1244 96),Z5280,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,Z6368,Z2113,Z2113⟩,⟨Z3048,(R Z7225 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z471,Z4415,Z471,Z471⟩,⟨(R u25 Z1473 25),Z5652,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2255 48),Z6739,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩,⟨⟨Z679,Z4843,Z679,Z679⟩,⟨(R u96 Z1652 96),Z5852,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R Z6908 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3493,Z7815,Z3493,Z3493⟩⟩,⟨⟨(R Z983 u81 81),Z5068,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6134,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2750 54),(R Z7065 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1031 116),Z5127,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u55 Z1994 55),(R Z6202 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2930 113),Z7100,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z310,Z4127,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5453,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2159,Z6446,Z2159,Z2159⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7300 u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z579,Z4571,Z579,Z579⟩,⟨(R u32 Z1534 32),Z5702,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,Z6780,Z2314,Z2314⟩,⟨Z3355,Z7499,Z3355,Z3355⟩⟩,⟨⟨Z740,Z4924,Z740,Z740⟩,⟨Z1770,Z5969,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z6944,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3572⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨(R u85 Z1126 85),Z5164,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2029 u119 119),(R Z6260 u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2984,Z7172,Z2984,Z2984⟩⟩,⟨⟨Z346,Z4199,Z346,Z346⟩,⟨Z1395,Z5558,Z1395,Z1395⟩,⟨Z2204,Z6600,Z2204,Z2204⟩,⟨(R u54 Z3176 54),(R Z7331 u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z628,Z4703,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5744,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z6815,Z2340,Z2340⟩,⟨Z3415,Z7566,Z3415,Z3415⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4983,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,Z6032,Z1825,Z1825⟩,⟨(R u112 Z2482 112),Z7002,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3880,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1212 32),Z5241,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6322,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7200 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4319,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5597,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2237 u75 75),Z6712,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3260,Z7398,Z3260,Z3260⟩⟩,⟨⟨Z657,Z4769,Z657,Z657⟩,⟨(R u32 Z1633 32),Z5823,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6886,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5042,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6092,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2664 116),(R Z7040 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3708⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5293,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2121,Z6372,Z2121,Z2121⟩,⟨Z3052,(R Z7262 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4435,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u85 Z1500 85),Z5661,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,Z7459,Z3321,Z3321⟩⟩,⟨⟨Z694,Z4875,Z694,Z694⟩,⟨(R u96 Z1656 96),Z5864,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6915 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3500⟩,⟨⟨(R Z988 u81 81),Z5072,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1951 98),Z6142,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7069,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3773,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1014 u52 52),Z5091,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1963 98),Z6166,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7080,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z295 u69 69),Z4067,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u25 Z1310 25),Z5305,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R Z2133 u97 97),Z6414,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u116 Z3080 116),(R Z7270 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z519,Z4463,Z519,Z519⟩,⟨Z1508,Z5681,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R Z6756 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7467,Z3326,Z3326⟩⟩,⟨⟨(R Z718 u74 74),Z4900,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5871,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2411 48),(R Z6923 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5137,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2007,(R Z6228 u74 74),Z2007,Z2007⟩,⟨Z2958,Z7138,Z2958,Z2958⟩⟩,⟨⟨(R Z322 u3 3),Z4147,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1360,Z5506,Z1360,Z1360⟩,⟨Z2168,Z6571,Z2168,Z2168⟩,⟨Z3147,(R Z7311 u75 75),Z3147,Z3147⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4619,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,Z6792,Z2327,Z2327⟩,⟨Z3380,Z7537,Z3380,Z3380⟩⟩,⟨⟨Z749,Z4932,Z749,Z749⟩,⟨Z1796,Z5980,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6952,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3614⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u55 Z1167 55),Z5186,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2041 48),(R Z6282 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),(R (R Z7180 u74 74) u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z352 u69 69),Z4227,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5574,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2212,Z6624,Z2212,Z2212⟩,⟨(R Z3206 u118 118),(R Z7369 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z639 u9 9),Z4737,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1600 96),Z5785,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6854,Z2345,Z2345⟩,⟨Z3424,Z7604,Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4996,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1845 98),Z6042,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7013,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3665⟩⟩,⟨⟨⟨Z250,Z3975,Z250,Z250⟩,⟨(R u96 Z1229 96),Z5257,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨Z3035,(R Z7208 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z400,Z4347,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5629,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z6729,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7409,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4785,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z5830,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6894,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,Z7780,Z3456,Z3456⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5058,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1894 u53 53),(R Z6104 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7051 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3813,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1018,Z5107,Z1018,Z1018⟩,⟨Z1978,(R Z6174 u74 74),Z1978,Z1978⟩,⟨Z2840,Z7087,Z2840,Z2840⟩⟩,⟨⟨Z299,Z4091,Z299,Z299⟩,⟨(R u25 Z1316 25),Z5330,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2140,Z6422,Z2140,Z2140⟩,⟨(R u116 Z3092 116),(R Z7277 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4503,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5685,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6764 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨(R Z723 u74 74),Z4909,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 Z1756 98),Z5942,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2431 112),(R Z6930 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3553⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z2018,(R Z6238 u75 75),Z2018,Z2018⟩,⟨(R (R Z2968 u50 50) u57 57),Z7145,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,⟨(R u25 Z1371 25),Z5520,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2185 u74 74),Z6575,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3155 u117 117),(R Z7318 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4643,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z5726,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6799,Z2332,Z2332⟩,⟨Z3392,Z7544,Z3392,Z3392⟩⟩,⟨⟨(R Z772 u75 75),Z4946,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1809,Z6002,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z6962,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3618⟩⟩,⟨⟨⟨Z190,Z3872,Z190,Z190⟩,⟨(R u85 Z1185 85),Z5211,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2050 48),(R Z6290 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R (R Z7187 u74 74) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4243,Z357,Z357⟩,⟨(R u32 Z1420 32),Z5584,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z6644,Z2218,Z2218⟩,⟨Z3211,(R Z7376 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z645,Z4746,Z645,Z645⟩,⟨(R u96 Z1604 96),Z5810,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6861,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7611,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5007,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1850 116),Z6066,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7020,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3684⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,⟨(R u96 Z1238 96),Z5266,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6365,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3043,(R Z7219 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z405,Z4375,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5641,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6733,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7416,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z676,Z4831,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5836,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R Z6902 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,Z7800,Z3488,Z3488⟩⟩,⟨⟨Z967,Z5062,Z967,Z967⟩,⟨(R (R Z1919 u69 69) u97 97),Z6114,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7055 u75 75),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5122,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1990,(R Z6184 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z7094,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z304,Z4115,Z304,Z304⟩,⟨Z1348,Z5389,Z1348,Z1348⟩,⟨Z2155,Z6442,Z2155,Z2155⟩,⟨Z3109,(R Z7294 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z567,Z4535,Z567,Z567⟩,⟨(R u32 Z1531 32),Z5696,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z6772 u75 75),Z2306,Z2306⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩,⟨⟨Z737,Z4916,Z737,Z737⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z5964 u74 74),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),Z6938,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3858,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1116 u21 21),Z5147,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2026 u119 119),(R Z6257 u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2975,Z7156,Z2975,Z2975⟩⟩,⟨⟨Z343,Z4179,Z343,Z343⟩,⟨(R u25 Z1376 25),Z5537,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2200,Z6594,Z2200,Z2200⟩,⟨(R u54 Z3163 54),(R Z7325 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z622,Z4679,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5733,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z6809,Z2336,Z2336⟩,⟨Z3397,Z7551,Z3397,Z3397⟩⟩,⟨⟨Z777,Z4973,Z777,Z777⟩,⟨(R Z1815 u97 97),Z6026,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2479 112),Z6969,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u119 119),Z5235,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2065 112),Z6300,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z7194 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z375,Z4279,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5592,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z6652,Z2229,Z2229⟩,⟨Z3256,(R Z7395 u75 75),Z3256,Z3256⟩⟩,⟨⟨Z651,Z4756,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5816,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z6881,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3441,Z7630,Z3441,Z3441⟩⟩,⟨⟨Z921,Z5028,Z921,Z921⟩,⟨(R u98 Z1857 98),Z6074,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2617 113),(R (R Z7037 u74 74) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4023,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z5286,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2115,Z6369,Z2115,Z2115⟩,⟨Z3049,(R Z7226 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z472,Z4423,Z472,Z472⟩,⟨(R u25 Z1479 25),Z5657,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2259 48),Z6740,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩,⟨⟨Z680,Z4844,Z680,Z680⟩,⟨(R u96 Z1653 96),Z5857,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6909 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩,⟨⟨(R Z984 u81 81),Z5069,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u54 Z2754 54),(R Z7066 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1034 116),Z5129,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1995,(R Z6204 u74 74),Z1995,Z1995⟩,⟨(R u113 Z2933 113),Z7104,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4131,Z314,Z314⟩,⟨(R (R Z1356 u74 74) u89 89),Z5459,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2162 u34 34),Z6447,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7304 u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z580,Z4583,Z580,Z580⟩,⟨(R u32 Z1535 32),Z5703,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,Z6784,Z2315,Z2315⟩,⟨Z3372,Z7500,Z3372,Z3372⟩⟩,⟨⟨Z742,Z4925,Z742,Z742⟩,⟨(R Z1787 u3 3),Z5970,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2458 48),Z6945,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3579⟩⟩,⟨⟨⟨Z177,Z3862,Z177,Z177⟩,⟨(R u85 Z1127 85),Z5178,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2030,(R Z6262 u75 75),Z2030,Z2030⟩,⟨Z2985,(R (R Z7173 u74 74) u75 75),Z2985,Z2985⟩⟩,⟨⟨(R Z347 u69 69),Z4203,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1404,Z5560,Z1404,Z1404⟩,⟨Z2205,Z6602,Z2205,Z2205⟩,⟨Z3181,(R Z7362 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z632,Z4715,Z632,Z632⟩,⟨(R u32 Z1579 32),Z5745,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6816,Z2341,Z2341⟩,⟨Z3417,Z7597,Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4985,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6034 u74 74),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2483 112),Z7006,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z5242,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z6324,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3026,(R Z7201 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z380,Z4327,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5601,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2238 u75 75),Z6717,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3261 u119 119),Z7402,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z660,Z4772,Z660,Z660⟩,⟨(R u32 Z1640 32),Z5824,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),Z6887,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,Z7773,Z3451,Z3451⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5046,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u116 Z2671 116),(R Z7044 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3710⟩⟩,⟨⟨⟨Z290,Z4043,Z290,Z290⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5298,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2122,Z6374,Z2122,Z2122⟩,⟨Z3055,(R Z7263 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4439,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u85 Z1501 85),Z5667,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),(R Z6749 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,Z7460,Z3322,Z3322⟩⟩,⟨⟨Z695,Z4880,Z695,Z695⟩,⟨(R u96 Z1657 96),Z5865,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6916 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3501⟩,⟨⟨Z989,Z5075,Z989,Z989⟩,⟨Z1954,Z6144,Z1954,Z1954⟩,⟨(R u55 Z2795 55),Z7073,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1015 u52 52),Z5096,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u98 Z1968 98),Z6168,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7081,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 Z1312 25),Z5306,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R Z2134 u97 97),Z6416,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3081,(R Z7271 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z522,Z4467,Z522,Z522⟩,⟨(R u85 Z1512 85),Z5682,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),(R Z6757 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,Z7471,Z3327,Z3327⟩⟩,⟨⟨(R Z719 u74 74),Z4903,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1749 98),Z5872,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2428 112),(R Z6924 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3849,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5138,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2010,(R Z6230 u74 74),Z2010,Z2010⟩,⟨Z2959,Z7142,Z2959,Z2959⟩⟩,⟨⟨(R Z323 u3 3),Z4151,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1362 25),Z5508,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u98 Z2170 98),Z6572,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3150,(R Z7312 u75 75),Z3150,Z3150⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4623,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,Z6793,Z2328,Z2328⟩,⟨Z3382,Z7538,Z3382,Z3382⟩⟩,⟨⟨Z765,Z4938,Z765,Z765⟩,⟨Z1798,Z5994,Z1798,Z1798⟩,⟨(R u112 Z2472 112),Z6956,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3615⟩⟩,⟨⟨⟨Z187,Z3869,Z187,Z187⟩,⟨(R u55 Z1168 55),Z5189,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u48 Z2045 48),(R Z6284 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u114 114),(R (R Z7181 u74 74) u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z353,Z4231,Z353,Z353⟩,⟨(R Z1411 u75 75),Z5576,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2214,Z6626,Z2214,Z2214⟩,⟨Z3207,(R Z7370 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R Z640 u9 9),Z4738,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1601 96),Z5788,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6855,Z2346,Z2346⟩,⟨Z3427,Z7605,Z3427,Z3427⟩⟩,⟨⟨Z883,Z4997,Z883,Z883⟩,⟨(R u98 Z1846 98),Z6046,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2512 113),Z7014,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3668⟩⟩,⟨⟨⟨Z255,Z3979,Z255,Z255⟩,⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2105 u9 9),Z6346,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3037,(R Z7213 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z401,Z4355,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5630,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6730,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7410,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z4814,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1646 96),Z5831,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6898,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,Z7781,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5059,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1896 u53 53),(R Z6106 u75 75),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7052 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1019 116),Z5116,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u55 Z1980 55),(R Z6176 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7088,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,⟨(R u25 Z1317 25),Z5345,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2142,Z6424,Z2142,Z2142⟩,⟨Z3101,(R Z7290 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4507,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R Z6765 u75 75),Z2295,Z2295⟩,⟨Z3335,Z7487,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5956,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2432 112),Z6932,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3555⟩⟩,⟨⟨⟨Z160,Z3855,Z160,Z160⟩,⟨(R u54 Z1111 54),Z5144,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z2021,(R Z6240 u75 75),Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),Z7149,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,⟨(R u25 Z1373 25),Z5524,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2189,Z6576,Z2189,Z2189⟩,⟨(R Z3156 u117 117),(R Z7319 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z6803,Z2333,Z2333⟩,⟨Z3393,Z7545,Z3393,Z3393⟩⟩,⟨⟨(R Z773 u75 75),Z4961,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1812 u97 97),Z6004,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2476 112),Z6963,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3619⟩⟩,⟨⟨⟨Z191,Z3873,Z191,Z191⟩,⟨(R u85 Z1186 85),Z5217,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2058 112),(R Z6292 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R Z7188 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z365,Z4247,Z365,Z365⟩,⟨(R u32 Z1424 32),Z5585,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,Z6646,Z2223,Z2223⟩,⟨(R u55 Z3222 55),(R Z7380 u75 75),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z647,Z4751,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5813,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6862,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,Z7615,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5016,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1852 116),Z6069,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7021,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z263,Z3995,Z263,Z263⟩,⟨(R u96 Z1241 96),Z5267,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6366,Z2110,Z2110⟩,⟨Z3046,(R Z7220 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R u65 Z450 65),Z4387,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,Z5648,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6734,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7420,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z677,Z4832,Z677,Z677⟩,⟨(R u96 Z1650 96),Z5837,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R Z6903 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,Z7801,Z3489,Z3489⟩⟩,⟨⟨Z968,Z5066,Z968,Z968⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6118,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2748 54),(R Z7060 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3821,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1028 116),Z5125,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u55 Z1991 55),(R Z6198 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u113 Z2924 113),Z7098,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z308,Z4119,Z308,Z308⟩,⟨Z1351,Z5414,Z1351,Z1351⟩,⟨(R Z2157 u34 34),Z6444,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3115,(R Z7298 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z569,Z4543,Z569,Z569⟩,⟨(R u32 Z1532 32),Z5697,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z6777 u75 75),Z2312,Z2312⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨Z738,Z4921,Z738,Z738⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R Z5966 u75 75),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z6939,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3859,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5152,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2027 u119 119),(R Z6258 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2978,Z7157,Z2978,Z2978⟩⟩,⟨⟨Z344,Z4183,Z344,Z344⟩,⟨Z1380,Z5540,Z1380,Z1380⟩,⟨Z2202,Z6596,Z2202,Z2202⟩,⟨(R u54 Z3166 54),(R Z7329 u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z626,Z4687,Z626,Z626⟩,⟨(R u32 Z1576 32),Z5738,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z6810,Z2338,Z2338⟩,⟨Z3399,Z7564,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4979,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1817 u97 97),Z6028,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2480 112),Z6970,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3878,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5239,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z6314,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7195 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4307,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5594,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z6704,Z2232,Z2232⟩,⟨(R Z3258 u119 119),(R Z7396 u75 75),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z654,Z4757,Z654,Z654⟩,⟨(R u32 Z1628 32),Z5820,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6883,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,Z7631,Z3445,Z3445⟩⟩,⟨⟨(R Z930 u81 81),Z5030,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6076,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 Z2660 116),(R Z7038 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3704⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4031,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1247 96),Z5289,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,Z6370,Z2116,Z2116⟩,⟨Z3050,(R Z7257 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z475,Z4427,Z475,Z475⟩,⟨(R u25 Z1485 25),Z5658,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2260 48),Z6745,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩,⟨⟨Z688,Z4848,Z688,Z688⟩,⟨(R u96 Z1654 96),Z5859,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6910 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3496,Z7830,Z3496,Z3496⟩⟩,⟨⟨(R Z985 u81 81),Z5070,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u54 Z1934 54),Z6138,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7067 u75 75),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5132,Z1036,Z1036⟩,⟨(R u55 Z1996 55),(R Z6206 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2936 113),Z7105,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z315,Z4135,Z315,Z315⟩,⟨(R (R Z1357 u74 74) u89 89),Z5480,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u98 Z2164 98),Z6448,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7305 u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z588,Z4587,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2316,Z6785,Z2316,Z2316⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨Z743,Z4926,Z743,Z743⟩,⟨(R (R Z1788 u3 3) u51 51),Z5971,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z6946,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R u85 Z1129 85),Z5183,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2035 48),(R Z6264 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,(R (R Z7174 u74 74) u75 75),Z2988,Z2988⟩⟩,⟨⟨(R Z348 u69 69),Z4207,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5563,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2209,Z6618,Z2209,Z2209⟩,⟨Z3190,(R Z7363 u75 75),Z3190,Z3190⟩⟩,⟨⟨Z633,Z4719,Z633,Z633⟩,⟨(R u32 Z1580 32),Z5746,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z6817,Z2342,Z2342⟩,⟨Z3418,Z7598,Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4986,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1840 u34 34),(R Z6036 u74 74),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2484 112),Z7007,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3883,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1218 32),Z5250,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6338,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,(R Z7202 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z383,Z4335,Z383,Z383⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2239 u75 75),Z6718,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3262 u119 119),Z7403,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z663,Z4776,Z663,Z663⟩,⟨(R u32 Z1642 32),Z5825,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6888,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3452,Z7774,Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5050,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1875,Z6098,Z1875,Z1875⟩,⟨(R u116 Z2672 116),(R Z7045 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3715⟩⟩,⟨⟨⟨Z291,Z4047,Z291,Z291⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5302,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2128,Z6375,Z2128,Z2128⟩,⟨Z3075,(R Z7264 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4443,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1502,Z5671,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6750 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,Z7461,Z3323,Z3323⟩⟩,⟨⟨Z697,Z4882,Z697,Z697⟩,⟨(R u96 Z1658 96),Z5868,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6917 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3503⟩,⟨⟨Z990,Z5077,Z990,Z990⟩,⟨(R u98 Z1955 98),Z6158,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u55 Z2796 55),Z7074,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5097,Z1016,Z1016⟩,⟨(R Z1974 u118 118),(R (R Z6170 u74 74) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7082,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z297 u69 69),Z4075,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u25 Z1313 25),Z5309,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R Z2135 u97 97),Z6418,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u116 Z3086 116),(R Z7275 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z531,Z4491,Z531,Z531⟩,⟨(R Z1515 u89 89),Z5683,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6762 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,Z7472,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u74 74),Z4904,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 Z1751 98),(R Z5891 u75 75),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2429 112),(R Z6925 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3852,Z141,Z141⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5141,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2014,(R Z6234 u75 75),Z2014,Z2014⟩,⟨Z2962,Z7143,Z2962,Z2962⟩⟩,⟨⟨(R Z326 u3 3),Z4155,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1363 25),Z5516,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u98 Z2176 98),Z6573,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3152 u117 117),(R Z7313 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4627,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z6797,Z2329,Z2329⟩,⟨Z3384,Z7539,Z3384,Z3384⟩⟩,⟨⟨Z766,Z4939,Z766,Z766⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨(R u112 Z2473 112),Z6957,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3616⟩⟩,⟨⟨⟨Z188,Z3870,Z188,Z188⟩,⟨(R u85 Z1175 85),Z5192,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2047 48),(R Z6286 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),(R (R Z7185 u74 74) u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z354,Z4235,Z354,Z354⟩,⟨(R (R Z1412 u75 75) u89 89),Z5580,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2215,Z6628,Z2215,Z2215⟩,⟨(R Z3208 u118 118),(R Z7374 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z643 u9 9),Z4739,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1602 96),Z5801,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6856,Z2347,Z2347⟩,⟨Z3428,Z7609,Z3428,Z3428⟩⟩,⟨⟨Z894,Z5001,Z894,Z894⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6048,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7015,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3670⟩⟩,⟨⟨⟨Z256,Z3983,Z256,Z256⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6348,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3041,(R Z7214 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z403,Z4363,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5636,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6731 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7414,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z670 u69 69),Z4816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1647 96),Z5834,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6899,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3463,Z7795,Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5060,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1897 u53 53),(R Z6108 u75 75),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7053 u75 75),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z5119,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u55 Z1983 55),(R Z6180 u74 74),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u116 Z2885 116),Z7092,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z302,Z4103,Z302,Z302⟩,⟨Z1327,Z5362,Z1327,Z1327⟩,⟨Z2143,Z6438,Z2143,Z2143⟩,⟨Z3105,(R Z7292 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4511,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5693,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R Z6766 u75 75),Z2300,Z2300⟩,⟨Z3337,Z7488,Z3337,Z3337⟩⟩,⟨⟨Z735,Z4912,Z735,Z735⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5958,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2433 112),Z6933,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3557⟩⟩,⟨⟨⟨Z161,Z3856,Z161,Z161⟩,⟨(R u54 Z1113 54),Z5145,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z2024 u119 119),(R Z6242 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7150,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z335,Z4171,Z335,Z335⟩,⟨(R u25 Z1374 25),Z5526,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,⟨(R Z3157 u117 117),(R Z7323 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨(R u96 Z1561 96),Z5730,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z6804,Z2334,Z2334⟩,⟨Z3394,Z7549,Z3394,Z3394⟩⟩,⟨⟨Z774,Z4969,Z774,Z774⟩,⟨(R Z1813 u97 97),Z6020,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2477 112),Z6964,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3620⟩⟩,⟨⟨⟨Z192,Z3874,Z192,Z192⟩,⟨(R u85 Z1188 85),Z5223,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z6294,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R Z7189 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z366,Z4251,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,Z6648,Z2226,Z2226⟩,⟨(R u55 Z3228 55),(R Z7381 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z648,Z4754,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5814,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6866,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7616,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5024,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1854 116),Z6070,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2615 113),Z7034,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3699⟩⟩,⟨⟨⟨Z267,Z3999,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5272,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,Z6367,Z2112,Z2112⟩,⟨Z3047,(R Z7224 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4407,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u25 Z1472 25),Z5649,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2254 48),Z6735,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7421,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z678,Z4840,Z678,Z678⟩,⟨(R u96 Z1651 96),Z5849,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R Z6904 u74 74),Z2401,Z2401⟩,⟨Z3491,Z7802,Z3491,Z3491⟩⟩,⟨⟨Z979,Z5067,Z979,Z979⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6120,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2749 54),(R Z7061 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3822,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u116 Z1030 116),Z5126,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u55 Z1993 55),(R Z6200 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2927 113),Z7099,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z309,Z4123,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z5417,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2158 u34 34),Z6445,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3121,(R Z7299 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z573,Z4547,Z573,Z573⟩,⟨(R u32 Z1533 32),Z5700,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,Z6779,Z2313,Z2313⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩,⟨⟨Z739,Z4923,Z739,Z739⟩,⟨Z1765,(R Z5968 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6943,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3564⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,⟨(R u85 Z1124 85),Z5160,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2028 u119 119),(R Z6259 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2982,Z7170,Z2982,Z2982⟩⟩,⟨⟨Z345,Z4187,Z345,Z345⟩,⟨Z1385,Z5541,Z1385,Z1385⟩,⟨Z2203,Z6598,Z2203,Z2203⟩,⟨(R u54 Z3175 54),(R Z7330 u75 75),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z627,Z4691,Z627,Z627⟩,⟨(R u32 Z1577 32),Z5743,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,⟨Z3412,Z7565,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4980,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z7001,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),Z5240,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6318,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7199 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4315,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5596,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6710,Z2236,Z2236⟩,⟨(R Z3259 u119 119),(R Z7397 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z656,Z4763,Z656,Z656⟩,⟨(R u32 Z1629 32),Z5821,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R Z6884 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,Z7632,Z3446,Z3446⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5031,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1859 98),Z6090,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 Z2662 116),(R Z7039 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3706⟩⟩,⟨⟨⟨Z288,Z4035,Z288,Z288⟩,⟨(R u25 Z1255 25),Z5291,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2119,Z6371,Z2119,Z2119⟩,⟨Z3051,(R Z7258 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z478,Z4431,Z478,Z478⟩,⟨(R Z1490 u21 21),Z5660,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z6746,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,Z7458,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4854,Z689,Z689⟩,⟨(R u96 Z1655 96),Z5862,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z6914 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3498,Z7831,Z3498,Z3498⟩⟩,⟨⟨(R Z986 u81 81),Z5071,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1946 u34 34),Z6140,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7068,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1070 85),Z5133,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1999,(R Z6224 u74 74),Z1999,Z1999⟩,⟨(R Z2942 u89 89),Z7106,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z316,Z4139,Z316,Z316⟩,⟨(R (R Z1358 u74 74) u89 89),Z5498,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2165,Z6569,Z2165,Z2165⟩,⟨Z3138,(R Z7306 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z590,Z4607,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5705,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,Z6790,Z2319,Z2319⟩,⟨Z3376,Z7532,Z3376,Z3376⟩⟩,⟨⟨Z747,Z4929,Z747,Z747⟩,⟨(R (R Z1789 u3 3) u51 51),Z5978,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z6950,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3595⟩⟩,⟨⟨⟨Z180,Z3864,Z180,Z180⟩,⟨(R Z1147 u118 118),Z5184,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2038 48),(R Z6266 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,(R (R Z7175 u74 74) u75 75),Z2991,Z2991⟩⟩,⟨⟨(R Z349 u69 69),Z4211,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1408 u89 89),Z5564,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2210,Z6620,Z2210,Z2210⟩,⟨Z3191,(R Z7367 u75 75),Z3191,Z3191⟩⟩,⟨⟨Z634,Z4731,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5749,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6848,Z2343,Z2343⟩,⟨Z3420,Z7602,Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4989,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z6038 u75 75),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u112 Z2485 112),Z7008,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5252,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z6340,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R Z7206 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z386,Z4339,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2240 u75 75),Z6723,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3264,Z7404,Z3264,Z3264⟩⟩,⟨⟨(R Z665 u69 69),Z4778,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1643 96),Z5826,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6892,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩,⟨⟨Z936,Z5053,Z936,Z936⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨(R u116 Z2673 116),(R Z7046 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3716⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5303,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2130 u97 97),Z6392,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3077 u52 52),(R Z7265 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4447,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u85 Z1506 85),Z5674,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),(R Z6751 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,Z7465,Z3324,Z3324⟩⟩,⟨⟨Z705,Z4893,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5869,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2409 48),(R Z6918 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3505⟩,⟨⟨Z992,Z5083,Z992,Z992⟩,⟨(R u98 Z1957 98),Z6162,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u55 Z2797 55),Z7075,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36499 ok36499)
