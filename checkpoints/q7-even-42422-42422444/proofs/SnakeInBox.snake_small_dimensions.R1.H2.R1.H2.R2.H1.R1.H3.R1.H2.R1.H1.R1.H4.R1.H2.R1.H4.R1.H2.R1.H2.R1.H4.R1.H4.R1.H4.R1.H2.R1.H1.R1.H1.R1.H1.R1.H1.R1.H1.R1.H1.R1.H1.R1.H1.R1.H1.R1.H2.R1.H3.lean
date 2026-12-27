import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40247 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3277175) (lf 8560181047596826542106) (lf 141841429446666)) (node (lf 11879686289) (lf 1144050655733727352) (lf 11879686289) (lf 11879686289)) (node (lf 6241804357) (lf 9371909858729212428340) (lf 6241804357) (lf 6241804357)) (node (lf 136905641238713) (lf 1062926485121548300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 878301993096364056) (lf 15838576678) (lf 1187857)) (node (lf 12416622761) (lf 7896017195049270280216) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356763) (lf 137449758998548) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578889951) (lf 1044913185855520782) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 50031738724379) (lf 878301994170105896) (lf 134153975529546) (lf 50031738724379)) (node (lf 499769) (lf 9371846795140289593372) (lf 499769) (lf 499769)) (node (lf 1621361844068098088) (lf 630578717038575624) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391773) (lf 129749620244500) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 1116999922052169780) (lf 1099005860212703300) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 9371846801737359360040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107185) (lf 9127362568) (lf 132507192107185) (lf 132507192107185)) (node (lf 3293511) (lf 891795194289471510) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989886728962057) (lf 3416479) (lf 13288128548) (lf 1188989886728962057)) (node (lf 64324987412501) (lf 7379454313390888255504) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 9371846811632964010042) (lf 65426780905495) (lf 65426780905495)) (node (lf 67627146502203) (lf 7305586271203111387150) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 7674566190327676371080) (lf 107212852936732) (lf 135247849619494) (lf 7674566190327676371080)) (node (lf 138001528610971) (lf 9371864807339775852568) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369885) (lf 134151224066084) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 1044917583901540372) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 783720904101576748) (lf 135255768875116) (lf 15944730714125)) (node (lf 2105529) (lf 981879282806915102) (lf 2105529) (lf 2105529)) (node (lf 8255283307) (lf 74770146295816) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 1071967769371164692) (lf 3326245) (lf 3326245))) (node (node (lf 127555698237576) (lf 1144014371850010678) (lf 9224471024023693590598) (lf 127555698237576)) (node (lf 114912724082829) (lf 8043591158634331406380) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131061) (lf 1044909887320522760) (lf 8121131061) (lf 8121131061)) (node (lf 3277139) (lf 8560181045397803286550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033287691) (lf 878285499884830736) (lf 135247849472036) (lf 5033287691)) (node (lf 65424767508519) (lf 8043681215233716191248) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 137449759055994) (lf 729175) (lf 729175)) (node (lf 68727732084845) (lf 1107963581577871374) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252030385236410391) (lf 1080953531236483100) (lf 1108019656671526950) (lf 1252030385236410391)) (node (lf 12685107381) (lf 8043537106642709839900) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 671777) (lf 761945) (lf 761945)) (node (lf 3482023) (lf 5503221780) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 1116987276527599660) (lf 108857154650162) (lf 52228882915351)) (node (lf 14430052551) (lf 1116994970222805022) (lf 14430052551) (lf 14430052551)) (node (lf 132507057823917) (lf 8559964864919107715080) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408175) (lf 84672461881366) (lf 3408175) (lf 3408175))) (node (node (lf 1433647) (lf 981894680869027912) (lf 1433647) (lf 1433647)) (node (lf 16040845515) (lf 8043681230626878980140) (lf 16040845515) (lf 16040845515)) (node (lf 69827109511223) (lf 78074720927756) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408225) (lf 10335076378) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552835717) (lf 963877532305375248) (lf 129749620506660) (lf 112711552835717)) (node (lf 135252682399894) (lf 7379454317788934766616) (lf 135252682399894) (lf 135252682399894)) (node (lf 1117012018962432152) (lf 1107963582316724238) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606975676) (lf 1071934784022134798) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107194376) (lf 112161125400606) (lf 15972810820) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 8043591149838238384156) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 135247849619489) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 409620) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 1116988376039227438) (lf 1108019656671526962) (lf 1319057)) (node (lf 119310502125705) (lf 7527055300772736909352) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 1062924286098178056) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522875) (lf 1071939182068547606) (lf 3522875) (lf 3522875))) (node (node (lf 1450033) (lf 1080981569252753494) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 9371846805035894243374) (lf 5436448785) (lf 5436448785)) (node (lf 1117028513516011702) (lf 9395535884) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3457387) (lf 137449289236506) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1098962979259039770) (lf 1335443)) (node (lf 16174686353) (lf 6420151563962208682000) (lf 16174686353) (lf 16174686353)) (node (lf 7852302357) (lf 7896044233139708969014) (lf 7852302357) (lf 7852302357)) (node (lf 9445854497302812360888) (lf 1125976880844406796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 900827138058944536) (lf 16778215462) (lf 44531361882121)) (node (lf 16711622825) (lf 7527091320773662916632) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434010) (lf 1062938032812687382) (lf 137453853434010) (lf 137453853434010)) (node (lf 140204310388959) (lf 9003056021156922195982) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738707979) (lf 900827139132686376) (lf 15838576722) (lf 50031738707979)) (node (lf 1056825) (lf 8043744272225569259548) (lf 1056825) (lf 1056825)) (node (lf 136904835899593) (lf 8707493781512778776584) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 5503483924) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999399) (lf 1144021519816441908) (lf 1099009158747635780) (lf 57728185999399)) (node (lf 44535388921925) (lf 8043744278822639026216) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856689) (lf 127552476479496) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490121) (lf 1098960780235522070) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 15838576676) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 6641602564839673528336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 8043744288718243676218) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140443) (lf 693632410490978318) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10403111059) (lf 783715955829489692) (lf 1098987168514752550) (lf 10403111059)) (node (lf 137451705688218) (lf 810733698323562524) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087583) (lf 1056806) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 1107967979624251412) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 819749701120606252) (lf 137454926381166) (lf 51129237069837)) (node (lf 581699) (lf 837768490630152222) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 1044909887320129544) (lf 8255266891) (lf 8255266891)) (node (lf 3260711) (lf 130849266352148) (lf 3260711) (lf 3260711))) (node (node (lf 26941055082509) (lf 963872585778118714) (lf 1107996566927065162) (lf 26941055082509)) (node (lf 114362968260748) (lf 7379517379178834346028) (lf 114362968260748) (lf 114362968260748)) (node (lf 139104664576181) (lf 8781541966586139164680) (lf 139104664576181) (lf 139104664576181)) (node (lf 3424597) (lf 9076707893861119770646) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42332338626571) (lf 756694357259911184) (lf 5503483940) (lf 42332338626571)) (node (lf 65424633258023) (lf 7379400274593406222360) (lf 65424633258023) (lf 65424633258023)) (node (lf 729161) (lf 1044909887320236040) (lf 729161) (lf 729161)) (node (lf 68727329366077) (lf 111060204470286) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118207768879251) (lf 92369915805726) (lf 671794) (lf 118207768879251)) (node (lf 12685058221) (lf 7379472334386467536924) (lf 12685058221) (lf 12685058221)) (node (lf 1056849) (lf 15570575464) (lf 1056849) (lf 1056849)) (node (lf 3211529) (lf 134148203511828) (lf 3211529) (lf 3211529))) (node (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 1107994367903711282) (lf 86440483642843358226989070)) (node (lf 48933166964805) (lf 981894675969933342) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590605) (lf 84671522357256) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195187) (lf 10066624534) (lf 3195187) (lf 3195187))) (node (node (lf 61026049777679) (lf 1135017068199903304) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 9371864818334892130348) (lf 14966907023) (lf 14966907023)) (node (lf 1684412239320891446) (lf 675616911396077580) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3514795) (lf 1107970178647638042) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828891648401540) (lf 1134996725959720976) (lf 137447141425188) (lf 918828891648401540)) (node (lf 3825655833) (lf 6641602569237720039448) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 1056788) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243729007) (lf 78070829056014) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 119309428007049) (lf 119852807774238) (lf 111063962566726) (lf 119309428007049)) (node (lf 8523341855) (lf 7527091322972686172188) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 111061479604298) (lf 1597603) (lf 1597603)) (node (lf 3277079) (lf 671764) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 878301994975412276) (lf 1062958370958917700) (lf 29140078370853)) (node (lf 1044953874766045382) (lf 7896017203845363302440) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140203907735727) (lf 9127116808) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440961) (lf 10066739222) (lf 3440961) (lf 3440961))) (node (node (lf 7583703087) (lf 1144031964036055126) (lf 7583703087) (lf 7583703087)) (node (lf 1712333) (lf 7527091336166825705524) (lf 1712333) (lf 1712333)) (node (lf 66528306077753) (lf 1044912086343532556) (lf 66528306077753) (lf 66528306077753)) (node (lf 3285391) (lf 1107970178647736346) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 9396355205) (lf 3506553) (lf 3355754532) (lf 9396355205)) (node (lf 1378133375302656034) (lf 7526956208386795044880) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9529622542) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072140) (lf 981874339165716504) (lf 127550328553510) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 7527109335172172431384) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869901) (lf 10805788698) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 9003083042754686468110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120407060603027) (lf 963877533915988008) (lf 16778215506) (lf 120407060603027)) (node (lf 1564849) (lf 9371927859933582409756) (lf 1564849) (lf 1564849)) (node (lf 132506789159081) (lf 78074452492296) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473695) (lf 134148203773972) (lf 3473695) (lf 3473695))) (node (node (lf 89462576903014139050622984) (lf 918834390481076278) (lf 9076707920249398837318) (lf 89462576903014139050622984)) (node (lf 59928551710733) (lf 6641611587432091074604) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818464106941382832) (lf 135249057988616) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3244363) (lf 909809593067536406) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900803498022609028) (lf 3441023) (lf 16778215460) (lf 900803498022609028)) (node (lf 134153036562613) (lf 8043555114444149587984) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804116066455) (lf 9298140900131284402234) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067032763) (lf 9529753614) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3556974613) (lf 837755297094647836) (lf 1126010965704917030) (lf 3556974613)) (node (lf 4094124061) (lf 918820090991067164) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 1318962) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 84666958954516) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736230924) (lf 900827139401121836) (lf 108856349327410) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 900819985864507422) (lf 1663171) (lf 1663171)) (node (lf 59930564993069) (lf 1107960283042840584) (lf 59930564993069) (lf 59930564993069)) (node (lf 3457321) (lf 1099005860212703252) (lf 3457321) (lf 3457321))) (node (node (lf 11068532865974057410572) (lf 1080966176089964602) (lf 1099005860212703314) (lf 11068532865974057410572)) (node (lf 16040730827) (lf 7379535393577343860780) (lf 16040730827) (lf 16040730827)) (node (lf 1135043461982863588) (lf 1062924286098554888) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3490135) (lf 1107967979624742934) (lf 3490135) (lf 3490135)))) (node (node (node (lf 42334217707533) (lf 810737552788455440) (lf 134148203773988) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 9371648634557661675544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1125988426656464904) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 130851414065166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870386017198226) (lf 98966985670686) (lf 16375513138) (lf 963870386017198226)) (node (lf 16980091053) (lf 9297933718055750565916) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 16778535034) (lf 1827025) (lf 1827025)) (node (lf 3457291) (lf 111055640772628) (lf 3457291) (lf 3457291))) (node (node (lf 86441664369572614550765582) (lf 900815593925050414) (lf 129749620506674) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 1117012562409111582) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366828) (lf 74769341120520) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3391797) (lf 1044917583901655062) (lf 3391797) (lf 3391797))) (node (node (lf 131403519221903) (lf 981896879892283468) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 9298140892434703007788) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 136905775538359) (lf 76969169551372) (lf 136905775538359) (lf 136905775538359)) (node (lf 3228003) (lf 108861986488346) (lf 3228003) (lf 3228003)))) (node (node (node (lf 17043571204107) (lf 756694357796782104) (lf 1108013059601661988) (lf 17043571204107)) (node (lf 8120639541) (lf 7895981166252251250712) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 5503197204) (lf 67626072694859) (lf 67626072694859)) (node (lf 69826975227999) (lf 1098956382189158414) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7969822190145161576584) (lf 138549404860446) (lf 130855172161606) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 7527109337371195686940) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1126027460996972648) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 16375513108) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681447600162) (lf 918833290969448500) (lf 1126010965704917060) (lf 1315079681447600162)) (node (lf 8560262142083443769480) (lf 7379517376979811090472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1974385) (lf 909801896485896200) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 10067001366) (lf 3547567) (lf 3547567))) (node (node (lf 3288670225) (lf 1117012567442522202) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 7896044232040197341236) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 108861046964236) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3441009) (lf 84667898822682) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 40134926016521) (lf 3277179) (lf 134148203528228) (lf 40134926016521)) (node (lf 33538661834789) (lf 756683904920043536) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 9371909859828724056118) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 1044913185855012878) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059465) (lf 1134996726496591896) (lf 127550328700966) (lf 114908697059465)) (node (lf 67623924949019) (lf 7527172385566955733016) (lf 67623924949019) (lf 67623924949019)) (node (lf 1024093) (lf 1056804) (lf 1024093) (lf 1024093)) (node (lf 1056893) (lf 82466727706644) (lf 1056893) (lf 1056893))) (node (node (lf 119859250954395) (lf 1116985077504344104) (lf 135255500439656) (lf 119859250954395)) (node (lf 1548449) (lf 981877083783626782) (lf 1548449) (lf 1548449)) (node (lf 1080992018976014504) (lf 675614712372822024) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3195173) (lf 1044943972181000212) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160329) (lf 981891933365026870) (lf 1098987168514850886) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 6862999537914772619308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846348531) (lf 1044909887320375304) (lf 16846348531) (lf 16846348531)) (node (lf 3490125) (lf 1098960780235669526) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006739467) (lf 95668450910254) (lf 5503336484) (lf 1006739467)) (node (lf 134153036562613) (lf 7379508356586416799760) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108004270018969750) (lf 88519813898248) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144052860663316666) (lf 78069889286158) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 30238650343447) (lf 963859940924637212) (lf 1071984262045827110) (lf 30238650343447)) (node (lf 8389107765) (lf 1116978477548159004) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 2105412) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 294932) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 963877534184423468) (lf 129749620391986) (lf 846764701413228684)) (node (lf 1468220762355195970) (lf 918836583665713182) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 68726792233005) (lf 675614714251886600) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457325) (lf 1099008059235991572) (lf 3457325) (lf 3457325))) (node (node (lf 129754989985965) (lf 918844286085726280) (lf 8781713156148537688168) (lf 129754989985965)) (node (lf 16040730767) (lf 8855274919476792344620) (lf 16040730767) (lf 16040730767)) (node (lf 1135041812513980596) (lf 8781695088973470040072) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3490139) (lf 10335059994) (lf 3490139) (lf 3490139)))) (node (node (node (lf 95118293082253) (lf 900827137522073616) (lf 1107994367903711268) (lf 95118293082253)) (node (lf 104465954168982) (lf 981868287690522648) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384921) (lf 9396297740) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 78069889384462) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13745439023113) (lf 102259078152222) (lf 13556596804) (lf 13745439023113)) (node (lf 4228341807) (lf 6862999529118679597084) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 5503483937) (lf 1712289) (lf 1712289)) (node (lf 3375377) (lf 130849265991700) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 963877534318641198) (lf 1099005860212703282) (lf 270361)) (node (lf 99135754527523827993837576) (lf 6715389554328785485864) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 82466727837718) (lf 3359035) (lf 3359035))) (node (node (lf 130853696299150) (lf 1135019267223158860) (lf 130853696299150) (lf 130853696299150)) (node (lf 1071978770662473870) (lf 7379517380278345973806) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310421719) (lf 82472767504396) (lf 140204310421719) (lf 140204310421719)) (node (lf 3178857) (lf 129752707727386) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1215988393138315274) (lf 783715955561054232) (lf 13288128550) (lf 1215988393138315274)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 134148203487252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 909805195557945358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 783718705078321192) (lf 13556662346) (lf 32437673631771)) (node (lf 516157) (lf 9150422815860589019164) (lf 516157) (lf 516157)) (node (lf 66528037642281) (lf 1126030759531855982) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 108856349179924) (lf 3522841) (lf 3522841))) (node (node (lf 1324087979945549858) (lf 981883685752750132) (lf 135247849734212) (lf 1324087979945549858)) (node (lf 58829979607051) (lf 8043618178033072422952) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991730552880) (lf 1071931485487153160) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342661) (lf 134150485868566) (lf 3342661) (lf 3342661))) (node (node (lf 11879702697) (lf 1117024659922944112) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9371846808334429126708) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456473) (lf 129751768203276) (lf 136905775456473) (lf 136905775456473)) (node (lf 3539313) (lf 1107970178647883802) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 1204357) (lf 3309943) (lf 9076689881661633511450) (lf 1204357)) (node (lf 16174686381) (lf 1144052854756982908) (lf 16174686381) (lf 16174686381)) (node (lf 7852417093) (lf 9371927873127721943092) (lf 7852417093) (lf 7852417093)) (node (lf 136905641107641) (lf 1107962482066341900) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9346855575561) (lf 837759151089598488) (lf 15972810790) (lf 9346855575561)) (node (lf 12416622745) (lf 9371756720948718764056) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 10805755926) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889919) (lf 1107963581578231822) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 32437673615371) (lf 837761900606865448) (lf 135253487173706) (lf 32437673615371)) (node (lf 499761) (lf 8043699236229295472668) (lf 499761) (lf 499761)) (node (lf 1621357445551554600) (lf 630578717172793352) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440925) (lf 134148203626516) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 1135006073083625524) (lf 1071986461069115460) (lf 22542605918217)) (node (lf 14698520779) (lf 7896125290236420390952) (lf 14698520779) (lf 14698520779)) (node (lf 132507192074449) (lf 108860778528776) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342663) (lf 909809593067388950) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 13556596772) (lf 92918464454789)) (node (lf 33538661720085) (lf 7527028265980833103888) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 7896125300132025040954) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946297033705294348346) (lf 7453160223793056235534) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 7674638256168252850316) (lf 756694358065217564) (lf 909835981346619430) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 756690501989810204) (lf 104466222637210) (lf 104466222637210)) (node (lf 1826911) (lf 135247849357345) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 1062931982679457812) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025429) (lf 878297596391964716) (lf 137454792163436) (lf 33537051025429)) (node (lf 1450145) (lf 837765192095219742) (lf 1450145) (lf 1450145)) (node (lf 7315742795) (lf 74771354255368) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 1098989367538040852) (lf 3162407) (lf 3162407))) (node (node (lf 1044936280432255112) (lf 900822190994817082) (lf 9224480031222948347974) (lf 1044936280432255112)) (node (lf 130305886871693) (lf 8855247897879028072492) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566517) (lf 1062924286098440200) (lf 8389566517) (lf 8389566517)) (node (lf 3293523) (lf 8781541974282720559126) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033385995) (lf 734172510832263184) (lf 137447141163044) (lf 5033385995)) (node (lf 34638307680295) (lf 9371846788543219826704) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 725162012505718792) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084797) (lf 9529868302) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1252047979033067543) (lf 1116982328255512604) (lf 557106) (lf 1252047979033067543)) (node (lf 12685107373) (lf 6641602571436743295004) (lf 12685107373) (lf 12685107373)) (node (lf 761937) (lf 1318994) (lf 761937) (lf 761937)) (node (lf 3514795) (lf 127550328438804) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 1135001675037114412) (lf 1044943972181000242) (lf 34636696870927)) (node (lf 117661167575234) (lf 1135009369000722462) (lf 117661167575234) (lf 117661167575234)) (node (lf 139104396091597) (lf 8781325793804024987656) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 693636809342795798) (lf 3457327) (lf 3457327))) (node (node (lf 26941189316623) (lf 981894683016511560) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939791) (lf 9371846803936382615596) (lf 14966939791) (lf 14966939791)) (node (lf 66528440148023) (lf 8707502790911056789516) (lf 66528440148023) (lf 66528440148023)) (node (lf 3440993) (lf 84665751093274) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552966797) (lf 981874338628845584) (lf 130849266352164) (lf 112711552966797)) (node (lf 1515577) (lf 7527028270378879615000) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 8657354772) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 1098956382189010958) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 101715094462601) (lf 117658683621406) (lf 16375513156) (lf 101715094462601)) (node (lf 8523341879) (lf 9371756723147742019612) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 137449758998596) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 557076) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 1135002774548742190) (lf 1126035154961088562) (lf 303139)) (node (lf 128106595147913) (lf 6715425583125804515368) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648379043718709294) (lf 1071931485487136776) (lf 1648379043718709294) (lf 1648379043718709294)) (node (lf 3350935) (lf 1098960780235423766) (lf 3350935) (lf 3350935))) (node (node (lf 3288719405) (lf 1117010366271782998) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 8043699246124900122670) (lf 7583965257) (lf 7583965257)) (node (lf 1144050111280234678) (lf 1062926485121433612) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3178861) (lf 84666959151130) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 9076843004048964386842) (lf 1597587)) (node (lf 8855234388183685070992) (lf 6641512492847125954576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544200349672228290580) (lf 8043618185729653817398) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 9445854497302812229816) (lf 8707908114877520871436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44533509398537) (lf 918823944382414872) (lf 4563812390) (lf 44533509398537)) (node (lf 16711622809) (lf 7896026202248525037592) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331803290) (lf 1071945232067444758) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140204310388927) (lf 9076842997451894620174) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033204142090) (lf 918826693899681832) (lf 15972810834) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 8855419025868775440412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 128108474212521) (lf 5534662808028219293704) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359007) (lf 127550328700948) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 837769597188259894) (lf 1126035154961088580) (lf 57727112241161)) (node (lf 51132458688581) (lf 9371909852132142661672) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789224625) (lf 129751499767816) (lf 132506789224625) (lf 132506789224625)) (node (lf 3539273) (lf 1107967979624480790) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 15972810788) (lf 110512261177481)) (node (lf 93091568025198314593337364) (lf 6715389541134645952528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 9371909862027747311674) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140411) (lf 84671925010446) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10335994003) (lf 810737553593761820) (lf 1107994367903711270) (lf 10335994003)) (node (lf 1548349) (lf 819740897712521244) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 127550328455201) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 1125982378402168852) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 878301994438541356) (lf 135256305746036) (lf 85835946946058649289785356)) (node (lf 614467) (lf 963869282075574302) (lf 614467) (lf 614467)) (node (lf 13355992209000642732106) (lf 1062924286098046984) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3309863) (lf 134148203888660) (lf 3309863) (lf 3309863))) (node (node (lf 59926672416805) (lf 981886984287633466) (lf 9224471026222716846154) (lf 59926672416805)) (node (lf 1062963875027697804) (lf 7527091331768779194412) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028069) (lf 9076689871766028861448) (lf 139104933028069) (lf 139104933028069)) (node (lf 3539285) (lf 1044917583902031894) (lf 3539285) (lf 3539285)))) (node (node (node (lf 42334217674763) (lf 878294295977984016) (lf 127550328700964) (lf 42334217674763)) (node (lf 65424633258007) (lf 7526974227183351070744) (lf 65424633258007) (lf 65424633258007)) (node (lf 991321) (lf 1071945231127920648) (lf 991321) (lf 991321)) (node (lf 114852675792889672658419804) (lf 9530130446) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118209782161559) (lf 107213658325022) (lf 15570108466) (lf 118209782161559)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 663585) (lf 15839010924) (lf 663585) (lf 663585)) (node (lf 3293449) (lf 311316) (lf 3293449) (lf 3293449))) (node (node (lf 86441664234464075638292494) (lf 878300895061114926) (lf 111056177938482) (lf 86441664234464075638292494)) (node (lf 57729259987013) (lf 981896874993221662) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 693629113969360904) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277107) (lf 82466727821334) (lf 3277107) (lf 3277107))) (node (node (lf 61027123585039) (lf 1144024267454660680) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040648847) (lf 8043744281021662281772) (lf 16040648847) (lf 16040648847)) (node (lf 1684415537855774774) (lf 693631310173995020) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3539297) (lf 1125984577425555482) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828892453732493) (lf 1144003925214478352) (lf 1062977062656868388) (lf 918828892453732493)) (node (lf 8120639543) (lf 6715389545532692463640) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905947) (lf 10804936724) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243728991) (lf 1044913185855406094) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 828750302635278472) (lf 119859854393374) (lf 13288226886) (lf 828750302635278472)) (node (lf 12819325111) (lf 8043600157037493141532) (lf 12819325111) (lf 12819325111)) (node (lf 133056209371298) (lf 1044946175029739594) (lf 133056209371298) (lf 133056209371298)) (node (lf 3293463) (lf 15570108436) (lf 3293463) (lf 3293463))) (node (node (lf 10773132750418941878306) (lf 837768497676632116) (lf 1098987168514752580) (lf 10773132750418941878306)) (node (lf 972891882211819656) (lf 8043591156435308150824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175194287) (lf 74770146443272) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 10066886678) (lf 3473729) (lf 3473729))) (node (node (lf 3288703017) (lf 1144031966183538774) (lf 3288703017) (lf 3288703017)) (node (lf 1712329) (lf 7896026217641687826484) (lf 1712329) (lf 1712329)) (node (lf 113643749955258445950943320) (lf 1062926485121449996) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3342703) (lf 1125984577425653786) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1122313) (lf 3539321) (lf 4563714084) (lf 1122313)) (node (lf 1378133375436873762) (lf 702640708720492560) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426915254295) (lf 7896125297933001785398) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827377979499) (lf 78068681179150) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 82209907429036952849072136) (lf 981891931351760920) (lf 130849266090022) (lf 82209907429036952849072136)) (node (lf 67624059232283) (lf 7896044216647034552344) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369947) (lf 10335821850) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 693636807732150292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120409073885339) (lf 981877088682983464) (lf 129757942218856) (lf 120409073885339)) (node (lf 1564833) (lf 819747494782369822) (lf 1564833) (lf 1564833)) (node (lf 136904835670185) (lf 639585917232857096) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 135247849619476) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582280) (lf 963870386754863158) (lf 9224281872839343685702) (lf 89464347826477860678582280)) (node (lf 59928820162629) (lf 7379481350381815316524) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818463007429755056) (lf 137448081276936) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3342667) (lf 82468875567126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812294115631236) (lf 3473791) (lf 4563812388) (lf 900812294115631236)) (node (lf 134153036562613) (lf 7379481334988652527632) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568621101254) (lf 9371927876426256826426) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578660539) (lf 1044913185855143950) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3557007381) (lf 878304192388087836) (lf 134148203888678) (lf 3557007381)) (node (lf 8389107771) (lf 963856087935860764) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 557089) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 1044919782924828692) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 918828892922937388) (lf 111055641018418) (lf 103914386186381)) (node (lf 5167980613) (lf 918834384642424862) (lf 5167980613) (lf 5167980613)) (node (lf 68727060930637) (lf 675614713312362504) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506473) (lf 1108013059601661972) (lf 3506473) (lf 3506473))) (node (node (lf 130304007577741) (lf 1116994973108994106) (lf 1108013059601662034) (lf 130304007577741)) (node (lf 14027415695) (lf 7527109346167288709164) (lf 14027415695) (lf 14027415695)) (node (lf 9298276040563618513076) (lf 1071931485487513608) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3539287) (lf 9076843001849941131286) (lf 3539287) (lf 3539287)))) (node (node (node (lf 42334217805837) (lf 819744752043212816) (lf 108857154650148) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 756688302966554648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 88520081440780) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 134149948997646) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 117659959230615) (lf 107214463729694) (lf 16509747250) (lf 117659959230615)) (node (lf 16980091037) (lf 9371720694350722990108) (lf 16980091037) (lf 16980091037)) (node (lf 1826977) (lf 135247849472033) (lf 1826977) (lf 1826977)) (node (lf 3244301) (lf 5503238164) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 900827139535339566) (lf 130849266352178) (lf 1318945)) (node (lf 57729796874309) (lf 1135026961187029022) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994217999302828) (lf 9127100424) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424565) (lf 1071939182068531222) (lf 3424565) (lf 3424565))) (node (node (lf 131404458745999) (lf 981896882039767116) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074081079438) (lf 9371927868729675431980) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140204444672215) (lf 76970377510924) (lf 140204444672215) (lf 140204444672215)) (node (lf 3260771) (lf 111061009776666) (lf 3260771) (lf 3260771)))) (node (node (node (lf 25839664226315) (lf 878294296514854936) (lf 1099008059235991588) (lf 25839664226315)) (node (lf 3825541145) (lf 6715398552731947221016) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 8657715220) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975227967) (lf 1107963581578117134) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 972878685320454280) (lf 139648916504606) (lf 134153707094086) (lf 972878685320454280)) (node (lf 17114325175) (lf 7896044218846057807900) (lf 17114325175) (lf 17114325175)) (node (lf 134156258181349) (lf 1071986462344200300) (lf 134156258181349) (lf 134156258181349)) (node (lf 3424537) (lf 16509747220) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 918841538447507508) (lf 127550328815684) (lf 30239724216359)) (node (lf 1044953874766045320) (lf 7527091329569755938856) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 62129856946281) (lf 74772293926920) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 127553416003606) (lf 3178821) (lf 3178821))) (node (node (lf 7583703081) (lf 1135026963804553306) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 8043618184630142189620) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554793) (lf 111060070252556) (lf 136905775554793) (lf 136905775554793)) (node (lf 3457393) (lf 1044919782925172762) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 40134926082057) (lf 3342715) (lf 135247849373732) (lf 40134926082057)) (node (lf 64325524299827) (lf 837748699420672016) (lf 64325524299827) (lf 64325524299827)) (node (lf 47834326425623) (lf 9371927874227233570870) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630683) (lf 1098956382188765198) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 97316510998665) (lf 1144003925751349272) (lf 129749620391974) (lf 97316510998665)) (node (lf 11585104751533025091634) (lf 7896107267041817853976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 761885) (lf 3355738145) (lf 761885) (lf 761885)) (node (lf 1056889) (lf 82467935666196) (lf 1056889) (lf 1056889))) (node (node (lf 981886983818403986) (lf 1134999476013858856) (lf 137454523727976) (lf 981886983818403986)) (node (lf 2105533) (lf 783720896249823262) (lf 2105533) (lf 2105533)) (node (lf 1117020815994978472) (lf 74769206771720) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3227941) (lf 1098987168514752532) (lf 3227941) (lf 3227941))) (node (node (lf 101166882300040) (lf 1080963977066709046) (lf 1107994367903809606) (lf 101166882300040)) (node (lf 100344827939109294114947084) (lf 7379508371979579588652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 1098953083654127624) (lf 2007157) (lf 2007157)) (node (lf 3539277) (lf 1107967979624628246) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1812045835) (lf 117658683621443) (lf 127550328553508) (lf 1812045835)) (node (lf 1499191) (lf 7379517363785671557136) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 88520082333708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135045111048782010) (lf 78070828810254) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 47830836387863) (lf 981874339434151964) (lf 1099005860212703270) (lf 47830836387863)) (node (lf 4094009373) (lf 1134992876326076444) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 13288128545) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 3355738132) (lf 3326211) (lf 3326211))) (node (node (lf 103364831715468) (lf 981879287706239020) (lf 130849266237490) (lf 103364831715468)) (node (lf 179225227747394) (lf 963872580610506782) (lf 179225227747394) (lf 179225227747394)) (node (lf 13429788193594314408012) (lf 675614715459846152) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506477) (lf 1099009158747635732) (lf 3506477) (lf 3506477))) (node (node (lf 129754184654988) (lf 918844288233209928) (lf 9003083092232709718120) (lf 129754184654988)) (node (lf 14966939847) (lf 9371783753541599313964) (lf 14966939847) (lf 14966939847)) (node (lf 1135043461982748852) (lf 9003056017858387312648) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3539291) (lf 909811792090529818) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112710479126669) (lf 918823943845543952) (lf 111056177938468) (lf 112710479126669)) (node (lf 135252682408119) (lf 6346436649659320827928) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885001) (lf 1098966829160628236) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 909805195020877838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84626873552489231146975240) (lf 107214866432030) (lf 671812) (lf 84626873552489231146975240)) (node (lf 4228341791) (lf 7379508363183486566428) (lf 4228341791) (lf 4228341791)) (node (lf 1153043564894748832) (lf 8657715268) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408145) (lf 134148203528212) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 981880387217866798) (lf 1108013059601662002) (lf 270353)) (node (lf 99135754527527676485877768) (lf 7379472340983537303592) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574827) (lf 909801896485879816) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 891795194289373206) (lf 3391803) (lf 3391803))) (node (node (lf 1071961176731410574) (lf 1144026466477916236) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 8043618181331607306286) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 9076473701182937939980) (lf 140204310192311) (lf 140204310192311)) (node (lf 3211625) (lf 130852219371546) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1215997190170861578) (lf 810737553325326360) (lf 13556596774) (lf 1215997190170861578)) (node (lf 12416639145) (lf 6862999526919656341528) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 134151224066068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186097745982) (lf 8707773007988211138574) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 810740302842593320) (lf 127556905664586) (lf 50029859676187)) (node (lf 516153) (lf 9297996768450533867548) (lf 516153) (lf 516153)) (node (lf 62129453998121) (lf 1108019656671526945) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244315) (lf 111055640870932) (lf 3244315) (lf 3244315))) (node (node (lf 1324087980348203042) (lf 981891933230809140) (lf 137447141425220) (lf 1324087980348203042)) (node (lf 12175256454401242972170) (lf 7527172394363048755240) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 111225898279994892218925104) (lf 1098953083654029320) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162439) (lf 135249997512726) (lf 3162439) (lf 3162439))) (node (node (lf 11879702673) (lf 1135039058432458864) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 7896125296833490157620) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 130851279847436) (lf 136905775456441) (lf 136905775456441)) (node (lf 3277173) (lf 1125984577425801242) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 1335429) (lf 3342711) (lf 9224263834251578359834) (lf 1335429)) (node (lf 11879653521) (lf 6198790635077291409424) (lf 11879653521) (lf 11879653521)) (node (lf 5570600981) (lf 7379535399074901999670) (lf 5570600981) (lf 5570600981)) (node (lf 136904835801273) (lf 1062926485121695756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26939175854093) (lf 878304192119652376) (lf 16375513126) (lf 26939175854093)) (node (lf 16711622837) (lf 6863008534118911098904) (lf 16711622837) (lf 16711622837)) (node (lf 137453853434058) (lf 1044923634303172630) (lf 137453853434058) (lf 137453853434058)) (node (lf 140204578824415) (lf 8707908115977032499214) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50029859659787) (lf 878304193193394216) (lf 137452510462026) (lf 50029859659787)) (node (lf 499745) (lf 9298077833243826683932) (lf 499745) (lf 499745)) (node (lf 1621361843598065704) (lf 76974940848136) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473693) (lf 135247849472020) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241189) (lf 1135014320561684532) (lf 1099008059235991620) (lf 57727112241189)) (node (lf 119860459299010) (lf 8043699242826365239336) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192074417) (lf 111059801817096) (lf 132507192074417) (lf 132507192074417)) (node (lf 3424585) (lf 82468875419670) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92919001325701) (lf 3473789) (lf 671780) (lf 92919001325701)) (node (lf 64324987297813) (lf 7895963147455695224848) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 8043699252721969889338) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306040904549089338) (lf 675618014934253582) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7674638256168252850312) (lf 878294296783290396) (lf 108857154650150) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 774704900767727644) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087639) (lf 311329) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 1071939182068416532) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069845) (lf 810742501865848876) (lf 134156391448686) (lf 51129237069845)) (node (lf 9445588753034933305504) (lf 981880382318559262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255299691) (lf 891787497707831304) (lf 8255299691) (lf 8255299691)) (node (lf 3211559) (lf 127550328815636) (lf 3211559) (lf 3211559))) (node (node (lf 1044936280432255112) (lf 900827140340645946) (lf 1044946171204354122) (lf 1044936280432255112)) (node (lf 130306155323533) (lf 9150395803058917769260) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675407239156768820) (lf 1071931485487398920) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3342675) (lf 9002902903167637831702) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9814001127880497659915) (lf 89619861585936) (lf 108856349327396) (lf 9814001127880497659915)) (node (lf 34638307680279) (lf 702645106767003672) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901719) (lf 74769341095944) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019261) (lf 9530015758) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1252047979033116695) (lf 1134996726765027356) (lf 13288128562) (lf 1252047979033116695)) (node (lf 12685107357) (lf 6715389547731715719196) (lf 12685107357) (lf 12685107357)) (node (lf 761889) (lf 1056850) (lf 761889) (lf 761889)) (node (lf 3547567) (lf 129749620129812) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 1144008874291871788) (lf 1071965570347876402) (lf 52228882915343)) (node (lf 1646665) (lf 1144016568389681182) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 9002686722688942260232) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506479) (lf 9076491721079005593622) (lf 3506479) (lf 3506479))) (node (node (lf 61026184060967) (lf 1080973872671359048) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681615) (lf 7896125292435443646508) (lf 16040681615) (lf 16040681615)) (node (lf 69826975031351) (lf 8781289767206029213708) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473761) (lf 909811792090546202) (lf 3473761) (lf 3473761)))) (node (node (node (lf 774704907479523460) (lf 1080953530431176720) (lf 134148203888676) (lf 774704907479523460)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 3825655861) (lf 3825655861)) (node (lf 51133398212635) (lf 270356) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609204256956) (lf 1107963581577969678) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 119307280507017) (lf 117660831105054) (lf 16509747268) (lf 119307280507017)) (node (lf 4228243487) (lf 6863008536317934354460) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1062958374515998790) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 13288128532) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 1144009973803499566) (lf 108857154650180) (lf 319523)) (node (lf 128107132035209) (lf 7379508369780556333096) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740300103726) (lf 1098953083654012936) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3375425) (lf 1107967979624382486) (lf 3375425) (lf 3375425))) (node (node (lf 3288719401) (lf 1117010368419266646) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 6863008549512073887796) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 9395552268) (lf 2039929) (lf 2039929)) (node (lf 3244397) (lf 891797393312727066) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 106663500726404) (lf 3449251) (lf 9224470999834437779482) (lf 106663500726404)) (node (lf 32439284441139) (lf 6715299469142098378768) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711205908) (lf 7896107283534492270646) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9445854497302006923448) (lf 9003074034455920082956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82208726765350394861289480) (lf 963859940656201752) (lf 108856349179942) (lf 82208726765350394861289480)) (node (lf 1531963) (lf 8043600154838469885976) (lf 1531963) (lf 1531963)) (node (lf 137453651968154) (lf 1098966829831716886) (lf 137453651968154) (lf 137453651968154)) (node (lf 140204310257855) (lf 8781713106670514438158) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404369013426366930954) (lf 918841537642201128) (lf 16375513170) (lf 10404369013426366930954)) (node (lf 1564861) (lf 9150566931048665137180) (lf 1564861) (lf 1564861)) (node (lf 136905372803273) (lf 5682236760618164142088) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 129749620391956) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 900819991971561526) (lf 909835981883523142) (lf 57727112224777)) (node (lf 59928551710789) (lf 9371927866530652176424) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445818464107210014928) (lf 130851011411976) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3162443) (lf 1125982378402398230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 16375513124) (lf 110512261243017)) (node (lf 93091568025198314593222676) (lf 6862963493724590800912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 8855419042361449857082) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067229403) (lf 693632412504244238) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 111056177938470) (lf 29139004497941)) (node (lf 4094124085) (lf 837755296490438684) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 137449758998566) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 10334978068) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 837764099630121004) (lf 137455329034356) (lf 85837127663781805736280084)) (node (lf 680003) (lf 981883680853491742) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1071931485487005704) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 1062977062656868372) (lf 3326247) (lf 3326247))) (node (node (lf 33538124849165) (lf 981886979388497978) (lf 1062977062656868434) (lf 33538124849165)) (node (lf 129756332400780) (lf 8043600165833586163756) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104933028021) (lf 8560199052099731406856) (lf 139104933028021) (lf 139104933028021)) (node (lf 3359063) (lf 1071939182068908054) (lf 3359063) (lf 3359063)))) (node (node (node (lf 24740957921293) (lf 774708755769425936) (lf 129749620391972) (lf 24740957921293)) (node (lf 65425170161703) (lf 7895909108658213191704) (lf 65425170161703) (lf 65425170161703)) (node (lf 729113) (lf 1098966828892192776) (lf 729113) (lf 729113)) (node (lf 114852675792889672658419772) (lf 127552879132686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100065759912082) (lf 94568939094046) (lf 15838576690) (lf 100065759912082)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 15973228654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326217) (lf 3355754516) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798358) (lf 819750800632234030) (lf 1107996566926999602) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 981902372551442462) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 7305604282303086018568) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309875) (lf 891795194289356822) (lf 3309875) (lf 3309875))) (node (node (lf 11142328850567662002190) (lf 1144024269602144328) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16040845455) (lf 9371909854331165917228) (lf 16040845455) (lf 16040845455)) (node (lf 140204444672243) (lf 76968230027276) (lf 140204444672243) (lf 140204444672243)) (node (lf 3162467) (lf 10335174682) (lf 3162467) (lf 3162467)))) (node (node (node (lf 918828892453707908) (lf 734172511369134104) (lf 1071984262045827108) (lf 918828892453707908)) (node (lf 3825639465) (lf 7379472332187444281368) (lf 3825639465) (lf 3825639465)) (node (lf 52232909840411) (lf 4563673108) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243663455) (lf 1062927584633323534) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 972865490711134344) (lf 131952334995486) (lf 127556637229126) (lf 972865490711134344)) (node (lf 12819325103) (lf 9371765730346996776988) (lf 12819325103) (lf 12819325103)) (node (lf 15906709733) (lf 134148203888673) (lf 15906709733) (lf 15906709733)) (node (lf 3326231) (lf 15838576660) (lf 3326231) (lf 3326231))) (node (node (lf 1315075283132653602) (lf 900818892459933748) (lf 1107994367903711300) (lf 1315075283132653602)) (node (lf 1044949476249747592) (lf 9371756729744811786280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718383) (lf 74771354402824) (lf 17114718383) (lf 17114718383)) (node (lf 3506497) (lf 108861718052886) (lf 3506497) (lf 3506497))) (node (node (lf 3288702993) (lf 1080983768276009050) (lf 3288702993) (lf 3288702993)) (node (lf 1974481) (lf 9371765743541136310324) (lf 1974481) (lf 1974481)) (node (lf 113643749955258445950812216) (lf 9395650572) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375473) (lf 891797393312874522) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 22541666230281) (lf 3187075) (lf 5503238180) (lf 22541666230281)) (node (lf 1482805) (lf 6862891436130552741904) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 9371864823832450269238) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979483) (lf 78069889138702) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849055752) (lf 1080953530968047640) (lf 134148203626534) (lf 82209907429036952849055752)) (node (lf 34638576115739) (lf 8043618169236979400728) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 294945) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 82465922400276) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102265051635858) (lf 981891932425502760) (lf 130857453863016) (lf 102265051635858)) (node (lf 1548473) (lf 837761893560287262) (lf 1548473) (lf 1548473)) (node (lf 1117024664621449416) (lf 639585919380340744) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 137447141310484) (lf 3522847) (lf 3522847))) (node (node (lf 89464347826477860678565896) (lf 963877534855512118) (lf 1044943972181098566) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 74771354501128) (lf 16577896691) (lf 16577896691)) (node (lf 3391821) (lf 1044917583901917206) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294652502148) (lf 3506559) (lf 108856349179940) (lf 900812294652502148)) (node (lf 16376070325) (lf 7527055287578597376016) (lf 16376070325) (lf 16376070325)) (node (lf 999917878962077846) (lf 8855355999663247949896) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144052860663513306) (lf 9529769998) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1243022086335823893) (lf 900809546141335580) (lf 135247849734182) (lf 1243022086335823893)) (node (lf 4094074925) (lf 981870486713778204) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 1318980) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 1062934181702746132) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 918841537910636588) (lf 5503483954) (lf 87971467575436)) (node (lf 1459208065542299714) (lf 981884780365135902) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 68727060930605) (lf 675614713446580232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522857) (lf 1126027458379579412) (lf 3522857) (lf 3522857))) (node (node (lf 130304812884109) (lf 1135009371618508858) (lf 1099008059235991634) (lf 130304812884109)) (node (lf 16040730823) (lf 7896044227642150830124) (lf 16040730823) (lf 16040730823)) (node (lf 1135043461982863540) (lf 1098953083654389768) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3359067) (lf 9076897045045469675542) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9887797121271134789642) (lf 837759150552727568) (lf 1044943972181000228) (lf 9887797121271134789642)) (node (lf 135802102669463) (lf 810731499300306968) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 9395511308) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 135249460641806) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 117659959222418) (lf 100066497314846) (lf 16778215474) (lf 117659959222418)) (node (lf 1564735) (lf 6862972507520915324956) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 108856349327393) (lf 1777873) (lf 1777873)) (node (lf 3211535) (lf 127550328455188) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 918829992434565166) (lf 134148203888690) (lf 270367)) (node (lf 57729259970569) (lf 1144034160575987742) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399170220) (lf 74770146426888) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3359031) (lf 1107967979624366102) (lf 3359031) (lf 3359031))) (node (node (lf 104465417232526) (lf 1080976071694614604) (lf 104465417232526) (lf 104465417232526)) (node (lf 1071978771065159822) (lf 7379508373079091216430) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140204444672183) (lf 891789696731086860) (lf 140204444672183) (lf 140204444672183)) (node (lf 3309923) (lf 10335436826) (lf 3309923) (lf 3309923)))) (node (node (node (lf 25840603766799) (lf 774708756306296856) (lf 409638) (lf 25840603766799)) (node (lf 8120639529) (lf 7379481339386699038744) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 129753177489428) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634747998) (lf 891790797048430606) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269787) (lf 774711505823563816) (lf 135253218738246) (lf 1269787)) (node (lf 17114325167) (lf 8043618171436002656284) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1108015261510713452) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 16778215444) (lf 3473689) (lf 3473689))) (node (node (lf 10846928735012546469922) (lf 963869287243235380) (lf 129749620506692) (lf 10846928735012546469922)) (node (lf 1663051) (lf 7896026211044618059816) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 1044909887320277000) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195205) (lf 129752439291926) (lf 3195205) (lf 3195205))) (node (node (lf 7583703057) (lf 1144034163059310682) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 9371783757939645825076) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 9395912716) (lf 136905775554777) (lf 136905775554777)) (node (lf 3482023) (lf 1071941381092048922) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1188972293469110281) (lf 3375485) (lf 409636) (lf 1188972293469110281)) (node (lf 29140480991253) (lf 981863889644011536) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 7896107285733515526202) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630651) (lf 675618011981463566) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 114908697043081) (lf 89620666892316) (lf 130849266237478) (lf 114908697043081)) (node (lf 11585104751533025091610) (lf 8043681219631762702360) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369933) (lf 8657453092) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 891795194289242132) (lf 1056881) (lf 1056881))) (node (node (lf 119859250946194) (lf 1144006675268616232) (lf 130857722298476) (lf 119859250946194)) (node (lf 1515697) (lf 810742494416699422) (lf 1515697) (lf 1515697)) (node (lf 1117024664621220008) (lf 74769340989448) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260709) (lf 1107994367903711252) (lf 3260709) (lf 3260709))) (node (node (lf 127555698294953) (lf 1116992774085738550) (lf 1126008766681727046) (lf 127555698294953)) (node (lf 100344827939109294114897932) (lf 7527082324569524437036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389599349) (lf 1107960283043086344) (lf 8389599349) (lf 8389599349)) (node (lf 3195219) (lf 7453376400973216923670) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5033271307) (lf 131952334995523) (lf 129749620244516) (lf 5033271307)) (node (lf 31339772796967) (lf 8043618164838932889616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 10805583892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144052310303523002) (lf 1044913185855160334) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 47832447000599) (lf 981870486714081308) (lf 1108013059601661990) (lf 47832447000599)) (node (lf 8389107757) (lf 1144000075715035164) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 13288611910) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 4563697684) (lf 3350935) (lf 3350935))) (node (node (lf 17044242358287) (lf 981891932693938220) (lf 134148203774002) (lf 17044242358287)) (node (lf 1468220762355195970) (lf 981886979388424222) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13429734148749316948012) (lf 7305586267904576503816) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3522861) (lf 1126034055449444372) (lf 3522861) (lf 3522861))) (node (node (lf 129754989961356) (lf 963880282359513160) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040681671) (lf 7527172396562072010796) (lf 16040681671) (lf 16040681671)) (node (lf 2023543) (lf 9076842994153359736840) (lf 2023543) (lf 2023543)) (node (lf 3318163) (lf 84667898560538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552868493) (lf 918841536031588368) (lf 1126010965704917028) (lf 112711552868493)) (node (lf 1107989974287310998) (lf 6641584554839210524696) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564270233) (lf 78073982910478) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975724) (lf 78070828908558) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107210772) (lf 109962102112286) (lf 15570108484) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 7527082315773431414812) (lf 8523341883) (lf 8523341883)) (node (lf 194620672196642) (lf 129749620391969) (lf 194620672196642) (lf 194620672196642)) (node (lf 3440913) (lf 135247849373716) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 981891932828155950) (lf 1071986461069115442) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 7895981175048344272936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856929839) (lf 74772293910536) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473723) (lf 82468875321366) (lf 3473723) (lf 3473723))) (node (node (lf 1071961176731410574) (lf 981902377450422358) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448841) (lf 9297996778346138517550) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371822294) (lf 84671790792716) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3309929) (lf 134150754304026) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11745239183) (lf 878300893584719896) (lf 671782) (lf 11745239183)) (node (lf 12416639129) (lf 7379508360984463310872) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 135247849332756) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711701987074490430) (lf 8781559984283183562766) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32437539397643) (lf 878300894658461736) (lf 129755928952906) (lf 32437539397643)) (node (lf 516145) (lf 9371783744745506291740) (lf 516145) (lf 516145)) (node (lf 66527500509225) (lf 1126035157578367094) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277083) (lf 5503336468) (lf 3277083) (lf 3277083))) (node (node (lf 1384489) (lf 1080962877555081268) (lf 1062977062656868420) (lf 1384489)) (node (lf 12175328511995280900106) (lf 7896107275837910876200) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192107241) (lf 1107960283042988040) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 137449020801046) (lf 3211591) (lf 3211591))) (node (node (lf 16174686383) (lf 1144046257687216240) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846519874) (lf 9371864822732938641460) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905775325369) (lf 134149814779916) (lf 136905775325369) (lf 136905775325369)) (node (lf 3211639) (lf 7453376403172240179226) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 1597573) (lf 3375481) (lf 9002920919765170602010) (lf 1597573)) (node (lf 16174686377) (lf 6346364587667236257808) (lf 16174686377) (lf 16174686377)) (node (lf 7852417045) (lf 7527109351664846848054) (lf 7852417045) (lf 7852417045)) (node (lf 9445854497302812360920) (lf 1107962482066489356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 44531361898509) (lf 900809545872900120) (lf 16509747238) (lf 44531361898509)) (node (lf 12416524441) (lf 7379517368183718068248) (lf 12416524441) (lf 12416524441)) (node (lf 122060489179290) (lf 1157552657650221078) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204578824383) (lf 8781695092272004923406) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 50031738740763) (lf 900812295390167080) (lf 15570108498) (lf 50031738740763)) (node (lf 466993) (lf 9371864809538799108124) (lf 466993) (lf 466993)) (node (lf 136905372803301) (lf 8559919828922833928200) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 108856349327380) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128487) (lf 1144013272338382900) (lf 1108015258624950340) (lf 57727649128487)) (node (lf 1679437) (lf 9371864816135868874792) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 9127477256) (lf 132507191877809) (lf 132507191877809)) (node (lf 3457353) (lf 1044917583901769750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 15570108452) (lf 92919001391241)) (node (lf 93089501971846011145191444) (lf 9371702673355143708688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 9371864826031473524794) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140467) (lf 9076473702282449567758) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7674638256168252833928) (lf 774708756574732316) (lf 1044943972181000230) (lf 7674638256168252833928)) (node (lf 137451571470490) (lf 783712100156686364) (lf 137451571470490) (lf 137451571470490)) (node (lf 8523604059) (lf 1318950) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 1098960780235292692) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 878300894926897196) (lf 135255903092846) (lf 33537051025421)) (node (lf 565315) (lf 819754091852234782) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 74772293779464) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 129749620506644) (lf 3227943) (lf 3227943))) (node (node (lf 1417261) (lf 918836589504331834) (lf 1098989367538106442) (lf 1417261)) (node (lf 129756332400842) (lf 9371756731943835041836) (lf 129756332400842) (lf 129756332400842)) (node (lf 139104933028083) (lf 8560181037701221892104) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391829) (lf 9076689879462610255894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 107212047630352) (lf 111055641018404) (lf 1155085)) (node (lf 30239992635415) (lf 6862891440528599253016) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 10805641224) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 108861181181966) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100615582834835) (lf 1144003926019784732) (lf 13556596786) (lf 100615582834835)) (node (lf 16980091067) (lf 6862963500321660567580) (lf 16980091067) (lf 16980091067)) (node (lf 1056857) (lf 2105426) (lf 1056857) (lf 1056857)) (node (lf 3178761) (lf 130849265975316) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431771) (lf 1144021519279570988) (lf 1098987168514752562) (lf 52231030431771)) (node (lf 44535120453701) (lf 963880277192015902) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 9076473698983914684424) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162419) (lf 82465922514966) (lf 3162419) (lf 3162419))) (node (node (lf 61027123585063) (lf 1117002669690388552) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040845511) (lf 8043699245025388494892) (lf 16040845511) (lf 16040845511)) (node (lf 1684415537923153974) (lf 9002650696090946486284) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3490145) (lf 84667898576922) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918820095555379332) (lf 1116982327450206224) (lf 135247849734180) (lf 918820095555379332)) (node (lf 3825655849) (lf 9371702677753190219800) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978075) (lf 1318932) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089087) (lf 909805195021025294) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007063) (lf 119857706909726) (lf 16778215492) (lf 119309428007063)) (node (lf 8523341871) (lf 7379517370382741323804) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1126008769299300422) (lf 1990819) (lf 1990819)) (node (lf 3211543) (lf 13556596756) (lf 3211543) (lf 3211543))) (node (node (lf 417827) (lf 819754099167117364) (lf 1044943972181000260) (lf 417827)) (node (lf 128107668906121) (lf 7527082322370501181480) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114734831) (lf 1107960283042971656) (lf 17114734831) (lf 17114734831)) (node (lf 3408193) (lf 1125982378402299926) (lf 3408193) (lf 3408193))) (node (node (lf 3288719377) (lf 1135024764781297750) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 7379517383576880857140) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 76970377658380) (lf 66528440393833) (lf 66528440393833)) (node (lf 3244399) (lf 1098962979258777626) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 9463472261) (lf 3473785) (lf 311332) (lf 9463472261)) (node (lf 1378131176279400482) (lf 7379382255796850196496) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544308438262711091220) (lf 8043681236124437119030) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 9445854496202495295672) (lf 78067875872782) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 82209907356971112272592904) (lf 963877532842246168) (lf 111055640870950) (lf 82209907356971112272592904)) (node (lf 33539064487963) (lf 9371765728147973521432) (lf 33539064487963) (lf 33539064487963)) (node (lf 761947) (lf 1125988427595989014) (lf 761947) (lf 761947)) (node (lf 9445881521099734106334) (lf 9003074035555431710734) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404369013426501148682) (lf 963862690173468712) (lf 16509747282) (lf 10404369013426501148682)) (node (lf 1564857) (lf 9298140883638609985564) (lf 1564857) (lf 1564857)) (node (lf 136905372803241) (lf 639585916427550728) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440927) (lf 130849266237460) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128457) (lf 900827140072210486) (lf 9002920943954426413126) (lf 57727649128457)) (node (lf 42336231399437) (lf 9372062974519473537064) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 134149546344456) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3195211) (lf 891795194289618966) (lf 3195211) (lf 3195211)))) (node (node (node (lf 756688309946753156) (lf 3408255) (lf 16509747236) (lf 756688309946753156)) (node (lf 12617973941) (lf 7379472327789397770256) (lf 12617973941) (lf 12617973941)) (node (lf 135804653068439) (lf 9150566947541339553850) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067229371) (lf 78067876003854) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1946361877) (lf 837759151358033948) (lf 1098989367538040870) (lf 1946361877)) (node (lf 4094124077) (lf 900805692213149724) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 409633) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 84665750994964) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 900814494413422636) (lf 137455463252086) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 837769590141796382) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 1098953083653881864) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424553) (lf 1071984262045827092) (lf 3424553) (lf 3424553))) (node (node (lf 59926403915789) (lf 981891933633462330) (lf 1071984262045827154) (lf 59926403915789)) (node (lf 14027415751) (lf 9371765739143089799212) (lf 14027415751) (lf 14027415751)) (node (lf 139104664461493) (lf 1044909887320637448) (lf 139104664461493) (lf 139104664461493)) (node (lf 3424599) (lf 1098960780235784214) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42333143965709) (lf 783715955024183312) (lf 130849266237476) (lf 42333143965709)) (node (lf 65424633159703) (lf 8043483061248158040088) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1107974028146950152) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 129751902421006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117657945956498) (lf 95668450738206) (lf 15972810802) (lf 117657945956498)) (node (lf 12684992669) (lf 8043555121041219354652) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 17248977012) (lf 1827033) (lf 1827033)) (node (lf 3358987) (lf 4563714068) (lf 3358987) (lf 3358987))) (node (node (lf 86441664369572614550798350) (lf 837765199141748782) (lf 127550328815666) (lf 86441664369572614550798350)) (node (lf 57730333745223) (lf 1080983764853276702) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399366860) (lf 8559982879317617229832) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3326259) (lf 82468875304982) (lf 3326259) (lf 3326259))) (node (node (lf 91277957943850287122137102) (lf 963882481382768716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 8855419034664868462636) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905775538391) (lf 9395404812) (lf 136905775538391) (lf 136905775538391)) (node (lf 3195235) (lf 10335322138) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1171471) (lf 89620398456856) (lf 1099005860212703268) (lf 1171471)) (node (lf 3825639449) (lf 7527046284777389129752) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 111061479538708) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663423) (lf 1071934784022282254) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 972878685320454294) (lf 136350381572126) (lf 129755660517446) (lf 972878685320454294)) (node (lf 17114325179) (lf 7379535384781250838556) (lf 17114325179) (lf 17114325179)) (node (lf 16443580645) (lf 137449758998610) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 15972810772) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681179164706) (lf 900827139937992756) (lf 111056177938500) (lf 1315079681179164706)) (node (lf 1044953874296258696) (lf 6863008542915004121128) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139654084812974) (lf 891787497707978760) (lf 139654084812974) (lf 139654084812974)) (node (lf 3522881) (lf 111060741341206) (lf 3522881) (lf 3522881))) (node (node (lf 7583703085) (lf 1117012565295038554) (lf 7583703085) (lf 7583703085)) (node (lf 1712273) (lf 7379535397975390371892) (lf 1712273) (lf 1712273)) (node (lf 113643749955258445145505848) (lf 9395798028) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3408241) (lf 909811792090791962) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 40133852274697) (lf 3219847) (lf 130849265991716) (lf 40133852274697)) (node (lf 31339638579237) (lf 8043483056850111528976) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470487) (lf 8043744286519220420662) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979451) (lf 78070828662798) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 79724190736521) (lf 1116982327987077144) (lf 5503483942) (lf 79724190736521)) (node (lf 67624193450011) (lf 9371783742546483036184) (lf 67624193450011) (lf 67624193450011)) (node (lf 761933) (lf 1318948) (lf 761933) (lf 761933)) (node (lf 1056895) (lf 10066509844) (lf 1056895) (lf 1056895))) (node (node (lf 119857237680274) (lf 1080956280485314600) (lf 134155988795496) (lf 119857237680274)) (node (lf 1548465) (lf 963862685005709342) (lf 1548465) (lf 1548465)) (node (lf 1117024664621449384) (lf 8559928836122088685576) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178789) (lf 108857154650132) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289417) (lf 981884785264377910) (lf 1071965570347974726) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 6715425585324827770924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846332147) (lf 891787497708077064) (lf 16846332147) (lf 16846332147)) (node (lf 3457357) (lf 1071939182068793366) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294652559497) (lf 3539327) (lf 111055640870948) (lf 900812294652559497)) (node (lf 16376103093) (lf 6715425569931664982032) (lf 16376103093) (lf 16376103093)) (node (lf 1108007568621101206) (lf 9298077857433082495048) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1144052860663513274) (lf 78068681326606) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1237015) (lf 918823944650850332) (lf 137447141425190) (lf 1237015)) (node (lf 4094074909) (lf 1080949679992324124) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1056836) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 2550431764) (lf 3293443) (lf 3293443))) (node (node (lf 103364831715482) (lf 963864889196724268) (lf 127550328700978) (lf 103364831715482)) (node (lf 1630279) (lf 900822184887795742) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 82472499068936) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391789) (lf 1071986461069115412) (lf 3391789) (lf 3391789))) (node (node (lf 103365905588364) (lf 1144016570873266234) (lf 1099009158747635794) (lf 103365905588364)) (node (lf 14027382927) (lf 8043618180232095678508) (lf 14027382927) (lf 14027382927)) (node (lf 1117027414004498612) (lf 8707908112678497615880) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3440987) (lf 9224480004834669281302) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112709673787525) (lf 900809545336029200) (lf 1098987168514752548) (lf 112709673787525)) (node (lf 135802505322647) (lf 837753097467183128) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 10805673996) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 137448483930126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 102265520603166) (lf 13288128580) (lf 1253401)) (node (lf 4228341815) (lf 8043564128240474112028) (lf 4228341815) (lf 4228341815)) (node (lf 1777825) (lf 108860308766788) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 129749620146196) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 963865988708352046) (lf 135247849734194) (lf 270365)) (node (lf 99135164195684672269221896) (lf 6641602578033813061672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135037413527748780) (lf 74771354386440) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3424567) (lf 10066640918) (lf 3424567) (lf 3424567))) (node (node (lf 130854635831471) (lf 1117004868713644108) (lf 130854635831471) (lf 130854635831471)) (node (lf 1071978771065127054) (lf 7527082325669036064814) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136905775308983) (lf 1098955282677137420) (lf 136905775308983) (lf 136905775308983)) (node (lf 3342691) (lf 127553684439066) (lf 3342691) (lf 3342691)))) (node (node (node (lf 25840603750411) (lf 878296495538143256) (lf 557094) (lf 25840603750411)) (node (lf 8120639513) (lf 7527055291976643887128) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 130852689133588) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747966) (lf 9076689875064563744782) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 17044376608779) (lf 878296496611885096) (lf 137452242026566) (lf 17044376608779)) (node (lf 1144019321196298414) (lf 8855274910680699322396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642313) (lf 1126029660020228204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 4563812372) (lf 3490073) (lf 3490073))) (node (node (lf 1324083581899038754) (lf 963877534721294388) (lf 130849266352196) (lf 1324083581899038754)) (node (lf 58829040082955) (lf 7379535391378320605224) (lf 58829040082955) (lf 58829040082955)) (node (lf 111225898279995991998988336) (lf 1062924286098194440) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293509) (lf 130851950936086) (lf 3293509) (lf 3293509))) (node (node (lf 11879702701) (lf 1144034165206794330) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7896107282434980642868) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554745) (lf 127552744914956) (lf 136905775554745) (lf 136905775554745)) (node (lf 3506545) (lf 1098962979258925082) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1188989886728896521) (lf 3391869) (lf 557092) (lf 1188989886728896521)) (node (lf 64324987412517) (lf 6641584550441164013584) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641372183) (lf 8043681238323460374586) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 82472901722126) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114910844559497) (lf 85766403506204) (lf 134148203773990) (lf 114910844559497)) (node (lf 138001394393243) (lf 9371846792941266337816) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 5503221793) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 82468875190292) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 1144021519011135528) (lf 134156257230956) (lf 1286173)) (node (lf 1515681) (lf 837764092583575582) (lf 1515681) (lf 1515681)) (node (lf 7449976939) (lf 9126969352) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 111056177938452) (lf 3309861) (lf 3309861))) (node (node (lf 127555161366664) (lf 1135007172595253302) (lf 8781695123058330501190) (lf 127555161366664)) (node (lf 130306155323595) (lf 7896017206044386557996) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867061) (lf 74772294172680) (lf 68727597867061) (lf 68727597867061)) (node (lf 3227987) (lf 891795195094941718) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1812062219) (lf 734170311808974864) (lf 134148203626532) (lf 1812062219)) (node (lf 31339772796951) (lf 7896107262643771342864) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 134151224172660) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1098956382188912654) (lf 2072701) (lf 2072701))) (node (node (lf 47832447049751) (lf 981891931620196380) (lf 1099009158747635750) (lf 47832447049751)) (node (lf 8389107741) (lf 6862945485923151052828) (lf 8389107741) (lf 8389107741)) (node (lf 778321) (lf 13557309514) (lf 778321) (lf 778321)) (node (lf 3449251) (lf 108856349065236) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870935) (lf 1080958479508570156) (lf 135247849619506) (lf 34636696870935)) (node (lf 179226167271490) (lf 1080966172666970142) (lf 179226167271490) (lf 179226167271490)) (node (lf 139104396091621) (lf 675614716399370248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 693636808537489430) (lf 3359023) (lf 3359023))) (node (node (lf 1062952877965025420) (lf 963880284506996808) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13624729743) (lf 7896107278036934131756) (lf 13624729743) (lf 13624729743)) (node (lf 69827109511255) (lf 9224416946743304585224) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375457) (lf 1125984577425539098) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479093893) (lf 963859940119330832) (lf 127550328815652) (lf 112710479093893)) (node (lf 135252279746710) (lf 6715371531134182948888) (lf 135252279746710) (lf 135252279746710)) (node (lf 16711884953) (lf 10805690382) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 1044913185855258638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210760) (lf 109964249595934) (lf 15838576708) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 7896017197248293535772) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 134148203773985) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 137447141064724) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 1080959579020197934) (lf 1099008059235991602) (lf 1319065)) (node (lf 128107668906183) (lf 9371720700947792756776) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574767) (lf 1044909887320260616) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506491) (lf 1044917583901671446) (lf 3506491) (lf 3506491))) (node (node (lf 130854635823246) (lf 981902379597906006) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965261) (lf 9371783754641110941742) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371822262) (lf 693631312992616460) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3342697) (lf 135250265948186) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11678122127) (lf 819744752580083736) (lf 15570108454) (lf 11678122127)) (node (lf 16711622839) (lf 7527082313574408159256) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 135248588226580) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889967) (lf 9002920913168100835342) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029725442059) (lf 819747502097350696) (lf 130855440597066) (lf 50029725442059)) (node (lf 1056831) (lf 8043681221830785957916) (lf 1056831) (lf 1056831)) (node (lf 1621361844068098120) (lf 630578715964833800) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375389) (lf 127550328553492) (lf 3375389) (lf 3375389))) (node (node (lf 26940786663461) (lf 1116991674574110772) (lf 1071984262045827140) (lf 26940786663461)) (node (lf 99740291233316286277107722) (lf 8043681228427855724584) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107217) (lf 9127215112) (lf 132507192107217) (lf 132507192107217)) (node (lf 3260743) (lf 82467935895574) (lf 3260743) (lf 3260743))) (node (node (lf 11879686313) (lf 1135043456478969976) (lf 11879686313) (lf 11879686313)) (node (lf 5973368901) (lf 8043744285419708792884) (lf 5973368901) (lf 5973368901)) (node (lf 136905641238745) (lf 137448349712396) (lf 136905641238745) (lf 136905641238745)) (node (lf 3252619) (lf 891797394118197274) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p40247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df419dc3290675483628f91eca4030ca490691bea3cb0ca490891be8fcf1ffc3f347cf8f9e48028ecc16723c9474605480d4a3970ca48e847d38fa60ff261bc72502f11f5e3eb84dc97a32edc30b8bd08fa31f448ec4c3582ca485a5dec4dd23960cea36bcc37177a14d461a46af827a01ec00086af0dad4b8e0ab80af04e60382970c01703da013495252df8402028a96ec4b50d294b6e25c843286df0fe410480a486db0db426a836ea5b30b4c331525587d24952385c14f0e1620b436c86ff01220c0c09745798d3a15e296bc3f701454b5635082850b5a182a09dc15d02754b4e15f8650a5a34a4c37752cf88aa12dc1f584daa59b14342878032873b0ccc1ee839ca52f133494b81509fd7041c30c820d1fd50d5e224833306ad4b2e0ab82b1020204b2964c44701760372963c15b009e127c09852c582ae0aec0268130a5871a6424c85a30ca53be610f82251df14b0613b84530dbf133436f80dc8f171164077472d8e5a05e2371c6e30ee21e2a95fc0af09364a4295ec7f70dc31f2437052bb83ea0f9c04852b98b2a4ade27784eaa537128494d8b110ca54ad60ac827708a6037495085f0a563128415f8653025a2c4641387078f921c1a55ec59509d51c5638a8b1115fa041c55e4715a5622d1407d8c328d8b1b1438a52b389f209d490dd21b0af54ac608080f916a94ab60ab92aca55f112c0ab8277015e4ab6070870102594aae138815708a602b406e52a982b21284056929a8e631fd4398529182b24a42953c30b01be1da4379c80d0de548e63b4830a86370c6c91c5269a4d20c2a952c15901c20254951c6f3101a1b723aac82d0ea94926924812ea543204437bc7c90ded4a7e0f4857aa53b032c915529b857e04c293fc59f24fd4a6626680910d821f1294bd2930f7d4a5626686df8de620343e146c18d821b7a949c82d0e154a46070870102614a3e2e587490ffb205c3fe528d8a2a0672945c6c50dc54a263ac880686730ce48e584dca4731a8c35085b4a387055c91c47cd8f9a1372190c4dd23860df218dc321063608ba380c70110421bc23f9c6c10fe54a1e00781be8f0f203c2ddc7f50f0d16d62dd84df0b694a16007800c8e6b1b1439a528381520032940c1f507ce15ea93fc2b90ca549f615f84a10be2194c93dc809103f208440f5279881a1e9c40452778e3e1dde3de8776a4eb15640ed46f98d8a1be2905c3350ee713743b988150f991e86195804106f91ace1fe80010f421fa435946c7902a1b1a396c72d24160cf2939c69f0976136a938c50f0c1d49be24a84a524cd49b60ff819a95a349b415982af15a149b656382bd15f549ae18585ef24d31afc3b45267a49204c2932c2cb026f057409b47c7899a1f1c20752638d2e123c30f925f899a497c33c5261899a488492fc82b0f7d495e0ae9256a4bb057416282eb0649496e18e830f03a949662cb84eaa4af12cc26d45938d4a164a92ac38307a11d9e3b3830aa4a715cc2b15069a0d20c2a928c32f0019493e2b783d69dbb091c76e524d90561bfa925c5990bb92e3e36287ca90171a5c34d8b8e8d7f1afc4055249899a1c0441087c0a463123c924412ba46204aa39bc8210e6d49262529248844f0b5c113524988820fec266840b0f8f1f043d3c8210f4d1b0e36187c70999491e82c841b20cd491626783d0a4871cec3ccc7c90f31490613285c506164884834c765105720b441546e7902e1b9a82ed06908e64172113c2ad04ca08341859241044d1d464108750a4831d444108766a47f116c30646fb8ffe1bea91ec5130c1d48ee0ff82c9036d48e6098822d0e061d4e4068752a46f16642755235859208c2919c4ed09d503ae0af80eaa4631c1c18586c30ed948be17582a2a45b148c77640f182be1174078522b82be03c23cfc7910f3d48a639392278ffe1b5a33ec697095619f2912c67f0bc51d664168758a4471e5c3fa8704a4431a5c33e521f90421c0290ec69d0af2486e18587f30fea1daa90cc4cd0f6a20b43df47ad905a1eb23f1c8150fc5485e3928176a42b1f3c26e46e98fd21ba2909c00f075948463a5833a8f031ef43c0520f8e2e1c8a35ec6bd0e594836396833f24171af43c146ad8d5a0ca43be833ea3e70cb490246d5902e1b520bdc16523e605ea8e7c165239d1d2e3c087bd0e551ad63a586b524131acc0005207865a1064902c33f07fa480e3be88170f391e463ff87908d531dcc35486a78d4e00028f7c16523dd480628f84dc8e431af439051d5800247540b846e5902a1b928fcc16523f147fe124841923f51e8e3de87a28fa713743e991fd8fd21e82392c4dd0e4a205c3e751fb865a0ff410987a30f7a1d328fcc1c902f547de0c28178a3eb059412491e589ba479410951f38e4a1ab43a48212a3e347043a451ef8492084a8f6c7d309b947ae3a38717902a1c5a8f4c32b0a461ac28e1d1c30f21479e26e821123cb1f4c8f1c7e90e951abe3ff86aea38f471c1c051e186560e341bf46b186fe1e4435891df8d5e00028e3d1c70f2147768e4878ea3b720543b951d9865613728ebc17b239b473439246b989ba1f5435bc6b90d6e00028eac717102a1a9a8e9c12100a9474619f91cf8efa473635686ab8d5600028e5c7cf2393205c3be51c78d6247163e884dca3871ffc3e851c1902e1c928dfc16502f5083e0b3820ea37b0f8c0f984fb0af1) (ReplayFast.packedGroup 6 0x4e1e1249200a70b053c04986c10e214e0e0c28176a70303bc018537f844a05ba907d20f02ed1f7e0bb86bd0fbd333e19586b0997313c4275431b99720c6c667537d827a01ea9bdc7810675331e1c383349973331c65c53798e3e05b29bbc74d0425189640c8624a6eb07240bb5373807e1ada9b8c52702ca00f41c7837ca6df245c48e855f11f14db640f876aa6d74a0495e92baa6d3059c26e536788e20ff29b2c3830909331e2018cc6a6c7091c8ec455b8ab613729b0c16d26bf1c648e081788f1f47340bc477d8efa1e3a9aec01f06761b343c1535b86964d6619d920b8f221dea337c34b241517a60fa83e7057e12840ab88270fee194432985770af617a4337830aa6af15b434a535584fe18329a9c3450a314d46178934f84fa096a9a6c5e50b914d2e3d183fca693106419f4c8789760f3a642cc87190a0c929a3c81f0ecd4d161248178a6871ec43af534187da164a99fc24b04254cf62c983170cc94cee90486fd02154ce6124820ea66f0fcc2c953358406163a999c8010e514cc632484930edd4cbe1a68d4ea62f107498b532d88320cf2995d0690cf54ca6208833ea64f18f431a82c70cc94c960078034a64709fc305531fa63e019a130c99304bf0984187825ea6430d2c19a531f859e06e298ec2491a711f4628c85150512182a3c8d1db06691aa6354833486fb0df43c887d0a6370fb42c753198ae6140a95bc597256d4c5e12780c4a62b09dc3b753138492172a988c18302d94c3e12791bea61b1c4c185530b8dd2030a984c6bf10610936389875e84830934120876e86430cac1c68320a60f115c3055305a3fa49ba981c21f041d4c0612d92ff84fa033a97ec5c909fa05e297dc34b06794be694f867aa5ef025c0194d4d86aa35328eec37d23ba0cfa97ac6b725e71d3410752e1853e4b82971c5970c7a18ec343865706494b861508324a5bb189c27552d985a604ea969c809103e193a964c419083a3d32960c403080e3af295fd051080a3b2295ac18d02d94ace239834308220e043cf926ea3d7083c8f58170a5634854957c7fd0b914a7e3618834a53718fc2b8853aa4ff0cbc941527d87220df2938c38d066949be23983fca4cf15dc931c7f30f7d1c2e0ab870aa4830b8c920523d83e64aca8ffc15724cd04ae0ab812aa387055c937482d85ba498a410c3e525c1205e0ac92c0902b055c94d480d856e470a3ffc69924f91fee0b291fe8feb113495f47e989364aba3f2c15725611f8622692e28fb71a6c95a435787ba0d5a3ecc15925910e7624b839c8fab1a6496947c98d3649fa3dec69d253d1a8e35192708f7309ec12c47718d4648f22f8c69b0be117be34d85ee8bd71a6c2f5412f82ae04ba096c157025904c60ab81308cf31a5c33c467b8d2e19ea33ac6970ce919de34b8676811b056c046408f82b6023a19ac327066917b634d85ec8c9b1a64326416d82c605b219ec329067905be0b1816e82d7058c0b5409582b60252048c15b012115d634e85748af71a742bd40e182b2038206ec15901b9036e0ac80da81bf056406f464f8d32193a329c6990ca5192e34c864a8ca31a64328437d86560df21bfc32b06fd0dee195837a87030cac1c045778d3a15da3b0c7710ec11cf63b8873c8e131dc438447b18f921ee23c4c7c90f611d8e3e487888e271f2438940018ec600023a7c7630e9d1bb63b186ec8d9b1d8c36646eb8f7a1baa365c7bd0d9514ae3fa852a8d771fd435d47978fea1e5a3a1c7f50e851ce63fa87388f5f20343d747a9901a1ea23c2c80d0f091d5e40687568f2b20843ca475b90421d6a022c82d00891ed641687b48f971fa43fd46fd8fd21bf23e2c7ff0fc91b4e3ff86d28f87205c3ed46c9902e1b223e0c8150fb114ae3f0852a89bb1f5426e44cd8f9613323dfc7c509991db63e184cc8ed71f0426646d18f7e1332185c76d06151b3e3b5830a808b1b3c02246bb8da20112000c6bb00010ff619683fc829705540a5414d82aa05320a7c155029d05260aa81488127056c049421182ce08420bcc16502f105d60b2817482ef05940bb433f86520cfa0a8c15502a148162929204a4ab12cc92a469f8d3e4b7291fc6a3247d1a8635092d8a5bf058496f52d782c24b5a3c5c15f0f154b0e15c92c2a577056c95d52cb892a4b2a940c69d25014bc6140926ca37b0fc41d446a5850248d2053c161014d02860b080a0814b058405240a382c2028a09ac15d026904e60ae81388b231a942c8458f8d4a163a2c6c6a50b192e3e34e91bc86870cbc1a140f382be03ca076c15f01d903be0af80ee870b0cc41c246658d421992307c6a30c1d1a5634f86948c1b1a8c306460b8d46182a304c6a30c11181e35186068d271a7c34946918d3e1a42347c69f0d1d198e35086628cc31a84330465f8d42197a32ec6a10cb90dbe0b0836e8ed3064c18587690e5f2034397476f861613345c7876e8ecb1d9418552ef86161dc43b752ed812e01a2975c0a9023947de0b291f6a5d314a429090fca40b147c89143d98652106490243d3839241e20efc3d909a20f4a0ecc1d90622077a8f4c043071a47a2396c3290e591cfe416873ea5cf472438c472d82ca1cb28fdc16723f548162389204a42f059c90b52e5801e4a0a90bc21f02d51abe01f86aea423179c2e448018fd220020b8c16302e120663f488188427059c109477d902e)) (q (ReplayFast.packedGroup 6 0x2d445a98a1d271e2d3aa53c16102a605740af8af5161e2c3450b8a4f16160a4c14b938f8d3209dc22981f507ce4bbc5e8c8130ff217b43208576901f184426983130c261a442de869302ba13d45e8880f253f2c3407c8b50901f29642de827708a617bc40787f30ab2058494f80f9143a517c2b38b4ea53f15640b0815d142e517c2b38b0a99cb03e42508b5294b305740af8a5901f2293a5eec69b04ee114c9ce85ee97a315640b0815f147a2a54617827708a617bc40787f328be159c616461386321844331816102ba136438a949f293a28f4a53861303da07d40f38bd1185a2f742b593348c27057457a83190c22198c61884a1057e2cf425782e902be2a540b08a3d0d2e054c26c8323253e0c2c9778837102648842de94ab185a164c27a8613185e143460f83e508a21dba309c15d15ea0c643088663186212843098b3d095e057c54a8161147a26b434b8cb102a616fc2298c290d8617c41f28641183e4e3c1a08ce4a957054c97787f902be2a540b08a3d09ae0c7c1f3945f0ede13d4229860d185d4a7e59e84af05d2057c54a8161147a1a5c26b831f02a609cc134827716f2302c61794a9185a0f9ca55860d0b7a175c9108c2908824a7aa55c4f50a2615e460f87f708a21b0aa54c4d90646143c2c954a786321844331815d0e2a527ca4e84d9064615642c78c2d0abe2f74a52c3230626075aa51c6c10d9d528605c8269261a0542a4fc15d0c3e185c9e3549d82ba185457dcafb1685526ea48933b8f060cea95fd2c1257d32ae25884349893055c0aa933a86730ca41a58338988b32ac6248185188932ae0c1818d19555266669821f1945525e95b8690a64b028c99280a4a92b00fc00054938f4a0ff2a48c1650001523e1f58342a91b0b241174cb98b2a32e2a45c2d103ee06daa44c5990c79521e1f48384a90b165c32a863aa9070d540c692b50a061f0c38c43818f260e02a40c1bb126551fe0018116a8fb16c414285b8a4a7147c3e64cc389660e1265ad1c50fce494a126c2db053a09340a74c67998632d42028c66a8f706bc0b6547982c2057c0078030a8ef0d140be851aa8eb136427584ed07591d2e3a5833aa8e704b40a692930dfd51c606e946f8de648e2a36c4af05d2053aa35c2bf0c9d4ece09793b3012151a627785f30a35519e05c8c828d6b1ad410954658e2e02c40b75463864e1ada0dec47507f906ee0dd83170379518601a802f08aa0fdc154545f83ea0f9c2bc545d865e0cc42b383ed079d4a8e27284e10b6216dc1668281054d10f613b845301be4a8c0494439887a133c21c545b865e0cc425b83d109aa10caa2cc32f08aa10caa2bc07505ca0542a2ac32f06620fac1e8545387c2125c3b65451865e1344267836887170e241c5876c834709ec0fc81a2a89f09dc2f6544d85e612e42ed8694a8970fb42c85449a85216441fc8032a88f195431b54458d8e007aa21c3ed0b1951061a69358a87f0e549ad543d8b3e3e22a1dc6630b7150e617a9356a86f18e4a1ac63d0b2e1992a19c2f30d2150c60fe8592a85f4db4327542d86aa0cd2a15c083003d50a61fa8590a84f0b8c3b75143a2860d3489b542588123b8298cc77b0f824c623aec43101a11ce639c875ca8470fa41ea5421804e03caa0fc16302ce4072a0ec5df0bc6115c307541b89761a4aa0cc6cd0ef14d5e25d9356a82f11c43cf54158a2606923cfc3810f3e0ff2a09c27f26aa183c2e88cb8a8230b140898136a81f07fc16182a69963059c658540d86820f42a05c41b23e55026a0383ed0b22077c104807ea80f0fb42b581fd0b2150161a585030676500e3c087dca803031419f86ed0f054ffe25b82a8a7fb19fc2ee53fb8006472436491c1067a00840bc841101ae08ec06851c78656471a9fcc165048e1e3a9fbc097001e4bb49fac067059e04da9f9c07d0add4fc613f93230c1e174491953ef8bae4c8a9f3c53527cd4fb622b860c8ee30a243b853eb8e6e06c2588c4a100a614e40978b110ca14fa6138859f0bd94f9e0f78576a7cb12e417985db0d214f8e168854d0cc54f8622f93df851603ca9eec209014d4f6e22a845d01a14f6622f80ee8a17142c27553d78b264f5633193d3a56e19929e8c45f0c1d4f3e2d484eaa79b138c28b52e380da019c10080a4a5c315f42a952cf9f0a100c7bf431b86364b8a92ec31b25c1495e18d92ce89b70c6c92b432586364972154c31b09b50a9e18d8324846f0a9c18682a8846b08dc18a8234a797003c07293b6a79307240bd53c7a7462d4a57dc0fb15f52f7e01c86b697bb2f745ef861517b549de93b816ea78b0c9c35c53c39236245c29a88f4a4bf12bc174925ea7830ba433d53bf895e0ba43b753bd865e13aa9ddd2150f864c629dcc82b0cf52c7e5818b4b01f23092552caa51642040458f53b7812e00c29dad2bb27671b0438253b184ee114c2f793af8af24eb63f9880e986f059461b53ab831605da9d4c579257a024a9d3c247041d4e9609b8066a74730c407c8b0ea6fb00fc9be52ed801e4bb2371c6e306b54e8638b816ea73f010c1c0539d8d7e1db29cdd1ed2733478c107539789f605b29cacb3b165e02f452b4b458c2a2d129c9c01725494e46017850b00611df63be87a0a71f16fc19c52b184964ac29c6c51f039230d29c5c13b022949260ab82bb00a649229c4c14d0d8a13329c2c1e72709) (q (ReplayFast.packedGroup 6 0x134c18f83130ba62c3e30694970c1508ce47388eb02ba0b5c16e8b35037f519c38a40fd846603e44738161143a23ac1588a5901160c7c0a9815d063203f458c801503e209cc5878715295e2d3c34e83e7187a0b5c59a946716a213e40df92a5012a02b436e8b2d0d7e17c42cd8238837f057418c8323008e01340df8aa4987b09cc0f88015061633243708c3ca95f136419194ad8ace163a587ca5904e6058407c8a1d03e20054158815309b20c8c34b82dd19924bbc1858121106e1b8404a84bf07ce19ec5a785590b1d03f611980f911ce058450e88eb14b2022c0a9815d06322c3c07e82fb04d209dc1378b3516a22cb4a548b4f07ce519c38a86710b7a175c5a684ab0cf220d43618ce519fb16b4332467182ba03e447588e728ce1c540b08a1d07ce0ac426b831f02a64b54306932319ca2d4c31c84f50b3633f43278825104e1fcc361867128bd519e26b84d3063e0c4c2ea860d292e4c8a07ec23301f2022c0ae80fd05b20b5c16e8b25166a1c54a52946728df0c7c189825aa8cf19fc668541589b20c8c2b4858e81fb08cc07c8161143a136419180fd03ce07d45928b4f0ad6163a07ec23301f229640b08a1d02a62c3c15892390de60c2c3708cf51692484c5a7870725de1eac41488e901fa32c418c94150cca166c24d9435815e4b1c354840ea82b08cc07c808b02ba0c641918ce516a61f54943c53503722a92909c4d9064614442c94cf5802e0f94666c0e1187b048404a4b0f8d3a1a6c5a794a916a1191e02383ac8467296418f816102a6057418c8323156a285c16d8233161e199432385ad15c20ab413780b1089a30f46648ac129522c2c0fa92390de603840098017282a2bfa664c01503e22c36a3780e08c8f0c640ae8233161e199455a82db14b213641918b0d0c8e164c5858cc9055e2b3c18c8323037133260ae8161142e07d422982770d36166c0a992ef102617c427c8cc91581332e009837099930c7c191819c990750d433147ad999a33242b98cca8c8f057418c86630cca22fc45d92b68c27134c18992b9292d08ce0ae8ab505b6058450b8a5909b218fc1598613161a09dc22987ad0c72191c27a823303da079c0fa8acf15ae2c2c2b493348467114c13b869902ba0c7c0a9831925de204c2f8859b0b3e08cc57046478c7e09dc22987ad0c721a640ae8161142e134c0a984d906460c4c2c98b0b03ea0f9c97788130c8e17bc90e85bd0ab21a52323c8290c7e18e404586470c9a179c67a88078b3218ea323c15d064613642c98b0b09ee2bfc4148813011614cc58f86470b3a193a323c45309ae134c26c83130c8e513c2de8695074e0ef41b447ad8d3205740b08a17156a022c269815309b20c8c1898cf70f5a1a4438a84af100e13d42c98b0b03ea15cc995480782ba2ad4257869902c2285c0a98807161607d41f392ef0ede204c32385f0900f057455a84af0d32058450b815309b20c8c2c785590cf620dc97781e70ad62b5a3d6c69902ba058450b808b02a613642de87ad09ea17bc403881310564bbc0f681e703ea2b3c56b8b0b266a15a42ac86770e291eb62de808b19ee1a640ae8161142e054c26c83230b2633c458581f509f214d49778ac1159e204c2f693e90b361a945704613856618fc0ae8ab505b6296404584d7063e136419186130c721c5467b87ad0b2618343078cf1161616f42cd85730cee20bc40f84990c9d1eb60458cf702ba058450b87ad161614cc29a8b1f159e1ecc6288017002a2bfc2898ac08f67058426c815f0f66144c909802e8f67058418c832302be4a1c01847ad82ba058450b815f295214345608641806e005462846138c7e135c269831f0626184c348860b0b2e18ea309c15d156a29640af85d50ba62bac069946685271d54128408b89a60574189815f0c22184c34882930baa174c069808b0c8229643d680f916122bac05f8c828f5b057c0698b35169a02f4641464182be034c18c86110cc605840a9815d09b20c8c59e8a3d18622bd454a8c2918161a6425082bf017e111c256826905c232243208c8d0be6164c61681f507ce1dba045c61109a60c4c34885bd0d260c64331815302be119c23a846f05fe203c57d8699011603ec52393951676111c322c76d0c871ebc211408b8d32057c069816102a605745568a1515ca2bcc05c826905c2111c2118c890f661eb432286f90eca1b4404580de85ff057432142938c260c64308866302ba0a4c17f8643820e040430c8aba85ff184426983130d2216f4349816102ba52ac17f8643148e03ec50a83e70ace2bda321c80f08a609dc18c86110cc62bec34c846f08ce05840a9815d09b20c8c5ee86c309ea20442c985ed0c861dbc5e880fb142a07d457b4bd182c2286c0fa8b3e85ff0c64308866315f6203c26983130d26156434885bd17a20bfaa55c15d168203ec57c4afb82ba2bea5e8c16102ba291c07d82e5142a2b541f3856915ed291e0b08a1b07ce159c59f480f82ba057c52380fb14ad0bfe17e82fb05fe11bc233815302ba1364191845317ba1b0c27a88110fee164c2f686410aee2cfc07d8af68527184426983130c261a4c2ac86910b7a0c64331816102a61364191815f101e164ca538293167a28f46188a95185e30b434c82bf04ee114c0fa83e717a24a2c37c92ef028604fc9c7d2bb02420372149c16102a60a4c14b8a5901f2) (ReplayFast.packedGroup 6 0x15ac3238715154e2ae416e81e704ee4caa07fc0fd011605840a9815d06321364191880f02ea236c5568a1b11ae184c32094ab04ee03fc25f83e7167e163ca57856b27ae156438a8b2315f60b9c0f382bf265503fe07e880f0c8252ac22982770c2605740ba8aad092a058450d808b02a61364191878f0e2a129c36184cd106a4a2c37c80ff0b1e156433d82fd19ea322459b801524262c5207fc0fd101e1904a55845302a605740ba8aad092a184c3c78715094e1b0c3fb8827106a03fc0b08a1b11b2022c6588319167e1adc64185e90ab2321433d86750cc60be42f3864f15f5320e2ad945e8bd305840ba8a1b01fa203c0ae8aad0c8252ac2298613092a054c3c78715094e2cfc361808b0632320c0ae871515f618e42f4857319f11ece29186b88f1f184c07e880f0c8252ac229815d02ea2ab424a81530f66133437c928b04ee058450d84d709b252bc5e8878f19ea2cdc6448c8b80260dca644c6f9251633323d9c0fd0c8252ac0ae8175155a1254407808b06320c8c252846d08d62ceca578b3f0f1e1ecc5a18b0f0cc633dc9438afa961f19fc5874b4386820ef459b84f719d52c3e26b84d308651ece22988d702ba2ab446d84d306320c4c34a86930b7a176431d84eb0cca16bc2cd8b29289e02b493c478f89ea05d407e880f0c8252ac229827702ba2ab424a88d711b6022c9ea8afb057e52cc2cd859f0c922ca2320c61302ea235c46d80fd02ba1e3c3d98641094a129c59d8b510e29184e0ba88d711b6057418c84d906461a7434b8699167e1c545a185930c2619923d9c0fd089a203a323c4d90646191a3c7c1611436136419183e707ca2cfc59b86478a1a164a320c0fd02ba05d4556849502c2286c407815309b20c8c361876b099a209c90f87a725161be43208b3f0b2652a42868b15166e07c41398cf48c8303f40ae8175155a03fc24a81611436203c045831909b207d4320859b0cca2bec3ea85331672192459486472551192618f8319047119060b08a1b02ba2ab446c8cb1063251ac5a186650b5a2ca413782b719ea50d20bac3190f1e320c587816102ba03f407d8a150c822bdc1f381f50f1e1c5434b81750952203c045815315f618e42498cf719f214d42998573158e2bc467887b3295609dc229876f0d86192440885f08f6705840ae8a150f66314400b801515de144c55f4b0f82c2057407e80fb142a190457b83e70f1e1c5434b81750952203c04583190ab219ec6428663161e2bea642c319286d2c3e41a815309262bce22686c28c8305743c787150d2e05d40b080fd01f6285445988af0952203c04584d90646057c2c785930ab213d49ea867b15f618e4418883719ee1afc57994ab295214343208abe95e705840ae8a1502a609dc22985f10c924bbc0f3856b15a91e3e0ae80fd01f61364191878f295a2bda3c7c17502ba03f407d88b3115e203c04584d709a60c7c189815f190a2bcc3c794ab28ce2d4457280d30172323c33f8b0e8f1f15640b0815d01f6285456a807507ce07d434e88b1020a12a44078cb102a6114c24786c30da21d143fb9293039e15e4a2b84f901721e3a579c0fd02ea134c1898af2990b05d407e84d3062615b4579c6950b7a2bcca55848f01fa203c229827702c2057407d8a1507ce07d434e81750952054c18c83230ede1b0c40885ed0b3619940dc8ad095e7134c189869502c2057407d8a1507ce07d434e88b3115e12a4407831f02a60c64191815f28ce2d4457280d315e602e41348c89088e322c2b98c850be61994646933115f505d60b0815d01fa03ec50a88b3116222bc082880f011632c417e82e9028604fc17282e10e2a2b54572941528ce2bdca5583e7087a005435b872b02ea5294656867f28dd03f60ae80fd167a525c6168cfd05d20b9438a941517b533f60ae80fd15ea2cf44d789ab09b20c8ca4b8c2d0b1e164c9ea93a3057e15640af8a9519fa30bc13b93d302c228f40458153295e1c54257867b106e4bbc0f3856b17b54f0625793c0a9674b4c2f853d586324f52a4bc15f01fa2a5467e8c2f08a609dc9e9815d15ea058451e8b3d02a60c6419181f507ce4e3c9d18665292e051c15d81b9176d525e4d589af02be2a540b08a3d167a05741748143027e0b941708715087a2f6c6058613002600540d18b78828f051c1f381f50ede0c2c09281290dc21bdc95d813d01b9051e0fa8146a71f07d42298277057e525c0a3c147028a050418586e10dee4e3aa4bc2bf09420f9c0fa845304ee1dbc2668143027e4a2c95d8121102d33f69e980fd135626bc0af8a9502ba2bd40b08a3d167a022c26b831f02a60c6467e949704e609a41378b7918162fcca549467185a1c541f384af296619943058771274616f460f84a108a2497aa59c15f152a057457a8b3d02a6166c2d693a3093650be226942ea7a703f44d589af167a022c0ae831909b20c8c34e8699188230b49d193d30b25525e07e94b519fa525c0af8a9502ba2bd40b08a3d02a60c2c37b94b316f200543f054b381fa52d467e949702c228f4a5494b307ce30b2a5ac9ab135e2cf40ae82e905c21c54a338c0a99fb057407e8af5167a0c6415b82bf17e633f49d154b382be2a540ae8af5167a054c18586f709361134057876f02820372a58c6f70dc2114467a549782c228f40f881f516f252a461640fd94b2113407e4b5189ae)))) (q (q (ReplayFast.packedGroup 6 0x52d427a92810fee1fe43f986e125de32341348b79165e1dc4a338c1f0e2a114425787be815b03dc0b08a3d02be2a5402a85450a9a30b4612804f093e048c38281310c9202b45f9412382c228f41f381f500aa14b426984d90d821e5c3f992bb073615dc03783750ab20f5207bc08b167a03dc0b08a3d02be2a5402a830106060aec09382b702460afc5db8bf31862151461685a9002a05ac5bc859b0d4916a60b08a3d07ce057c54a844d254905ae5f98161147a057c54a89ab135e26b4658831f0646004c00a801716f2307c35b871f034a05ac28585a91941324632983e126d932060fa83e7243531be0ae8161142e2bd4045805503da07d45678545148131ae0af815d149e16a457080b118d5314e2698313157a1a42627c54329392d3e1f3926325011eae1f0804f0ed61e541cd408982ba022c02a94850c9a103407d88db11ae31d438a84a70d2e058450d8495101e166c0a985ad16521134057826f01111036045864d101e0154a42859b0a5a05840a9815d115e22cc50a8aad18ea12a438a8697169e16b456c848f089a09bc0588089990211dc23a8c6f081a18643d587a718a61be43b5808901c12d3e0ae8aad05d212a40b08a15101e135c18f815f15f65274249864b103a209441587f30cf219ec2de85590c1a13d49408af70a1e14346278abe8c9b0154a42859b011614b426b831f02c205740af8101020e284c44e88a1148a31d438a861f094e0b745a78abb0566193440e882510561fcc33c867b0b7a156430684f525022adc287850d189e2a8a5a7c15f02ba29142d68aa9161702c46404a4182ba2c2c07c8b4e8cd3057404584d306261a4438a84d7063e183452c805502c2057c2be850f0a1a00dc6488669002a006c5204c9182ba2b0407c8b1898a32af46284c8d802a09cc04a812725dd314626b831f0c1a058451e815f152a01542be850f0a1a2de4627c037002a19a66288c4f0cd2312a63ac4d3062632e43484c2f811631d46174c8b811605749e34c8585ba19e2641d1f102f131de07c8ae098eb057494f4b2f811605746058b2f01f62b925aac249131515262a492dc968b13b42be923311b2189c2a74b0f8ec220a246cc57d0add227e0fa85768f5b07d41f392668f1f114c98a46478cd2172a30cc3a3070916be00b8bb08a1309cc664417589de17cc28a411989de17cc28b40ff84ee114c93540fd81fa186430b8b5481fb2d1459e408b82ba0464648405582ba046464884d7063e05840a9815d0632057c04580fd01fe041c0808a45142605d455b869d03ea0f9c2d785090ab2015438a8c8505ba198c33d8abb105e20cc41584930566207c3f986d10c9e15e4229859b09ea183c55c40558a1215642d7815d01fa03fc08381610202284c0ba8ab707ce1a740a9864100aa517c309c7f70bcf123c361405581fa03fc08381010c8214242d7815d02c2284c0ba8ab707ce1a74084808b09ae0c7c0a9831909ea01542de867f0cc633dc55d8493056614d43b5876d154a207c35f864f0b36183c55c84f927d22a8c3528aa880ab13d40ae815f148a135c18f860d157209dc27b8aaf0bce123c320855902ba058450983e703ea1a74450815f148a227444f8cb102a60c643b687bf0de61b043f980e1012a15dc8ef86d300aa2aec332861301622aa202ad3e70a6601522f3c4d709b2322a284c5af02ba03f407f810702c204045098175156e0f9c0fa869d1142057c522889d0116135c18f83190bce199455d84930566191c38a863905ba33dc67c857319e21e3c223845108a62acc5578ab90c1614242e784ea8f1f057c0ae8a4509ae054c368876f105609a413b867915562ae42de93228c8f057407e80ff020e040418c866515760acc24985af02c2284c0ba8ab707ce1a740458153064619043b5881f250e1942320c15d1142057c522889d088e114c5598b511571179e2d7815d01fa03fc08381610202284c0ba8ab707ce1a740af8a450116054c2cd85e71576124c159942e8bcf166c2d7815d01fa03fc08381610202284c0ba8ab707ce1a740af8a4502a6179c2d68ab904ee114c247876d0d7e17c427a87ac8bcf0c6433185af02ba03f407f8107020205d455b943702ba2aa418c86630b2e058450983e71142057c522889d09a6054c18986950b7a13ac2d58ab9091e02c463a8bdd0ae631da2d7c0fd01fe041c0ae81011142057c522889d09a60c6418984a5094e2acc38a85e70d2a1a4c2ed85d9155613ac31d86650b5e2aa4058820d18d5179e0ae80fd01fe040408388a1113a0c642f382b3055a2aec55486650c2716bc9e745e781fe03f4083810102ba129c38a856d154e0b642ac815f148a228444e84a515662d4455c827702c2284c0ba8ab707ce07d444f81090116054c90e84f7155e0d045878ce7067a473c656417581fa057426c83230b1e05d425385670e2905d607e80ff020e04042f3817502ba228444e84d90646163c2c993d515760acc249869902c2284c0af8a450116135c18f81530d86209c327859b0c262abc00b859d157252a4305803718a219fc31c46138b360574450889d09b20c8c2c993d515760c7c18c86471572167c2f4c2391551179e0af815d148a11442298aaf0c8e2ae20bac0ff01fa041c080815d1142227426c83230b1e164c9ea8abb05661a642ac81611426057c522808b02a612fc1f28aaf295e) (q (ReplayFast.packedGroup 6 0x15434e86971882290438a8627052f14fc275423382be05740568a4f117622fc134826f15d62b84a33812483471aa4671416b82d61264645416b991605ac090c61109a60c4c0ae808b191602b457a86170e2a1a442de86930ab222ec45f805509ae0c7c0908cb9294e183c2e6923282d705740568af505661a640938ab505b6057c52788bb117e022c02a852d02a61944413882925de09a413b8aeb185e519c38a84af15e5049e0ae80ad15ea2ad416d815f149e058450b88bb117e022c02a852d09ae054c26484c307c20f9c58f8a410a8e150c6458ad10242194441492ef04e609a413b8ac115d630bc28794128243022c269815d0626184430b80f78e2a159c34940ad811601542968cb102c202b452c80f9143a23a4093816b01ee0bec14b82d9046630bc22984c1191633943ea8823104a1bcc36081a301c2037c09086af0119068e04580ad01f2058450e8a59024e05ac07b82fb00aa14b414b84c119ca322c3ea882729622d2441287f305b22c9416b8b350026005458c81a309ea14449408a408983022c0568a5901f2049c0b580f702ba0b7438a82d9164a0b5c59a8161143a0ac402a852d09a613642608a4107ce131c552854d1696013c24f86390fee1b843cc8091073601bc1ba856d07a918e60b08a1d07ce0c8c189889f0b5315640eb44c787ce01340d8873b0e6e1b843f780950af6004c00a84f503462c62260c161143a05742a18545169601ac0278c5682d7058404580ad01f2287402a815d0d3a1a645208b530a8615145a5806b009e30ea093c161011602b407c8a1d00aa134c0ae831303da079c0fa8aa5164a29042a28127028f15a4094c693100e1a52093c161011602b407c8a1d03ea290402a815d03da2a942a28c8b0c7203f466840f7811602b452c844d011602b407c88e711d6296402a852d02ba03dc134827704de2cd46178b2d28ce1c540928c8b19ca18e4a4f87d5104e2074415812709562d342eb86690ce22902093c161011602b407c8a1d02a61b0c1f38679148216f4334412589ae0c6496a85ad2912198207bc161011602b407c8a1d0562296402a852d09ae054c0ae84d90d9e4bbc3b3830b0f2e1fcc414921f0dee52c45a480f7187a049c094876f19ca127c0928b1f01c2150c0098a4106e613d46404129811602b407c8b1916920ac402a852d09b20c8c25e81290aee29042888591028e322c328856701f9051e0b0808b015a03e450e8a5900aa05742a28aa5015e4b12094c4bd00de022c05680f911ce23ac0b08a1d00aa14b4269815d09b20c4c2ac83d507ae0dd41a08b4d09561c5434986950b3218ec2a48b4b009e0e6a093c153015a0ac43b380f725de20a436787f30d82058404580f9143a015429684d302ba0c4c0948091097a01340278aa5163e15342a38c8b1482194444f861101fa156434940f782c2022c05680f9143a0ac402a852d02ba0f841f38b1f1482151c552804d27d502b60458055063e05840a9815d0626057c4d789ab167a2a5451e80f7024e05ac2608c2f0d36114c05684f1290a314c38a82e9095e051c61684c709ea501c5ed8cb903ce01d4a50825b165d04a6367876f0d8204a404840ad82be2a542608c2f08a61a6c0b580f702c228f459e89ab135e022c0a9815d063202b4616938f03ea0f9c0a38c3105d2050c09f82e505c2198438a843d17b62cbc3138013002a005c5bc8c1f0a16068a056cb3d135626bc045805509a6057426c8323062602b417482e50e2a2f6c2b4859102471a4c34a8599246502b60af8a95098230bc229869b02d6049c07b8161147a0154296815302ba136419184c709ea164405692ef024620a45db804d18b601ac2a18c8b0942194a056c15f152a130461784530d36049c07b8161147a2cf404580550a5a054c0ae81ed03ce2edc5ed80ad0a8e15a46458c250e2a128432983e1095e4db2263c69b0a5a1ffc2f88c311026151497781ed176d13060b5812701ee058451e815f152a022c02a852d09ae0c7c0a994b5098230fc30784f5190230b4351850d16f200dc00a8c4c8983022ca5a816b01ee058451e815f152a2cf44d589af00aa054c0ae84f1290a314c38a8697098230b4226814689830574045805509e226ac4d7948518a6314438a416b824e03dc0b08a3d02be2a5459e89ab135e022c02a852d02a60574184826904ee09bc5978c2f17e6519c38a84af02d616b464584a1089a02bc3298815104e013402786c3176e2c7c1f38547185905ae0af8a9504ee30bc1348b2f135626bc02a84d727e1049e0af8a95135626bc02a84d70b36049c1348277165e4fc4617412782be2a540578161147a049c5db81ed01ee057c54a808b02a605ac26384c108a64b146178707296a0c2a0b5c49b02c228f40af8a95024e2edc4108c1f009a07b42cd80f7167a022c26b8153258a4a443818707002a1bcc5bc80dd0ee204fc617869b0615049e2cd8161147a135c18f8319015a322c09181f103ea2de461686a3185e167c0934123815a322c2508161147a2cf402a852d09a613640918c2d0a8e30941f0804f02d61b043cb8091073601bc03a837517b615ac1ea416b82c228f402a80ad1916048c6168547184a013c0af8a95063e0c6438292a9024f08e45f9412389421a6407b8161147a057c54a8b3d135626bc04580550a5a135c18f815302ba4e3c1f38c2f0c1e) (ReplayFast.packedGroup 6 0x40450d88d714ae236c5a080d301121dc430786a3166e13d40908b3f17a2114434e92810fee52c43618269094e06fc597408981a602b404580db01f604045a088db11ae125402a852d02ba1364191859b09e2521462980890e2a2bec253949d057e194c40e882b01fa0bf45e8867b0a1e15642c840fd8b36036c04580ad020203ec5a0808915f60afc24a80550a5a194c41287f3103a20ac0ae84f1290a235c46d8c530e2a527425380d302c2286c26b831f01fa0bec33c85bd0c1a13d428781210af62cfa07ec59b01b6022c056810101f62d040448afb057e125402a852d0ca6209c06984f111b6057c52b88d702c2286c26b831f29622cdc289812681a702b404580db01f604045a0815f14ae058450d849500aa14b458a801501a6166c0448afb057e194c092882281a7022c05680db0202057c07d8a5702c2286c00a81f11682236c46b805509ae0c7c0ae860b0c1e04840a18095008e01340278aa516721534a3a8afb0b9a17442e7859901fa4e540698c8e8287058450d815f14ae005436e81258de61f82090c3e707ca2cfc2868b3681b702b404580550a5a135c18f816102ba051420681250c1e04840b5880f142a036c0a183e707ca2bdc2868aee828705840ae8a15157e00540f881dd0125036e0b0815d142a2afc00a81f104e62ab418f84d70c1e13d42968153063201bc09e8143087a2bdc34e928119021fdc3fc86f70e6a036c0ca8223047308e456c443d89a6058426c815f0a1a15f401b83d7188608ce218834283bb05840ae8a15157e00540f88aad09520c7c26b860f09ea054c0af86e125161fdc2bd8af70a1a00dc5778c3908a2123c266416b863e135c056840d0c1e13d409285bd011601540b0815d0632057c0838a13113a2284522816b154609cc0f8801504662adc286857d006e2abc6258c4d08a20f9421e8733032a064c0ee80930dba1bcc07082250bd107760ae8323062601bc0e481dd154d10f60ae816114260f940af8a4508a2134c26c86e10ec6024c1ad806f066e0f5a119c15d011602b408381611426015429681530d3a0f9c94087ed0fee20ac2f386410e2a187c6424121811602b40a2831f09ae103430784f500aa14b40ae81210ee210f4083889d114208ca21ec16102a605744078a15155a2bdc57784a90d3a0f9c94084510c2508ce18f84d7015a103430784f501160154296816102a605740af81071426291455b8aaf0d3a0f9c94084510fe605ac24787be82d702b4045815d094e129438a8b51156505160ae94ab020e2ae2092c0ad09ae0c7c206860a824302b426b831f02ba048457c840d0d450486056808b09ae0c7c0ae81071572193435140ad8116015426b831f02c2057405688bf11762bd450b812503da07c40fa8acf158229042a08121185e1a8c2878127957a1832090c0ad024a022c0ae8af502c2285c0fa8a41024e07c45608307156a057c527831308a6048406f80b701721ee45754121815a04946378c8b02ba058450b81ed159e01540458af503ea29042a38b03093a0c0c29686f1103e04843284141827a051494a80de824f05740b08a1703e22b040af8a4f063e0c8c009801715fe14440d2412582ba02b455a815f149e058450b8af5117622fc045831f06320c8c0b5812700de04f403a8ad7087a0504180828f055a2b840928c2f08a608cc06f8013002a005c5608aff034a08e4635850a84670574056812700de2ad40b08a1700ea2b5c21e8af501161c54260814505b61bbc41584c88283057404580ad02d6049c0378ab502c2285c03a8ad7087a1c5434b813d15ea0b6c0af8a4f02a605042638c2f046648e4379844d01bd131e2298277254d10f619183130ada076a0a0c4c102ba02b455a8161142e049c03a8ad701160514037816b15ea040c16d815f149e22f445d88bf19620c7c0a983230026005400b8ac115fe1adc0a08c2f0d3609dc3b2923910561afc21e84c9098e1c52264c323062649d433d44c182ba02b455a808b02d62bd408188bd117622fc02a8cb106321302093c16b02ba02b457a808b156a040c45e88bb117e01546588319024e1306308866109e2314c38a861d0d71049e0ae80ad15ea022c55a810302be293c0b08a17117a32c409380150d6e1c7c26082af02da325a260c15f02ba02b4527816b02c2285c09380151582005c57f8141185e09dc34d8af501162ad46588103117a1adc00982db117622fc18f815306460c2c3b292390e2620ac35f843d0982131e313850b034913060ae80ad15ea2ad416d815f149e022c18f815306261c54a4484af02a2528405b84c0887b057c0ae80ad149e2b0457f8141185e09dc22987dd15ea2ad416d88bd117622fc045805519620c64330859b09e2314c2f88715095e19ec2ad85028283057c0ae80ad149e015426b8771290a16b45858ae0824f05ac093815d015a2bd455a82db02c2285c02a84d7063e054c04986e1028210f4617860b04664b54a428ae118820ab4185443d82ba05840568a17024e2ad40af8a4f063e0c4c21e80b70172130612e8aea828305740b080ad142e049c04986d910561b8457a8ab505b6057c527808b0b7a1304617843d017202ec0a08aeb161219e42ed8714898305ac0ae80ad15ea2ad416d88bb117e01540a9823309820c2c15782ad159e2b842a581250b9a13aa260c15d015a2bd445d88bf0116))) (q (ReplayFast.packedGroup 6 0x9dc229816114261a6c02a852d02a60acc32892ef104e07d40f686c3156e2a941f085471561036e044808b015a034c080815f02ba041c522827708a60584509869b00aa14b40a9861f094e0b7406d8abb09260acc328882710521b0c97783e107ce07b45588ab70a8e2a9206dc0d305ba02b4253861f0112022c080815f02ba041c522827702c2284c34d80550a5a135c0a984d901b6124455885430a9a2adc55281f5055e320497784f509ee20dc55786790b7e0da41a08ab281b7015404580ad01a6040408380f705ba129c30f808902be057452284530d36054c06d8aaf0da220ac33c85bd0b7e2acc26b84d3068210ca07bc15d02c2284c1f083e71562150c55b40db81a60b7405684a70c3e0224045810102be05740838a4504ee114c0b08a130d360c7c0a98313002e0f9436884cd10561be433c80df0b7a170405b825d1555034e044869b015a022c02a852d02c2054c0ae880f08a609dc069859b09e2521406d80fb092a286c46b88db18a61c5425380f7002e0f9409381210d860c0c0f688270ca62a942a28afa81ef02b40ae808b00aa034c278948501b603ec46b88db18a61c54253816114361254044880f08a61a6c296815301ee1eac23b847319dd03de056808b01b603ec0ae805501a613c4a4288d711b6314c38a84a702c2286c24a8089101e09dc229869b0a5a2ce407b816b0243058450d8153167e2f441f3812081fb02bc070840f0f4e1bc207bcb3702c2286c229869b09ae13640098015162a04941b940db80aa034ca42808b015a203c658816102ba28544588aad020a036c00b80f70922119c0d140f7815a022c0ae8aad1962058450a880f01b6041445886b7002e005402a80d309e2521445788b318a61c5417484a90b36022413b84530d3614b40a980f701fa204440986c325de0f841f38af115ee151c2a18ad081fb1f7413b84530d3632c40a985f10a06156c3d640f782ba058450a808b015a203c06d801715de005455f81f515ee144407b40db82ba022c02a80d309e2521445788b318a61c540568aad0952058450a859b0112203c13b84530d3614b40a980db01fa2bdc091830303da2b1c2a3854515e2324457d412382ba054c4078161142a2ab425480fd15ee0ba40a283e10246313c57840fd83ea0f9c0a240db811601540699485015a119c66840d3815a123c0b0815d015a022c06980fb142a036c57b83e703ea12a4044880f04ee114c34d80550a5a054c0d28b4f099a2afc27a928b01ee050404940f7863e0c8c07e40db82c20574056808b01a603ec50a84a90112203c13b84530d3601542698153062606fc07b8abf01b61334361928b104e08e456381ed02862bc42a1813f15f62b4430886150ede1c5417286930ad22b5211cc1bf02ba14b418f83190a8a2bec3e48238828705840ae8a1509ae13640f68051012a004c00b8aef0a220dca09fc1bf0a5a05742a3854315a2194457d40db815a022c06980fb02ba03dc55f8161142a022440782770d3601541f083e515e22bbc2a38511158e036c0f6871505d2050c09140f780aa022c05680fb037e05840ae8a1509520224407827708a61a6c2698153062606941f08af10a862bec09f86110c2a03da09fc0fb02ba058450a8153101e12a40df81a507c22bc42a18afb0a8e2b4400a81f10a5a048c328813f1046077637980de837f0574249849115f6150c57841a5802a07c40a2c141099a4a2c049412382c2057450a852d02a6130c1f08af10a8e150c5688afb25de20a432840d38112022c056880f04ee01540b0815d14362ab40698b15002a048c0a283e107ce2ce459f816b8a8e2a9415d804d0fe9048e0698b1502c2286c04480ad01160154269831302460f841f38a4716722cfc34a86930a86201a091c80f02c2286c00a81f102ba2ab424a88db11ae09dc229869b0a5a054c18c8c8910521fe4266846f0faa2bec330862702462cfc91980da824713e494040d391b6235c0b08a1b011601540ae84d90646034c5e881ed03ce2a94591854716720f840a281230ad21642069c0ad02ba2ab424a816114360224045880f04ee114c34d80550a5a054c0698715094e049c59b8125028605141f083e716722cfc2a38543280e2a9457d8b23057619441739346828b022c056815d0e2a050c2538aad092a022440784530d36015429684d709a60c7c0a983190626057c36188270faa2bec3309489015e205c05b825d086e4e520a1c3190c221984a4e412582c2286c0a984f50a220492093c01707ca048664484cc81a702b40ae8aad092a236c46b816114360224045880f04ee114c34d80550a5a054c069812109ea048c092cb4f167d048e26983130afa048a090c15d155a058450d812101b62cfa090c31f02a60c8c1f384cd191203f600981a481a7236c46b808b015a203c04480550a5a134c18984bf08da11ac2528b3b01a6036c59f80fd0d2a1a4c67485d90c7615241c240fd82ba2ab40b08a1b04ee114c26b84d90ab22d0c44f87f70ff252c46448ccb166d036e26c83230ace1642069c4a5167612fc46d88d70a5a134c18984f501a615ec59f857d0d2a176491940d389ea11bc0ae8aad092a236c46b880f04ee114c29684d306320c4c3f787f1103e1afc3ea85ef15f616f4330854926ae2d1434a4089815a022c02a852d09ae0c7c0b0815302ba057c06d80fb092a) (q (ReplayFast.packedGroup 6 0x1c7478b91990812459238ec71d15a245aa38ec40715aa3c1a260c4c116460ca438e8f2b1f5e45548da91b70ff242ca38ec3290e3a3a7c77e8f271e522c7c769471d88124dfc89a90971f261c748f1878e96470ca481c8ec11e9e4194830901520c608843b144c1a57e0ca45918b251d4e3ce479d8edb1e06106c260824726152c9619484051f32462484f9185227a1fe628f87f896470ca420384031d363c3477b8f0f1d9e2c7e10f87638a3e1d8a58cc003070a04440334b158f5639c42038e1496172acc58580aa96231eac734481b8e9e206a585c09727ee2b5c584815f01ca0f0c4d64b0980064e423f6c46f0fd92bfe2018e9a8fcf106c19487e695f70d3419d4af98086471a57bc35117792bd60dc8aae837f06fc0194ab1956200ba2b1c51f221105162b1814527052bce0fd82a695e310147724aeb8a3e43c229ed3970a792b8620d833e956f0cb40b1841b067e2adc8e487cf1e592b660d3808100d12b5e1d184f295ab100c568c4051e351f2e20d87ca959f100c2028ef0958f15cca024ac186961c5c8ed87c102da4c8429b8502957f106c19e4abb880a384255cc6ad0e312ade8f9833f08c61dec1c291db070e4c8255ac20103712ace3d58e44956303ac077845d00652abe09b8064955b010c7154aab875e0aa23b9c5230ee52aa61f483a6954f080c1048068954712c42444a95877626b252cc00306c600d252bc2c903711cce3998e4894ab12cc2444a4f858208c2523ce490a46393a326c1550c992916973833a94830c9c3e94a3d874a287604e806894370c9c3f2933a942f1e0c19e4a1585ea177a509c2eb054d26b61d082a891d323a44d68aa902022cb24d6c10718ed23a656c8bf301f62ca245ec361068522ce16281369163521c9ff48a197d62c9c05d8a78913f227c59580b91501227e05f80bd14a920b603382cf00d1208e0fd80a48e6f1cdc70d821d1cc52086161806a903b05bc40bd3990e39205617a8692901f1b1440941b5836a06cc15348078cfe177a1bfc47306fd1a9633f86a48ff308743b147f1a7ea01a23f7c35f08520d0a3f6c71f02dd1f860c287e08fcf1f943d2926e8fcb010c00047e1849e05e499992108fab087c99c47cb88c647ca3dcc4e309c24a123d6c781067d1ace3598e3e8f5738442048e528f4f0d8c1a146b188e6010c358478f843e4e9a3b8c185043e05ba3b1c2470c811cee23687d68e6f089470847338a52395a393c7cb0e391c562fc85dc8d67102470746a984760dca352c61909be4c9a351c29908ea47ea338c403080a386a334c1590f1d193634b93be8c93149c8e3464182ce4e6a31cc51f196918be0b392b08c270c9c35445e980864aca2f3c697248103f622680fc8bb71a745a744c782b2131a2ecc15b190116a60ad87ac81ff056407f450982b614222adc1670d65152e02091ca8a93055492f45418a3e4eea288c49f24910c8629183208a171a6c91e44d9894e20b2090c2d7024104fe0f6813e8247056c09144d782b22f72269c167292913260ad94528983058c90644bf864e477a237c1630d6d0c6e02091dc80ab015418d414783ea051a236c32929210af615e8b1088cf003c9db443d8d321f92207c5ad0281022e229808a83431284a35419f83420c740cf440d88a6513a1b9c59924490d062cc93fc864712843ea431f85121a8a18cc2f10f710c4e25d945c86070a2c9e842ff88ae4fba15fc3f927b908e614593d8837f0a1c07741a587de028a0d1c57d0a2d05ae10f821d1c3505860e4920082bb0c4418e825882a7125c1cd414787ce024495e889e828b1f9c3934143889e13dc2f74141859a1982094c1f703a9049e163862f0cc104960f4857882430ab413286ce81ef07e406dc2f103a9034e18e8317045d02b606f82530eaa1bba045c2770bdd022603783d680ab134c0ae831300aa14b404580ad01a6040408380db0e2a048404484bd097e03dc55d82b30ca220943f9812902ba058450985590ace227c55b40f782ba022c06d8715015a034c083810100aa22740b08a13114203dc313854909d62ac42a58aa500d6014462b40f7863203da090c15d0202041c44e88a10632184417f80f798ea1982044c15d0116036c38a8089015a034c080815f020e2914229816114261a6c02a852d09a6054c189812105f20b64553848f01ee2aec32888270d860f9c0a38ab681ef0154044869b011602b40698101020e057c0ae8a4508a6048417c82d9154e123c093873d05fa0584509852d02a60c8c18980f70f7e1fcc0928ab1027e2a942a28ab70b521eb209fc0510361049607b852d02ba150c55b8323062616a42bb412182ba022c06d8715011202b4069810102be041c5228453113a058450988a10d36015429684d3062604843fc8125154a0abc0f681270986124c2488abb1562150c55b85770ab215243494127905214b40a9815d099a194407b8aba824b05740b08a1302a6049426683e107ce2ac42a38ab6824b057409241218112022c05680d30202057c0ae8107148a09dc0b08a130d3601540a98123154a0484092c49309222aec2a68ab08243022c0ae80ad01a6041c0a980890d3604040b08a1302be291413b8123154a036c38a8453113a228402a852d09a60c4c0908abb0a8a152c55b87ad0ab24b743494123855e07b497741218112022c05680d30202057c0ae8107148a) (ReplayFast.packedGroup 6 0x2d4601d86b6967b1c7c0b8908115b306bc6f24111822213c42768b3d080a438c86e8fcf01523dac628907682232b642778b51022202a46294111880a438c7b584c102212d4656c84ef167b2cac7714ad9984a2d441c284630112502c7758ad91b963ac4a1f8eb495b3059c044832901522cf456c8e9b1b9213741ca8c5696a32d44612cc2518a710147e74c258152314c61284051ed5309626084050e5630925a8ceeb1d5a0e1c0548e9716a23b8a62bc77709824c8474d4c53880a4372628c78f189f47c45a94c4d8e9a0842088d01f0e9a3132044c1110112436a626c78f20ed312e1a5937a822302240888ad7a21a2ae62048ee88fbf4d7c58c47cf8ae6062c3ef85028d53147c35c44f38bf22cfa088cad70d52022486d941f09e2022408887cf070e4c843bb941f0652442c2b184dc8223022419b8ad109e62ae408847258e4a2d4a58cc21d02dd04461c28111163211fc04e83d698870874620c247187f060c61ed35f02dd30ee13c822e985b00fc35c46a98d520f145684bd182be436a56bc089158d2ae61c3935a8d531aa404490248d5302243548ac715ae430c771821d283e3f3c57b871f15712b5ea0f84f3869613cc7ea4ac789de441a354c4ef0152441c86d815f0d7a43247b88b5320f913ce5a6933a82bf0d2c99d408982be0cdc35484f3158e02248264ac789e630f45e88c2d283e02a40af833715ae2b1c61d44f389e630f60af901f02be430c5e884f109de1aa4a0f815f0652087459a90dd0fae1c8455cc16f030a41da354c15f203e1aa45e8815f157230ee203913c957330b45e88ab902be02a43548ad7283e0cdc563cc3b158e0e8c86f4c3b843a2bdc38f840702de427c0c28c2e95ef0ca49b94ad7880e3fda55cc6a909e714b427984f517a2057c60f46a982be13c486f815f203e057c861832902be30b40548bd115ae13bc86e8bd1043a057c83b818502de1c6455c91c1082210640bc86a921c92b5ea0f90c3043a439c56b8fce8ff306140b740898746186457b87f907de12cc0444bdb88322f6a61cc419049230c63d68178985f30bc8c284ed230130be27784f122f92cd659a90de985b057c7b58bd102be307c80f84c10e56430c612cb5320ed307e2038bea97e713bc8284beba1ba2f7627790e28f5b1eb43954b53830a2d4a5edd3390d5b1ab43a44bd182be3b8a5dec097005d2d3619494949647025c0324ab786962acc2318b2307091f2e2018f3082bf101475c8405165610142778163066e057c19487cb007e1aac8e4833b06963baa3e5cb4d070a058c19484ef0f962adc1a5833b0f0213c426e8ad916f302a47564ad99d46148456c47cb969a1f2c1c24b4d969a2b3a5a9c24702f12d461a58b4fa4162afa5a6cb23069613bc5a5c4051dd52d263c1833e96870ac43fa4b4184921cb259fc42b06812cf60548ea295b33a4c2418eaa9567106c5598abe956f3a840548eb282bf2b1c5688ad902be13bc1c38ab726b20d341a58b42956f13bc1e28387156e4d6259dd0810a3e420a55bc3c307460d141a59479135a4f2c2028f2f156e3a820afcac702be0e1ca208b09880610146974ad9958e0e8c5688ad916120f145a04b378696357a584c3c509de2c24591c38726b12c261e183a30652507c1a2834b28f241ac83689ad0a3e4f2c26e84c11ea12b66563838702be51042018d64958f2b441e28af715b213bc27887cf20922cfc6cf917322ee2cf48ba47cf89e213bc5848b3f078a507c0018ac7069a0cec3bd91c90d8e1c5c3e7818d16451f3e19491af0f9e46b2563c3c51b6236cc6d78ac7030a35ca584c4ef09e20f1459f8b08964b40ec0c590109613418c6ae905f20c215cca02818b20292b6657b8ad102be436c5848b251b0e0d3419d877b0d8e1c5c56c834d0ff2020400f818d1daa102485d4b25961213cc2968b25166e0cec3bd86c70ff2020400f8b3b20de062c80c4b3b88123ae259bcd650812346a584c4ed16122cdc1a6833b0ef61b1c38b8ad916760d3419d87810652507c859840909ba147c76b4b3b878a42fc2048ed8966f36d42048d2696130f148318d5d069a0cec8e48329283e2c24204906496131f3c7624af795a20f1459c84ef09e22cec59f941f15ee2d2459b917d2272368c0c68b091e192cde1948b36969336041a890dc95ef0ca46ab904f209a412c28f8af696772ce42788ad1078a13bca0f8b3f16822d245a5840516752d2e2028d2a96930f141948b49069a101419d877b23921c5c8ed9215066a147c29892b51e5d2d261948b43069610141e28d2d0a822d160c28d1c968710146944b41a83e2d042028ec496830ca45a0834d080a0cec8e492150a3e3b1a5a0c4051a352cfe04b87f8967b0d440c6931906752c2619d821d16112cee3fc8f2d01020d440c6935c96732b3c5974b378676472490a8b358a3e4382597d0e3165b101c7714ad98006060c9888ad9003d2cae2018ef096531014593c4031e052c961a6834b1ac213b46af453d89ba47143e687770f8a1c5c29e83349647007c56c92b4963f1e748fd86e71617040c062411180060e143fc83ef014a4b8c18b8111026d2c269d0877a95c313bc7404ad7853214848f34ad19c962aec7224ab3a4060ff23fcc00316321fc2260c78115c1057e0018b0b01522acc04b8b1907462b5c58480d702be0f0c1e289ad06ce00cc0be84c10e3b))))) (q (q (q (ReplayFast.packedGroup 6 0x59c5638cad0a460e340884ac786422b1a650c409194210147574ca18a76010c0b383208a773b5c2018ec719423b1c29d8eec9daf3ba4763c4050a7610247574e158f2e1bd229dcce71db23b5c20183bd1dde3ae476583bf02ce0c9c70a81850a763b1a76cc4051daf339c1df8167064e0ef4885851f0fae134c725453d864e0e540d7853c9c2b059c70a803f0d523cec2778f2e9d8f059c193851f0fae134c3384eb580761aa2758c24725e93a8e1278f048d6b091c35a47878bde0d6e3c3835a95730884320472595721c948124e63874a0aa20a2c51f02892b8629387d695732b843928ab89b6b0ef48854d278086431a67ecd2719f9338e021910087270d4c1c98334995b3bb4650c4f11de13246631830a97a3398c8774b4fa39a4dd2588c3c9076e0aa2570c72521923ac45708cb51d8d2b863928eb116222b841c680891d6a324410e82470e4a000c1078cad0e8e1bac3bb8717066a2c641a2817d03060d0c20880c301ae00d46d784ef1b692c466508ac7196a2d3a570c72501122f44570914122960efc72e4ae197a23ac439280891d6a3a8c10e8eb1048e1c94107874923822d4c67183bf15c22c425e8ceb10e4a0c9c0448ed72282452c5e883bd030a4e348a94ed78e4a02241238eb51d8e08741078749238216d45a98ce3077a46bc27791b69d8f1c947744eb5a3323c5c2778cb523293abe75791089d67120c30c4b4f969e4552758c72520f93abe278910c9d5702248754ea39e3e0efc70b4ea19c6a0f2c8414e9b862206e2749c163278939c6a0f80009cd3149c26e4cf589060e12392c725080a33d2731c4f121e538fe39581788e4b10143924e1b8a463b9a29dc51f0a75314654a847d15551c963928ee097d71a4c2ef4725880a3ae40b38beb0a46314419387251d95386623991e88f23043c05f82128f1b1bf40874111822217a43c683450f21385670d84ef1c312a5654a8384917b109c45e4beb880610145f54e0f807e1aa22dac24723f114ee19392530fc61f0438b85730a8214040b783330bca08542da853a9baf0a6487b45b58c7e16d26e8c10507f9372e89284ef2229323e87984ef21d92fae5f58ee7283e323a6e4c2f32835323e64783bf19ee0c9c31c8e1103923b2a67bc3bd1ddd323e0448ee497d73bac2778ef0964f0d7c21383428f6713541d393f686ff010c239852323c10446021837e811302243d9811122a213c48aa8c8f22691ece0448111164e1ecc2038ef6964f10140888f0109e22c9a5a7c4f122a11ece89c84f12279022604481111d7640e420290328703010c5a683808d6309fc3074089811204445a786b122661ecc7bf80a91fc51ac65f5838d0a4633dc08886b1219133de0888c768d63058c19486b0969f2d3c08890c2969f04445f59425169e04448644beb8222022486347b382c61eca0a2c57302892d3e1c68111169e0d2c2028eff09de3c0a088c11117d6407a665c3290983130426e4beb99ee332c2038beb0222316a6d8c7970f7d367e7be8f7706e63dea5bccb791d2d2fae5f581110112367c6d1cf6b01523f3a6cfc1670652436483b852300861cea695d09b09e2427a62dcc5b21bd33e634e869b0a012fae5f58ccb080e33de08890da97d7332c5f58cb5022241da5f5c11117d5332e0888ee2967b1cfc0e74a1b81164a8406f4111999633dc6958a1b0812044250dccf9167a368c1a5816714352cf66cf84f119ee34ac6d88409167936c66d18d2b19ee32d483e4da39b3e13b469591069b3f34ac66591089a5b1afc0454cf999f213c467b808908124402695c40519ed349e27684f1222d33f688984ef223d33e6665808921f933de67b8ee89943328427884ed2361328665091ac99ef332c67aceed09e22caa678d0fd09da43ea677c41b26091ece02187b28f430ca426987930f4119be194866e99d710247604cd1880a43e2665cccb19a233a62018ab89997059c0448ccb19cf43e4672c4051dcd338e8d284ef234d334666684ef159e4432666cb4b220d332e1948523071a19ba664d0fb09de44023d9c3290f65323682684f120a1044683284f120c10226088808920492f466469154967b3ebc0549008958f3cac2788f26811302240888b3d1ee202a47ea803b158e058c194800117a12b1e0888ac71572436a65acb53030a32c6391871716312cf60888b3d21b532b63a6821d041e091c83e4ca189de46d2648cf2b09de3c92647c4091df92cf659e81111571312e2048dce811304440448df4967b2b1c6258b3d0222432259ec72b02222d4c886808909e22cf40888ee8991b13bc8a74ac7958e04448864ac782222b1a645c4f11bf92cf610e8b3c991319fc31e4c8188aa00d2594cee1044a4342088cb290222430a637c22522bd2ca60888c6f09de2ca263bcf6901523f32637c11118de31dc2028eff283e3202642c03b000132061948e9902be02a4000803b1d5d31de2028111156e3bfa637c111011210146e846e58dca1d1a0d2c205034904466378111203d31d620284031e711f2e20287ca98df0444635c4051d71315e20284031bad307e37c88288223044460f816701120ca462b86b7007610146f74c5b89e2438a62bc16706522d446e74c53872a4c82612c21f043a3bc260fc71f184a314c58c8185080a307a629c0891b9e3b8c01d846d02be314677584ef16553096765840520ed) (q (ReplayFast.packedGroup 6 0x2b542778599064e3f8c65682150caa1d8e87890790ec643ba520c4b70bc5206e10b905e8d67206c3599105077a43da40dc6b3185a13bc40d8a40985b0a6423a86b301ea30b42468a410b2a332419784eb046e26aa73fc13d11d533262f98595016e428c12386a3082217842ee868b04b209e47f14a4194820a641938403215e1ad401f83cb1cfd30b614c847501ea30b41988abd046e26ac1e08488985b0ef456a46b3999244a466486b309de30b420191aa985b13b42778167064e3c8c90283bf185a395a791c40323413c86201912499931acc27a881b08063322520c403231d206e2778ad5077e0a6423a8167064e2902359c6b322521acc40d84051e41206e14c847501ea0cc42018237224a4ae44d58aa323591ace2028ef50806101423a82990a4a1acc79186238b2a3f8c65682150c7e084440d8622a5030cc40064a418f1a19c2359c327053214949b18475016e290420886b30b2a42a62f98fe30bc21774796c2791e591ace20190a9077e1acc01f84be9483149423a81671481499e32a8556a43715f428a521386ce4f2a19cc4050671427e8e491c10676486c0bb43398672044490950978b2e473a1bcc41b212e0de4a05509782ce472a830c6e9020e0312595c4051de52c7e20d8b1f07f92afe3ac829c8673101419c467384961d34401933f041e172c2e482ad042e19cc2f8928905391fee1a581850e590ce619c8ef4818305540ac80c0898314a48634339880a3b843fd8b790672499ca0f83270836425c7768ef30496148426e921523b21e8c3fe909e86733b8493387fb16f2106c1938abf06722de4a0f928109812afe005800919722caa317c6ed0d7a418219ccef304964a1c20d941f02220c9c19c862f09ba179477587810afa14541a28abea50f186c3ce87a50ffa1d3c2e5861d04254a062928eeea4f3081c2c7461b883a0ff4310861b251e084a3fdc7fb24eb101477a526b86660dea79dc04308e6156a3fdd1730ff647a240cd29302a11fee79d847505321fec567800b0012101440c85211de632e47764819880a3cec23a82990ff62b3ca0f8111064e47b440c85951de532161938c84a49b49349104f3b9e762bc2656c5950be616c240cd1e3103208446568622a4d3148487752679e763b92931c4732209497e87b852921d1492687b852521e1464e23a9192a48319542a74dd19ba21ada91ec473273d489601e8ddca40712e434751ad8b2a17cc6e45173880a3b8234fc3110d3d3cee20280c91dc129662be8518819348948b98a590192454c05b92030222409410e91ad041e1d248e0817902fa060c79d8d86819348949018a5922e6443c7b88249204a087410787470e2e2c640be8183030a361c0649106a44b296483e521b82fa4d4a5a8c32716a1482e293910aa407296477451d7830a446252cc40514b13f7e7bd80a91fbd42ee11782850b61374620e8dd0a13709ec12d4dd18dd61e8c6e84a59a3d2059c08883270016002484d824714b2107420191d7241a1a8c82b804309d642ec1df920b1cad475e84d8eb914b2100c20e91e9048e059c088832723ae3bc47739203077a3bd43238eeea3af3bc412692030a523bd284dd1e902ce0c9c52c824916f2486c84d8eef1dce0efc8eb8e10a4372de40b3811115f214a477a9213a4062caa908c035006208140ce520d883a092c0b392090ab61ba48f180c5020e4cfa905d2031ca5191e2928646a407002c0049258819303243d351e9880a3b2a8f3c52715f10d4e0b3832727f21ad4309855b030e062414a828f06a6478620b905ea3bb0eec794c6551e5252128ebc03f2389473e32a85b8a39b09248fc51c5a39a47e252cd1731de503260648a5895f311cc57c51b7a112149484151b58a4a364a8d6d07d196a441a372c6e5041d469e888852522154696021803f1cf1466687c85292221448e882852521fd1e4697491228d6b059c35a44bf82ce0c9c25f92090ab61bee37d91e30f214616143922aa2eb319c1d783bb055145ce088800b001245cc275859515ad45ce088800b001213ac2ca8acea16311cc8584a578402295a8b5d2690bd9459625c8692a2bf3d5c12590869d5f092c7575153848e092c85a4bbd80062ef240bc817163145466b487a720fd37466e89316a273118c9a55057807e04f482b9208a17744142cb9100849b1074124816323ea1f5c26e91ed0c821ae437686bd0f46200410c9317261e0ff42e584a900ee187c12650b388f64d0c14e509f87fa187c2e5509b877a3b9a84bc0090222002c2758595165541be23a82990f1b00fc09e878d241141ae2d882cd045d418e37c8836a0c34c5c98780770001417e20083ff0edd415e37480c48c8f47b44008646a0a316547f1504d8a2648fa80cc5212251404691081511fef1b1441b4fe38be616da7e4c5f30bb93cee1b18a590472146a796c2f304b137262f08dc90bb93ca631a82ef0d293c967ea80a91ee13c7e0208e4a9db30a149f64ed780864f12763c52322093abe7a282471f9132b631f8cac998f0d146634eab853240c2656c2150b712b1e12391d68223022456381111dc932861109056969f10148754ac7880a3aac088c1111dc2101408890c88e4b058c0c28b4e82231c940888b79080a044456387251ee12b1e0548fd489bf137c21885e08a770bd42b6941a822304442018ca11dd10446650853b0086) (ReplayFast.packedGroup 6 0x10441c9902b0e5607243d1817b07fa0a34231811c835301e4578828f035210448a841a9851e0cc419c800d00aa02dc0b383271f8241fc6b48ca71c6a0d8c1de83bb210606a45558b2722be421c3238403080a42242418648835341fc6b487a7194a32a405b8167064e00e435386b70e2e1d342019085086e08548ea820f02de06a40d6823f048a1da2147c3310672003405b824708060a5420883bd03b2059c1938353082e07248fc894d0e52470412f91e3242a083c28f8525042a1e7414787a71b1d0a5614a840506620ce40068403048e059c19384d30f4a1de41fe8463070a0ef41c38335068a19246fb91150c321f5c28f91128c930d0c1dd84e3016e188c10a820f0e921d1c3738717018605bc06b817d0a3600d422b8d05188e2a52311cef1086f139c2718fe30b6e17fc21b44d38d7a38442da8cf6852b0c9c14a8411077a059c1a980390d5647042da8417a22a1e9c6c643539a221e9c7264295867201541938405052a00e470842958d6a156c146810588c60474756407986620ce40068079077e0414201841d08220efc05b84051e363c74147c4e709c642a2130c21d1dc904162028f1880f30efc8768331067200341df840321e60efc83c824709ce138c05b80790872098203cd079048e0c9c1e28cad1fc608543b186410caa492202ac079020601541a58405156611cc773410380f22adc02ac05500f2041483f407980f20d4c19386fb00860a3c20b86fb051e0c9c021805502ce040c355911923822d4c817428f864e188c14c828d08e6010c0b3828f211216642019085052a134c324879321060dfc33f944721010a560b391e71d410a3e1938623051e0a5414c8473008601540b386b30fca1aac62482150f26101420191c106fe1e745a993f90312061c116875119321d9a3ced11b222e33f48898599239d1bee37d907a8e470b0c15146fb80aa43ec8118cb51dcd0e2632a863486a701e402a832721d2010c2398623052a0a3c83c90ed197a32ec35993f906a63cec136818707124782354c167158d188e239804302ce3cec8ef86fb241112fe10e8f1c839713c492c41ab86aa0634a15407980f206ac0e583bf02460c9c20bd20d210d072e83c81ab80f201541938103223240bc65a8ef280f306ac03c900e835706ac03c8327077e0ef40e581670d5647041c9ce310b6a40aa0e5c03f1c6106ae810807980f206ac1df81cb077a38d401f8167064e100c84284f121061aa484041cb877e015420183bd064e059c0e58b53030a47049fc9215007e1eac72884f10a3e393a0e5ccfd1c9a383c6e541aba0f201e402a8327048e100c3ce8c8f197a32ec5e88295051e2d4c0c2872b0e461ca49fc93610dd61ddc38b91e30356188c1c9816f082e206a03cc331097e16645859237077e2c7c1de8b5100f2048e01f8e3480f30efc2cd81d90c22059c1938ca91c6a420c09e86a90d6e477c46790810e9a489c0e584010caa01e447885b90c96085441491d5041e084411f812296a312fc5858331199248da58fc331246e02dc1df859900aa0c9c2018c2d163e00fc01d8c5f1b82314421385f50bba178479685b6963f059c9fc86b7030a1cac72685b5077a4452585d07900aa43b456accb51dc912fe56a832700aa47a425f911b030a4fe401f83bf1cad12fe1238299097e084c3a483bf23822d4c7264ad580aa43dc14c90790f3b091c1098c4f21d91a8e1b18d92820b0c9c0824055864e01548f481058836091c08282470836059c904855b20c21ad2311cb0b0425041658f8105280112fe0b3906e80ab12fc02a83270c461a8c20e81030f3a3cec83d479d8206059c20e824b20ae0efc71a4103883a059c6e8920d0e9a4cfc08181090dce1e741fe46a3816e097c84384ef02ce0c9c351910300861f9435986b50f26085414c837f225e425c89046a3848e0cbc351912f256e0efc72a878d827a2352351c16708ea0a643c683bf1ca9188e25f8055016e097c21c90f5083a092c4ca86a313264adc87b44bf880612fa081d3170206483225fc05521e60c9c89584bf19c6483225fc167083a092c82b83bf1ca5015625f8055016e0c9c31185f309de166479d8411249617847f1868304f20962311c05515aa371c20183271e7610443d38d8f210a010c1938b50897f01542398043064e100c25f84ef0b2a10147f18623042a1acc76f44bf897e101479e4b5183064fe225fc473008612fa311c52909de0a6431144bf853212fa359c1671d610156359805516a231ec2778cbf8806440263dc599064e2c9c20191011fc608540b3907b197e091c107874d0d6e00fc5888e4896a31acc02a90e895b317cc1a0405580aa2b6427680b718f62d426e3c403205931ee2cc84d5084e0d7c2fc85e10bba0d040ae86831b8d2d4602a8ad909da13bc27a83bf064e10142018c7b077a31440b38b511b96383c67e4dc784b2163c13d851c96a33a3c7488eb51b8d2b6602a83310b3248dc59383bf19922b647f1821516a2403a56cc3bf164e16647f18cad042a19540b3832716a238d46539081007e314456c91d496a3059c1938247041e1d3435b8b51007e370462f8c5099930efc2018c2d877a076489290851ca604f40e488ce80ab166407a80b715aa17cc616867f0bbe05742cc85f30cfe177c11d8341082213bc7f18cad042a0b3413c820f245e015489c874c985b))) (q (ReplayFast.packedGroup 6 0x1376a0f84dc96a3507c90a46afa83e1aba5a0d41f23952c7ea0f94628c270d34a0f86128d6f507c35b4b0b867241da579c2870f152bae19c8ee295c308140534ad5861e2b1e186822e956f17843484ab38c561a42556c265041a08aa371c44f003213f437180928e6b1cd47fe919323191cd639a919d08ee3ffa39ac47308e240120c9c1930e6a204a555c883110a003254ac2cf036d28f60ff81b694270bc457948df840206da46dc3fb08f1228646e88df0019227e46b88db0019207602c92de8f3b016c09c479ba4f617c2085c47302151cf639e8cd918e21024676473d8e7a31b42038cde8e7b100c2028c788dcb0b2c117439b97be38fa05ac0b5195e319410e8c94816b08ec6578c6502b2055c37280b483df0b2c09d416384fa1e72025c329030a058c1a5935b280a207419d877b2392125c38b816f056a10dc02581ef06ee48520f7c3df03de0e6c3cd873d036120769ad85372809206e172814e900b09e450947e5865a1ada3e9c7fd2382472420c824925fa4cb23e8c41916811e7622c929c8ee7227c45047698306483c0b747638ec61d9e3b3847308ea45c23b3d17b08ee45ba3b1cffb1fe211c47f747618ec23efc7de84711f751d8682e847708ea416a3a4c749216e3f1c23b90ac8e931d2423a84711f891d268588fca8e8f151c99a429b8eb60a6a398c2ad0e511cb61fc85908e5309b43b246c78d8e060ca3280208e4f0bc40fe82a68df7116c30346ed81e60332375c4ed24351ba64ec94810dcf14d44ea46a393a20ccc4e046738a36186e28a82070335172622f80ce8b4b0b0461d4393a90e49ca180c5b30bc20b2c61d424d858216e2122c117046d084e160822e838f41dc8f4907c835312e431e4195846a259a0c4d07702cb0594842418789c60a04142851a82f71dcc938416789c61f420b2c4091d9504fe39385a4820b49dc19a4103a1c2072483b40c592be248429a89628183059401c91c480f30724867400180022adc1938001048e059403c86b324121ad49fc86a9055a1ba40c2818703120b640608c990ece1d442018405045901e60008079077a2b54810407988060c9c00082470206059403c90211fa243cc5a987292382478c90a821324922bac1468483290a43ba03cc3270002040c0b28079077e04143eb80c51f7238c4126813e818b0c9c0b280010fae147c29280c4820b1af45a98392818b091c0c28cb5103a3bc477a8eed042a030e278909680f300048158cb51ddd0006000819500f10006123807908361924081832702ca10145a486ed0d7a1d3c00080c3018a46fc107821304de01dc10c8e11078a071c1ff86e680f3041403c83bd204101e60828079204104fe01c8de080f310142018079048e040c193816506ea3b0c1df83931c621e9440287d708020ffc09f841d02ce186c2e585c9094e11ec3dd87b70f621d8435f88350be20bec180867b053a4f2209fc005066240bc95c902c820b101408283bd1dc904161238079080a100c0028103064e05941ba8105030609140bc881d27f24d8439587292382085410c86cb0dd61ddc3d191e3242a084c2008eef0a4a147c67e817b082210741df834303520d1401c8335003e0f8409f9243073506a67268e5320a239520bdc0c507fa0b6c25490b2820b10142018005066204140e38411083a06a41df8403000a091c19381651c2247e439491c123c64854779820f0a4a147c10a8cfd06861e741a986a2820b040c20181c7048e0c9c0b2840508020ffc0bd806f020a19cc37d91eb103a0abc0c086e68df7086410b86e68ce7001419886e90dd647b42928673077e06a2373c0c3018a038416d86ef25261d640a7829d095214943e94105848e47ec10981050e8e060410b93a082f7091c0b2837502f638448fc872b0e52470437587a323c6485406283fd041e149416d84a9043242ca0bdc005048e0cc48ec91fb02f6149428f84630392395c67e8e4f1c8e394c91b859723b9071e2028eee820b091c109817b0e92071c37380c3018a038425492d1029d01e603c8105032b106c123810306722d2437686bd0e9e030c06280c1237e05e4107821304e60b940f2828d055a32647dc86cf023a1cc42318195069a2aca1c9c6bd0725041620d824702060ce45a4874f041e084c10e828d020a502a324c34d03061cb2317c21d1c21188e107821d1a3d179e25585e68bb70cac57045d9865639a22d4c3290d6d03f624d80fc8ab70cb42ad454982b6176a269c69d0b5111fe34e85d8886f0ca4a4d44178d2e15221a9c331246d0a560078a3c851f13bc656426180822ab20d1c4ed034508fe00792f680f301e4810805506720c9c11f416782ce10743179492849b147c29290291d6640c211fc247066202dc7dc8c97204e0ef4006902b077e38c40ec81c9129a1aa412f8039164e3784555847f152901e603c823f077a0cc419c800d077e060c00981d9049a393488a819f039223e2126c183048e207410a821f043a098420e824c84c30cc419c800d09ce138c1238183103a087410f82151de23f8c779424d86620ce400683bf016e134c3d2877907fa118c1c283bb070e0cd41a28623068509160c18247103a087c1988055064e43b487981a9049a4adc924423f80f2091c0c18261103906a687690f5257243ca03cc1a9201e06a403c833900aa40841238fb91aa6409c71887a7077a) (q (ReplayFast.packedGroup 6 0x16443a81691d6e101480a422d82b2113405880e10de21bdc3a8822d056a470c8e281731d9a086475b422d845a05a48e181e51922471649480591159470e4908059115132460b982df192140f6300828b000a0a2401a802f07ee180c1b482a9063a0f2496b4245914e22ac45188bb02d20912406c005006a00bc1fb831d101a4b5c1b483bf0751203627384e30b72001401a802f0026166c1318315061e011c02e805b012e496c81e85430caa0a94406887111f623d445182b50fe9203640688a9115a229c45588c110da22bc0f481692152470a406c49b05761fd440642bb85620aec15b8b98a3871a740ac8226901b21ec43a90a902d220328d6c0cd087146ae24b8b829fef05347fb8678a33b12b425789e8a327168413885eca31f0bac9a7517b801208dc1768d64995b32b419d5171868610a4588516f81a62b540eb515f84fa0bcc12d515983f20752595d0e51656443a8a8c343096e0ed41545139886e071a878c009019e4d4406a50b786561ae2859c3e1093a0244328881f0db542c61fd8cdb246142be0cf8005004e0a1c072819d055207fc1f48068a15b004c0c1819f11f542a605980b110d9428e00283a107de019a82ed05d124941ae27384e3046a0a0c8355097801200144d580fb113d40f61f88369207a0e9a839c4e307e20fcc28a461b833e138c22e82870c353b0e75b8ebd1a363b0c1aa818b120d41961b6904320e6355c6ac834b20c941ce821818b20260d54832c9c709f22712821c917123213dc483503d87e20eec1544ec5a07a41cc1108ec4848b00243b08245023533ae95f904919d641927dfd0431d563efa55ac00503760b0c55a505b965a416c88650878ace506a837d42521a1418629681af0722520282ec0b3114d2ad655a806699d3430c87382991f9d2cb66748b2d21b5416e56790e28fff113413b859d0ffd415e0ff900d858606da804c287000a01b403381ff200f009c0cd4f319e62087411291589e633cc410f8efe9e73113c3cd47c9816203823cdc2710f92167c3cd4f2785a21514786c20303713c061ef857a98eb3c3463a8f2698df3c0410e8c6e9e033c0410f8f38a00b07dc0eb4fff86c608ca7fec2c3023537766ee8fb89ff7498c8884ff19fa611c47ea4245801209127f1cdef071a37ca7e5c5590cf53f1e0c294b29f8b0c2c383812c9f7b26d429c89a69f7726d42ce89b29e7b401c804847120193cb619988b69bbb37740d78fd89db700b40cd4ec9809a013c4994c7389c606ec2a78bcf840606da5dcc01301bd295e002806714ae01b2590d0fd071e437a58dc61105492a967538edb048e3c0a4a0c4e7000a138c2678b1b08ae115422c8429084e2504497887504be24a45528ed7006208140ce8281124a16dc46685a1016202e47534b1b89ce002449b834308b60d8422e8941033e21d447a8b2117724f6c2f089291636170c05e84f91f36351ca418f5497730d0c22e845b001209e406784e704be096417985dc9643067c47a88751282139c27189250b6e16840588d211d9206347984b1b88ba21d422d8941126e139c00493db0bc224a42e180bd1f652a960cf88f509fa006c518cd751b7a09246cc4a2d84ea13e42f746f9814a16be03e8b1a861302bc21f84d50612004c2d78bcf14621a74053804723fe12b459045af802610fc26a8159094a1be48e184cd008e1c2405392cb0b5e28b237cc3fb18e50c2621f8159154a129437c84cd0d3a0c245dc8bb782024ab237cc7090df24b2c070826f17312a9621f8bb7174209bc95680f915493c8e0fa809294632f0400b8a309e33523c6cdc4b30551359608b82c5054934be16981369a4334846aa8d650442346a690cd2f1b3608946904d2f843e08746974dbb9b76357c10f8d98991316646444ec788e2311a3c8d2e91d8e1e426b4c0411ad11eb63d68176937726e44dd84ea98cf0ec41544a1398ce284a393cc670e4d0e4e63383929163319c458480598ce2012731cc671cc52c466338b1098a3319c62849ad98ce26b20dacc6703693b7e63392a29daf319ca304ecb98ce503a75acc6724b93ac663392569d43319c93942a998ce0aa2153cc67054d39a6088901e9c7f1a5c17192389c3311cc61d4e0f8a461ae26e8c51f09b9372e27892669b8f0c9c7384d698a52505a67ec7210fad33b6968814899c716642f04cdfa3822d4266cc03d0a4649f2667c6970edd332e0c1816e99930ca465d8176997b149c91e4cbb8d6e1caa5a3c32d168d32be8fe8b52995b47245a84b47968e0ff2654c047036d329e35b92f2902f087440b4a178652285a652c1830fd932660c18176992f15ac0eb4b479ce21e9250bce71142d2cc65a38c0d01762cc25a3c0bd01722d1a64ac19b0a31323e35b871e8737507c1cd4bdfa83e2f7a3f2d41f0fc905eea0f817a990b507c6424647a83e191a39dd41f0e7531eea0f93c495f3507c57c4c79a83e3b5a638d41f1c31176ea0f85da98db507c82b45d9a83e17621c0d41f070114f6a0f853c98bf507c665466fa83e19ba627d41f23a92bdea0f8af6969b507c5a645a9a83e16a23f3d41f0fcd1ae6a0f86b88a97507c2a54c49a83e494a31cd41f0c71311ea0f91c68a83507c2a04c3ba83e333a1bed41f06f90c86a0f83208d57507c35546a7a83e1a9a616d41f23bd2f46a0f92088faf507c3eb4b53a83e47b23e6d41f0f99) (ReplayFast.packedGroup 6 0x181443f8d191d6e343a68cc45b07d60aa2687c28504fe18144b3828b045a00141448d188c0b222c11684e305120a14145860505520f6c1f783eb07da3fac28c88291a4221444be8d0f09f625b2687c1f11aea42440b989489053470c414883e8c0b222c1168009000a0a2413f828b0bfa115c22d860501a200d451891df164a343c06c8edd84963b728efcd67207942fe85f821f212536766ce931d1a8d477600480cc9b3b359c1278d9c98c7318c43f4d0f964a21fc6878188a3b31d240c18760a3ab0ab415c89b4a17315a40eb50ad84923d2a848c31d061e496c0eb806f0ab24ea27f5c005005e0fdc01a4f9589c6160c28c4d7ba172063480b4d5193364dac4294d459ad635ec10f8d509a3300d4690488b9a323e54142828911f608b4271827f05163fac4454d199a320a1414488fb045a001413f828b08ae116c01a8d449fd713541f583ed0a32181a7cac5fd050a0a2447d827f11fe08b4004800505160c541878f95212200d41fb82a9215a1a0425a8661054a244c464891b120604747f550ad8bfa3e5414580050512424401a83f7055217ec13f84e70bc610b41b450919a320a1414488fb045a34827cac2891a320a1447d822d000a0a2c0178d209a8b21c400480d1192234ce6998d39043e351268cc289051621c45868d19050a0a2447d828b04fe08b44454dcd849236567c084191f09222e15484e71d4229044454d1980260a241458871001209fc22b845b0c0a0344648890706863464654c34d06a23e52445c87111fe00241548ea1096e24740668c7f121e0dc62e28f8b1eaa087c7da422d80120a2413f828b0c0617dc445837111fe21c41168b0d055212dc0668c7f121e17147bd4b0d87de0fac424880d802e241a116c28905160dc4438888b045a17dc301827f161a0aa41ed83ef101a0fac2288906961b21c447f8009096e033463f890f0b8a351a406c3710512212414288fb051621c41168263062a0c741f683e9122e07d432981b7008e02c495246539216245c424800509c601a447a855300a214dc6844371911608b42fb86010c060a24142827f0516098c18a831d161a0dc41ed83ef07d60fb432991c3101a470c81e8853131a266c0f8845109f6357c0b4821d125232a49524d678496091c6be437180120aa425b80cd06e221fc437888d017e28c21b8c2a9096e31fc5188d59002a3adc4298371079202926accd671a8128c66ac8a311acf34cc0c28d349ab32c946878f471a3b06347af4d0f83063472586c00912ce21ec58682a9096e03343b989750b8a3d947aa90ad1a8d2c361f783eb07da470c4b68d5912f9222e11685f70c02180c144828504fe0a2c131830f161a343c1f783eb07da194c44591c312da25f46ac89669a1f00241548ea1096e226c4d080cd18fe27a468783710de2272c00d903d0492351a687c8f3063a0c3c1e383c903ae02944b2886b02e601d400a8d0e91170c3c131828b04fe0a1414486030c0217dc1168b0d09a20fbc1f583ed0ca6470c44591510d2a272c4fe89a11ab313ec518488b8c0208b41878263051609fc14282890c0617dc5868d590ca70fa41f783db0516194c4454d598bee0fac1f7822d0c0209fc8e1880d1ab22632586c8ff10e223ec48e81591d4212eca1c869507de0fac1da83ed11f22124483891705be079c2288017166e1a745188d95043a08645864d1d831609248384b25964a060c0c6909090530064443480d9a3a40f2329c28b107e0a24438828510f609fc43f822d0c02166c0028263062a0c7418783870ca62034414887500d205a409d90a91b9920a6004800503723c9c2968655112a0a94555820d05ae0ab481e847f031a2c92329c83f03e2056c1318315063a226434c82b9093a356c43a81b9036e14b40238653104a20a436092ef01220b7c037925b10f1356e1c3800509c6069c0b480510a7201a42ab8de29a6306146ad4d1d9a3a09246988d669a3b354410e8d1c9aab06146aa4d959b2a0d2c6cb4d31843a092469851cb830a35b41a58d6e9ab3470c81d8b37043a2d146944b379ab22cdc6ab503da07a35528e3c2991b25470e00a801b10ad450e25c8634a07740ec845903ca263422c6ca8d9706963662845d14306a20d54898503b9aaa40d41a8903aa07b35ac0c28d989e2703e47a14ecf91f205a44904ec3848e09247544eb791fe006c4c64aad955a25b268ccb431922006c6b78d971a4a356465a8da6992323fc05e890e955b263448389bd017a1bc40588aad1d852cc621c8c7f16862cc263fcc7f132602e44714c7f817602f446a4b439f1e3e841aa8d3c966310e45988907137a1bc47a681831a792ab60c18d1890db083474c480d808e06dc09d887500a621b23a8c07d24b51bc67ad8f6508323d72116c60305160014144802f002617dc300859b09ce138c142827f04c60c5418e830f0b72203481e809724b62ab43788751000a00bc0098b4310fe08b447f4b439686318c0588f1304923bda631c87102e621e25a1d0131d9e08748454aad808e166c0048005023e126c03681b90caa0a945a180b3056e04c43fa870310fe2aac3a98aac968721ec5a1896a8de3166c378875192ce252447d8173038d1bc6002802f0026324447f887111f2228c0ac844d01620b7c02c80e111ea1bc437b82b503c61d44185822b18c6092463f4c91845a21fc436887902e6)))) (q (q (ReplayFast.packedGroup 6 0x2b0c0ab926109562e7c22c91f906663c3a305c4f50b7a0b4416382cd17320b743338ba50ab21bac32e8611249619dc22c88311a5a29a223dc5bd05a20b1c1668b9905ba021c5cd80eb174a113c042850705a62b0c0ab83170b22164c2ac8543173a0f749308413895e2c72075c0850a0e0b44166808717360b4c5618157124a249c18a831706d603ac2c984130cb6150c5d3860f060618245ce843f08ae29a48fc84eb0ba20f745cf8b97095609a405e86de81d70c5c1b582d1059a249449384eb05a20b344938925010a11ec5d3850f16ae141c0438b9b0b4e03ac29fc5f9055103ae16882cd05a62b0c0ab831505564c1c3058b13173e10fc53491f90956006c13987f501c2011c37980eb0ed911ee18b836b061a11ec1544507859a0b444928927062e0c3434e86970d362e8c5d38ba505520dac209847b8bf24b743484413862e0dac18a85930cb613ac2e6860886d7141c29f8592810b0b44166808717360b4c56182c717320aac18b84cf010a2e74224836b07ba1c1c251815723f6133403786c5245d021616682d1058e2e641698ac30e0e133c25180871736055c18b808514522c7416d8413106e112423d84cd07c62e8c75084b30a862e9c5d0858f0c3e3f2a23dc2cd05a2133c1b5c69706d5104e15583170e121b14097921b008e01bc0514085859a0b441638b9905a62b0c38380871736055c1f2808514d2114458e84cf09460b6c75084b7174e2e7c34b80bb2711021616982d1059a2b0c163808717362c741f284cf0946055c04292931d4212dc5d38b9f0d2e110c368408785a60b441668ac3058e2e6418a82ab0fb21c1c37f812d010e004c07991f8810f0b3416887d9010e0dae7508ba6810f1f6415484b305560b3416882c717320b4c561815706d628a43ec82a90e0e1bfc097804f173a021c02384a31742187c23d82d1058e0b345cc82dd062e1eec3d8928b106a381433d8ba30ab2483a043c047010e2c7415484a305b63ac475084b3173e2e9c5d086970c3e11ec3dd87b50f621b143688835029a104c33c447b88f60dd48de46ff97322b0c154870709461bfc41592930f6a2c7416d814d1d623a842598b9f174e2e8430f8679083a11e2917d21b16391f6616682d108ba29a422d8ba504ee11545cf82d31586490c1638b9905561f64906c70702590dae16982d1059a2b0c1638b9905560c5c9068a6906d610fc22d845524862e945cf8277245e004c053804702621f6638186f30fb22c72917c2770e0e4ab21b5c2cd05a2483453482d315860b1c155831705520dac96b80a700de004c0158b5704e647e45cc8ac30e0e4ab409684470dfe2e7c949922ea4a71ed423c436b859a0b449068a6905a62b0c155804706d6004c0158b5704e61fd21b5c317014a0aa41e4836aa45f128c5cc84b1163a23a490dc2db029d483618a845d005203ca1d5d22f05a20b3490d82c717320b6c1698ac301f20aac3868713243e20d4096920d07562e6c154924388ba47e21d5c2ab245e0b4416382cd17320b4c56180f90e1a487c09780470d8a486c34d8157062e113c26683e507ba0f8c5148b9d1746028c2a1858f078a0eaa917c2d1059a0b4c24d8ac2a4370b4416682d31586486c24f922787d22e7290dc3db05a20b1c16682d3158648565cc80f90d36055c155844b0ed6133490f86c5025a02148fc520f8a86163a906c4a3097612cc25b8ba717422e7c30f92098b7e19e2383c0f9163903ae16882cd07b60f741f18b9d1746150c1d6408597320b6c07c8155062a0aac18b814d029e02dc03780ef01d608e43c584d5087e11745d28b9f17361a6c05f8b97010a28a401380a316ae011c13a84fd025e1c0c38386bf061617bc0f285bd0b7e2e44a1c8ba6810b1a6c0378b9905b603e40aa82ab00ea0f945c8876b243e04bc042876f04ea03dc5ab51fb87ba1dac90f812f008e013c0518a28a3f302cc0578a68a3db01d40f380929607126c24b848f160547ae05c826901bd464e22591928c8b0fec2528644a3d303cc154827d096e03528f3c0f9095a14428f0c28b08be48aa1abc4c90f0a0d5a063c0c700194246a3f92829ec70bf417c93b2962f003c97682cf00cd208616288209627117c145860a94a7294c5898a65017e297a589c0b901762dd2529cb1714a602f4589457787be15da791c5d3260d2ace1778ab29c0b0f9c7914d33a04243bc0d78df08f9309bc3e44d0f88b20aa252cc0b114b12b8605d80de94b30f9413793928aab0e1c29c83330aaa381226dc3e909b5222e0e48e568ee70b0417682a68c4b0fbc57046058c4a2d4a1b8c4ed14b108b6144828504fe0a2c273822d1116181426884cf097612dc8ee85e30c0e1dcc1b8887f1d6e1434687437189ce178c1b88c7f10de02fc44643719a663d8c00a887b11360dc44464f6390d6217c1b888509a67004c18e8751014a2c44699818302e63d544b285c512ad34ce3788f471eb23d8c10f89749a1f004c27385e3063a21fc4d08993133631fc00a88530ea202949f9894d1622157c37881831ea51dce30284cf045a09fc25d84e7096e178c30384b305164774445800505120a143b9802f006a1d44286856f1a1e21fc4cb89a1132625344cd8c7f0abe0fec7d64d0f89ce178c0c4817318c625244b2895718fe0dc23b9cd0f1b3a35143b98d349a1f21fc4b38c7f1a651816144827f0516) (q (ReplayFast.packedGroup 6 0x17aea478ea08b5f12cc24245798e0204c22bac4ab24111526103827b054d14be15880f9017651ca261c67f0add12f603a82e5097a130c9c2425384ce05cc129450787ca47b2250c02901e102162d0808488d31a5c156861f2655064e27c81931459104e143819a8817129c17185c10cf24c242f743df802e09a422880de87573b0c76e8e94872f153ca45855286b709243ef432388aa0aa2184c33104bb12d424241db801612dc067414f85120a9a0a1c5a30b3a2602097c6970abe0f7c930412582ae12849b6832281d7112419987c6818f143491f408789ee0d6c0a1408584e217c2035c2d1059a021403583ef145101ae04282cd05a2021c15582d3059a0b441638b99010a03ac0358ac3018e126c1ed8707025a1c0c38287a90f2e04bc5d183e9024a2e740278333073a102c1cc852f08d20104623412f87da0212092c3e907da2e745d1804f276a4b1a035c0c71586126c1ed815700d62e8c34e83aa80d7020456183f507e62e6c5ce806b0666013c6e940eb958603ac1f68ba281d747e418a84d501e6004c1558b9901d6013c91340eb83ea126c1ed80950db6487c383812e818f1124043c3eb1735021616682d105a62b0c24d808505520b44166814f174e03ac0438b9b018e2e8c1f1808505a62b0c163831505560c5c186843f024a115c22f8b9f14d247e418486290d261a442ac85d5172e02f413480dd0dea1fcc0ce8b8f16ad049616882cd087e053c5d380eb010e2e6c0638ba307c6021428382d31586055c1868ba509ee049436184cd0da220443fb87090f6a076c5cf825d0d261a442ac85bd0af20c1c2f7425d85a60b441668ac3058e2e6430886291742040446d41db85a60b441668ac3058e2e64155830d08b229a48fc92cb04ba18a45d0412585a20b340a78ba7010a0c3409285590d2618a45d084a91639049616882cd010e2e6c0638ba3174a13dc0a78ba701d6021428382d315860b1c5cc82ab062e0c340ed8b9f08b229a48fc825d0c52049212ec6911e6a16f404588091dfe487c14c812c83b70b4416684ad1639053e04282a9087e03ac16882cd010e2e6c0638ba307c6141c1698ac3058e2e64155814f174a13dc12e852d0cb2076c2558b9f08b229a48fc8f350cd619b404593ad0ae9076e2968157062e0c3436192150a921fdc51485750f7a15645c885af03b5053e21f8157082503ae16882cd010e2e6c0638ba307c6021428382d315860b1c5cc82ab062e0c3427a814f01d614b432c84ed0d260aa45d38515087e055c22b845f173e47e425586c3099a47fc2a487f70e12011c51487bd025a028c07c85ae81d7053c16882cd010e2e6c0638ba307c6021428382d31586055c1638b99055603ac5d28397174e0aa421f841388ae117c5cf91f909560eae266870924190e5e186853f0d2903ae0a784f505a20b340438b9b018e2e8c1f180850a0e0b4c5618157058e2e64155830d089e09745d380eb0d2a2e842de810105520e5c1d68047025e1c0c90f86bf0ed6022c2528a6908b22e7a1cbc30d0d2a0e145938c8684bb021415482d1059a0b1c5cc82dd010e2e6c22780c717460f8c042850705a62b0c0ab82ab062e09745cf845914d247e4209827702ae1db433491ff0de607d402380e11452004c053425d895616fc3618835102219e42f586110b3619720a7c2d1059a021c0638ba3010a141c154814f087e156427a82d1059a2e6c1f182d31586055c186852d0cb21bac2ba85f908ae1fdc3488b9f0d8612ac5d3414f859a0b4404380850a0e031c0a782a904ba29a421f855917362e8c1f182d31586055c1638b9905560c5c18680eb174e0b741cb85ff08ae19745cf861109564be21cbcba705ba156427a8b9b17460f8c0ab8ba504ee48742b781f5145201f4052870700261fa212ec43f0ab20b441668b9b17460f8c1698ac302ae0b1c5cc830d08be11645d286eb173e03ac5d382dd095616fc930414f8ab213d406380850a0e021c16882cd058e0b4c155831704ba053c092845f0dd5097604282a8829f0b4416382cd17320b4c5618ba10202156427a80871736031c5d183e3010a141c0ab82ab062e10fc092845f08b214545cf84ef07f6129432e86d10c22494a092c43f17322b0c5d0810117362e8c1f1815714d247e418492cb173e1c1490f84570fe61dac5d2945f024a12a43f48a2900261be2075c6290d2205d432e40c7810a0b4416680c7174e159c18b830d0d2619642c740c7862e0b44166860b173a150c2c785590b2613d404282a9072e0b1c5cc82dd010e2e6c0758ba5089e141c1698ac302ae24944938315061a053c5cf8461095616fc930922107ca20c451486bf0bde09ac13a8b9716ae009c312825d00ae031a0a7c2d1059a0b1c5cc82dd05a62b0c155845914d22c7407c84af07561fa40a78013002e01bc1b78a288c170b44166841305a20b340438b9b07ba0b1c0758ba505a62b0c90a8b1c88f7129c97c4397810a0aa40758087059a11ec1cb860b09af13bc828439788f613d42de82d1058e0b345cc82dd010e2e6c0758ba5089e021428382d31586055c18b858f0a5a19642a18b9d07ba19dc26b8b9f09561b443df882b0f2e19e430f8ba1066612141ba839689af0b44166808717362e741ee82d31586116453491f90666135c3368f148cef0b44166808717362e741ee82c717320b74042850705a6) (ReplayFast.packedGroup 6 0x298450282b50d2e0b8c1328441092e0f740ad876e84a311341ef825116b22dcc5b18b7108d3014452c43df889a056450f8a23144e2884058849707ba0ccc34b87c684a309a4226815907be0f9412880bd17162d748d58b690d2e0b8c15a876e87bf09a4226815916b62d945bd8b81056a125c1f08697284d09461f2801707be2cdc37786f50de61d54360809504a22d7c0288b8684a309a422681590d2e0b8c71f84c904a208645b3440f869634ea1b5c183030a362214bc1c91c3d089e0968d7b1af104b60c181851b71049e8dd8f2f080e46ba035c12700d616640968317044e0a5c332422780d6049c2d59236825b01ac093836b246d01ae09385bd081e089c2ca85cf0b9a174418184690a5a150c2a2847b0b22156433082ab062a0b1c169860f099e10fc22d806b025a15e405980b1149915e61498579041a30742978c228af3304c2978c0c85273bf478184031ded04b639e865f016604b4149852f86663bdc7888f09043e4b0216bcd2306a23c1a149c49b05262f0c54f8c1100a615e43804293893612ac1498ba9180a014c16e924d02610a4e24d8627105e20c490f86f3026229c40298a6c825b02cc0968aa1182a309c1378701017a0b5c10682930ddd04b624d80b3095604b45448c0705ba14bc599412d893602cc31385e7105e20c490f86f3025a29c407a8a6f1522501c24481e325962f8a32fca510cfa2c1c5258ae90162197a528cb0115ce2bbc5428a488cfb125c1ee83330cfa29445768afd0162083477b467d8d2e12ac93082dd05c62b92035c73d05a60b1c155806b150219f453f8bfd15062fb45fc805314e238541ce4a8197f62b7c5408bf7092e014c057839d244604c2542c2650c4e0b8c05e820d10621d5c128467d95c62b7456d869709562a4c33e4a7f89361a5c2558a93244220bc418921f0de629fc0578a710262014c5f44a7f94fe29f40298ac894e302bc38046fb99d63cc40c281888cfb125c1ee92608cbf189c83187008c5b3b04795821f1df9189e171867c8b4f05a4675447b862e1982113c227052e11a62c983170cbd089e2d584ea824f2e9409386090b4e13aa093cba5063a0c54131828b050a0a2413f85930b2214b42a185450ab213ac2d386fb0c0e10fc22b8661024e1844313862d14e211a423d822717ea2db45fc8bfd18062fb460082af05ae07ac1ee8491066612941fd8cdb0edd089e54282271822305460d8a8f098a3062542cb87171a2e045c58a67098b0f7419980b12161089e0f58169044e30846198c2b184e0fec1999048844f083464e9033207e1024113447b82b22a3c5418a67152e05a41068c9a88d32a74234847b098a2a142e2949919f52a160ac8a5f151a05a41fd8c9e898b0ad42558697098a07ac2f384cb1816301c54283dd066602c491844cb8d2e0b749dc8730898b1a5c262867b106a20dc97781e3099629ee24b848f1709132e34b86c307ba501c5b044c585ba0b8c5b7447b89561a5c549867b106a131423d8b6b16ce12441ee86c2898b056426284cb14f229fc1998bb288f707ac2558a930cf620dc34b92ef055e29ec00d847a95270b741718be488f712ac34b867b106220dc37992ef01be0abc05e8be488d31a5c23d81eb08d22ffc5fd8a8117e2129c24883dd02b20b74157876e88f71a5c5ba8b83235629945c482e307ba056423d4469856a07ac0b48a931812305c54582dd094e05642344a938d2e0b8c5628c2918462a4c253849107ba05643b74ac5841a40cc81f840320712a7634b8a9d181a2fdc54d8c1d16fa056405881eb02d2089a54ec69709562a745f38bef16ca29f417182af03d605649954a9d953a2ddc5b88ad316fd2a7615a81eb02d22b146078a9d02b2179a562c4ab07f6419c64f85c5180a0b742344a71973e2b345818ac5173647e415d8b9d14e22d745e58bb500362eda5cecbad17392e7e5d78ba717a62f345e48bbb178608341fd833322692b365668b9b97522e6c5df8bb115a62f02566c697159a29c45ae8bc517962e7c0ac801b092e0f7425392950f912b365668b9c975b0f7434b8333092e2ecc5358bad02b248c25d9c4ab0d2e0b8c2e28ce124c12b3609d804715992e765e38bab17662e74569c3fb0b8a08348ab4acd89562b2e34b8ac987ba1cf41ce84971b612b165628acb15922b4c5818acd05c60f7439e8697095617149304ba58b560dac18e8608974718c433145ad850a16b41184ba185d219e25ccc47d1a312e5e22a84570dd52e4626884d508692e3e01e8c3a96af00f485b4b279b06354c0e38d89033e0db40c28b1d8696241a561c4f1239d0e262cb838894d30ca426e4a45a36a3632514c5e10bbe0bbc8b2498187de1fc2493c8091981042e0ab81550215236e2718089001920264048cb2904714a4763466d87de19b2404c40518c920161a587f58cba366402a8d408fd30d2c65647d99a2a342c68980551a191f2e1a5932c8f774ca48e847b588ea11dc87c47b18f96459a18dc39106351ea626a92448e1308748aa840522791c1e0c4818319d51c160f582b506151c0613480bd01b91bfe1768eca8df30b0440246df89660fa415446d1861a0c5c0ea467799121d22337c11d022e0b1409d466d80fa208a334c351148a4ad232ec65d06964cba32ecd4d20010fde01a802f07ee0da2312c529225904161a681830209182e291838d0cdd))) (q (ReplayFast.packedGroup 6 0xdc19780bd06d206444b789a5098a263c10682ad04e6166c197836912de263c13284e509c20cc44848b250a12164c2a18545137624c41548169094640cc64d8229207240dc64e83ff0ea60e2a284c909000e07f41048953006605cc6b544c5806e0cbc05e8369032225bc4d282ad000e09fc9aa860f0baa175c4e689bf05ba11041398909098a14241018209126200cc0b49027201e062c6a9450984fe196c12b8238898b0cbc1b48909139a1a5c44480b10a122164104872d264a0f3415440bd806e115c22f845b084620dc05e8889134a02c43e38889137e002c068886d131d02f641b8789084600dc003845b08be115c267833104e600d44408701017a164c2a185450caa12144428c4502d221dc49c8935098a24f205ec7010016034410181fd110a05a44958877124624e405e80b102e63a52442c00b01a224444828873120202c4436c0bd10d91c06197867d166e1c0443948818f8e00da41bc4230f9209ce10382728f9300dc22f819110fa116c4b78457065e001c01a88fd00362cdc3cb87c788ae002c2e4825e8f2f21f447e801b12ee002c19780d112d202f48e58d408f13108c0c880370016001c22d845f08ae182499e828904fe150c01a80d10ede25bc4bb887d12e625a447e8333017a1c1c69d476f800e00d41978d210e5e422c3808881041a2212397c6fb12111c06197908b0036241410689008bcf1c1c69045798d2e498201bc03703230b342d6406b8a860e9a01bc06b045a0c2c7938005006e0644750845708be116c43d887510e20d0c443803504890646750822d061600242678457032223ec82d80b10bea1724559825f1206324443688fe848b05a433e419181ae001422d803508ae0d0c00481910b92097c122801b1559091612f85cf207a35640588d6712cd064606b800508b600d400484570baa17d406886fb0e0e06246ac8967048e40f201bc06b006e064412284238bea416a122c4e7006e08ac2f180d7045a00243078245019e0572122c00909ce0aa42f1815901ae0c2c79380050b26164432d852d0a8619541e382eb06d20fdc22684b3079a0f0408e93251a5e0914057842311ea23ec424890f1216241c0f684fe8847470c2e7422b88ae15c20c8c06b006e08ac22f830304720aa42178190845701ac11680371e4e139c211822b283a178c2fa8571896e0aa2115c89b0b7a175c11584ab1119108e03591dd006e175c0c8905a8617081c0ce419189ce00dc2f185bd1e4e08b42fa82a9094608ac05b82570cb608240fe819110a225d44a4844111a2515c38787af0966108c1fd89788323196c0fe82070412078405b82a909463c9c0c88945123a259443582b502d209b40ad807f11e60b94a2b8075252631743b241918d2e196c103820903c202dc15484a304763c9c00285711d9e24844ab88f9109e21e415a844104da056c07988cf002600cc1748345061648e43c4872f084a47940c845718d2e196c104831703c202dc15484a31e4e0b9c2b880f3002602d403f85e704da1c043ab82b502d215e4977872f106e064491081c91c611d5e466945710991c06136869725261c4c39888350e0a19e458d892c8bcf081c104831703c223d42f3884911921c4403a86c1011a011c026813b1145196e2c9865b054d179e10482071092515c46445718012033a115c22d047209640ae887b113621d416a82f10b22067434b82b510f221bc2ac887103c60554910826d20d100de793822d001217941ef93ed0c1a1824063843f0b92166c12f94070e0208ac446887b10fe226c43a88790956171415a81e3006e179c6518cd3043a31f201bc3431e4e15c42ac85910b1a08241038543006d08ae0ac825f06863c9c3ab89e9126e264c4ba8957056a09a405881e30af20eac3a9822a8eaf056412f8f270ae21d5c05e8929129a259c4d082b503c60b9c13780b10d2e12ac18580eb0dee264432f8543266e081c75b475782b2097c3788757125225344b389a1056a078c173826f01621a5ca3847578eaa02c44c389490b8a05cc7cd8fb3280a3e9a3aacec31d311c0612f89cb12da263444389bd016202f42e28ea88cfb189c59b8355069a415232fc44d0f91189e6ab904b0316404a2e8c1691a3602cc0588a488b9f34a45a28d1a8b57340468381851a0503ae1ee849701d515e634b82e7247113fe028849707ba29641ce8a670f2a1a5c255876a88d32d745328b6908d2289223dc69726550f7e22f828b0c1909ce144819c84a71a5c17384ab0edd094624b84490f7e1e5c1ce4037806e09441ef847b04a600541398b37239635d46d0817306662e540b48bd684e70054226827317aa2e4c5f080b1056a1a5c171850884e709cc16f8173015a35b46ba8d6f017a13fca0192fa84a709cc0ac8579145e28cc51c8a43147e0ad416f80bd1c7e1d5c129457980362cdc8e58d751b4205cc1998a3488f711ec5158a37147605a400d8b3688f7113400a847b17ce2ea45ec8c1101620ad417386970a1111ee59b91cb1b420ccc5f4816917550f7e1ef8a7314f22a245068a6b15162a1c54782e704da125c1ee815b056a110466743df87be281c5058a09141e28440b481730666404a1efc26702b60f7c53e8a7515362a7c5368a9905be110434b82b5092e0f843b743df80322cdc8e58d751b4205cc1998a7684a300dc1288a5b14ce297c52e8a6514c6) (q (ReplayFast.packedGroup 6 0x27e2269c9b9125e215c46e88b5137a271424d84ad088214dc269478989c61e24425c3df20d616da423c67d108e06340c19098908f1fa46d04789800a00cc00480d50f12241c485884914a621c419980171a751e2600480d50f1121061eb8cc303bd20de17a82ed0c6d1fa68e58b368b9f173c71d47c980ba237a3e3c15502b628623cbc2eb04b51e26414876f23be31fc43f476f905235623b5c0751d0d1d4e22484168e8f104463f80bf10fd19d61018590850b1a641ee849d0ed6207c32540c38caa13c42cb85b101860a14a4686748e5f0bac12c470188b60da2342c41d049e264a2e7ce291c6e387402a8e3889ff173c27f8eb88ceb19d406186550b2e18dc16084f1217519d66e584f10caa15441f985970b62030c34284b5055217fc2fa85670ce91a166e584f10caa15441f982850b2e521417782c1054e16242c08685055217d47944685899e1a1237dcf9f1f26041469f469fa282414c8ca8f17196a429233ac69f0b21196e21090ea8c4f006c3138da1030a35b2147c08b08a64a8406e4175851e4a6c0ba464d801e4942304c5d52865181e68c83428bef0fcc3a345d1864e1fa22a2c0431c3114be04b807e8a1307e417881d689ff060c0c68ed485af3a7416b8ea8887b10f47538f99080a3eba21ec43d1d3e10247c94469831a3cc221ec40715fd0e2e267936485af106474f42738cbe307c961425387ca03f2114c5a3016610f207ec4ab0af102f624b849909362c1201bc29f0c6d001e1398191006e002c00380eb08b6117c22b80bd066201ac2a2803501fa0824053806d2822033c114896f1262242444489bf138622840b480bb07f63d3a114c03701d6117c22d8007006a0cc403581910a8a0cbc28480bd01d603f41048037000e1514198806b08be116c01a80a700da34bc114832f07161f24129821d05ae3c2a129cebd0c4e02c44394229858e17d42fe8eb50cc103f6075845f08b600dc0038035032202f4198806b0a8a01a42e892d904a611a407e85f5045214b499e4469800e00d42fb838b0c9a166c47e890d19d6087429740fd84fe18242cd864d11fa212c43988a504de03f2114c45b08be001c03492d904a6174401a8457087e0b1c27285f50bfa198439e862b0bc60bac153864d03c223f4486846911ed03ae05e82c7006e0cc4035800703221514197836904e603ac330859b045200cc034860727be4b6412985f709fe4d522fbc64d11fa212c4808873114a099407ec01701f913fe05e82c701d619842fb8037065e198c19882eb0cb61604a044469909613fc234464d865e19f432691cb1b41193600c801b1081181e0038033058e198430385f701e61746003806900660cbc2e84607800e01a4019832f07be174696c82530a131e24436867c84a7001c019896f1262242442c85d1002a2222114c0bd058e03ac114860d061e0a92114c2090e5a0aa405e82c701d6198401b84e50bee1a2432d82eb148103ae15484a3006e09cc1978369017a0cc403581910a8a1844342863101d61954a1885930b1a078418e82090ab212dc30685bd0452001c01984e509c219342848931137624244a98859139a26fc15a826d02b60f8422082528a131124303850907ba0f9442e464d892e123c4e94607865e247c12289468a131a5c33a8417106a211c262c15b0d8508a64b789731312234c22483dd092e105a075c0bd0c620aa434284a3006e09cc1978369066201ac0c886070c1e16f418e827f0b221564114896f12e626244b4873d08920f7424b80ea84531cbc37d873d0892243453d891f12020f74075c2e30af102f605e82a9006e0cc4035888121ba1dbc05e8273006e001c197836901d600cc10485930caa1314306872d0d12196c114833100d615140c8800b0a120bc4259811d0ea625744bd891513a624f447589f703ca0ad413683dd092e112432640eb8ede166c01b833100d62204139822903220cbc1c590dd01d620dc59b40eb89463604197818d06a223f44868cd519ae087407544c58ede00dc198806b017a2204139822903220cbc003828b04fe17dc38083f70f8e13142848797043a3c2a3b7c037066201ac05e888104e60cbc1b48191000e0c0c30783f704fe1dbc28488fd0e0e3682440c0bd04e608a401b832f06d2001c0c885450f1221b4380860f11020824019867c8e030a2c13f8700910302f42c982a90caa00dc0c8822904e61514436800b066212cc08e87610666274a2a2c2030a8a164a436c78910da05a4199897290db0ccc49a478986662432284c4c5006e001c0c88229065e02f41b482a90a121c041ef8837166e00cc104872d0d121e2241bc32f06a20d548224701800e0cbc1fb867d0e0223f2284c0bd098a0aa41148191006e002c4408509023a00dc05e84c505520644114888109ca0c24258883710d914261988753091a1422440c4e50d0a21de259863c90db178c43646858d021a14436c60d063a16423a9c32f06621d4a41bc007065e1e241ef83f70f8e1e5c442818d23951f1e005832f23591e2600584e5065e0cc42f184b11912047428487538ec60d2c39a450992f626bc1068998898b00dc0038229065e02f41b484e507160fdc019828b06060f7c104872d0cb61a2c2b885e287170cbc8984229806e0cbc05e83690322001c4d2896f098a263c106822906060c7c1fb8909164a36ec6aa8d448453) (ReplayFast.packedGroup 6 0x20ac2af81ea81d7492c273863d0966108c1544063a49603f41a78191045a139c2f185bd0c2203ac031806f00fe0fbc2d38fc90bea001c154814b10ed169e075924b01fa0d3c031807f07de01bc0c8822d09ce178c2de80090c22169c0a5948909660aa422f80cf0879052e8ce815505d60a8c15380f5040209340a5898712ca27f44a2871304da0b9434e87048b4f0fbc00382090bf20a9c15482eb096652221a7c4c307da001c2f9857d0cc903ae8ce924b09ce178c2de8611066e0d0c68c84b30c7a0bac15180f5049a27a44b282e5029a1c3c3d784410849018e92580fd069e05f48ce8155032208b42de800509c618440ef8063070a21043188b9909aa0fbc28c80330c1e161c34b82e9174203ac41a882b0e2607aca2b855f10c9161e4ed89cb0666211a031d19d02aa492c07e819109ce178c2de80090c220e0c31e82eb054603d408b824d130e25944fe826d05ca1a740a687130e0a25142a6806303750d3e1f680070be6143433283430a8621020f5c94911f20d3c0f981eb12be3c9c490434f929e1cc447c4349829a1c343ad829c81fb492c11684e70bc6002431b863505d60964067845f0dbe03f215ec11310b903f627385e3249608b431b82eb04b202dc31a85bd0c220d3c07e8317054603d4089831f0b5a09344a288c7057a280a18fc8e113b609368ce82e91fed03f6126855909c6492c11684e70c6e18d42f182eb069e155c0048259019e117c2de80050c220c9437c81d700da4c6c25982a91a320f6ca4783ef063e17cc05e83490b0e03f44dd45878b0e134c4c188ab12da212c4924587818a16142af893e8b0b14dc29c89fa89a731bc762434989c6155c4ed8945118e261c50180b30a7231d218fc005033a00cc122831f0abe276c1a48986863f0c7c4aa4245922e271449f824512f912061f78032869324744a28a031ab621aa18fc8f9129224844278d5b12c50a167468dc5072a39ba126d24b09ce18dc2f182eb045a096400480cf049a0a1427384e3063d0a1611684e70c6e18d422f860f050a0c5c44085831b350a1622f822d0c1e0a9c2c28284849b139c31b85e309c6093418fc5a50b71093692584e70c6e178c175822d04b218d41a7824d09c6155c00480cf08be183c2c38285058a0a7c18f8519173212cc243431f88be08b4289942109a50a1622f822d0c1e138c15182a70902169c154851906ca4f82126d24b09ce178c116863705d6096405b86350b7a184418f859b050a0934470919d10e509362cd84e3069e155c002824d054603d4089806d0ea60d243c485ad919a23c415e889c849b138c273824c863f492c00484e70bc608b431b82eb04b2033c22f860f063e138c1a28635069e155c2de86110b0e14642d38325017a438419989d507c603f22d3c45f045a183c0cb93e08b0f4c6c18b858b05461204154431f868a492c11684e70c6e18d42f182eb069e002412c80cf08be18442d385870be61c8c15386f911020aac18f83330b59169e1a2924b045a139c31b86350bc60bac1a7800904b2033c22f8611050a183c39182a70df20aac440831f0b0616b415484a308920c9422f83dd045a183c27a875327c2004c05a835d0b76169c34b87be8b4f24744a285a7130d220626181d5096620161dc82a88e47138c2c2851903f2130a142d24b045a139c31b86350bc60bac1a78259016e16f47e48284869f1c8c161811318e606d455a42858b360d141a184e70c6a18dc3088dcb050a467443988050886279c49b853922d20d3c8be487393b6276417493c1105e20d440f87130342053445b80f510bb0b1415148058f1250443a94285919a23c447188f311c214e422184ab19ba0a122c3d24b0012139c2f1822d0c6e0bac12c80cf08be183c2cd8345068616f400286110b0e0a9c0ce83250df20aac1618dcb00da16b43a983490f12233444e88f11a66014c29c834b1c151e261ee8155233a105c4a28a030a720a121a4c34506860d242218d33126d1d4e24e849f118916b647089db121625c44998155233a0ba413681eb08f5161e925800909ce178c116863705d60964067845f000a0d1431a8317054612041548587098607ec0fc803327c115e61ca8fe281fb23843a989da81d716f4129867f0af20d042fa822d0f120d0c00280c30c22195c2d6887301d6130c0fc8033100a18c407e88470666238442d89db13a211241f2848f082d03f648587c714f6243c48e83dd01f920161a080eb098607e40f0867f0b7a184442e8805108e0f743e3890f123a125c07ec44901f921ce15382f12682130a42ec67f068218440f080eb09860ccc0fc880481d7161c075480591c2273c4ed89a7121625c40aa84ad0995094e2de87890476138c2cb80c3100a094c2ea85b70b6209e432b822e8203425c08080f911cd094e1a1857910ba0ccc224840111c2273c42d89db02aa094a42ed1af0696465a402cb3522ee45fc827909d065a337c8fb45799372215c46e89bd1396125c0ad83e1095a11042bc4789868600242cb861101aa1e242de83730bc6178434086830bea0aa41f68805131a23744de80bf1b3d20161168005018621b442e81bb200a019c03f82cf03be0a9c67a81ff006636946d488051b6521b6009819f23c220a4586887090bb001411c8031033e2cdc11386529097014c2aa4789800a138c3c4819f109600c242cc69d0d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f610f8975149e08b42ce89e280c703f40f589e905d20b741e3919d00c6002430881c70492264c12f80b7019e09f43cb825b13520c3418f8975055a0d2407a80f9026e22e218fc27d158e096a0f5c2dd078e03f48ce806309ce002430885a304be02dc87880cf04fa1e5c12d86370c7a0b541868311063e15d458981910caa06e42df872303d6253c4a482ad069203d407c8137115107ae05b81eb12d62494157834901ea03e409b88aa83d702dc0e381eb043224b41a480f501f204dc45341eb842e1a5c0aa82b503c607ac3b281c910311c8e8108419204916fe05b919d136e25144c382b5069203d407c8137118d15d600480cf063e02dc8ce87270b7e08bc2ba82ad069203d409b45bf8e4e002408a872301f2231c2df88c28e4f26dc2df89b28e473f4420c8fd48cf32afc3b245a3878e0b740e3824901fa018c00480d50bce168c2dd465f883210747b645a38cbe106420e83fb1eda168c4cb465f9ee210843a3812f825e43aa321c25f12ce1d1c43f80b105ad16b62d6821d043e3c6a2d6cca11d7d15d64c385bf12fd0f1e16e83c70aea10648644575878e0b7407e80630aea097c2d685e70b7604bc3a38f688bcf16fc2e189a08b7728042e2899c8b5b097c7c085ad0e8e26842df8239133915d603184e7001216ea1e3c2dd01fa018c27380090aea0f1c2ddc0d5019e09f43cb863d063e43121e3c9e909ce097c4c985c10b5a278c1a185a3045a116c063923f1a3218d458889e10f4e0f1c0c881d9245625d44ab888d0abe02e40588ea48b5b3e04127908c8b470d0c22d8f188aeb03f44f482dd00c6139c00485ad0aea0354067827d0f2e18f42319207219115d64f4825f132617044f1822d0b4615d22d6c5a704be264c2e089e308be116c44689bd01723dfc967834b1f1217fc7c345a789ce002427180cf01ca117c835861b12ea16dc2f3890e8b4702e47b445878082431a2bac0ef111913164f483fb13e911ee19687e526d10d3e12381c6863f0d0c22e8f1885bb018c595424d849a0352129d10f083643d20f5c217043211ea0a9c5c521a503f647988e300c6139c004815301fa18f447383fb03d6097c126d2ff0f2d07ae471800901aa23542e29157216a091c7d8415391e6238c03184e7001218dc4788153045a1e5c06a88d50b8a07ac2cd85a3149e23420f5c4e709c607ac10985b882a723c447184e70012138c2d888ef0b3a16fc0a981eb231e03520f5d1612182097c7da824711a9054e00480cf10de097c63f8fb481fb0024471844111e6018c00286110c62227c16e80fd11de16fc2ba88310d7e1bcc8c988d120d6033c437825f18fe103413b8fb1080e037207ec8f30012238c031819111a203f42e288d504be033c1ef93e102a64324812821d1dd1054e20c87a702972bc486b40fd8322234400480050c62227c471806301fa035446a820d1f16455c63f841b10de4524097c3df0f4e478207ec61111e6238c2558009000a18c444f82dd0cf220d4220869700c6097c067845f0295018e2738009000a18442de85e3249608b407e819100c6238c47988d109561a5c220812f0c62227c16e8679106220d4379814b08be17e42fa80cf10de33ac0c4815d0cbe060c0ce88c8829712cc36f82a911c20f6c1f78497098a2112097c44111e612ac27386110c7a239c16382eb0546123c1fd825901ea11e405b86430f6d018e07e924b045a139c2f185bd0012018c1788259019e117c09782f104b202dc273861107b60aa4259863d058e0a8c509872701ea09344fe83e710d504be27385e3249608b403182f104b202dc0aa80fd0b7a1844097863d058e0a8c39380f5049a27a44fa89fd0882123c34e8644825f0024273924b0bc608b403182f104b2033c22f80b7233a055407e85bd0c2218c425986df05520fb4075848701ea093418f89e9136e27f424b844105b61a749c440eb87620ecc0ec4063a33a492c07e8191045a139c2f185bd00121844031830d05560b4c16382590c7a02dc06784b308be346415486df07b607ac4db8987118e0b6c07c849b016651ca031d19d01fa492c11684e70bc616f4004861100c603ac31882eb0546096415380f5022e02dc0f0824d12ca24741728549040a05344fe886b0e2201d41f386c10122011c96c40eb80c6492c07e834f233a05542de84e709c6184431e84b31a320d0c07582a90dbe0f6c1f683ef00fe077c1ba8483025e052c27a85f30cca14b42a981ff036e011c1298ba1105e20cc3ca87f302a627543de895484a727f44e589db0d3a09420a5c4e70c7a12cc15483ed07b61b7c9258d1901fa08b42f185bd0012184430786550296033c12b82a703fe42bc09c81eb13d226dc4fe894513b6231c220869d23cd07ae0f58417048b110422489bc83d7126c24b88b6825f46740aa8903123a243c47c8907122e242c16d8443092e04ba0a5c3ef07da08b4002815d10da06740dc80330ca503ae2598d19068608b427385e30012138c26a843f08be17e42fa83cf019e001c332838302ba14b42a9819d036e2474483890b008e2b2a031c0fd249608b427385e300c602dc12c82eb0c7a12cc07583ed0a7e001a075d24b09ce178c1168063016e0964175863d096634641a182d502ba05f407e834f233a05540c885bd000a138c308851901d613541f483ef0c1e00cc32a82530b0e06e434b8ba1048a) (ReplayFast.packedGroup 6 0x3dec6ca824911aa3a84a1c84bb190e159c1e883670a2e01fc32182810dc708140cd46819f6209247c2464b80c611a401580fd0b4e002406a8ea10a7f17fc21e419589ce1a0429f85e0805703f423485a700120354031802b032a1a04154861b8bea10f20cac22d0b4e002406a923f06861bc42df819f0a020654483908b1a7116fe0029210832b067c28088ff10e2241c6ce824916620d347cd402b81fa11a42d3800901aa139c2f081950056067c47f89190b863dea015c1c709ce11a42f080fd0b4e002406a8f7b0026065427384690bc203f42d3800901aa018c30d864b1b2a092446a887f133a23fc256844704ee2b8401592d10b7d192e1b085ea8c3711a40ca861b01fa169c00480d500c600141a18035006208140ce82811b2a092443f899d131a259c10e821f0fb613dc4cd85670e59186e00984e70bc203f42d3800901aa018c7aa8f4b0492235443f899d11fe12b4223827715c21bbc94985bf00560d0c9648f4e8b7f235442994570b1750e44a6419589ce11a42f080fd0b4e002406a800502fa140401a858b1e92002406a85a70a02004c27385e1030a06047d98f870492235443f899d088e2b8437b88110be2166c10f81948b17002423480d501fa018c2c585eb0de1162e1b086f08a0335642c585008b4f1d1c63f886e88d311a411685a584f2168e27384e30b3f16dc82d45758b6e10f22a4c5750a91162e0c18d1c8aeb0dac0e34573919e02ec43c45498a0215cc05d88ef0a9223b22b9c897112a152627c90268a0335647a3818b1ea111a603182f309ce0024271825904b6033c34085d5055211740728343078f41ac30d82718b6e146c0e1c1a1123223ec4838d2119d61684798870906aa3c420d0c4e309ce16dc67584ff09c6139c2db81a112da11a469041a189c6139c2db903b108e08744bf8409080a13f48d840fd80c6002407e80d5019e0bcc13e825b0d0206842d382a88343018c00480fd01aa0bcc067827d04b617544f1867f0b7a06840e183c7060209c40cd43c7838e067c487830386d6354c0c590268603138c28d83f527990a7e14f818b031a38ba14fce33030638f2138c31712ae238c00284e30a9208140ff819f13c2217c03f893720e601d44e7855300d214dc0288dc283870f6c11d81c103b214240eb81fb03fa01bc1f5890f03c2217c4f089bd04ea1b8c22780192402064a0d0c063001203f406a82f3019e09f412d867f03d6255c0d0834900f301e40e341a180c6002407e80d505e6033c13e825b0cfe07ac4ab85d513c602dc47184e709c6184418189a9034203d407c88b91a5e279c3728301053d06860e382e5038625d411782cb046a0aac16688b90b360a744f38b0f0341070e172869b02aa09c4156829d0ebe1d64389876503860522181c9e309ce138c31585a513ce16cc14fc9750b3e309481641eb8606075a07fc1d912ad03f6471806309ce03fc0f5868304b2264c2f0829f01f90d2604c807e80f301e47214303813e00140fc82dd87d600ca07ecf6903d603fc031868304b2264c07e89a911c608344ba82dd01f21b9445c42dd83d603fc031868304b203f44d48993041a25d40048f410dca04520f5c25f132607ac4f182dd06060c7e0e382491ef50c0e0f589e31ed20b7612f82dc853f02e414f41eb84be264c07f80fd1352238c0318009063e0c0c31489dd023a07ac0838eae8607179412f89931352139c27189e7069225d42d9820d0b3e0c0a1a4c9e711c6097c4c985e51352139c00484e30dca16c408a88b90b3a03e47578fe6863f03fc07e89a911c6018c004831f0c520f1c1a486e5022a3c4c45c434993ce179427384e3069225d21e3c25f132626a44718009041a25d43728115117203e40f9431f84be264c4d488e30012277408e81eb020e07ce79f82491e8903fe47180fd13520b6c0aa806309ce0014271830f063a0c54131822d13c60c7c44680ff12ea09e4140899318fe178448781f3078e0ac415782b3117224dc4f381b700b23c9c0178517146107ce0f281f312ae42e44f043c788a61a6c97784c71026004c51884f5046a166c2f840ff863e223411689e30d360c7418788e301fa26a416d8063055a0f1c12f827b0b7a19fc48781d712ae079407f84f509f213f44f0942913790f1e10a831f111a08b44f180fd1352018c27384e3132631fc2f0820d03d618a44f383498b6650f218fc22d13c603f44d4806309ce138c13e8283132617844ba820d03d618a44f385b30b3e3e24181d095049e45820f5c9a911c600244ee811d020e3fa47a1824f1f8503f607e806305de18cc4ee862b13ce124c27384e30c22071c0f5830313c60c7c4c9815d04b209ec37c826304fa243c4ba85b3111a0ae481684531f8d0c7e0e384e70476091c12785e121a50c0e116825905bb31fc14fc239111907ae0e380fd11c6018c177863313ba07ac31589e709ce138c2cd82dd132631fc123824f111a3f34869829f0bc21a04116845f23c20c0c15382a906ca065c2c5851885bb097c0ae85d50df2278c2cf897481fb238c03182ef0c6627740f584a90c56279c24980090c223da47a48f41022e0b742cd80fc85bb279c41d84e709c63de416e899304be175418042dd9ef23d247b481c709ce08ec1708249029a3dec6cf870d0bc217cc40f85e51ee6192c0c2857318921f0428041eb81ea03ec15182c51171)) (q (ReplayFast.packedGroup 6 0x77402781250056097c7bd82390b4d00ae027802b291e03f403186830cfe02fc1f68193056607e40eb42b387de0fac1f483db09c6184408f81df290e18a4319854f056623b447088f10a663dd2159c2f906020acc234894e856712b40aa8e1f00ea25444aa896308860acc16e430188d2257a17cc4ad02aa216c42b886910aa110c159886505bb127434e853326da19420c9c04f024a00aca4780bf07da064c11c8fea85b73d6c7a681851f41064e8f083ef07d6064a0f5cf611ea6060c6a1419389c614643b788711092241c00b8d41081e34f20a6c22d032502fe03181250baa19fc341822d009e00aca4780fd0b4e478400981eb069205340168027017e064e287830a817f02fc46788dd108a23b4221869d03ce056c1ed8009000a18441f481df11c2521c314863311e2227c24e85330566194441288270d821fcc36180930aee107c1e940bf87b6055425680bf129a266c4c688530d3a110c28386c10f7e0fa40ef8991290e1274314899e829b00141f58480824b013c01580fd00c6139c0a681250d06178412c827b04fa0c047f582db0176064c46442db9fd60c04438819387da1522092c125029a013c0ee802b09aa03f4031825f0b4e064c143922b005a0b6c05f83ed131a26742718515133613dc88c42db89c6235447788dd07da145447684f705f242f20c9c25f0602055c16d801305ba2354477826b088a0e94467817303ca064c85e88ed09fa0fd446e43a584d60bd40ec81d50ad2078447684f903260be6123915a85bb0c0405f899d088a0be42c5801309a200141d282ab013e1a541889449133613e488c409f800a1a1c153809f05b90e960f282e504ea1a6c0aa83db0d9e4bbc360881323da28b442983f913350be60aa84d1061e0c7418a828324b61a544b382f912990b6e12f815706021354268922b061e0c7418a828324b61a5416d8155017e25344ce896705f30b9417c892902d240ba17cc3db09c606dc0dc852d074a15fc2a7899b0c56142c156898a85b7235446791df02e60a5e80d818d2179049602781dd00561344031811f05ea04941a08b2a82af23fc05f88c8829b013c01584d100c6053408f82f5077204920a6c063029a15b40ec414d809e07747bd804f0056018c27386830cfe178412c827b04fa0c047f5850111f204e60e382971eed0496273869503ae05742f0411f87de01fa027c1dd0056523c1ed80fd00c6139c0048611016e035406782f304fa096c33f85d5009e049431d811f04261a6409c88e713de25e40aa84ad088a4fa440884990d8504e61ed8493027211040aa84930d32191209cc8ef11a2111415c82f8824b521c17983db00120014271862b023a0fa41f683eb07de077c42c8515024a01bc03f8509200a075c0f580690aa60c5c33281390b36053425282db02ae238446e8845119a232402882fb803216aa16dc495092222da0abc1550eda4a5c35f82fb05b617b44d9414d91ce26ac4e8893b23ce22ea092c4450886271a08fc3db13e627fc34d844507d223c40aa89d909221912027c0630012035417980cf04fa096c2ea80b703ba00ac26883db01fa1844314863308820fa40a6811f022a121c07590a307da0fac1f784b50376216402788f1136a27648f38942809f047c05e8125095a238446e8845119a013c2aa412582ae133409286c5018a1d5c29c86e6860b01d494b414d8882002406a80cf04fa0f6c0a688f1118a27fc4ec8155095a125c372869b0eda260c35f9192829b110400480d5019e09f424c814d095a23bc44e88e107da0fac37288ed11ba234429984f70f35053627384e30b62002406a80cf04fa02dc1ed814d01ea0fb425a83050b3a00144c081348b3b22dc45588c10a66134a182c00920d6033a0a6c4e709c616c40048005029a1b9491a81150aae01b46ee88a6829b12640a68155060a23bc46882f9a7d21674969414d8d321264266876d0d861b1435f8827029a23bc9f488d0829b053417c82db1f76193a0eec063001216f40ee80d522be033a25ac4e307d20fb42a7446980ea387a0eec5bd04be00aca4780fd0bd6077432f8f7083bb00aca47865b01f900ae07e806309ce002423480d5005607741a184b508be17842f582530c86196e342865a8c8717ac147898d09c6117c6ca86431e9e3e7c7c9834b1f56146c16b817d0fbd190e27384e308320fec7c78997080618a42d88fa484a7139c22f85e10686094c7d886431f35192e1a689068c87101416b45eb8de217ac855841b216917ae20e8421214912d67508062851f09241278d9483bb00ac031845d1d4106563788dcd1ef500ae031802b032a0d0c1af85ea832b0774015806308d2065407e85a70012035418f802b00c611a40ca80fd0b4e002406a8d951f150776234887f0c96267413b80fd088e2354256828f0056138c28d8515040e018c0ca85a71d42133ca1c8567129a1a541eb82e5061e01bc0cd815100260774387428f8c96018c234802b032a13d407e85a700120354308828f0c5218cc25a82a9087e190c43f899d133e262c13b82b309321674a59464389ce138c2d886f10c861a04967840304923e6a321cf8904923ed2147c0fd08d2169c031802b032a002406a86f10c9613d43778393070a0d9c1c386430d020fec44889ef04d2170c14784051f35190e37888d5132e190c1fd82150df63d3a377c6f109c6) (q (ReplayFast.packedGroup 6 0x14640ff81b90caa0bfc1168f230f6e06d416a800524da004c29684b705520fa403383db032217940be84f50c7e011c0d3812101220a7c15086ff03b201bc3ac8d51042e083410c846908fe26c2150c95f109e25543848f01257a0f4a14fc1c10d0601fc729412189ce0a7c090863c853f00ac208863105ee07040ec8b11038e1eb4862413f8056027c79384e3010e3ac428a82d10a3207fc0dc865505fe08b479180050a5a1edc25b82a907d2019c0da819102fa13d40238411027e01bc08f8b110eb2070481590bf053e1eb48a2429f843e449209fc1d905ee048615088b28123087c09f9216810f00ac04381ff033a3ac417c4087813e3c9c01584e701220484043830f083e195491a8eb1096e0a7c17881d905ea50745888432853f0014019812d061e183c287807f0eda1efc6c4862b05e61a0c3c48b25129a08344a440878242024404f8f27200a01fc01580051d6212dc01982a9025a0fa404382bd053e1a0c427801912a10af66c4827511da21944ea89c513fa12bc3f4869708920cdc1ab427589f615fc4e54087805612dc15483db025a3ac403f86290d2a1bec45885bd0f7e077c341833712be213c4a88961003209d422780868243027c1688f270f6e00140908147025215bc0518ea105730fa49d24147879a2012090c09f1e4e00ac273830f0d0e107c2b7865505e23ac425b860f0bbe1cc2048c09f05a23c9c3db80470f8e212448b81f5012207dc0dc852d0caa153415c890b0ab215dc0a387f300de04a492d80db05da48d40904091922e0f9c0fa88c90c2223e403a80910db220ac94982bd0c5618a448189130952041c40d42bda6de4f0448e42b9813e3c9c48b884911921edc023802b0a5a06cc32a82b911f240140ec830f00de183c9b58eb120850ae648b8849000a01d49b58eb100661d1c821409f8f7a0aa41f687bd05520fa43db87bd101a107c15483db008e00ac002861100ce0b3c0dc81e1063a07fc0fb809f057a1bec37282b8857b139c31a82bd0c6d0ae640f807f09ce138c9e685b30dda209415c853313ae25c427c88268573216447689f910ca25f44fd815505ca09d404882b9294514ce27384e30b6620444c1897f0a6613e47424811904e13e4433881113fd209e72f8e33043e3a22412c94912be258c427881112a91bb637686831d6225244af896312aa25844a8850f093a14cc79c46ed9d62089a04fc7b70f7a20340028067059e06e40fb81ff063a107c154802b001215bc26183b5013e096c376843a903f232442488f91236242c48b88fb00ea204615c8533216520362718e630a9d1f6e1f483d70f83109c15447bf8a1e1daa3dec02b09ce12c48a147b78c7606ea3c4c8d710aa01d44a7476d80fe001427180330a32183c113936f0a1e1dac341894912a2213c00c8dba8ed70a7c68b422789c6146400280330ed6143c113906c8ed7138c28c807f1192212447c90430ed5028e004862b0c520472050c2a908b2028c05082051dad1d7e63181c68eb7378c700821f1c191b6e002803301d9023e047936b0db627144ea879507391d66428936b12f919ce27181870ce51d5e28a82f88a17001401884e30a2a067c0ee850f0a151d4e27384e30b6208d2026c4e30a3201342e98ed88e8f138c1168457192a183a398d15108651c8e123824914350136002803109c614540cf81bb0e46241c43888f51092410c4518017009a341a391c4e30a2a001401888290a1e3622384c1e903ea213a32fd0a90cbe22aa37dc5d30d291be60288fe3081d1bde271851b09ce109c0e1c5b703851bc611785b68b5b16b48a38ef920691bbe271819b033e081c28a46e38026006c00b88fb0dc62142373c19f1a42193c2d68ceb0e0e3cc41a889068927139c2718235092608ba112c2250e111b1636285ea8daf056c0ac883e8d8b0a3c6ed82471c051b0e0f18fc48d33091c02746838392071a322c48f0c89199647d93c309a5197e85480af10f51946328865b9052212440688708ca3138c28d8d2112fe23ec1a4896c8c9f422c59289068c8725fc43d89830ffe22aa31dc0c320b518ce23082a88bcf278c27c89e08a6b225443a85351131141e283890a8b770a3c2f5412d844e04b480b818b20d916ae18b81d68b3b139c76581ff0c6e0b44153441f861a3a6a029c41f00a624ca2c5c4e32481142e00283eb0062138c2a98069033e0774414850b1abe341c8308db683bb0fac00283ef006607722c2c9cb138a15fe2af89508ad3251449f855f12411556973816c8a7314e42dd89e28a93089c832906c8a73179c4f485c11325143e28789f909f6271a287c4f909fa2712285cdad1a6235c2096cd63025a35e2283c9170a6e23d2029c41f00a6229a24ace7b1cda0e3c6e144938cae16c2243c3ef000a0fa4033441f890e013420f44879086014445b446990a6083442a4121922e23fc48188fb0d3a0482222c34d0306429a20fc05310b50bee0be80050066138c28c840f05ba1b5c17d885a85bb161416e440f9bd6378c0c18d0880a73b24029884c87f3081480343d3812a07d40f3895e874b00645938846869313f46c4430183fa075a17cc005050e00c40cf42dd927e14cc4a142b3a75e17c20eec871161a0fa4329419383fe0fac7ca41258b06138c1f5851481fb00cc07940bf89fa42f2031c247208206148ad404fa292106c8ab402b81fa) (ReplayFast.packedGroup 6 0xe9442d4087810e0704042905b00ba00ac00284e31d6212dc15480c3023e0fbc1f683e900d2146414f8e4d0406059c14283af0866174c728827526dd0a7e00283e907de0174034811f20b6030c1d8816b9c62392472790611b81021e0e0808520b601740158411000a021c25b82a901863ac41da83ef07da0fa40198f9500d205ac2b784c31a66199c0e3833f0efe200414f8b271b010a7e32d864f07be059c9899118810f11fc341905b00ba00141e982a901860fbc1f4806902d6064c6fd4085805612dc04281c107ce00ac20882a9023e0a7c17a88b108c6120c24a8e510aba021c7258caf07f9125603c802b08221a0c7ed910b007e156a23fc68320550bd604281c10552047c82d805d01860f9c00283ef07d201a4101816b0d0637ec0c9902a840738c417a8203083e24cc24a8391072a399a20fc1af1c9d0bd67468e7d20c237ea14fc0850552416c02e80c307ce0bd420f83ed0382047c0be800511da24fc41e89d507de01a414f8864883f070408f942285eb416c02e80c3055202141f3802b11621b7c142c1c1023e00141f783ed00d223b449f886513aa01d402882030509021682d805d0056021417a88b108fa0aa4061841f07da257a20fc2a91162248400286df07de255442780690a6e01446fc42f5805612dc02e808507ce416c15480c307de047c4679423109e20e4490817d000a01a44aa829f80a237ec0288fe31b8637ac0388cbb26e902161f3817d20b60174015841109ce001427181d903f206a40eb830d061e0bd41768837033a021431e865505520fac1db809926361b7c28a8069053d0f9e0be802b09ce0f9c25b8301055218dc1dc83ef07da0fa42b781c103f2496c0ce8eb1000a0174034905b0cae030c015841109c6454428a829f832204ec029829f1a6641746ea43e7805612e4154867f076a4b6a0acc15502b221ba1c1c383074d0c0615483b906020bb48ac43d3896e00aa1d5c62b120502fe28091df01722c9444b88870496091c05f4357800a1202180c3ed0add0bfe25b843285f3139c40342bd87de0fa41f6850a856f4544213842904bd0a8625781508527006c31387f51b5d09ce00480cd11a2259c43d822b817210f2113c07d03b1080e3418dc0835307e40cd830f03ad064e0d7911c82d7233403a884c826300cc76b83ef1a1d048625b82a9084e0f3a05ec16b00f1021e1968e4a810b00ac27384b1035101760158eb1001204c40028085006a02f42df827b019a021c100831503720a0413187b700b20174271809d0242004c0d3802b0822139c2db865f096e0aa421f8193154a080c2ef82270cfe1cb42a7422789ce00140428131006a02f42df827b0f6e021c02c805d09c60274090802b0822002406682810cbe069c0098263096e0aa421f81930b6e2a941018427012e496c79384c31081080e1d58f051dfe3aec74c87e11d99064e02391c5132221fc4b3849f056e4a42098c7b7010e021404e802b08b215c2090c02b045a115c9f685bf055210bc3c540bd8f6e021c042809d09c600ac05e822b0a2902f627a87b7010e021404b809d00ba138c02c8201034e00ac2738f270f7a0aa422b84590ea616dc32f80bd0b1e14b44208429084e097c09083ab052504864ce91c510fe1ffc4cf40bd8f6e021c04284e30056027479387bd0552115c28d8199172e107c2b3859c810b021c336808702421edc043805900ba0804023802b09c6047c25b82a908ae1164042851b017a13fc32f8753046a295c793858a817b228c4388907121602bc1998ee2810b116422b843f033e4bc4048809f09ea197c793858f017a14b43218ee3010a271c3cd89c8810b02f479682b702621c0c19986bf010a275a090c20107de029204fc4e3033e49b41168514810f1edc015800509c6021c26a84cf08ae116422a8031013e070403f81210326146c28a81ff24da17dc2c7831500ce04dc75983d48327070403f819f0cea089c0b386831c990486015808708aa001422c803109c6115c048851b0cb636240b3802b010e11542718457000a116401880910a3613543db84e71e4e080c2c985670a8e18d431b941100cd027e015808708aa001422c803108ae135427181210326024428d865b013e35d20c9c0050062138c139851b0cb6064c6ba4273800a00c42718272824300ac090808684e707fc0cf926d25e214541878f270b1e0c044b1852d109e254443c8949002e09ca0c9c4e30a3604fc0fb859102cf143c821409f813e04fc2b5850e827f25444b084fd11f1048622a845909aa115c21f8121000a00c4271813f03fe067c93692f109ea14541878f270bee163c18089630a5a25544a48961093a1e6a09fc0050062138c28d865b1b12354c0c290430406512a090c455000a1164018845709c6024428d865b1b12027c1b58d52813f23e42b590428123115422b84e3033e49b45cb8515062a3c32043c1a700561044271809f0c7e3c9c1688087024204fc0e081f70372195475891510a3214540be85e5057a071c3d690c5012243ca09fc02b0ade130c7588ea102ce0fa40c9858b0371048609f812105420704341807f1c610a86090802b013e3c9c27180871d621454168851903fe06e4116926d002614b425b82a907d20f6c0be84f50f6e011c20882a103b22c4415ed021053f1eb40e34121827e00ac04f8f2709c6021c758851505a2)))) (q (q (ReplayFast.packedGroup 6 0x12761d9849c8d2b39240e4907a8cfb41f40e48e4a8caf195c86246759b56036478e466987e20da232bcdd71fa1195617682a4885b10b43e0465380324ada322c18506b5190e9f280cc8c7f10a415446398a4642da1afd48f06be0d0a31bc1af1be918c6884852122210e7e1cf82a88c5718a401f81231c86392c0008e1e8c533f347a08fd500023f02281c18b0a05107e6e0841f1c610d7e1af82a88c4f025c58b460f84ee037a0a7c1ff029d063e22986bf0de6022c0c780e08b0316042b7438d8c1e37ba195c32b0719183e6258c8b1bf117de02091388ba7012c334459d882247422cac419169115e60e485b524524df22a3c019246d151600792808a6f323c9884027865e10d2011c023004e21ec006444788a2111c5be453388aa10d227cc4ed25c112e6a008b490d7a11b403b91be84bb097408e449d87860aa224ac3392049124e22c846688ff00ec25c4111827e00ca044c4950a6e12742a3832d0222022423f90450a6613e42bc8cb50ad200fc2a2447f89f215e42a3832d08fe0444249904f0a6632d42b48f97007e1652249c547077a124c299450f8492143a249c4f90af20cb40888493008215a42038e0f1919124e27c857908fe04442498185196a2c647c8871f01521adc01f8fee8ad306142b4459581523fd22c5c523247911fe23f85468ad315a458c447f8a6e14cc27c85790222101c2c590770a3e0cb427c85790222072461a859517e618e423f4595822206145ee847e8b1730bc6468d2b0392061465893828aff15fc87044f9893a151c73484f90b16148c24a818509f20cac29985370b1b33f458c458b822214cc2038c5a8a8b04440448f8f01523fb21c8c5230722151227cc4f9077e044486c457f8a4e2be22bcc1111c8915de08181448ad311bc38f455b808642da2a4c32b0d6e17622a3c11121b514de08890c28a670444771450f99064c0a285c249187d141e19585230fad13e6088808921ad12e60d78c4e893b044483b44958222436c23f811109de2cba249d04f077a411a23fc11121b90e3602086b68207040c7224175871a0cd41a2817488fb006419781ca888b00fc7254433896e50320fdc1f703f62aba207c18d02dd0f9e2208644815b09a4056417b865605ea15ec3eb057902f605e8e3083bb0fb40ee4063849e018a0f9c3e703e509b6136870487e70cac79d43e7816e3aba085c04302150ca61948dd087a711f463343ab86622af2150c2e905410e2e1c586de874b138446d406b87e601aa18dc5951f910be60fe8c9685eb0b1c5d142b38b2e16da14fcf630e150a4e194873a850b17cc2ca84ef0b620b34828416b8bc212e42ef41598152033a09fc1bb03fe4c7a026c33921b100ae17880cc8033138c00284e70056104482d8019099e115c22c84550b6e01340e0916f01a62b54249856d0ad607541408751030e09e42ef816707963b5c32d8dbd1aea36649c38da6817f001427180310b7e089c2b58514810f004c00b801b0cda1bbc424404da0b6139c015801908ae138c2d886570b6e133c22a8459009a08bc4a88879000a0a040c38ed711f204fc00d8d88809b416c273802b0032115c27185b10cae16dc0268281045d0176134827713390136015801908b2115422b84cf00ba0014271851b1dae056421384291282097c0b58167009a021c464887111fe02e47b94087803236240f1802b08aa116422b812d0146006c04340a384be21bc05f887e809b05ac00c802b000a1164267845709c6139c82d85b70b620174061845509aa0ef41e5856f074e028c697806d0142013213ac0bf11b905ae00c802b08ae138c22a851b09ce416c2db80c309aa034c2c941598056006422b84e308aa146c82d80c308b21354004815902d6164c13a82f9235909d618e83110056006422b815d167e096a0b5c02b0032115c27184e720b616dc22c80090ade130c3438439019a09e412d41598056006422b84e308aa146c22c815920b6139c2d8805d018610fc26a859b0b1a21640b3816b119223d4483891910e2245c17281e304ee17c41f1881305664bbc9b782af075505ae004801909aa133c015845708aa138c28d905b00ba030c2c68167000a116476b84e70b6215240b58569125e21d4a2680a3019a0a4a0b5c1e50056006422b845502ce001422c84cf1dae138c28d8087108e021459340878056006422b885908b2056482d84e709c616c422a843f0b3623744e289c7110e0b942af82770be2272c409862b25de0abc4d14085908e111433e401982d601bc043808520b601740158411000a3ac425b82a901860fbc1f683e900d200cc00c81d911f224844aa895f109e14dc028840e8033001427183e907da14641f7803300d20ed41d8827511ea24bc426893f1266211c00c84fb0af236da13ac4e30a32001401980691a6609d40e3836b2052408c6f08523063509d62718519000a00cc03489071092194c3d6808306a237a20b5c087010a416c02e802b000a3ac425b82a901860fbc1f4806904060ec41dc816a8407138c1f68519000a0fbc019820303b223e44af895109f61daa101c00509c60fa41f6851907de00cc1d98b11040623d449783a51099080e2718519000a00cc0348d3304ea080c48b89071092242c329835100a24daa101c40f1642080a13ac00509c6146401980690a0e080c37c853710c9080e27184e71376) (q (ReplayFast.packedGroup 6 0x253c2de89b305ce12bc13b83930ab2488441886bf0bda464c2cd8fbb028225aa1c9c019026a097c15b84b704c21f6c244838482c304d43fa82b7082209840b48019038e091c1c983d503b21f840e48161129a195c12f83af08590f561c981350fea05a40e38247056e10441308019077a12e432b439382d200643f942b7826a09841ea83c10aea0adc1c98e2a8aeb09841ea83c103b204d40388019046e173c09cc139129d0f5619383d500e2006411b84890aea173c32b8613083627744718107067e3f848e4862116a1184e0b480191faa0a6488845cf801200143da8aaa8aeb04d403883d504c2204c15485cf0c0e0f5c27384e30c361774345825904f215d227bc3e309ee4ec2303c4e70bc208b468c85f90bea16fc11a86e704e5173e00c848907aa01c409a8169046e097c2a187f51356262c4d481f30bd61a0412484751f6d150e63f85a711190f560048071026a098400c823709ce00141de83431a323724347825f0a72173c15b8aab18fe3dea15bc1d9026a01c43fa87e10d0615ca09ac0710012033c0388009019a098440984b71d620adc038880109ce001427182a9085210ac22b83d70ade04d418e827904f616dc992802f0ca104d625b801909120aa422b84e31d6208ec208807109ce096c1868311026a4c940be822f0b6e1c2c1dacc31038d04d6130838500e2001427180310336146c32d85930c32150c09a87530cbe1db215bc26100e200240ec925b01d600ac1e082a9019e0334215825a84c301c40048261056e0ed41ea80ce876b01c415b83eb07de09840e381690f8e184c1da84110efd0f5692d800900560334094825b0bae0af21dac26103b20adc1da83eb07de07040388169003208dc3e38613048e262c9008656856f09840ec856b003214ec92d807109c6071c15b8eb1096e0f5415486070f8e115c05f85150dde19b432d81670c2636746c087d90f1a353a15bc1c70032098429d807102d208dc2738009019e1f1c3bf85e30fea2d54595426180e2002413081c7056e033c1eac4b70c7e0f4215bc2610e9605a43a882470f823ac425b83d107aa0adc35a47c180e21d443a587bd1122277405d88e68f6b26a405d889e8c0f139c1e8842d0c0e17723a8c7f50f811ad63de89968c5309e42cf4613800a00c400c823700121fd469b85799556268c00b885488ef196c0804393838e05a400c82990fc21fd42bc8e5684c301c41f7800507d600c43a58169003208dc3de8477135622444e08863002e471a080c1671b1101c619381010032098430981c71c563f841c983ef07620ebc7ed8fd10a4a0724467884f09ba01c42d4439380323f840e382370e6218a41c982a907823f6c0e487508c530e141c3845908ba0d0c7e88fcf0c520394a208d488c27098408081690032139c27181d90a7603ac2b583c10552116422e845f0a2a177487887c703e6267429c899b131a13dc8054261803208dc3a587bf0202098223bc74b1c561ef4473895b00ea218a130c01919d200647e98fb91fc214a41308e9287cf1ef44ad410182d2006411b83e70e9611dc3da89ab0532040445d9265101a20421f3c1c702d200644098731070a0e1c1f382991cae444401f86b50552116422e83430cae33a400086130fea03948e346b58032395c1e081d90fc21a0c3ff88ce87cf204c39881c7003208dc4d583e705520f040ec894f0d6a11d444591288d6b19f488543e7864e249c0e38169003208dc22c845d08be0d0c4d489a313660fec86d869b1c9643ac01f8af7068e1ad43a691ef07cd204e00c84d10912521a408c96b11a2041c4bc447782d2006411b8eab2062408c23b89aa901b087477a47f38fe6395a402c16909ce00242f180d50fea20141a78992900b106c210910e900300640048643019d1ffe0e380191fc2222c083895a8feb05a400c8f4105323df23f9c2991c551f860b480191fb60a6489445738ae6255a3e3c15d01b51f0600c8237091a1efe4d587bd80321ed47f88fe08f6b1ed400c8ffa8f6f14e47bd477f98fe091c2d38a8a8b9f05a42e78e831ce60004713476d89fe34a46928b1d1a451dae05788ae8eb302c44b5473b87660ec403c416982d21cc600c8a548e0b001427185150a3615ac0d48227006118762e08f8a89832554199895082d313043828019046e0e143ac877f0ed61db44d589dd203a432483a841921a61cc4193801909ce27d42ee85e30c3a185c11d89f327c6064449d897902d230da398c705003208dc3b684c10eb21dfc3b589dd2192106c7b4800909c60e4c25d8731019e159c22f80e508ba35fc28a873a8edb1c143b68fcc8e631d6400c84e70d1e506c6e4830d061e0bcc2fa845f04621cc4139477f8032139c1df83bd07760d0c03c81d91a32256c4a78dc90c3e1a3c4b247598982521c3828019046e1dfc3b583bf077a10b43ac477f88221c147e6876d23e643223b6c47521911dae3828019046e3f9432b914108ea26aa3acd20300f207643a8c96512b6187c4a7474b803212cc24547479d2633a2260c32721861c142608fcd1a4e371c3eb473b833e2c94489473196524072385c235003208dc32b85ad12d51c1600c90d48e070d443a593aa8d730c9c35c46b18bba1ac42f146fb83ee075c18681b8886335cc6d781851ab90cb621880d4864f0cb419390da8df30bbc34946ed8532084236fc3eb1d41) (ReplayFast.packedGroup 6 0xf2c1e685671a32195c154861308ae117c40280cf006a33a412f87f50bf2106c02a865d137902068e38d48802b006411b808702c200542b389b0802b006411b80150116021c0b0868900e2063c1dc82a9087e262c4a782df0b7a01bc0b48009000a07a41e2874b1356071c12381731206020442a8205113e12a40a880af0e1e08b414086bf1366464c4b5408180e2063c040807e831f021c2b681618116139c00a85df0bc6115c043814700e1022e00a85bd010e1564038806f02d2006411b8009000a073c17e830702c226cc0f293e5136e227c04584af129e48840e98831106a1afc38982a1016e096418c827d04f2240c555896b031e08842064161802a006411b85d502c226da0f2c1cf002a021c00c823709ce17942ee853b0ace253c0f489b0839f006411b81cf136e0054043868900e2006411b8489078a1efa0e7c0150b7a021c2ac807100de05a400c82370012001434b808b129e074c0b089b3113e055425782e9244220c441a882b0d7e1c4c15080b704b2098c13e82790eca2aac4b5821b081905860438071003208dc045894f03a600542de855900de0024002822d0bae09644d480b70956227c17490108117199c00a85bd010e15640388019046e00140e082e7077215bc1e283cd0e960aa44d584a7244220c435f808b08ae34640a6845f0bf217d44d48903006a1c1c1fd84308117006411b808700e20f143a589ab079a0aa41e580150b7a139c004800513661774758845913462aac3b187350696022a00ac087003208dc00a89b70ada006411b8015136e0024002889f010e01c40b4894f00fe047c1e283cd0ace3a843a594330d2226c421f89ab13160c3c18881e909520d3c057c019046e262c4a782e5010e1564038806f02d2002400281510e1e1c443798743039e08f40b9890307f2066c5dc8aaa802b002400c8237000a227c043855900e201bc33384af05d202bc0b0898b04be02dc150870f0e221c4c3798743106a19ec00a894f023e15bc1e283cd0e960aa44d58615136a3c9c49681e3039e07944d480cf08be1c9a0f2c08700e20f34154843f003208dc1e2874b13560f2c05b898b0012001420880cb08ae2aac4d987610e6a09dc06f86490ec500560048019046e001444f807100de02bc0b0898b04be02dc150870f0de61c4c174869702aa021c17890f103a2096c84d80cb062a08b413c8903155626cc4b584530c1e09b49558015125a22bc42a8059036d058600c8237010e01c42e285c1135226cc22b8146815f002400c8237000a227c17484af010e1564038806f02d2488441a8713054202dc12f834f1315021e04380710032139c05781611b92178c29d84bb1a320d0c08f82a908be181a0b0c019046e021c4d480af131604d44db85c5165504d625d868e81f71a6c10f821922d502be00c8237010e01c42738009015e04846e4822d04b2033c22f849d01f50486004930104bd02be00c8237010e26a40048005113e12b4057807100de138c16a830d061e0c4417982f102a2253c03f92930e2620d4090825f019e1cc41fc89ab120604d422e845f01ca0d0c28d906b034104d6038849d0f7904864db8697135212b40aa801909ce16f46e492210abe26c4a25814d0636240c118866103ca25ac8ea8728815f006411b80af01f71d2c3df40af816e006411b8169038e091c4c5825f010e01c4273849d1b92117c2e74087896e02bc15483db003208dc043894f102a26dc34b807100de0024002849d1d620fbc1f683e90916268c42a89b1134e227c4d5815b03ea124425780fb1106048494c92bb089e1b644d99293045a0a8405b878a8243269c271804700a20e5c37d892c81f7056c2288017099a4a2c70240af803208dc043894f102a26dc0b48009000a10fc22c845708aa2aac4d989a304ee02bc4c582e3026a089c38288550062227ca038017033e02e40b387231a6902be00c8237010e253c1788160810f01c40378019046e002400281c1010e4f944db811f00fe227c09c8eb1096e10fc22c8457155626cc13b8161061a02bc12f80b722e20a841e784890e1e0e14379879d0ed60372057c08700e2070409c8161061e0c3400c8237000a002422c8aab08ae26cc13b889f02aa12dc9f289b705ce1a5c03f811f024212241c289ab0f3a1f2424788af125a08bc07d80af05761b0a0b0c45708b212dc758800502c2097c12c827904f63b5c37b416188ae116425b8eb100e2006411b800509c645c4215825b213609e476b89030a360682043c1c100e2006411b80871106050622c8139823e15c2043c00901ae03340434135816e05a400c8237087e10a4215845708aa12244d989a31356170409a814102723fe48c5847522f1050680191a308ea466a09cc269069a0d2c3914135815a42841a690aa810f006411b898b02d20d3c00c8f7d1e8208dc7b88475154626aa038c019046e00240028071026a0584555889f0282262c05c808703b204e2043c071003208dc002800902c22aac09a82b7113e05044c580b91d62268c25b826109ce0ec415484570726253c92d853b017e021c2ef8d9d1a690e4e00c823702c20adc25b826107620aa422b8eb1000a0ef40388009155604d40a089a3087226cc2ac84e70b7a177c2b389b103d213da0a0c071003208dc002800902c22aac15b8eb11346114409a889f27ca1f1c12f85d7136e))) (q (ReplayFast.packedGroup 6 0x253c4a8814110f200d4018846708a204e44678205201a115c49089611a6609dc08485bf09ea2e5c37c896528da1c3c35f86f30f0a17c4070840906b1042600c81508117001403e803115e600ca043c161096e00642738109011613541dc83ed076e0fbc21d81210a7606a42ef91e102d2196c04341218032139c4a78951129a213c514808723c2005c43c408b821212dc00c82a908b2048404583bf01021214083895110f225346ce801b002e23e442782050336054618783150549041e00c917a811712dc154845908ae04240b0808b129e262c03e8106811712dc154812108b2115c084808b033e054403e82ed038905464a88879129a2d0c12786748117139c271808a824312dc154845908ae138c08481610032139c21685df0a76253c4a8894d145204842b385151685042600c825f02c6175c0a8842d02120bac152831504b1054627183b307da0edc0a8416189c60a34040816104be05742eb8099030204241d983ed02a30fbc15e8515013e196c0a841098302057412f85d7013200649f284b70552063c03f810905e21c140e2c65b05f205420c7c06f002a03d400c800900fa029c4a88965119e047408a804700b651b4242895509821c341ba83dd092e1e541cc418182ba097c2eb80990b7a00649f2806f002a03d40028035063209ec0ce896110f2259446784f5089a09dca36880f0bdd026625b800509c611640b1827d055202641f6928d006505861468081096e058422c843482c30a340408f6d096e058415483b907da0fbc0b48247218905a6002803109c625344c6887f10a606a400b88ff0a321fa46d34161851a02047b6800508ae04844a6898d10fe01f4382803110a6501c0cf801702a3059c6d34121820e01f443c80b9119d041e273800509c600c4043865b033e022e3398705129216dc2d640879b2e091c69e4081896e005400c8009077e01c6242811c802b0064002816900e200540e38087038201f408387f5048e048404584112402195c58883b7085a116412f803110a6263443f80170101022e09081c702d2005408387f5048e021c0e080190686195c04592008243071c0b48015020e1fd4123808700e2070400c84e7068a3ac48f2865707922c441e58d1908ba37240904107810e01c40e081c7002a00640048107068a3ac406a80cf047611748f28b110cad041e038808700fa05840e081c7002a006400291710cae041c20887ad02fa060c0198080820f041c0388087003214ec0e0806f09ce002427180d5019e43c42ee82f108be0be4154814707d2142480285530405041e00a801900e245c432b808700fa07040e38009000a138c1e684b701aa0bc428482f9006614640408703020d04d61438eda810300540b480190101042627385dd0bbe10ac18c4107802a05a400c8fd70532446a043c01500e2006404381070912256c3de8109077e195a084c071010e0064083848912b61ef424e843f02c2005430981c702d20fec4ab92010f5a116422b823d030a060c43c872312c1041e043807109660f0c1f34087802a184c043807100de006416c81e9020e15641e583cd078a195c24481cd0f7a1d14a0591f30e2610540a888e6820f005416c8613010e006427387e10abe15740c0818f0912041c68c8dc9026a1312083c3270032122449381c7002a05a4309869d00e201bc1a1865719d2041c1f482a9079e10fc00084dd021210049bd841507f60f8c94b88e682c300540b4801902c1063e03884b309760f0c3de89f483031044084c327002a184c038801916a213748e487a307fa1ef41df833f0cad041e1c287bd0d45021e04380710302071c043895f002a184c0c787e1038a249c16c807102d2006424489ed0f7a0e1408489fd28360c34179807f11da1e744cd8107118208f464982b109363f142028ce88213005400c85610c3e3efc7f081090e8d060625983c30301063e0388019079a0f1424481818f7a27b20b0ceab1f7102be16687528117106c309408780e20fb4043808b00fe02bc00a8019055233a40b0845902d200243098489030203343fa843900aa0efc0f986b4830301c41f68087011601fc05780150032138c154845519d2058422c8411041208ec12f91710cae06041e2872d0a3605f41da418182d200543098019000a138c0e38c3123e605f48ec87610a3600d48e387fb1a9d05861548411002a05a400c842d0856195c3fa8613038e00043de91f2815f006427380af0ace3724347412184be150a057c4e70bba0aa400a80710032002427180af0796195c402812104be0c3c067845d01ca41ac1fc8270815f0064244820905520054004872d0b1e0d7c32b83cf100a186412f82bf01ca033a045c08700e20fb400a801909ce002427184cf00fe04e41e684bb079208243968dc90cae2014090825f061e033c1fc851b005247a2043c087029a01c403f82090e5a1434038808b093a006409c811f1d4200545888657100a0aa425984a30fc208b467480af04b6097c16a80b7002a01c4309806f07fe10043de89f511ce270434b8155068e4a5a057c015003233a40e38613045a05a42f980af0fea0f9c12b82d9038a0a9c49387bd055627d44e089130d2e0d1c675818120bd02be02a940b08063cf2045c01500320024267845708be17e4347835f019e195c12f8804810f053400a807102d2006400480050772) (q (ReplayFast.packedGroup 6 0x1772040c005006a01c432d80230686138c28c80791b1208b404c808109aa183405085430baa15bc2b98b270205028632d8005006a1dbc69e8b1d1a75026611684e7099e12ec02e860d01be178a040c005006a01c432d84e30a32362403c80230686006415483d70ade18243038151014501c6011834300320fbc33680a506de0c4418b815d054a017415483d70ade181c348405d802a0024259811c8047005400c84e70012001427184b700ba008c03882a908ae116428d8035010219b4052836f06220c5c100815d01a6059c152875f0b6e362408e8661031e0e2c2a780b10cc902060118005096e01c41548459006a138c22b851b0cb636246bf81c71aa634dc65a8d1e80f3196c002803509c6146c080407180460fbc00284d507da0fa436d865b0066360432d80050066138c28c8071120e0ccc48540719b12071c0c28d5280472bcc011405989c6154c16e86e88047138c00284b7002a0064004802305520fb41f483ef0062067c04f851500d208b40cd8311062e0a949c54023803212dc02c84e308ae01c437785bf0a2a058c002805d09aa00c40508197017e008c2738079010202461868087845e167a040c0150032002400282a71d960b1408b838b00d901e600a8009022a0bdc0a0407180b2115c21f84d5004601742718005096e005400c8009061e0c7418a925b02120a04348811d022a04ec03880a5033e13d428a812102a2020403c857d01220e0c034407989c6115c27385b700f209ca040c95110f2005c4274079817a01e4106878880e30c5400c84e308ae139c14085b70cc2002400a8109022a04ec92d831d09aa001425b80310332207402d85570b2615bc1eb894104e6134c06282dd1f7a01e4106899080b3115c26a802302fa01742718005096e104400a801909ce002421385df07ae159c28a819f0b7e00c418a81090502028408a85b700b2016c33081c704e6154c2d684d318620b7429a822b11c1008e0be805d09c6001425b8411002a006427484e7001208ec12f815d0bae037c13d811d022a16f40cd819d002613d428a83ed055210b421f845924aa0f5c01886eb0d4216c437281c7186216b44b6802312fe25c41ee82770f0d017600a800900ba097c0ae85d701be0264038827b03360964233808680e3017412f85d702ba026425b80710552020413c8ac704b1020600280350ded01c6271851b000a00d41f683ef08ed017625b8005010204c4040805d096e005400c84e7001201c41f6814d0552177c22c8567210e119c5148087861a4e2a038c08100e212dc27180870552115c22c85150b7d021e0408071000a13541f79380810302040e0808708ae04e2051c98d11fe13ec4cd408780ba01c427384e30bbe1bbc28d8087020200641f685670b220c44843408789c601c4377851b010e017404081c10cb6063c1f7842d014602c448388c9017232a45a140b18036140405c88dc8147138c28d8887112e318c43884fd21320d34853405d80e2020403784e3096e05a4154843f08ae116406c86ef0a36041c0b0818f05be0174051887080bb1bbc0c784e30a36005407a805d0352232405c81490e1e1bcc06e80b1042623ea0d4c01b04e9063e75b887e82c3138c28d816102a336740a88d6a830302bc117414182660a9a06cc4b702d203640a041638ace1a3a06cc30d055211642338015001204ec06c4141896e05a41548459000a00d403885bf032e005400482a7020e0b1406cc0d9022d041e25b80150012047406cc01908720efc2424071896e0054004830f062a08b408480d900e205a4154845908ce4e2a06cc163045a021c06c889710fe0424441830f0102070425b801909ce138c348889b0b82041c140887b0b6e08342d09160820f138c28d8c6310e20a5c6be40d9845a138c083851b02c6036427f88ff0282071a0b4c4b709aa0edc21d40d9820e058c25b80d882c708b4084830f00e312dc00a801909ce00242ef941b078a01c2070c65b1b110366070822d09c6146c06c815102c326344ce834911fd05466ce8d671a69036675b80d9063d038611684e30a360c3c27380e102c2177c0b18b251d6e054448c41639b3a40f447f4161845a138c28d830f0032506c84383cb02ce193c6cc415181c200643488d9d123a036430e4107821208b418a830f096e006427384e3033e0a0427a851507da421c15485df087e16dc33081c7024236740a0810701b23da20a0cec31d461d52090c3150032138c11684e70b6e19840848263133a262c4b389a1133e0ab42d08617093252ca083c0190eb202c44b389871306091c12486171f6d03867ac8d6b01b23b32040c081038d037e084872e81270b8405c8ced23d5020604084b7082200143d6817d0262104404087ad02fa48040708951096e138c043887901260fbc15488cf08ae02e428d85008127006c228826700de213c1f281f101261b7437980df048e35fa070c081096e104400c84e7000a138c29d807d038e48043d6823b02fa00cc04388291b3a177c22b82a907da146481e82470a01022e0cf81f90e0a08b40cd408782c612dc00c84e708b2478491582a9162210ec18783b917d502060e384b70032021c04583bf16220edc1e5842d0102115c22c86f9090a097c2338107129a233c1d4896110f2259405c85c109823e6a045c0870026058403784b7002a03d400c80050116) (ReplayFast.packedGroup 6 0x3ac400a80190012026425984bb00ba045c16282a5062202847bd85390b8a024c48e40a18a8604d40ab40998046005c1f58eb100323464154845d0b4e3dec29c85c30d22246402dc30f06220262011c01707d63ac400c84e71326008c4f484bb0a763a8468c895708ba178455b888d02c60c3c1888c7f00b6243c04cc19b06ce067202dc4e302fa05cc2f385171ebd008e00b8eb11326006427386670bc6016c04c890f004614e41168d19018e01744f0917b12ae15bc0b9855f1ec2092c8494023802e3ac404c890f00b6139c33385e313260fac00c802308ba0aa402e810922f6238c250895710be01fc0b980751c81026627380171d62199c2f180930a72008c22e802d2309024e116904c80b7005c758866707d612cc68c82a90a721174011c4e70cce178c00dc5431ef5005e00a80f50046005c00d805b050e0fe404980990142415c05180a5137a217c4f489cf126e0f8434b8051014e12cc08988e31172467424f8511053e10fc0378075060203fa053c28707f2217c4e780510d2e0f840ad838513ba3f8c2538250814b415c27385e3050e0fe41a180a51342276c435894500a21b12052d05709ce178c14383f9068602942558697002a03d44c68853132224a422183dd02b6014428888ad022609441c28fe28147016c00b8287014502962f585c50d323dea050c01700b60a1c05080a381de024c00b805b050e0fe400d8023003210fc22f8539071641ac12989bd10be27a44f1897513ba0f940ad86972326123c253939c8143026400b805b050e0fe40118343002a0014804806902261bfc03f83850f5203ba04cc093002e016c14383f90036008c00c84e7000a138c0508099105a01a411781ff027e03bc11c85b7033a14b421f85390cc213d412989e713c625d424c879a81430174049801700b60a1c1fc801b0046006427384e307d20aa421f845f0a720e2c835825313ba16dc4de885f13d226a439e83e509b1026600d84e70046024c2f1801700b60a1c1fc83430132028405280a310ae214c19985c521c902962f589a113960a3c199913f048e3e6a051c24509ce178c1a185eb014626342e28153048e3dea051c4ab0d2e13243c283e109ce178c19980a30a724392051d1e107be004c27a835c8143006c27380230126178c1a185eb048a017400b805b050e0fe400c84e31376264442d89a713b60f942e2815b09b2094c4e882a9090a03ac4aa8f7b048e1cea04cc01b09ce008c04985e3002e016c14383f9132627a44d4885f137a0f944e78005002a03d412284970666026449b81ff027e48ec0db8a9505a214b44ba88b90452279a04cc69702b6006402881ed055e381c6f38e090cd60902049c0170036008c273825f0472177202dc01b0046005c02d80ed0046005c00d805b000a00cc1f780818552017408480ee80b7139c271845f0a36177412f853904a6243c4f189bd20d613f42db897520e20894799401b802e008c25d801b00b60c34187822f0102117c2d140818046005c25d801b00b60c3c00282a9090248aa02dc01909ce016c55b827d04b1016e22f91e106ae0aa200dc4bb002e008c00c84e7050e006c750845f00b6096455b405b8976006427384e306220bcc0ce85e102c6145200dc017050e135407740178046006c049801707de08140ce809900b612ec177808080b7026400d8093002e08140cd8015001202842598117058a016c233813a80b7026406f802301420064259917b002a002408b84e70bc6005c1f7801b0686069402d88410ade053429c8b2a8143026406f84e70046178c049801b002e08140ce83ef0552150c05087b68133024c00d8017040a06741f7802300ba0aa404c80a501450286052825f0141029627387148147005c1f7805d0552008c230825f002e0fbc02e82a90126006c102819d004602862ff85430879026600b83ef00ba0aa4049801b040a067401183430032138c04082f30c0e150c0b1853f0a29020600c84e704b22adc0408690802f024c00d8023002a00642738009000a00c40cf819b0dde0c4418b815d054a017400b85e301021a4c1d8808b8b5e047200bc09300360014018819b0622006418b82a500ba057410381e1033e13d404580230d2202640698016813300140188009013205442bc820d038e432486986851ed1026636b894d131a21fc4c589a110a6266c1f2826f05b20ab42af921c802f0014018896712da21ec428801702a1024e011822d0212017400d863300e308b427183ed07de1d5a00dc01b01be0054004811d004601c400d825f02ba037c049805d000a00d41a1801909ce121424e83c51b9217e42fa8d89046a348447d87e912d9024e02e8005006a0d0c00a801909ce002432d83ef014e0aa408e8115090a04cc1e28dc9045a17e42fa822f0dce25b4371887a803701c40378005006a008c1a1801501ea139c05083ef0a86006c280887111fe23242238093014617842f180990c0e3a82051c023121e241c1a185bb1f660d447d3401b804602842a183ef000a00d41a184e30a360204052818f032a243c446801b1379020627385e30bf23a82038c005006a008c00c84e709c601c432d808103b214ec3e3856b0bc614640a880a31b1102962a18d3681030204002803500e2028601185430cb6001401a8d36810302041f680230686139c12f80df00ba0aa41eb85670846))))) (q (q (q (ReplayFast.packedGroup 6 0x3462016c01b08be005400c8009000a138c01684b705520fb41f483ef00a2019c08a805b096a154c163806280b700b400a800900a2045c08a801b08be12dc15483e907de2ad417a8053000a12dc15483e907de019c1f6805a80a3006c22f802d096e0aa41f783e907da005427384e300ba04cc16782d3059601642a9805080bb006c22f802d096e0aa41f783e9045a001402e813b00d20444079405d803608b4117813b09c6006c22f802d096e0aa41f683e90aa614b400b805d07de0f6c0658005045a011c0d980f3002600cc0ce84f500ea215c42d885108d20ccc86140758032056c03a853b00f207d42bd92bd012901e64fe89c511da275434b84af04a101d6047807d11da01d44af405d8036117c01684b705520fbc1f483ed07b6005c271822d016e005400c84e7058a044c11782a5116245ec16a831105de15bc08f81df04664c1c9f684f50a32104c009813b0b72011c331852d00fa27f44e289ed11da257c4328449091e1a5c2538155060900b600d845f005a0aa4011c05d00460b14014402d805a0064273800509c60fb41f483ef006601e404286a1027e01a40f7805900a337e402885b909a50146428892500a225c2042c079000a00b41f7803309c60fa41f684d107b6005c009801b016e005407a8019001214b425a855305a64b640c88661029e011c85784d705aa13d487880d505e602d403e89e113fa2714476895f10ca110c34b84ab00ea12f494b407d8e1215ec3fb86e10f32025442b839d10b501e6002802d07de00cc1f483ed09c6019c03c84b50aa60b4451e4079800a0fa41f7806707da005400c80090376014c02d8663058e045202dc1bb00b501c6029805b80b237e2016d3e1003500a600a80090966045a011c0170032002402e80d505d60a9200dc02d0036008c22c834300f1008e016801700120014011803500e2005c002802d004600d400d801509ce00242718159019a10ac048909a8047008c02d802d002e00241b79171019a0214014807c810b09ec3774023803600b4273800509c6021422c80310046067c37781870b3d008e00b801b010a10ac00c805b099e058c016800508b200c421484e3087e02dc28d940700fa02bc011865b09c6146c0028031120e2464438884911f224744058b370c1e0f940f382e70dea131c3608095008e06b45e788f480fb138c28d84e7038501e600d802d002e139c27180e5078d016e01684e7000a138c28a807902ce01f401980930686016c83585b7034223ec7988cea80b701f4016805a812700b4002807900fa00cc0b384e30a2a006c22c80e080fb006c00b8019001201f404284590c85021600b801502b2138c273906b0b3d02066b2811c80fb006c00b84e700fa10ac2ee407d864e00b403c816709c6145400d8017002a0064004800501024fcc03e9171012600d40ac80cd082208ec04c936f0b0a02146df86471b7902660968db922fe192c8cf409382ce138c28a84e701ca41ac0d085b726de049a040c01b099e135401680170102116407283430cda493a040c017005a006c03c808109c6145426784d5001216fc992866d062215bc12d83d708520342040c4d5063a039c992407989c600b428a801b002e00240cf80e50b7e01c613d80cc80b7138c28a80050062067c23b401b805a005400c84e700120014271801b063a0c54084805d022a047415484db07da0fbc0388079050604ec2db80690cc212d40dc401b805a0054004800509c6006c02e811505520fb41f7851500b600cc079807880b700b400b86ef033a16fc18b90af0275006e016801700320024271801b096e0aa41f683e907de145402d80cd0102067418883170549020600280fc80c7403418882a480b7138c28a8019000a032c1758031054a067c16282c31042059c32d80531a0d006e01680170032139c004800509c603541758797054a006c2ee8dc9062e0b1416182c71d42421c25a85b307d20fbc092806700a6067402c82fb0eb623ea016c01709ce002475883eb005a3a8415485dd049a0172016c01700124f6c2d1802984f2060200dc01905820a9200bc01b04be139c00b8eb101be017468c85dd05e6169412c40238606071a00dc0171d62139c00d85e30bc212ec68c401b8046005c758801500320024271802d02fa006c01484cf08ba116c29c869102c61a3c17785170a8609741de82db08323dc2014c01b0046005c1f58eb11d4214e40148421083a04bc2d34029802e0fac7508eb1003614e411680c70552017400c84b322f615bc91f802d004600a44cd89a1129a157c0f58fad0f4e10647d1402980ba0064259917b0b8a25944fa81730bd63d9c7ae8f6107760f242388694803700b401180171d6200a400d84cf00b6028c1af836100c60a5c0a8405b9eca3d5404c818506ce3eca00dc0171d62006c00b83eb010100a6011801707d6006402d80a5055212cc02e8093132e45ec46a8029129a01fc429807507f63a0a052c01706ce0d847bd80230bd600b48eb924680b700b401180171d62016c2d380999eca3d540c18d468127005c758801a80b7005c1f5845d01e20aa4084805c805b005c1f58eb1013223fc049805b0a723dec05282a900ba150c084802d01e1029600b8eb1013223fc049805b0a723dec011845d0b4d016e1f5801909763a8402d869081471a642f540a1864e30d204cc023002e) (q (ReplayFast.packedGroup 6 0x3bb20dbc40502b503f601d80fd0da63ba40db81cf8c7644220dbc03b072a18dc8e941ad82260a4c1e28b3482b73bcc0638ef08223056c08881cf1c8639340b18e108223056c088801b039e18441ba8927218637bc65b90dd013e06dc0c2871f028205b466486b928f60b7c11e81e3035a14ac36741e1832243920eec18528f5064e2a390e482b704447228111218637bc09d874d02b616642cb90e50faa438a0adc3310ca6044c871815b21bd04266c08def03060424089871f28f6437a088c1930222006c0ee8df52192443c7259107049206140a041dd9c96441c0c281cf020206dc0c8910a832704440c98331018e2b5a0c9c1110036073c19885a90e9a059e329812fa192443c3ea910c824f432488791cd2215044600d8127022204bc2cc81cf0fca1c7c726818503c21fe2097c1cf08da1e0c72a87cb1c99044609781270036073c0808167032604440c841938fca064c88a83292225059e09781270036073c08083310126100c88b8167039706140c84167a22e06dc892412f824e006c0e7846d01fe040400d8403080a04bc0618167223244840c28ac082cf1e0c3e58eea825f445c86887d3225502661248098824f0cc43298ace822306145a5401b83960ef41df812703d6049c09781cb003607bc1b583bf077a0cc40b38e511c9a34441aa87ab012604447274167866200fc0f681e501b207746c687790126059ca16911d0a621ae20f7c3bf077a014419c81ea824f072c1df801b18a20ef4097812703de391401f81e883df04bc0e5801b18a20efc09387ef0662194c1de80f50c56077620181dc824f1fbc02887a7117a0ce42088e4521ca049c7b541ed807e06dc0f241eba1c239140db90dc83d3360487081731c8907766c78e5302e6449200dc12f039607741df83bd0662073c3f2872b270606140b0801b0206166420181e1032606dc049912483c3078439b41dd83ba2d2c86e41dd8662194c59c401b8fca1cac0bc81dd0036390a0f2cd891c9a05cc88a4193830a06dc3f28dfb03264de20f0c1cf0fca058438f821502da2b0c20f41dd830a06dc3f29127219e1cac9a241cf807600fc6e040af843e02ba0e5c14b025d071628f853c8387004400641b7807e04b2047d10f011e361a097c12f0662194c0db415b843e056a0dbcb2d221904be0e190eb077e06dc09781c51d023a0c72e818506b6385a0e2c12f066202f42cb81c9038a4e0c395803f013d07168d9914f236209248e691f1260506de1df8e4b007e07240e281b703964e0c084872a839700fc6d78173830605cc9ba41c58392441c9c1872b027637d20e1cdb521d5049e1278126837f0abc33c40bf851a02fa0ddc34d15f61b1c3bd418f831e2bea0dbc0890f7106ce10f816083533f3c0b48fd4834b0d2c89c41a180821ae20cdc0411d25066695780dc832b027c38f4191a38247240bc823b26520dca07dc18506a2103c01085030a0a114c0f480fa831f472406e4187813e31320c0c041104505ce04f872a82d310147564167864e14da0b1c3270ad1058619387ec82bb0c9c2c6415b864e11fa0abc32719bd0016002864c82ab00149de4153864e18120a8c0052121053e00283aa829b0c9c6534141864e0e6a09dc32717bd04e619386a8826b0c9c3594131800a4a02060c327018104be0028352825b0c9c3924127864e31b2092c327157104861938c4e823f00149424115800a4b92089c00524650446193854082130c9c2374107800a4a0a080c3270d5503fe19386a681fb0c9c61640f1864e2f42076c3270fad03ae1938b5281c30c9c3e640df864e137206ec32716a103661938e7081a7001493f40cb864e1aba063c005257103160029250801b001400640bf864e47d205ec00509d502d620180c31fb902c620c8b46815f0c9c65240638ffa018a053c1a7014b0dc466384f881470d340bd409f864e1ada04cd1bf02f207040be88d90346199c2f285c680c74d340314095830a01e2049c00503950246002832f256d023e0c1824900f102160c1807880fb17940314079864e30da02dc00500b501d619381830b1901c6193864080cf0a1411784d680c747248e0833d28ee05e202ec3650b06147202dc4ef277901661aa87ce80a7001419892b880a300142a2402d800a32e2014c5f906ce1452011c1bf0061006e1248e54803309241238fa8802f14a42388b8e802b12c41914009a4d243da002c015002e006c011802d00a200a402d8009004600b40028051003601640c8822d0032138c1f683e907de01742a9803100a6198c18b865f0336196c67f4009804600b40028051003601640c88029045a005c2718f270cbe002415483ef0062027c28c865b0c1a08cc3b640098036005c00484570b9101660288029004600b400d8017002a016403184b500b5018e0288029004600b400d8017002a06ec02d805d80a2121a02cc05d096a016202ec0510052008c016801b002e005402dc2a908ae056202cc051000a0fb41f483ef00d201c2028c05b004600b40028051096e006c22b82a907de00c41f483ed045a0054271831702660b3c169819b0aa6016428c8023005a00141f78031033e196c0ee8d771ac206146db405b804600b40028051096e006c22b82a907de00c41f483ed09c608b400b8009027601a404f85190c1a175c06640518046005400b802d02b1008e00d8eb10046) (ReplayFast.packedGroup 6 0x130a04cc8030e56026202ec145007e04045a6878315ee184449390c721fa0ca487f805f220606440be812d09de436457d8d850be60d0428d805d0865017e57b88030e9a1cac01f8419016211ac02f4145818604b6880840321b1046e00d811b234a04b400d90f9025f18e4884412d8036046c8d2812d21d64324883818502c2087c23e910c825b469427690eb065e034e329854701a5046e00d811b025a392400d8a470ab504b608d8e471c8a11f4338411f88063a2208dc63b0236006c08f803f0c7200fc88990cd0d72058c916411f807e43f487d90c70d72058c70d411b8036046c08f803f01b21e4c197858b21be100c329911e823f006c86c8091197d046e874803f01b21e4c877837f21ad041e1c880d90f2632f43f2871f22ba46e40c28b191e6d03fe0c290fa81a7027c3a6812e818b06149a240b5825a43ea047c185036501860d594192859017e12491cd268a47bc99c85cb02fe132a02bc5271d25006e00d80572049016604183510316511407f401b80ae436c00d8059077e33d402b80b521d5006e02b8e4b00ae436c02b801b00c23f548648cf507420e1c2418eb30662023c875935b2882441c6c381151ee2091c25c8421221e16642a380c70d4a017a047d10906620ef406480512216361c33e8563028a1da40479107043e031c886406180ae436c02b80611c9643246fa8f71048e04ec395874d23ee1e3c88382072219018602b806100b233d405ac38726b6441c1038ad680c3015c72590eb1bea0ef48858061220e02ae3f7917480c300e4096405980ae006c7ea405780ae016480f405f87ae12ec9934059867202d40db805900ae33d41c394410155016602b80b5036e33d4241833100b20efc02f9045206a00047a6405980ae407c02b8059203a00047a4405980ae407c19880b5036e045402b8eb3204238c40f482090392016202bc0b5036e33d42418eb30662015c06283c500be01847b590df044a4382030c33119ea120c02f83870672510408f8060818b33d41c380c501a639147b590c301cf106c12384b881a74d6c11040c59d660cc408a80c51c8a3604861818301a6039c86e81ad02e5039e19881f30ca6439428790e281a7040c59a80a0818b33d41c3944126b60cc46c484030ca6363a02bc0b5036e015c1df90d7066233d4241805f077e07b202fc10700be054202bc0b5036e015c75980c521ae391486183bd04362cd40ab40c580ae06dc67a8483016a0ce40f6811700be0312030cd7f000234da02bc0b5036e0cc408a8227033e089c0548331022a33d41c384831d66052c1b583bd18a2034c21481d92886018402b805f0416046c75a80e701a208ec13f81790e561ddc11490dd21be15dc8704229866a0d142304227829608263f78c50840b3f441de8fda816b02d410284830412407a102c205016a3ee2112c51f18bd084e0c19360816b06dc05a848304263b8c861821d0cde02a47b5824708361ab410742218442081c82d4221a19600047b940b5816a0efc86b8213836e120c104c3390cdd081e198865283db3db400090c4836f08141038fce835b0d44381833b00e60306a22877a816b06b405a80c119e905ce21b834b03d903061f4863b075902d606082051f9e38ac01c80d90ef20cc405a8fd90806314c1098fdc818305cc0db820921ae0ef47b590e11c8a37bc12380c084373dac2da90e0836f430c6f681b71c85084e3298fd682e70814100820902e6120c054866e82e738b47f68ddf00720ef404f8ff50e5605cc09691cd1a963fcc7ff8ff884132aec08881b7866204ec38f840520b618ec32981b6840f05a4102c01b03eb31ac80f41f38662151c06381f483d340841de902a82b729a407ec781269103ee1a6937a80b3409c6a98059205102ae0288d528127030c675401b81f603f40ad849d0126006c86d81f3066203d408f80ab279603941a28bbd26f605f40f441f39b0e060c1a6937b03d31c7c0b3cb191dd1056e07d809301fa006c0ad844502bf3ba40b1910682b70cc4222809f02021d348e481670a8e022486d8afb00a2361a07dd0c90127006c07e820103d20cdc198815b03e6067c1b6836b040a03ec77190dd1b0208741a883c516ca057459a8093046903ee1b58209069a4dec38f872b0fba2c640bb81791dd603ec366815e83e70cc407a800f012e047c19c8ee321ba06140ae83c5166a0e8c3f8415b866207cc102815b1dc64394063840721c5056e198820703060d340ad42079b22031c58442058b2a30e4124874f0306188a0f9c331001e047c1d283390a8e3b8c87281f1843a2f6a0f4c20101fa006c0f481f3040a08241b5834d26f61c7c58c81f102be3baa0f9ce451dc6437401f816283d3081c1098e451dc6360401f81f3030604040f081e884270cc41048183069a30e40add37b0e3e2c640b7821f02b508262028d1e840f003c10283311dc607cc1d28192840b003c19c813084074fec3ba42019dc207fe20290c283eb1a9427983d283e716545a684051c8907c65a68e1083df08740eec249029903ee16f89271dc23bac68f823d01f506de77581dd1dd903f607e8df501fa06b66f78111880a373a07ec11101fa436a088c111003600ec0db81ad03db437486181eb82c63b8a0d6c03b08da165419890e50b3206b20dbc03b08da16541988403036e00ec07f84051dd6061456081e58c76))) (q (ReplayFast.packedGroup 6 0xce408483390c2220248708cb701223b8a02dc057021e049c02d80c9a1d6032486d405b8672016c5974127824e4322097c04318ed049e0818056821f043c093412d984a01c2093c01b21f1043e00d804d00ad03ce1bc8c5e819b00f46ec40918a4e043a03ec3772881015e03e80570122436c051c0a31b0e06ec77440a38036361c0c190f91dd2087458c850b0e3e1c6c3bb87c521d6443c197859902264424291817520b50246864805780fa015c04880a31b02060c77187df0476091c1248f6b21ca4744066842b01e6101c14184d721c5047e10e818306b6205c62090e504760cb47b540a3a186024603e8091024210140f280a31a3d0246578840508060244778411b896e009a047c403023501f6090805d00ae023c052807d01ea18444938ee321b637bc8618cb7021e0de42938f6b21c2484c0a3407d80ae048407a8611124e01f47748cc5219202fc087c21d01c203ac038871723c6090c11e8b1902e208440bf81be817f148c0e7407d811e04848b9840503ca2b3c29184ef01c201f48ed87e302ea3bca052c0bf2192436c01e8ee9043a065405240bf807a11b428380a70c76437a047c12100ba02fc047811e817f048402e8057017e042c202810e817f00f409390c321ae3b8c10e83cb06c61e9c09a90e108223dac293879f0466118c08e80bf21c9049e2028ee507964dc477741218036339c86c40a7807a029a08fcdf5000a43aa087cdef000a435a085cee5000a373a047d0db007a0e3c87583cb24160df202bc05721b6006c0d4805721f201ee021812f00864324047807b043e030c886408fa4163a4a03dc0d90ef20484047816080af08040d480d3008611cc02b846d07e602c4283841100f6042c59780c315b2461a085c04308da1e4c3c1847324d60cea03dc04308da1e4c65e807b01864384021846d0f2632f4790407b808611b43c98cbd0a0e460c2028f3680af034c10081a900ba015c02d807a82130f2c86b407b87961c7202bc05b0afe010c03d80571b1a02bc892407b9e42149c201807b21e5016e2cb859b00b6435c638811a81a7006c86c801b19c9029e31c8099880a079202ec0a7003601740d480990152034c72e8e171cf2389410e8f1f0269034e04c83391c8a029e069801b014e43e4020815f2191034e00d8099014e034c02090f881a7022400580d2814f006c04c8339014e010486c40a780ba06a404c8103067202a477180a71ed5040e19c90c280fb106412480dd00fa066204cc09915a102f655d8e4a8133006c07f80bd21b2010404c81eb21b9026600d80ff013202f486c8ee306561d34020821d03ba439406c820f026a08ec7b5810921ae040c2a541098b3200140aa875d27c2137a05ec01b00ba026407f80bd0082011c308832b01b21d34084821d0a0e0792084c0d9024205840a682110a0e05fc12182af03621ce414e40bd99a2006c773409981fe042c04c804102c60cac38f821d0036017408490dd014a02f2084c0ff0036017405e810b01fe087404c804106561c7c05280d90f061d340ee820f0476042486b833f0207141c20890e521be16646718373022617cc0ec8103046a252a084c21d026a077419790e51ed616641198363021102960b881af080a073a04cc0ff0216006c02e821d017a04ec04c871f0ff243ea04cd0d9007203643bc813b0e3e13d410e817102de069c0d7817d21fa33c405280990b3205540ef40bd9bde37cc0878df7009637c419781850082058435c821f0a4637f41c685970179043e6fa804118aa3164308811f1be2152c2fb8639082a0d1c128810e823f024462b411ba1e6030c877410f924e112406c87930a960d1c1bd84a507f6123c23c8cc52431042e6e7801b1dce00e406c879319b2079207fc2012191031667c8764816b0fb426140a7843a04d204ccee703de440a025c1850696012c2aa833a80f70d8c2f4405d80ba392c04c811b0036017487c91a5014e04042de86112192441c0e5807a814f43e48d2854b082203c48f185bd0c22432403d867f06e60c6c11d9303221901ee2fb854b0886040436a846d0fd6482c88583810f42072403d40998036017487c91a50202470404c9107219203148874099a34a026203dc07b0aca0f7423284168133027c05390c9221e436c04c83212211029e08091c1024d023e0be80a680bb046c00d805d1c92010c08080b501fe023c14985270a463a340e58e84811f010c08082930a4e030c0478191030a047c735408f9d0e39840478e9081ff010c07886fd02161f94395871f08da1e9423980b11d1631840c291f7270605840b68e65047a090c0f18219041a1f9c9378765021e105440c40b59c92010c23687a5016a03fc08385270a4649bc74684111cda19fc201831b1d1d041e021829281ff030c58a40b59c92010c23980b11ca9017e20c8b4080bb046c01f8af7169a03c4080871f0e9a1e0c3c986fd00ba017c2a593490bee11cc65e810b082210542c5837b0666439405a80ff032206148be40ff87ba00fc0838cf304a102d606180b501fe06441b9818504764c0c8c040ffa2fe1dc48c440b5a276072c89b405f8036017c01f8101016a43fc07f819080bf1844493910300be431a02ec01b023600fc07886fd169a1e4c3c1805d0a964d242fb8473197a042c20a858b06f60ccc1ee838721ca32dc87090df04a215f42768047072e) (q (ReplayFast.packedGroup 6 0xd34004812506620594318821f029a060c3e880c7080607220b2c3310036194c0b24171824a089c0b84009844604940e58009044f006c59d4223824a072c004801b077a41e2004c12502e20ef400441cb835a072c0d2821f029a174c016421fa112148484041ad824a006c83b81250036420428f9083005a05447e083c5005a048e091817a824b06b4092907b035b1e4400181ac835f265444780b911c900b60e380c5038e00b40d741fb9dd22c6486441afa33240943188ee9035e443c0fd91070c8a43220fdd1990c62469c0d7910f1dd24094864835b02fa068a0d7c17320b500b60aa82230662087c0e38227035e29146c98d8f1afe0ef42908d831b1600b46c8824908321fec6c481fb034506be1148405035d077693481dc845310147788225066200b41de833900a23b946e78ef300be00e41e28e10844f100c10f42259dde149477a4223843e088620281e4843f073c0e381a5036207c686d8ee320b60ef486b901f066200b487281f12185086e88a85252235086683d907d0132148c84081aba0ee030e20180c3210903160018154812703140d58003012506ae00181aa818b03142948ef5080a4442108c291043208420eed021000643da09fcfc11eae015483b411594aa0e12044c13f00d100a604b802900fe01ee044807b25da08fc1f583a680f707e403d408983ee01ee0eb830d03722aa49764029812e003c1988029022a086c03f4029812e01fc110800f0262022410f81d7061a0c3c0dc807b25da077493c83c3005226b2110c09700fe087c0eb830f033a01ea10fc31d03f201ea10dc05d03ae0c3457a421783060d349fd419f833e0db4484420f879a12120fac0dd00f247240be823f068a0cea0c8c47103e9031e06386530321082672e84051cb1081e202913284030bc450a41fb82fa30c209dc13b1c2107d623a8fd283e706c419c91a6836f06dc7b541ef999a4372066c0cd1edd048609090d880a7014c88641eda1e6014c87641eb99ee3b920f4cee900023a5a0f2cef50a523b9a0f0cd8f1b22014c6c441dd874228720e7c0c521b1073617b811d0d1a12120e5d1130a42446a0d9c1b3218907268968521223d005e1c78016838b19842a841c39c3e00fc7a041bf9bde00e472241b786723dc202cd0dd1c8a37bc02c8d80816b02d41e841b3a18e0ef486740d38086034a080c1010afa44e41a2909f0dd607042e688d883470f040d18d1906e106c6870852521cd058e0b18fda816302c488141af9dda148477a41ad8356408a0a6c14d206106ae2919028834b437c29090e682130424728417fa20205fc8814199807e3f520cad103005a44020c9d0d50a4243320c8d12f0a4244820c5cdff0a4a37ea0c3c331038505fe26b90fa8093388c02a8e66803f0d543658777003e0124a16417982f2433a0b8d20502e105160a28ee6807b00f46f640378cb200da0bdc34d2271023e6748043011e3b8a052c0a5218d05e629290d4817f02fc8914175812e003c0174173866200b20b8d0192239058e2928fe0822f0474192811682c34094202901e82bf0394215815882bb00ec06c4157892a407a0aac1f52049054667a8387288105362909028829740c4292902a828b00f46e74135807a3a4a097d0c306724322026c04d2331049e8a986811eb904962919080809b04940269014824b000c83e4121807a37ba08fc31d03ad029e0539022821f1894880410d83ae003c02e410b80723792050c1c90a4a0282084c5251cad040e10e86ec81e7478c07540f1843a3b42069c03f1c9103260be8078818b14a487340bf8a4e14a489440b18a5244ba053c5292061029629490d4813314a484440598072016202ec31703f5016e135840a80af010c912404da04a000e001805b0036013487c804d00ae01740528099035219140c28b191ee21c648e487df0476443c19687bb21d502960268ee9009a006c87c805d009a3c9402b80998086058a02ec057196a016e0268ee880070134001910680af4324026c04d00b6015c0018339014e32d4771405b8206015a026c04d00ae01740378099014a061405880431012016a058c08900162de41ad85471fbd029e19c90dc813301740018057009a026403786111dc20614097809f01e2058438f872b0bb21bf4111816d270605e463b81e305be11cc0e680b30e820a6c0864099867244da047c21d030d013600d804d00ad016e0c28161013e085c10c871f0e561f742ec816d270605e40f18243039a1cfc062405780ae02940c280d300b608046f7808f21ae3b8c0ae835b1632149c872871903224382047c0051b02047c7714057814a034c02b860b0131015e05280d300b6101402b835502f6079202dc121007a080402d846d0202023c0c281a50bb61f4c0f090e0811f048400180a721b9016e02e805b21ae023c1e590e0811f048401e854880b7017409080a50162016c1e5808e816302942028eef080a07140f240a5800643740018b4a81470d6c773409199de03c203dc00f012e2ac202dc5230a79015e0858d1e8007017402b810f024e016c048807b03520294054808900063ba486d8f711bea08740518247012e30f40be80bf177a2ac4092823905060acc886407b80f6436a048c05b024e043c02b808900160ce404881a9015203cc7b54091808611cc058819280b7015c09380c900ae016c093810f00ba) (ReplayFast.packedGroup 6 0x3a0a00cc009065e00b421c825f0032030406180c92336455c12381f481930cbc87a80c78836265412390d281873e6c7d884051d51030601680c504be0cbc21c80bd018202fc7c08f8f0492101416b8994817f0cc420c8995049202fc7c140c180120064016832f1f3e1a040fa40bd865e093c4ca8421083a43aa00cc02d018a097c197843902aa00644ca8009065e0cc402780bd1ee2106435c8f9d0082388205ec009065e0cc4210841d231a068473a404f80120cc402780bd1d0646a40cd9178817b00241978331083645b473b819b2321013e1988e271f6e3ec40c08fa880330cc402780bd0492006412381271c4e35a47db40bd865e0cc405e824f0d023e0c7c080bf87b23e3205ec33122ae458c73281812299013e1978331051e013c00c8247024e389c0c08fb6809f0cbc0278f8a81230cc40d4848d046e022e045809080930cc41d38626805b055400480030092002c2728331001e00b411d825905e60bac08e8485099e12c407785dd01920cbc05e402d80060124005802d010213941988485061212c42f1402d89ca0cbc0018049005a002c198800f0622073417785df0bc6115c11c80bf017b02f41fb40bf833a02f62f9905a81630cbc0118ab10a261c02024c02d0a5e05540628049066212340d4803f046e022e055808b135d02ae004829908f64442024c091035100fe198803f008646940248e5a811700241988e930ecd00b60e0808b018a1b4432a802d03b2003c05581d5013607e455840ab8016139419782f10d1608042f1811d08ae32aa045c1c100160cc401680c50156022c057c2ed0b560a92055c00b0662003c0e881d3041e0a9c0998ffd1645029e19881a9091a08dc4d78b1f0ecd00b619881a901220314016804300fa04e47b8407d846e0cc42468473135e01f46744091865e0cc4693802d21923da404890c4814b002474940a38012041a04cc27d04f605d2049c09701061dcc03f408385060a040ba407d801231e2039c2f100fd018e20c806280c3002463d405f8012037202cc00901c100ee00480de807300242e840218012156a00ec6b90013008400e80390012026483c847d0311008600e8021007501560c89104809b0a64882402d9ede431c86c805521f1007600e804d0072002401683bd20fa06ac8db402d807241e4016803902f641da01dc03920ed007601c907b00720074004805920ea00ec759813f20f900ee02c80390075016601c91b7077a00747ab907900b2042c1e28e3480b300e4004861908c6502c83e403b8216379471a803b00b23f02026d07b007300e4026800303ca017c0268003007238441e2822480bf00e400e8e970072017c7728ee901ce3b8202fc04d000600e41de8224809b3ae401cc161003a013401c802d030600247b884071ef213c40a78f7b06b63da2026c04d03fe4322026cc43005900e60019199080a073a010c02100fa00b2010c17b0059007600e80090042007401c8061044100e600e804c804318ec0e7401d803a41dc01080c1003b008400e83c5077a15640aa8039017a00fc0b48198807300e402f802d080a06ec875405f805a05ec0f5402180420074004802d00e604240419249077606c40b1803f01b21de402f8387073e50b43f7821a810700840d88021003a0454016834d00420074004838707460cd43bc8163190a062a039c021036200b40f9813100be0e1c8db814b030601cc1df924880e700b41a682030669017e010801d022900e60168fc120ee048c83c40218036017a00ec02d0026007401080091d6602a40c3402182aa00740168021007205f40c6818320fe068c00440398072069c016815502da1c7c00e8021077a01cc83c80fb20ed01ce00e80210072069c0aa816d077a156400481f10e3247240168afb02a243aa010c155005a00e40d391b726221c648e4802124922bec0d84021805a46dc0aa81830072069c98887190d9201cc11d801d015202ac10d802101ae03442149174804300b40108355036101ce109802c80b3006c1df814c803b016410c8003014a086401681830072069c988871923821b248e4936104761c7c00180bf01520924058809f003a1ccc3dd83cb24bd0076016818302ee000c039801d01ae1d7492f8afb039d00e601680830072002402c8061024a073c04981832332029c92f832f0806028c0ca40a7805a060c04981cf069a1f4420180b1039e00b41a68337030602fc0048013021e06540cf84f909ae0e1c10a810480c3031402fd07720fa0314061800880b3029c062900e8073002401c801b009706ac83e4039807206c48d38405044900e604183c502aa00b40e383bd0012004c0638387074600e402f84f50096016202fc3bd00720cc4004806121b643740df84ed0226040402f90e480c351040164039805a060c72390d71be201840a08039049202bc0f690f4818f0ef42ac80c721d6435c0a8c40503d5031e0168155038e002427c80c1009606ec775408382a2031c0418178818307c4004408382a20f140aa907502ca0dd42ac81b3005a060c0048e4321a6020c6f683a309f2430c2e990ca81070dd42ac81b3005a020c861834d219203049964165801205cc83790c282a3029480e800320e90536016907702a241e2092c09920f500260928171077a00240ee9078801300240d681a4801300240928193018f006c83a4009805a)))) (q (q (ReplayFast.packedGroup 6 0xcc4189806b0c69008e00a803f00160cbc1988023013a026c04b81d507a20bb42598029023a06a2011c03f002a002c198800f009a008c26883cd09661b4408e82ed054a04a4034804b074d008e00a800b065e0cc400780350f525154019803100460a1c0fc80f701aa0674a2d8067031100d6026803f0ada005419883b903a2074c027820f006e0a9c0418034806f139401b8048809f0054005811d0102024c75a8035809e00d2026c03f001e0cc4197801503520174014804d03a615ac270814727ee1ecc02a80651a5e154202ac4e509c215340da947d0311013636882b907a100a60e0800b079a12dc71a80db019600a201fc01500160cbc198800f03be025c026803f00aa4fdc02e83e903ae0f3c0398ad5099e12dc031c0d5016200d202ac32f0662077c026807b002a002c02a8295079e12cc08e804b015d0156197833103be013403d803f002a002c0da82ed023a012c2d7404d865e0cc429781de808303c4847402d865e0a241458601005900d627284e10b6e0622016c60307ed00ae71a8e7f1ead00a606a8f568043139412a80bd100d00662f588e4802b03fc00c8097002a0084062802d006a00a403f800f0056095c020402b8016043401580d501ca10bc73193f6808301740eb403f861e047a01ac097066201fc2d780af25d500b6062802100320054198820f005a06a411b803500fa013402a89ae806b005400c8021005a0cc40d48035014643e201ac32f21d500b60af81468043006404b8015004e038c072802100160cbc17f80d4804f025c005817508ce076ca2c80d1005a0086039825a803300640108027001200d406f832b0412384a01ac00902aa00d412486b900e2010431740358012037c1958e54804f002419880dd004e440c19784e106620924874806321f1009e1988efb040e452a010c019002a003c0138021007e038c01a403f865e32041fb4021802a002c27284e10042038c068827f0c51008601380150032002c01080d1006b0f7c01a402184b60c341178020806b00d41178079046900d627284e10b3d009e00a8019001613942708027005a0674188831704b608bc06883df0b3d00b600580e304f60342013c027061e0c741448edf20b5009e00c84e509c206749f68317010d006600c830d061e08bc00c830f0622009c0ce80150043002416a8155016e0cc449380dd01da47043e1872101b2034c0f78185012a4e0c67c88fd02da232c13281e3056a01dc986814880330064010802789ae416a010c019004e008415382850469008600a800b09ca003c12a80e3017a0a04068816b1dad00660138015008e00b401080f50032038c153819d055604cc004815501ba03b48e087c30e4207bc0c28095270633e447b88a505be078c0b78265016604aa00cc015004e002c197800f006a034421583f7033a02f400c905a806b00540168021004e0554197800f04760954153819d026600d41fb806d068a116c1c38079005e00241978331218a390c3be90c6805f00240964021802a00bc01f823b066206a406980c5004202ac053937680430cc401090c680f3139427085b7059a16c201fc00b01a900be00483310352034c062832f0822037406f91c9014e33a4055865725f6432a016d05b004e0054272832f001e00b4153825501c602f42f0842b00320fda016c4e509c20b2416885b8804f031427284e1062e0c7482d8027036a08bca1d4027a0b6026c18e8317004e003c01f802f032e00b4019403f89ca13842fa86f0805f003c04d806900ca416c18e8317018a005400584e5065e1384334803302fa08bc2dc86a11cc610bc06a823b001201e2016c32f0662082c03483f50cd216241d34027818a005419784e10662003c0ea8317013607dc0fc81fd005e00cc03480e50cd20fc408c81c5074d006618e8ede802b13940078019061e0c540168099018a02f400a80270bba0c2406281550016020415281a90386022a013c019001e00b404c802704fa09ec25b8ed6804f0cbc05e84e5066217840b58b9107a10056004800f003200b405e8099018a0554187800b09ca0cc400a85e102d6121401380e91dae05f403c8247010202442c38e42802b00240078019005a02f40aa84e509c208ec13c827d04f600d400a836708aa16dc05d80951e61005601680190132003c13e827b006a0d14017809d01720314187800b017e104400a8081035200fc50b40bf803209f4007827b006a00bc04e832f06d200b404c834504f208ec05c80bb02aa0cc426b87370972106c31685f7043a452a05cc00f003200b405e80c502aa02e411d827904fa09ec01a80bf0012139419784e106ce16dc34f80950f6102fe00780b904fa09ec017809d006a09e405e8315065e0da405f84d70b5a02ee4bb88d3017621f205fc32f06d24f9400a832f09ae19842d6898512f626240a18615234102e605c80bd865e0a2414585fd0bf60fda05cc31d061e139419785e102d610d422c8ed71dbe0a042d6896911a602e443e409989ca0cbc02780990bc205ac21a85330925013e144828b02e900b6197843904be00b405e802d04be3dc4004832f0872013c7c08f4d04922654038821d05ad013e20c80bf132a000c856402d8186097c1978439003200b4063914920b2091c0018995009e020c25f8968805b00241978331233646a48ab917920ce091c74981f50082) (q (ReplayFast.packedGroup 5 0x4e8402c4013a19241f410e800d048e004a006c00d036e02a47ea800d1dd20034864800d204a006c00791e3001a000c0819110803741f4006cb0b0672430c00d8155000600cc01a8ee7001a441201ac1b702aa000c01983390152023a00dc339203e006c01983391dc6430c00690e680670ce46d14031843a004a006c00d020500b601e90c6801300245ab402b801204d2014c00902b5009e004818e8047002403a40218012021200cc00902a500560048c5e80270024038400f801203aa006c00901e5002e00480ec800f003c0068009002a002c272832f066200a40d480190026001c01181551c6a516c01084b30976035412d830d05d604dc117863d11d21d2402089af0702195a011c013000e009c0728147007d001e011852f0026006419880290352008c01f801500161394197800f0f5200ac01084d1096612ec06a856f0bba095c016809b054e001c1428188800f13942ee84e106621ac400386350b7208dc3a49265135e23ac07c88be805b4b34a28830b006500861978331001e0082015c32f0662003c217802187a20fbc1f487f08027006419880290352008c01f8015065e3d5c009852f1c6a1ea409e802b02360082015c32f0662096417982eb0ade0fb41e884b30cee23aa010c33106e612343a4802a802700a40d48023007e156400a832f008e004c21c825f0bd62564010806f012e00c2010c32f0bd610e47ab8e35027a239200cc0290352008c01f8015065e0c3c18a82a300423d5c2978e35027a00b421c8018805b0cbc198802d096602d4246402d866219dc0154021861e00a418a82a3004600fc00a8331001e004c05b80e3004e16f412a80bd004212343a489f112ba26bc4cc889308a60b6405640278016009ca2d80ce8053008c01f801500160cbc198800f0052027404d809707a21ea425b84b3097615bc01a830f010200dc01680e303b500de27280bd0bb900b6308832f0312097c2f5802d071226544ef89eb13ca164c22584f500b500d600584e5065e045c06a85e31eae03bc2f581ae8053008c03f802880630cbc21c85eb10c226540f3808d05be2cf436c4029804600fc00a800b0662003c014830d061e0c44117803105de1a1c12e4031865e0cc43d4800b0ade0fb41e884b70966045c0314029865e0cc43d48023007e003c01a831d062a00a40dc803107d61b7c46c8368806300cc143803080530cbc19887a9001601a41f492551d4215bc0148080806b0cbc19887a9004600fc0078035036a01a40328e63026612ec2c082a6806b008c01f800b065e0cc4007803507a212cc25d83a7010204742b78aa71d6900d600783e907d60224019402989ca) (ReplayFast.packedGroup 4 0x11c0e38003124e002c02f87210d7a1d3c8e48ef518d23a5c7708211000e0dd401980a50002347c0c180212622326411e824303c61b3c35d8afb014207aa003c1c700063bd400791fd1dce4d9c20880071a3e01840108043047647440d44005804600fc0e38015006e001468f8ee1048e0082011c041038e008c01a4041880a00fe01f800b0e42071c0c181fa807f001c6c3403d8276373a00cc1690032002c6428110803300f400c800324e900f6023805f2392002c35e8721124e0dd464980331a924c440108c991996078c15a82df04ca1d9401e8045014900f60c18afb26ea081200cc0330003003c8fe81bd088211d4202800b0d7a1c8402f892718d2347c0c19311004232646658ee103c60ad416f826500024d1410681e92472006400987af0956085c21240118016071c0088fcf02ba37bc0198d8100463b8a008c1c7002200dc771803b013e008c6c08033077e06fa008c1c7003a3b8c008802300663602011c023218500460df803b002a03f47b590e5002600440af849c806f435c5a78ee4805737d401590f8806b001c6c0403182420072006c249006100160068004806700340284013801a04c2003c007001b004c585800d15d6004a006c12f001a091c018815680274324774800d0026091c0189024802740540098ed28037))) (q (ReplayFast.packedGroup 3 0x60c0028007014a002c01d801b0d7a007c10a80090026100c9a2817e801b0014003800d0002071c0018d051b0a005c6c94007800a00440038037001a001400a8039080600a40f04015800e009c01b400d803a00340028013002200348b9800480270004016400d800a000400e800d024210140a2400d800a071c00380370026003477181e90032017c8e48039067e0cec775841108320d148e881591de608ec0129469005d003600284050021001e00e800500020efc0df803b080a00f2002d0c9038e002c3908005220e06140b34005a192071c86d80051dd200342048053221d001686d802b0003008c7718005007e) (q (ReplayFast.packedGroup 1 0x4092001d01f0003000c00080070061000e00380050002071c001800d001237b46ff8df3014a015c007802123fa08ec12393670b3a0332004c1c7001a) (ReplayFast.packedGroup 0 0x50006000463540058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40247 : (runProg 6 (evenMask 217) (s40247,get4 s40247 0) p40247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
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
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h42 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u106 := (R u42 Z2136 42)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40247 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3855,Z7455,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1241 96),Z4726,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u42 Z2141 42),Z5642,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3093,(R Z6987 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z353,Z4076,(R (R (R Z7573 u21 21) u83 83) u85 85),Z353⟩,⟨(R u96 Z1450 96),Z4985,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2337,(R Z6230 u74 74),Z2337,Z2337⟩,⟨Z3249,(R Z7152 u105 105),Z3249,Z3249⟩⟩,⟨⟨Z628,Z4268,(R (R Z7664 u21 21) u85 85),Z628⟩,⟨(R u32 Z1632 32),Z5156,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6717 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3452,(R (R Z7243 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z991,Z4460,(R Z7756 u98 98),Z991⟩,⟨(R Z1897 u39 39),Z5381,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2870,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2870,Z2870⟩,⟨Z3649,(R Z7344 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3875,(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1317,Z4789,Z1317,Z1317⟩,⟨Z2209,Z5716,Z2209,Z2209⟩,⟨Z3125,Z7059,Z3125,Z3125⟩⟩,⟨⟨Z401,(R Z4124 u79 79),(R (R Z7595 u83 83) u98 98),Z401⟩,⟨Z1508,Z5028,Z1508,Z1508⟩,⟨(R u48 Z2364 48),(R Z6390 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7182 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z676,Z4314,(R (R Z7680 u21 21) u85 85),Z676⟩,⟨(R u96 Z1654 96),(R Z5217 u79 79),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2686 49),(R (R Z6753 u74 74) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3496,(R Z7268 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4510,Z7795,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R u42 Z2962 42),(R Z6842 u98 98),(R u42 Z2962 42),(R u42 Z2962 42)⟩,⟨Z3703,Z7364,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R (R Z7520 u82 82) u89 89),(R u1 Z207 1)⟩,⟨Z1369,Z4863,Z1369,Z1369⟩,⟨(R u48 (R u42 Z2243 42) 48),Z5951,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨Z3163,(R Z7105 u83 83),Z3163,Z3163⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4174,(R Z7630 u83 83),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5083,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3335,(R (R (R Z7208 u74 74) u82 82) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z737,Z4358,(R (R Z7698 u89 89) u105 105),Z737⟩,⟨(R u103 Z1796 103),(R Z5265 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2773,Z6773,Z2773,Z2773⟩,⟨Z3538,(R (R Z7295 u21 21) u85 85),Z3538,Z3538⟩⟩,⟨⟨Z1148,Z4570,Z1148,Z1148⟩,⟨(R u103 Z2017 103),Z5468,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z3006,(R (R Z6889 u21 21) u85 85),Z3006,Z3006⟩,⟨Z3759,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z292,Z4028,(R (R Z7547 u82 82) u105 105),Z292⟩,⟨(R (R Z1412 u83 83) u89 89),Z4942,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2292 u106 106),Z6163,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3207 u110 110),(R Z7124 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z591,(R Z4218 u79 79),(R (R (R Z7648 u21 21) u85 85) u98 98),Z591⟩,⟨(R u32 Z1578 32),Z5122,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2509 113),(R Z6561 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4410,(R Z7730 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,Z5331,Z1853,Z1853⟩,⟨Z2802,(R Z6801 u82 82),Z2802,Z2802⟩,⟨Z3596,(R Z7328 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z1201,Z4678,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z5550,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z6947 u21 21) u82 82) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3806,(R (R Z7433 u21 21) u85 85),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7471 u105 105),(R u65 Z31 65)⟩,⟨(R u96 Z1247 96),Z4737,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u42 Z2156 42),Z5657,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3100,(R Z7000 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z366,Z4084,(R (R (R Z7577 u21 21) u83 83) u85 85),Z366⟩,⟨(R u96 Z1457 96),Z4993,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2344 u105 105) u110 110),Z6274,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3254,Z7160,Z3254,Z3254⟩⟩,⟨⟨Z638,Z4276,(R (R (R Z7668 u21 21) u85 85) u105 105),Z638⟩,⟨(R u32 Z1638 32),Z5178,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2668,Z6726,Z2668,Z2668⟩,⟨Z3458,(R (R (R Z7250 u74 74) u98 98) u105 105),Z3458,Z3458⟩⟩,⟨⟨Z998,Z4468,(R Z7763 u98 98),Z998⟩,⟨Z1925,Z5403,Z1925,Z1925⟩,⟨Z2879,(R (R Z6823 u21 21) u85 85),Z2879,Z2879⟩,⟨Z3658,(R Z7350 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z185,Z3879,(R (R (R Z7507 u21 21) u82 82) u85 85),Z185⟩,⟨Z1329,Z4800,Z1329,Z1329⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨Z3134,(R Z7069 u83 83),Z3134,Z3134⟩⟩,⟨⟨(R u65 Z443 65),Z4134,(R Z7602 u83 83),(R u65 Z443 65)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5060 u79 79),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,(R Z7186 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4322,(R (R Z7684 u21 21) u85 85),Z680⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5236 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2698 49),(R Z6758 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3503,(R (R Z7274 u74 74) u105 105),Z3503,Z3503⟩⟩,⟨⟨Z1107,Z4530,(R Z7801 u105 105),Z1107⟩,⟨(R (R Z1972 u98 98) u110 110),Z5444,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2979,Z6852,Z2979,Z2979⟩,⟨Z3710,Z7375,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z251,Z3986,(R (R (R Z7524 u82 82) u98 98) u105 105),Z251⟩,⟨Z1375,Z4911,Z1375,Z1375⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6005,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z3176,(R (R Z7110 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z542,(R Z4190 u79 79),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z542⟩,⟨(R u96 Z1556 96),Z5092,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2468 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3352,(R (R Z7212 u74 74) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z745,Z4370,(R Z7703 u89 89),Z745⟩,⟨Z1820,(R Z5272 u79 79),Z1820,Z1820⟩,⟨Z2777,(R (R Z6781 u21 21) u85 85),Z2777,Z2777⟩,⟨Z3555,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3555,Z3555⟩⟩,⟨⟨Z1167,Z4582,Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5480,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6901 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3763,(R Z7421 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4042,(R (R Z7551 u82 82) u105 105),(R Z296 u69 69)⟩,⟨(R u32 Z1419 32),Z4953,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2306,Z2306⟩,⟨Z3222,(R (R Z7130 u98 98) u105 105),Z3222,Z3222⟩⟩,⟨⟨Z611,(R Z4235 u79 79),(R (R Z7652 u21 21) u85 85),Z611⟩,⟨(R u32 Z1582 32),Z5129,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2520 113),(R Z6602 u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3427,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z894,Z4424,(R Z7736 u98 98),Z894⟩,⟨(R Z1865 u98 98),Z5346,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2822,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2822,Z2822⟩,⟨Z3616,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1210 32),Z4690,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5589,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3067,(R Z6965 u83 83),Z3067,Z3067⟩,⟨Z3823,(R Z7442 u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3863,(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4742,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨Z3105,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z377,Z4102,(R (R Z7582 u83 83) u89 89),Z377⟩,⟨Z1473,Z5003,Z1473,Z1473⟩,⟨(R u48 Z2350 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,Z7167,Z3260,Z3260⟩⟩,⟨⟨Z651,Z4292,(R (R (R Z7672 u21 21) u85 85) u105 105),Z651⟩,⟨(R u96 Z1645 96),Z5186,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2673,(R (R Z6736 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3464,(R (R Z7254 u74 74) u98 98),Z3464,Z3464⟩⟩,⟨⟨Z1010,Z4478,Z7774,Z1010⟩,⟨Z1934,Z5418,Z1934,Z1934⟩,⟨Z2891,(R (R Z6827 u21 21) u85 85),Z2891,Z2891⟩,⟨Z3665,(R Z7354 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3883,(R (R (R Z7511 u21 21) u82 82) u85 85),(R Z189 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4808,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨Z3141,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u42 Z475 42),Z4147,(R Z7611 u83 83),(R u42 Z475 42)⟩,⟨(R u32 Z1522 32),(R Z5064 u79 79),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R (R Z7192 u74 74) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z697,Z4332,(R (R Z7688 u89 89) u98 98),Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5248 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2744,(R Z6762 u74 74),Z2744,Z2744⟩,⟨Z3512,(R Z7280 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R Z1119 u21 21),Z4538,(R Z7820 u105 105),(R Z1119 u21 21)⟩,⟨(R u103 Z2006 103),Z5454,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2993 u106 106),(R Z6864 u105 105),(R Z2993 u106 106),(R Z2993 u106 106)⟩,⟨Z3722,(R Z7381 u105 105),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z263,Z3998,(R (R Z7528 u82 82) u98 98),Z263⟩,⟨Z1383,Z4920,Z1383,Z1383⟩,⟨(R u48 Z2260 48),Z6026,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,(R (R Z7114 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z562 u67 67),(R Z4202 u79 79),(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5100,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3366,(R (R Z7219 u74 74) u83 83),Z3366,Z3366⟩⟩,⟨⟨Z749,Z4382,(R (R Z7713 u89 89) u105 105),Z749⟩,⟨Z1828,(R Z5304 u79 79),Z1828,Z1828⟩,⟨(R Z2782 u117 117),(R (R Z6793 u82 82) u83 83),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3564,(R Z7314 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z1184,Z4602,Z1184,Z1184⟩,⟨(R u103 Z2025 103),Z5501,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z3029,(R (R Z6906 u74 74) u89 89),Z3029,Z3029⟩,⟨Z3769,(R (R Z7425 u21 21) u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z302,Z4058,(R Z7555 u82 82),Z302⟩,⟨(R u32 Z1426 32),Z4960,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,(R (R Z6205 u74 74) u105 105),Z2312,Z2312⟩,⟨Z3228,(R Z7134 u98 98),Z3228,Z3228⟩⟩,⟨⟨Z616,(R Z4246 u79 79),(R (R Z7656 u21 21) u85 85),Z616⟩,⟨(R u96 Z1603 96),Z5139,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2553 113),Z6670,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4434,(R Z7747 u98 98),(R (R Z908 u2 2) u50 50)⟩,⟨Z1869,Z5353,Z1869,Z1869⟩,⟨Z2840,(R Z6810 u83 83),Z2840,Z2840⟩,⟨Z3620,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1218 32),Z4700,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z5602,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,(R (R Z6973 u21 21) u85 85),Z3078,Z3078⟩,⟨Z3828,(R (R Z7446 u98 98) u105 105),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3870,(R (R Z7498 u82 82) u83 83),Z160⟩,⟨Z1312,(R Z4768 u79 79),Z1312,Z1312⟩,⟨Z2203,Z5697,Z2203,Z2203⟩,⟨Z3115,(R Z7047 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z386,Z4114,(R (R Z7591 u83 83) u98 98),Z386⟩,⟨Z1485,Z5012,Z1485,Z1485⟩,⟨(R u48 (R u42 Z2360 42) 48),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7177 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4302,(R (R Z7676 u21 21) u85 85),(R (R Z668 u69 69) u79 79)⟩,⟨(R u96 Z1650 96),(R Z5203 u79 79),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2677 u115 115),(R Z6748 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3489,(R Z7259 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1035,Z4496,(R Z7779 u105 105),Z1035⟩,⟨Z1946,Z5432,Z1946,Z1946⟩,⟨(R u113 Z2930 113),(R Z6833 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3677,(R Z7359 u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3919,(R (R (R Z7515 u82 82) u89 89) u105 105),(R u1 Z195 1)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4828,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2239 u105 105),Z5875,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3155 u117 117),(R (R Z7097 u83 83) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z518,Z4166,(R Z7619 u83 83),Z518⟩,⟨(R u32 Z1532 32),(R Z5070 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4348,(R (R Z7692 u89 89) u98 98),(R Z721 u110 110)⟩,⟨(R (R Z1786 u39 39) u51 51),(R Z5259 u79 79),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨Z2754,(R Z6768 u89 89),Z2754,Z2754⟩,⟨Z3531,(R Z7284 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4554,Z7833,(R (R Z1143 u82 82) u85 85)⟩,⟨(R u103 Z2013 103),Z5460,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2997 u106 106),Z6870,(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨Z3739,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z287,Z4012,(R Z7537 u82 82),Z287⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4932 u79 79),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6055 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R (R Z7118 u89 89) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z567,(R Z4211 u79 79),(R (R (R Z7644 u21 21) u85 85) u98 98),Z567⟩,⟨(R u32 Z1574 32),Z5116,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2485 112),(R (R Z6541 u98 98) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3392,(R (R Z7223 u74 74) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4400,(R Z7720 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1842,Z5315,Z1842,Z1842⟩,⟨Z2787,(R Z6797 u82 82),Z2787,Z2787⟩,⟨Z3589,(R (R Z7321 u83 83) u89 89),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4614,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u103 Z2029 103),Z5522,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3037,(R (R Z6920 u21 21) u85 85),Z3037,Z3037⟩,⟨Z3793,(R (R Z7429 u21 21) u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),Z4066,(R (R (R Z7569 u21 21) u83 83) u85 85),(R (R Z322 u3 3) u39 39)⟩,⟨(R u96 Z1440 96),Z4979,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,(R Z6221 u74 74),Z2318,Z2318⟩,⟨Z3234,(R Z7145 u105 105),Z3234,Z3234⟩⟩,⟨⟨Z621,Z4258,(R (R (R Z7660 u21 21) u85 85) u105 105),Z621⟩,⟨(R u32 Z1627 32),Z5145,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2646,Z6698,Z2646,Z2646⟩,⟨Z3439,(R (R Z7239 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4450,(R (R Z7752 u98 98) u105 105),(R (R Z960 u3 3) u51 51)⟩,⟨Z1891,Z5368,Z1891,Z1891⟩,⟨Z2865,(R Z6814 u83 83),Z2865,Z2865⟩,⟨Z3641,(R (R Z7340 u21 21) u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1232 96),Z4710,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5616,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3086,(R (R Z6977 u21 21) u85 85),Z3086,Z3086⟩,⟨Z3832,(R Z7451 u98 98),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3856,Z7459,(R u65 Z21 65)⟩,⟨(R u96 Z1242 96),Z4730,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u42 Z2144 42),Z5646,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3094,(R Z6990 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z354,Z4078,(R (R (R Z7574 u21 21) u83 83) u85 85),Z354⟩,⟨(R u96 Z1451 96),Z4990,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2341,(R (R Z6246 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3250,(R Z7156 u105 105),Z3250,Z3250⟩⟩,⟨⟨Z632,Z4270,(R (R Z7665 u21 21) u85 85),Z632⟩,⟨(R u32 Z1633 32),Z5160,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6718 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3454,(R (R Z7245 u74 74) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z992,Z4462,(R Z7759 u98 98),Z992⟩,⟨(R u103 Z1899 103),Z5384,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2872,(R (R Z6820 u21 21) u85 85),Z2872,Z2872⟩,⟨Z3651,(R Z7345 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z179,Z3876,(R (R (R Z7504 u21 21) u82 82) u85 85),Z179⟩,⟨Z1324,Z4790,Z1324,Z1324⟩,⟨Z2212,Z5719,Z2212,Z2212⟩,⟨(R Z3130 u57 57),Z7060,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z403,Z4126,(R Z7597 u83 83),Z403⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5057 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2401,(R Z6393 u82 82),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7183 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z677,Z4316,(R (R Z7681 u21 21) u85 85),Z677⟩,⟨(R u96 Z1655 96),(R Z5224 u79 79),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2687 49),(R (R Z6754 u74 74) u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3498,(R Z7269 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R Z1040 u83 83),Z4514,Z7796,(R Z1040 u83 83)⟩,⟨Z1960,Z5439,Z1960,Z1960⟩,⟨(R u42 Z2965 42),(R Z6843 u98 98),(R u42 Z2965 42),(R u42 Z2965 42)⟩,⟨Z3704,Z7366,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,(R (R Z7521 u82 82) u89 89),(R u1 Z212 1)⟩,⟨Z1371,Z4867,Z1371,Z1371⟩,⟨(R u48 Z2247 48),Z5966,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3165,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3165,Z3165⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4178,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5089,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3337,(R (R Z7209 u74 74) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z738,Z4362,(R Z7699 u89 89),Z738⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5266 u79 79),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2774,Z6775,Z2774,Z2774⟩,⟨Z3540,(R Z7296 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1154,Z4572,Z1154,Z1154⟩,⟨(R u103 Z2018 103),Z5472,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z3009,Z6896,Z3009,Z3009⟩,⟨Z3760,(R (R Z7412 u83 83) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z293,Z4030,(R (R Z7548 u82 82) u105 105),Z293⟩,⟨Z1413,Z4943,Z1413,Z1413⟩,⟨Z2295,(R (R Z6183 u74 74) u83 83),Z2295,Z2295⟩,⟨(R Z3208 u110 110),(R Z7125 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z599,(R Z4230 u79 79),(R (R (R Z7649 u21 21) u85 85) u98 98),Z599⟩,⟨(R u32 Z1579 32),Z5126,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2510 113),(R Z6566 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4414,(R Z7732 u89 89),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,Z5340,Z1854,Z1854⟩,⟨(R (R Z2810 u39 39) u51 51),(R Z6802 u82 82),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,⟨Z3613,(R Z7329 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1203 32),Z4682,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),Z5554,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3051 u115 115),(R Z6954 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3810,(R (R Z7434 u89 89) u98 98),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,Z7477,(R u65 Z32 65)⟩,⟨Z1250,Z4738,Z1250,Z1250⟩,⟨(R u42 Z2158 42),Z5658,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3101,Z7022,Z3101,Z3101⟩⟩,⟨⟨Z372,Z4086,(R (R (R Z7578 u83 83) u89 89) u98 98),Z372⟩,⟨(R u96 Z1458 96),Z4996,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u110 110),Z6278,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3255,Z7161,Z3255,Z3255⟩⟩,⟨⟨(R Z640 u9 9),Z4278,(R (R (R Z7669 u21 21) u85 85) u105 105),(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),Z5183,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2670,Z6732,Z2670,Z2670⟩,⟨Z3460,(R (R Z7251 u74 74) u98 98),Z3460,Z3460⟩⟩,⟨⟨Z999,Z4470,(R Z7768 u98 98),Z999⟩,⟨Z1929,Z5407,Z1929,Z1929⟩,⟨Z2885,(R (R Z6824 u21 21) u85 85),Z2885,Z2885⟩,⟨Z3660,(R Z7351 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z186,Z3880,(R (R (R Z7508 u21 21) u82 82) u85 85),Z186⟩,⟨Z1330,Z4801,Z1330,Z1330⟩,⟨Z2225,Z5742,Z2225,Z2225⟩,⟨Z3135,(R (R Z7070 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4138,(R Z7603 u83 83),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1519,(R Z5061 u79 79),Z1519,Z1519⟩,⟨(R u48 Z2407 48),(R Z6425 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,(R Z7187 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z692,Z4324,(R (R Z7685 u21 21) u85 85),Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5241 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2705 u21 21),(R Z6759 u74 74),(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3505,(R (R Z7275 u74 74) u105 105),Z3505,Z3505⟩⟩,⟨⟨Z1108,Z4534,Z7816,Z1108⟩,⟨(R Z1974 u110 110),Z5445,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2983,Z6854,Z2983,Z2983⟩,⟨Z3715,(R Z7377 u105 105),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z257,Z3988,(R (R Z7525 u82 82) u98 98),Z257⟩,⟨Z1376,Z4912,Z1376,Z1376⟩,⟨(R u48 (R u42 Z2254 42) 48),Z6014,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨Z3179,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3179,Z3179⟩⟩,⟨⟨Z548,(R Z4192 u79 79),(R (R (R Z7637 u21 21) u85 85) u89 89),Z548⟩,⟨(R u96 Z1557 96),Z5093,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2469 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3357,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z746,Z4372,(R (R Z7705 u89 89) u105 105),Z746⟩,⟨Z1821,(R Z5280 u79 79),Z1821,Z1821⟩,⟨Z2778,(R Z6783 u98 98),Z2778,Z2778⟩,⟨Z3559,(R (R Z7309 u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1168,Z4586,Z1168,Z1168⟩,⟨(R u103 Z2022 103),Z5494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6902 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3764,(R Z7422 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4046,(R Z7552 u82 82),(R Z297 u69 69)⟩,⟨(R u32 Z1420 32),Z4954,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2308,(R (R Z6190 u74 74) u89 89),Z2308,Z2308⟩,⟨Z3223,(R Z7131 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R Z612 u74 74),(R Z4236 u79 79),(R (R (R Z7653 u21 21) u85 85) u105 105),(R Z612 u74 74)⟩,⟨(R u96 Z1599 96),Z5133,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6606,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3428,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R Z905 u50 50),Z4426,(R Z7738 u98 98),(R Z905 u50 50)⟩,⟨(R Z1866 u98 98),Z5347,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u103 Z2823 103),(R (R Z6807 u83 83) u89 89),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3617,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1212 32),Z4692,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5592,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3073,(R Z6966 u83 83),Z3073,Z3073⟩,⟨Z3825,(R Z7443 u89 89),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3864,(R (R (R Z7491 u82 82) u83 83) u98 98),Z141⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z4751 u79 79),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2199,Z5674,Z2199,Z2199⟩,⟨Z3107,(R (R Z7042 u74 74) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z378,Z4104,(R (R Z7584 u83 83) u89 89),Z378⟩,⟨Z1476,Z5006,Z1476,Z1476⟩,⟨(R u48 Z2351 48),(R (R Z6303 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z7173 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z654,Z4294,(R (R Z7673 u21 21) u85 85),Z654⟩,⟨(R u96 Z1646 96),(R Z5196 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2674,(R Z6737 u89 89),Z2674,Z2674⟩,⟨Z3465,(R (R Z7255 u74 74) u98 98),Z3465,Z3465⟩⟩,⟨⟨Z1014,Z4490,Z7775,Z1014⟩,⟨Z1936,Z5421,Z1936,Z1936⟩,⟨Z2892,(R (R Z6828 u21 21) u85 85),Z2892,Z2892⟩,⟨Z3670,(R (R Z7355 u98 98) u105 105),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3884,(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z190 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4816,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2236 u105 105),Z5746,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3147,(R Z7089 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u42 Z478 42),Z4148,(R (R Z7615 u83 83) u105 105),(R u42 Z478 42)⟩,⟨(R u32 Z1523 32),(R Z5067 u79 79),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3323,(R Z7196 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z705,Z4334,(R (R Z7689 u89 89) u98 98),Z705⟩,⟨(R u42 Z1723 42),(R Z5249 u79 79),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2748,(R Z6765 u82 82),Z2748,Z2748⟩,⟨Z3514,(R Z7281 u74 74),Z3514,Z3514⟩⟩,⟨⟨Z1137,Z4542,(R Z7821 u105 105),Z1137⟩,⟨(R u103 Z2007 103),Z5455,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2994,(R Z6865 u105 105),Z2994,Z2994⟩,⟨Z3724,Z7386,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z267,Z4002,(R (R Z7532 u82 82) u105 105),Z267⟩,⟨Z1385,(R Z4921 u79 79),Z1385,Z1385⟩,⟨(R u48 Z2261 48),(R Z6034 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R (R Z7115 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),(R Z4204 u79 79),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z563 u67 67) u79 79)⟩,⟨(R u96 Z1561 96),Z5101,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2476 112),(R Z6525 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3375,(R (R (R Z7220 u74 74) u83 83) u105 105),Z3375,Z3375⟩⟩,⟨⟨Z777,Z4384,(R (R Z7714 u89 89) u105 105),Z777⟩,⟨Z1830,(R Z5305 u79 79),Z1830,Z1830⟩,⟨(R Z2783 u117 117),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3566,(R Z7316 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z1194,Z4604,Z1194,Z1194⟩,⟨(R u103 Z2026 103),Z5502,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3031,(R (R Z6907 u74 74) u98 98),Z3031,Z3031⟩,⟨Z3771,(R (R Z7426 u21 21) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z303,Z4060,(R Z7558 u82 82),Z303⟩,⟨(R u32 Z1430 32),Z4967,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,(R (R Z6207 u74 74) u105 105),Z2313,Z2313⟩,⟨Z3229,(R Z7135 u98 98),Z3229,Z3229⟩⟩,⟨⟨(R Z617 u74 74),(R Z4250 u79 79),(R (R Z7657 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1605 96),Z5142,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2574 u82 82) u98 98),Z6675,(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3434,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z941,Z4436,(R (R Z7748 u98 98) u105 105),Z941⟩,⟨(R Z1870 u98 98),Z5354,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2841,(R (R Z6811 u83 83) u105 105),Z2841,Z2841⟩,⟨Z3632,(R (R Z7337 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1219 32),Z4702,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z5603,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3080,(R (R Z6974 u21 21) u85 85),Z3080,Z3080⟩,⟨Z3829,(R Z7447 u98 98),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3872,(R (R Z7499 u82 82) u83 83),Z161⟩,⟨Z1314,(R Z4773 u79 79),Z1314,Z1314⟩,⟨Z2204,Z5701,Z2204,Z2204⟩,⟨Z3119,(R Z7050 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z391,Z4118,(R (R Z7592 u83 83) u98 98),Z391⟩,⟨(R Z1488 u21 21),Z5015,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 (R u42 Z2361 42) 48),(R (R Z6357 u82 82) u89 89),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7178 u74 74) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z4306,(R (R Z7677 u21 21) u85 85),(R Z669 u69 69)⟩,⟨(R u96 Z1651 96),(R Z5208 u79 79),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2678 u115 115),(R (R Z6750 u74 74) u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3491,(R Z7262 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4498,(R Z7780 u105 105),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨Z2946,(R Z6836 u89 89),Z2946,Z2946⟩,⟨Z3679,(R Z7360 u98 98),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3951,(R (R Z7516 u82 82) u89 89),(R u1 Z199 1)⟩,⟨Z1360,Z4839,Z1360,Z1360⟩,⟨Z2240,Z5879,Z2240,Z2240⟩,⟨(R Z3156 u117 117),(R (R Z7100 u83 83) u105 105),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z519,Z4170,(R Z7620 u83 83),Z519⟩,⟨(R u32 Z1533 32),(R Z5071 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R (R Z6457 u21 21) u85 85),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3327,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4350,(R (R Z7693 u89 89) u98 98),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R Z5262 u79 79),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R Z2755 u50 50),(R Z6769 u98 98),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3533,(R Z7287 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4556,Z7837,(R (R Z1144 u82 82) u85 85)⟩,⟨(R u103 Z2014 103),Z5463,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2998 u106 106),Z6871,(R Z2998 u106 106),(R Z2998 u106 106)⟩,⟨Z3741,(R Z7403 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z288,Z4014,(R (R Z7539 u82 82) u105 105),Z288⟩,⟨(R (R Z1408 u83 83) u89 89),Z4937,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2285 112),Z6090,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,(R Z7120 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z586,(R Z4212 u79 79),(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z586⟩,⟨(R u32 Z1575 32),Z5117,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6543 u98 98) u105 105),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3393,(R (R Z7224 u74 74) u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4402,(R Z7721 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z5317,Z1843,Z1843⟩,⟨Z2789,(R Z6798 u82 82),Z2789,Z2789⟩,⟨Z3591,(R Z7323 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R Z1198 u85 85),Z4618,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z3044,Z6930,Z3044,Z3044⟩,⟨Z3794,(R (R Z7430 u21 21) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z4070,(R (R (R Z7570 u21 21) u83 83) u85 85),(R (R Z326 u3 3) u39 39)⟩,⟨(R u96 Z1444 96),Z4980,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,(R Z6222 u74 74),Z2319,Z2319⟩,⟨Z3235,Z7147,Z3235,Z3235⟩⟩,⟨⟨Z622,Z4262,(R (R Z7661 u21 21) u85 85),Z622⟩,⟨(R u32 Z1628 32),Z5146,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2647,Z6701,Z2647,Z2647⟩,⟨Z3445,(R (R Z7240 u74 74) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4452,(R (R Z7753 u98 98) u105 105),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1893 u39 39),Z5373,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2866,(R Z6815 u83 83),Z2866,Z2866⟩,⟨Z3642,(R (R Z7341 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u96 Z1235 96),Z4714,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u42 Z2084 42),Z5619,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3087,(R (R Z6978 u21 21) u85 85),Z3087,Z3087⟩,⟨Z3847,(R Z7452 u98 98),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3857,Z7460,(R u65 Z22 65)⟩,⟨(R u96 Z1244 96),Z4735,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u42 Z2145 42),Z5653,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3098,(R Z6996 u98 98),Z3098,Z3098⟩⟩,⟨⟨Z356,Z4080,(R (R (R Z7575 u21 21) u83 83) u85 85),Z356⟩,⟨(R u96 Z1452 96),Z4991,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6270,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3251,Z7158,Z3251,Z3251⟩⟩,⟨⟨Z633,Z4272,(R (R Z7666 u21 21) u85 85),Z633⟩,⟨(R u32 Z1634 32),Z5163,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6719 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3455,(R (R Z7246 u74 74) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z993,Z4464,(R Z7760 u98 98),Z993⟩,⟨(R (R Z1922 u69 69) u117 117),Z5385,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2873,(R (R Z6821 u21 21) u85 85),Z2873,Z2873⟩,⟨Z3654,(R (R Z7346 u89 89) u105 105),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z181,Z3877,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z181⟩,⟨Z1327,Z4793,Z1327,Z1327⟩,⟨Z2214,Z5720,Z2214,Z2214⟩,⟨(R Z3131 u57 57),(R Z7061 u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z404,Z4128,(R (R Z7598 u83 83) u105 105),Z404⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5058 u79 79),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7184 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z678,Z4318,(R (R Z7682 u21 21) u85 85),Z678⟩,⟨(R u96 Z1658 96),(R Z5230 u79 79),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2692 49),(R Z6755 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3500,(R (R Z7272 u74 74) u105 105),Z3500,Z3500⟩⟩,⟨⟨(R Z1041 u82 82),Z4516,(R Z7797 u105 105),(R Z1041 u82 82)⟩,⟨Z1966,Z5440,Z1966,Z1966⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6844 u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3706,Z7367,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z3982 u79 79),(R (R Z7522 u82 82) u98 98),(R Z218 u21 21)⟩,⟨Z1372,(R Z4904 u79 79),Z1372,Z1372⟩,⟨(R u48 Z2248 48),(R Z5977 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3167,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3167,Z3167⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4182,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5090,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2464 48),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3339,(R (R Z7210 u74 74) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z739,Z4366,(R Z7701 u89 89),Z739⟩,⟨Z1818,(R Z5267 u79 79),Z1818,Z1818⟩,⟨Z2775,Z6776,Z2775,Z2775⟩,⟨Z3542,Z7305,Z3542,Z3542⟩⟩,⟨⟨Z1155,Z4574,Z1155,Z1155⟩,⟨(R u103 Z2019 103),Z5475,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩,⟨Z3761,(R Z7415 u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4034,(R (R Z7549 u82 82) u105 105),(R Z294 u69 69)⟩,⟨(R u32 Z1414 32),Z4946,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2304,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2304,Z2304⟩,⟨(R Z3210 u110 110),(R Z7126 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z600,(R Z4232 u79 79),(R (R (R Z7650 u21 21) u85 85) u98 98),Z600⟩,⟨(R u32 Z1580 32),Z5127,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R (R Z7734 u98 98) u105 105),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,Z5342,Z1863,Z1863⟩,⟨(R (R Z2813 u39 39) u51 51),(R Z6803 u82 82),(R (R Z2813 u39 39) u51 51),(R (R Z2813 u39 39) u51 51)⟩,⟨Z3614,(R Z7330 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1206 32),Z4684,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z5587,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3052,Z3052⟩,⟨Z3813,(R Z7435 u89 89),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3861,Z7487,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1255,Z4739,Z1255,Z1255⟩,⟨(R u42 Z2159 42),Z5666,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3103,Z7028,Z3103,Z3103⟩⟩,⟨⟨Z374,Z4098,(R (R Z7579 u83 83) u89 89),Z374⟩,⟨Z1466,Z4997,Z1466,Z1466⟩,⟨(R (R Z2346 u105 105) u110 110),Z6282,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3256,Z7163,Z3256,Z3256⟩⟩,⟨⟨(R Z643 u9 9),Z4280,(R (R (R Z7670 u21 21) u85 85) u105 105),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),Z5184,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2671,Z6733,Z2671,Z2671⟩,⟨Z3462,(R (R Z7252 u74 74) u98 98),Z3462,Z3462⟩⟩,⟨⟨Z1005,Z4474,(R Z7769 u105 105),Z1005⟩,⟨Z1930,Z5411,Z1930,Z1930⟩,⟨Z2887,(R (R Z6825 u21 21) u85 85),Z2887,Z2887⟩,⟨Z3661,(R Z7352 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z187,Z3881,(R (R (R Z7509 u21 21) u82 82) u85 85),Z187⟩,⟨Z1333,Z4802,Z1333,Z1333⟩,⟨Z2232,Z5743,Z2232,Z2232⟩,⟨Z3137,(R Z7072 u98 98),Z3137,Z3137⟩⟩,⟨⟨Z471,Z4142,(R (R Z7605 u83 83) u105 105),Z471⟩,⟨(R u32 Z1520 32),(R Z5062 u79 79),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),(R Z6446 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3320,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z694,Z4326,(R (R Z7686 u21 21) u85 85),Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5242 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R Z6760 u74 74),Z2734,Z2734⟩,⟨Z3506,(R Z7278 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z1112,Z4535,(R Z7818 u105 105),Z1112⟩,⟨(R (R Z1976 u98 98) u110 110),Z5449,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2985,Z6857,Z2985,Z2985⟩,⟨Z3716,(R Z7379 u105 105),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z261,Z3990,(R (R Z7526 u82 82) u98 98),Z261⟩,⟨Z1378,Z4915,Z1378,Z1378⟩,⟨(R u48 (R u42 Z2255 42) 48),Z6018,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3180,(R (R Z7112 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),(R Z4194 u79 79),(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R Z559 u67 67) u79 79)⟩,⟨(R u96 Z1558 96),Z5096,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3359,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z747,Z4374,(R Z7710 u89 89),Z747⟩,⟨Z1822,(R Z5298 u79 79),Z1822,Z1822⟩,⟨Z2780,Z6784,Z2780,Z2780⟩,⟨Z3560,(R Z7311 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R Z1172 u21 21),Z4588,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u103 Z2023 103),Z5498,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3026,(R (R Z6903 u74 74) u82 82),Z3026,Z3026⟩,⟨Z3765,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4050,(R Z7553 u82 82),(R Z298 u69 69)⟩,⟨(R u32 Z1424 32),Z4956,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2310,(R (R Z6193 u74 74) u98 98),Z2310,Z2310⟩,⟨Z3225,(R Z7132 u98 98),Z3225,Z3225⟩⟩,⟨⟨(R Z613 u74 74),(R Z4238 u79 79),(R (R Z7654 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R u96 Z1600 96),Z5137,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2549 113),(R Z6641 u105 105),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3430,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4430,(R Z7739 u98 98),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1867 u98 98),Z5351,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u103 Z2833 103),(R (R Z6808 u83 83) u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3618,(R (R Z7334 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1215 32),Z4694,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5597,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3075,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3075,Z3075⟩,⟨Z3826,(R Z7444 u98 98),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3866,(R (R (R Z7494 u82 82) u83 83) u105 105),Z158⟩,⟨Z1307,Z4757,Z1307,Z1307⟩,⟨Z2200,Z5679,Z2200,Z2200⟩,⟨Z3108,(R (R Z7043 u74 74) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z379,Z4106,(R (R Z7585 u83 83) u89 89),Z379⟩,⟨Z1478,Z5007,Z1478,Z1478⟩,⟨(R u48 Z2352 48),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R (R Z7175 u74 74) u83 83),Z3262,Z3262⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4296,(R (R Z7674 u21 21) u85 85),(R (R Z665 u69 69) u79 79)⟩,⟨(R u96 Z1648 96),(R Z5197 u79 79),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2675 u115 115),(R Z6741 u105 105),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3467,(R (R Z7256 u74 74) u98 98),Z3467,Z3467⟩⟩,⟨⟨Z1015,Z4492,(R Z7776 u105 105),Z1015⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z6829 u89 89) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3672,(R Z7356 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3885,(R (R Z7513 u82 82) u89 89),(R Z191 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4817,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2237 u105 105),Z5757,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3152 u117 117),(R (R (R Z7095 u21 21) u83 83) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4150,(R (R Z7616 u83 83) u105 105),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),(R Z5068 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,(R Z7197 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4336,(R (R (R Z7690 u89 89) u98 98) u105 105),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z5253 u79 79),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2749,(R Z6766 u83 83),Z2749,Z2749⟩,⟨Z3515,(R Z7282 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1141,Z4546,(R Z7824 u105 105),Z1141⟩,⟨(R u103 Z2009 103),Z5458,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2995 u106 106),(R Z6866 u105 105),(R Z2995 u106 106),(R Z2995 u106 106)⟩,⟨Z3733,Z7395,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4006,(R Z7533 u82 82),(R Z272 u2 2)⟩,⟨Z1396,(R Z4924 u79 79),Z1396,Z1396⟩,⟨(R u112 Z2273 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3189,(R (R Z7116 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),(R Z4206 u79 79),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z564 u67 67) u79 79)⟩,⟨Z1572,Z5104,Z1572,Z1572⟩,⟨(R u112 Z2481 112),(R Z6533 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3384,(R (R Z7221 u74 74) u83 83),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4386,(R (R Z7715 u89 89) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,(R Z5306 u79 79),Z1834,Z1834⟩,⟨(R Z2784 u117 117),(R (R Z6795 u82 82) u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3572,(R Z7318 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4606,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u103 Z2027 103),Z5511,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3032,(R Z6908 u74 74),Z3032,Z3032⟩,⟨Z3773,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z308,Z4062,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z308⟩,⟨(R u32 Z1431 32),Z4969,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R Z6214 u74 74),Z2314,Z2314⟩,⟨Z3232,(R Z7138 u105 105),Z3232,Z3232⟩⟩,⟨⟨Z618,Z4254,(R (R Z7658 u21 21) u85 85),Z618⟩,⟨(R u96 Z1607 96),Z5143,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2628,Z6682,Z2628,Z2628⟩,⟨Z3436,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R Z958 u51 51),Z4446,(R (R Z7749 u98 98) u105 105),(R Z958 u51 51)⟩,⟨Z1871,Z5357,Z1871,Z1871⟩,⟨Z2861,(R Z6812 u83 83),Z2861,Z2861⟩,⟨Z3633,(R (R Z7338 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R u32 Z1221 32),Z4706,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z5607,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,(R (R (R Z6975 u21 21) u85 85) u105 105),Z3081,Z3081⟩,⟨Z3830,(R Z7449 u98 98),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3873,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨Z1315,(R Z4779 u79 79),Z1315,Z1315⟩,⟨Z2205,Z5711,Z2205,Z2205⟩,⟨Z3120,(R Z7055 u83 83),Z3120,Z3120⟩⟩,⟨⟨Z392,(R Z4122 u79 79),(R (R Z7593 u83 83) u98 98),Z392⟩,⟨(R Z1490 u21 21),Z5016,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2362 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7179 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4310,(R (R Z7678 u21 21) u85 85),(R (R Z670 u69 69) u79 79)⟩,⟨(R u96 Z1652 96),(R Z5209 u79 79),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2679 u115 115),(R (R Z6751 u74 74) u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3493,(R Z7263 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4502,(R Z7781 u105 105),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1950,Z5434,Z1950,Z1950⟩,⟨(R u42 Z2958 42),(R Z6837 u89 89),(R u42 Z2958 42),(R u42 Z2958 42)⟩,⟨Z3699,Z7362,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3959,(R (R Z7517 u82 82) u89 89),(R u1 Z201 1)⟩,⟨Z1362,Z4854,Z1362,Z1362⟩,⟨(R Z2241 u105 105),(R Z5887 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3157 u117 117),(R Z7101 u83 83),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z522,Z4171,(R Z7621 u83 83),Z522⟩,⟨(R u32 Z1534 32),(R Z5072 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3328,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z735,Z4352,(R (R Z7694 u89 89) u98 98),Z735⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5263 u79 79),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2757 u50 50),Z6770,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3534,(R Z7291 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4566,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u103 Z2015 103),Z5464,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2999,Z6872,Z2999,Z2999⟩,⟨Z3756,(R (R Z7404 u82 82) u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z289,Z4016,(R Z7545 u82 82),Z289⟩,⟨(R Z1409 u89 89),Z4939,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2286 112),(R Z6115 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u110 110),(R (R Z7121 u89 89) u105 105),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z588,(R Z4214 u79 79),(R (R (R Z7646 u21 21) u85 85) u98 98),Z588⟩,⟨(R u32 Z1576 32),Z5118,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6549 u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3394,(R (R Z7225 u74 74) u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4404,(R Z7723 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,Z5321,Z1844,Z1844⟩,⟨Z2791,(R (R Z6799 u82 82) u105 105),Z2791,Z2791⟩,⟨Z3594,(R (R Z7325 u83 83) u105 105),Z3594,Z3594⟩⟩,⟨⟨(R Z1199 u83 83),Z4674,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2041 48),Z5540,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3046 u115 115),(R (R Z6934 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3799,(R (R Z7431 u21 21) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4072,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),(R u103 Z336 103)⟩,⟨(R u96 Z1445 96),Z4981,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,(R Z6225 u74 74),Z2335,Z2335⟩,⟨Z3236,Z7148,Z3236,Z3236⟩⟩,⟨⟨Z626,Z4264,(R (R Z7662 u21 21) u85 85),Z626⟩,⟨(R u32 Z1629 32),Z5147,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2648,Z6710,Z2648,Z2648⟩,⟨Z3446,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3446,Z3446⟩⟩,⟨⟨Z989,Z4454,(R Z7754 u98 98),Z989⟩,⟨(R Z1894 u39 39),Z5376,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2867,(R Z6816 u83 83),Z2867,Z2867⟩,⟨Z3644,(R (R Z7342 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z1236 96),Z4718,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5624,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3088,(R (R Z6979 u21 21) u85 85),Z3088,Z3088⟩,⟨Z3852,Z7453,Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7465,(R u65 Z23 65)⟩,⟨(R u96 Z1245 96),Z4736,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u42 Z2146 42),Z5654,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3099,(R Z6999 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z357,Z4082,(R (R (R Z7576 u21 21) u83 83) u85 85),Z357⟩,⟨(R u96 Z1456 96),Z4992,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2343 u105 105) u110 110),Z6272,(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3252,Z7159,Z3252,Z3252⟩⟩,⟨⟨Z634,Z4274,(R (R (R Z7667 u21 21) u85 85) u105 105),Z634⟩,⟨(R u32 Z1636 32),Z5164,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z3456,(R (R Z7248 u74 74) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z996,Z4466,(R Z7761 u98 98),Z996⟩,⟨Z1924,Z5389,Z1924,Z1924⟩,⟨Z2876,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2876,Z2876⟩,⟨Z3656,(R Z7347 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z184,Z3878,(R (R (R Z7506 u21 21) u82 82) u85 85),Z184⟩,⟨Z1328,Z4798,Z1328,Z1328⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨Z3132,Z7066,Z3132,Z3132⟩⟩,⟨⟨Z405,Z4130,(R Z7599 u83 83),Z405⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5059 u79 79),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,(R Z7185 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z679,Z4320,(R (R Z7683 u21 21) u85 85),Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5235 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2693 49),(R (R Z6757 u74 74) u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3501,(R (R Z7273 u74 74) u105 105),Z3501,Z3501⟩⟩,⟨⟨Z1095,Z4518,(R Z7800 u105 105),Z1095⟩,⟨(R (R Z1971 u98 98) u110 110),Z5442,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2973,Z6850,Z2973,Z2973⟩,⟨Z3708,Z7368,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,(R Z3984 u79 79),(R (R Z7523 u82 82) u98 98),Z247⟩,⟨Z1374,Z4910,Z1374,Z1374⟩,⟨(R u48 Z2249 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3175,(R (R Z7109 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z541,Z4186,(R (R (R Z7635 u21 21) u85 85) u89 89),Z541⟩,⟨(R u96 Z1549 96),Z5091,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3351,(R (R Z7211 u74 74) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z740,Z4368,(R Z7702 u89 89),Z740⟩,⟨Z1819,(R Z5271 u79 79),Z1819,Z1819⟩,⟨Z2776,Z6777,Z2776,Z2776⟩,⟨Z3553,(R (R Z7307 u82 82) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z1166,Z4578,Z1166,Z1166⟩,⟨(R u103 Z2020 103),Z5476,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6898,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3762,(R (R Z7416 u83 83) u105 105),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4038,(R (R Z7550 u82 82) u105 105),(R Z295 u69 69)⟩,⟨(R u32 Z1418 32),Z4951,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2305,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2305,Z2305⟩,⟨Z3211,(R Z7129 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z601,(R Z4234 u79 79),(R (R (R Z7651 u21 21) u85 85) u98 98),Z601⟩,⟨(R u32 Z1581 32),Z5128,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2519 113),Z6598,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3424,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4422,(R Z7735 u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z5343,Z1864,Z1864⟩,⟨(R u103 Z2821 103),(R Z6804 u82 82),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3615,(R Z7331 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1209 32),Z4686,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z5588,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R (R Z6961 u83 83) u98 98),Z3054,Z3054⟩,⟨Z3821,(R Z7441 u89 89),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3862,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u65 Z62 65)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4741,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u42 Z2162 42),Z5667,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3104,(R (R Z7040 u74 74) u83 83),Z3104,Z3104⟩⟩,⟨⟨Z375,Z4100,(R (R Z7580 u83 83) u89 89),Z375⟩,⟨Z1472,Z5001,Z1472,Z1472⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6290,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3258,Z7164,Z3258,Z3258⟩⟩,⟨⟨(R Z644 u9 9),Z4290,(R (R (R Z7671 u21 21) u85 85) u105 105),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z5185,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2672,(R Z6735 u83 83),Z2672,Z2672⟩,⟨Z3463,(R (R Z7253 u74 74) u98 98),Z3463,Z3463⟩⟩,⟨⟨Z1008,Z4476,Z7773,Z1008⟩,⟨Z1931,Z5416,Z1931,Z1931⟩,⟨Z2890,(R (R Z6826 u21 21) u85 85),Z2890,Z2890⟩,⟨Z3663,(R Z7353 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3882,(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z188 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4803,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2234,Z5744,Z2234,Z2234⟩,⟨Z3138,(R (R Z7082 u82 82) u83 83),Z3138,Z3138⟩⟩,⟨⟨(R u42 Z472 42),Z4146,(R Z7609 u83 83),(R u42 Z472 42)⟩,⟨(R u32 Z1521 32),(R Z5063 u79 79),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,(R (R Z7191 u74 74) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z695,Z4330,(R (R Z7687 u21 21) u85 85),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5247 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2737,(R Z6761 u74 74),Z2737,Z2737⟩,⟨Z3510,(R Z7279 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z1114,Z4536,(R Z7819 u105 105),Z1114⟩,⟨(R u103 Z2004 103),Z5453,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2990,(R Z6863 u105 105),Z2990,Z2990⟩,⟨Z3719,(R Z7380 u105 105),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z262,Z3994,(R (R Z7527 u82 82) u98 98),Z262⟩,⟨Z1380,Z4916,Z1380,Z1380⟩,⟨(R u48 Z2259 48),Z6022,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R (R Z7113 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),(R Z4198 u79 79),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z560 u67 67) u79 79)⟩,⟨(R u96 Z1559 96),Z5097,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3361,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3361,Z3361⟩⟩,⟨⟨Z748,Z4378,(R (R Z7712 u89 89) u105 105),Z748⟩,⟨Z1826,(R Z5303 u79 79),Z1826,Z1826⟩,⟨(R Z2781 u117 117),Z6787,(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3561,(R (R Z7313 u82 82) u105 105),Z3561,Z3561⟩⟩,⟨⟨Z1173,Z4598,Z1173,Z1173⟩,⟨(R u103 Z2024 103),Z5499,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3028,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3028,Z3028⟩,⟨Z3767,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z300,(R Z4054 u79 79),(R Z7554 u82 82),Z300⟩,⟨(R u32 Z1425 32),Z4957,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,(R Z6202 u74 74),Z2311,Z2311⟩,⟨Z3226,(R Z7133 u98 98),Z3226,Z3226⟩⟩,⟨⟨(R Z614 u74 74),(R Z4242 u79 79),(R (R Z7655 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1602 96),Z5138,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2550 113),(R Z6650 u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4432,(R (R Z7741 u98 98) u105 105),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1868 u98 98),Z5352,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6809 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3619,(R (R Z7335 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1216 32),Z4698,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5598,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z3077,(R (R (R Z6972 u21 21) u85 85) u98 98),Z3077,Z3077⟩,⟨Z3827,(R Z7445 u98 98),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3868,(R (R Z7497 u82 82) u83 83),Z159⟩,⟨Z1309,Z4763,Z1309,Z1309⟩,⟨Z2202,Z5693,Z2202,Z2202⟩,⟨Z3109,(R (R Z7046 u74 74) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z380,Z4110,(R (R (R Z7590 u83 83) u98 98) u105 105),Z380⟩,⟨Z1482,Z5011,Z1482,Z1482⟩,⟨(R u48 (R u42 Z2359 42) 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4298,(R (R Z7675 u21 21) u85 85),(R (R Z666 u69 69) u79 79)⟩,⟨(R u96 Z1649 96),(R Z5202 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2676 u115 115),Z6742,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3488,(R (R Z7258 u74 74) u105 105),Z3488,Z3488⟩⟩,⟨⟨Z1034,Z4494,(R Z7778 u105 105),Z1034⟩,⟨Z1945,Z5431,Z1945,Z1945⟩,⟨(R u113 Z2924 113),(R Z6830 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3675,(R Z7358 u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3886,(R (R Z7514 u82 82) u89 89),(R Z192 u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4826,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2238 u105 105),Z5759,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3153 u117 117),(R (R Z7096 u83 83) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z512,Z4154,(R (R Z7617 u83 83) u105 105),Z512⟩,⟨(R u32 Z1531 32),(R Z5069 u79 79),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3325,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4346,(R (R Z7691 u89 89) u98 98),(R (R Z720 u74 74) u110 110)⟩,⟨Z1765,(R Z5258 u79 79),Z1765,Z1765⟩,⟨Z2750,(R (R Z6767 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3528,(R Z7283 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4550,(R Z7827 u105 105),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u103 Z2010 103),Z5459,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2996 u106 106),Z6869,(R Z2996 u106 106),(R Z2996 u106 106)⟩,⟨Z3737,Z7397,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z286,Z4010,(R Z7536 u82 82),Z286⟩,⟨Z1405,(R Z4926 u79 79),Z1405,Z1405⟩,⟨(R u112 Z2274 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R (R Z7117 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z565,(R Z4210 u79 79),(R (R (R Z7643 u21 21) u85 85) u98 98),Z565⟩,⟨(R u32 Z1573 32),Z5110,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2483 112),(R Z6535 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3385,(R (R Z7222 u74 74) u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4398,(R (R Z7716 u89 89) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1840,Z5314,Z1840,Z1840⟩,⟨(R Z2785 u117 117),(R (R Z6796 u82 82) u98 98),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3575,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4610,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u103 Z2028 103),Z5512,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3035,(R Z6914 u74 74),Z3035,Z3035⟩,⟨Z3774,(R (R Z7428 u21 21) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z314,Z4064,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z314⟩,⟨(R u32 Z1432 32),Z4970,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z6218 u74 74),Z2315,Z2315⟩,⟨Z3233,Z7143,Z3233,Z3233⟩⟩,⟨⟨Z620,Z4256,(R (R Z7659 u21 21) u85 85),Z620⟩,⟨(R Z1624 u79 79),Z5144,(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨Z2645,Z6686,Z2645,Z2645⟩,⟨Z3437,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4448,(R (R Z7750 u98 98) u105 105),(R (R Z959 u3 3) u51 51)⟩,⟨Z1881,Z5363,Z1881,Z1881⟩,⟨Z2864,(R Z6813 u83 83),Z2864,Z2864⟩,⟨Z3639,(R (R Z7339 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1229 96),Z4708,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z5611,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3082,(R (R Z6976 u21 21) u85 85),Z3082,Z3082⟩,⟨Z3831,(R Z7450 u98 98),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3874,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1316,Z4786,Z1316,Z1316⟩,⟨Z2207,Z5712,Z2207,Z2207⟩,⟨Z3121,(R (R Z7056 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z398,(R Z4123 u79 79),(R (R Z7594 u83 83) u98 98),Z398⟩,⟨Z1502,Z5020,Z1502,Z1502⟩,⟨(R u48 Z2363 48),(R (R Z6373 u82 82) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7181 u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z4312,(R (R Z7679 u21 21) u85 85),Z671⟩,⟨(R u96 Z1653 96),(R Z5211 u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2682 49),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3495,(R (R Z7265 u74 74) u105 105),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4506,Z7783,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1953,Z5437,Z1953,Z1953⟩,⟨Z2959,(R (R Z6841 u98 98) u105 105),Z2959,Z2959⟩,⟨Z3701,(R Z7363 u105 105),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R (R Z7519 u82 82) u89 89),(R u1 Z205 1)⟩,⟨Z1363,Z4862,Z1363,Z1363⟩,⟨Z2242,Z5943,Z2242,Z2242⟩,⟨Z3158,(R Z7104 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z531,Z4172,(R Z7627 u83 83),Z531⟩,⟨(R u32 Z1535 32),Z5077,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2458 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3333,(R (R Z7206 u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨Z736,Z4354,(R (R Z7695 u89 89) u98 98),Z736⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z5264 u79 79),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z2771,(R Z6772 u105 105),Z2771,Z2771⟩,⟨Z3536,(R Z7294 u83 83),Z3536,Z3536⟩⟩,⟨⟨(R Z1147 u82 82),Z4568,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u103 Z2016 103),Z5467,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3005,Z6873,Z3005,Z3005⟩,⟨Z3758,(R Z7410 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z291,Z4026,(R (R Z7546 u82 82) u105 105),Z291⟩,⟨(R (R Z1410 u83 83) u89 89),Z4940,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R Z7122 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z590,(R Z4216 u79 79),(R (R (R Z7647 u21 21) u85 85) u98 98),Z590⟩,⟨(R u32 Z1577 32),Z5121,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2508 113),(R Z6557 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R (R Z7226 u74 74) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4406,(R Z7724 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1852,Z5326,Z1852,Z1852⟩,⟨Z2796,(R Z6800 u82 82),Z2796,Z2796⟩,⟨Z3595,(R Z7326 u83 83),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4676,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),Z5541,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3047 u115 115),(R Z6936 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3800,(R (R Z7432 u21 21) u85 85),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4074,(R (R (R Z7572 u21 21) u83 83) u85 85),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R u96 Z1446 96),Z4982,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2336,(R Z6227 u74 74),Z2336,Z2336⟩,⟨Z3248,Z7149,Z3248,Z3248⟩⟩,⟨⟨Z627,Z4266,(R (R Z7663 u21 21) u85 85),Z627⟩,⟨(R u32 Z1631 32),Z5152,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6714 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3451,(R (R Z7242 u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z990,Z4458,(R Z7755 u98 98),Z990⟩,⟨Z1896,Z5377,Z1896,Z1896⟩,⟨Z2869,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2869,Z2869⟩,⟨Z3647,(R (R Z7343 u89 89) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u96 Z1238 96),Z4722,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u42 Z2138 42),Z5638,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3092,(R (R Z6981 u21 21) u85 85),Z3092,Z3092⟩,⟨Z3854,(R Z7454 u105 105),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40247 ok40247)
