import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s40175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 1126015365898977306) (lf 90117)) (node (lf 1450033) (lf 9297915703657241051164) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493409292) (lf 9372026965513663807564) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577798375) (lf 1125977981563551756) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 3375445) (lf 9076680881059448520742) (lf 11745239183)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 1157515273717448718) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1107996568403755020) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 6346364587667236257808) (lf 1126015368717549636) (lf 50031738707979)) (node (lf 4094124077) (lf 7896026211044618059816) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1157559254988521498) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 909835985910022158) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125356406571173) (lf 6198808653873847435288) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 1157560357318737988) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 9076689879462610255894) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2751602693) (lf 3506477) (lf 7305712384087305895972) (lf 2751602693)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9372026971011221946454) (lf 1695823) (lf 1695823)) (node (lf 1621361843598065704) (lf 7748326142271943819276) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 1126015366704283686) (lf 7674638256168252850316)) (node (lf 135801968418967) (lf 7379535385880762466334) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262711230546) (lf 1044923633766301710) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880243) (lf 909809597630562318) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020867438799962124) (lf 8043483056850111528976) (lf 9003056051943247773766) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 8855364989270316662824) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1107975676944629796) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950943288) (lf 9076842997451894620174) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3288670247) (lf 9371657641756916432920) (lf 3288670247) (lf 3288670247)) (node (lf 179226167279687) (lf 9150485880549023481910) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 137452241600545) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 1126035156840136726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155085) (lf 3375425) (lf 8560181053094384680996) (lf 1155085)) (node (lf 133053122248883) (lf 7822320292945868685340) (lf 133053122248883) (lf 133053122248883)) (node (lf 13893197967) (lf 725164211797442572) (lf 13893197967) (lf 13893197967)) (node (lf 9150634525732254580904) (lf 7231871351402665394188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 47832447049751) (lf 3277173) (lf 8560181060790966075442) (lf 47832447049751)) (node (lf 8120639529) (lf 9298059819944828796958) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 891801246972297238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 6567779558648170446862) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572614550798358) (lf 9297915697060171284496) (lf 9076843034835289964626) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 8043618180232095678508) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 1107976778603741222) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 7305649325995941199894) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1044936280432255140) (lf 8855337958876459368472) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5973286983) (lf 8043681238323460374586) (lf 5973286983) (lf 5973286983)) (node (lf 1056849) (lf 1044950573076250706) (lf 1056849) (lf 1056849)) (node (lf 3244303) (lf 8560036932408750424090) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112160656195725) (lf 3260743) (lf 9076897052742051069988) (lf 112160656195725)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 1044923633632083980) (lf 14027448525) (lf 14027448525)) (node (lf 138553767592108) (lf 7305793435686459179020) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1253401) (lf 3375485) (lf 1126034059207540786) (lf 1253401)) (node (lf 3959840795) (lf 8855419026968287068190) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748119) (lf 801729254693158938) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511255) (lf 1125991175837499406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319071) (lf 7822320286348798918672) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 8855337970971087274030) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 891820489163980868) (lf 6241869909) (lf 6241869909)) (node (lf 16980599005) (lf 7231925400095752077334) (lf 16980599005) (lf 16980599005))) (node (node (lf 11879686309) (lf 7379409283991684235292) (lf 11879686309) (lf 11879686309)) (node (lf 972891882211819716) (lf 8855392028460266979400) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 137455329091700) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195163) (lf 9076680874462378754074) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 565253) (lf 3211559) (lf 1126034057596928026) (lf 565253)) (node (lf 7583703087) (lf 7600833263271384809500) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 9371909873022863589454) (lf 121509793849541) (lf 121509793849541)) (node (lf 1892551) (lf 7231799293808627335180) (lf 1892551) (lf 1892551))) (node (node (lf 13892968591) (lf 3359063) (lf 8560181054193896308774) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 8043555122140730982430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089990970954121427) (lf 1157522970298957838) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1974505) (lf 9076743917160580661260) (lf 1974505) (lf 1974505))) (node (node (lf 10404369013426501148682) (lf 7526956208386795044880) (lf 9076897070334237114436) (lf 10404369013426501148682)) (node (lf 4094074909) (lf 9371765736944066543656) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 141304022646810) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363734) (lf 9076689875064563744782) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 161631296618535) (lf 7526974227183351070744) (lf 161631296618535) (lf 161631296618535)) (node (lf 1459212463857246212) (lf 9371900851529957670964) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826911) (lf 141304022990916) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 1098989369820086294) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4899282961) (lf 3277107) (lf 9002812838871671652388) (lf 4899282961)) (node (lf 16174686353) (lf 7379535384781250838556) (lf 16174686353) (lf 16174686353)) (node (lf 1504253957957607438) (lf 9372063002007264231514) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 128108608430249) (lf 1125984578633416716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295474329) (lf 3309929) (lf 9076897053841562697766) (lf 14295474329)) (node (lf 9076653869361651925158) (lf 7896044219945569435678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 1157560353694859278) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 1125982379744346126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832345243) (lf 6862900443329807499280) (lf 1126034060549718086) (lf 14832345243)) (node (lf 4228341815) (lf 9298113868637915480104) (lf 4228341815) (lf 4228341815)) (node (lf 9150562459341049888920) (lf 882796797234806822) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775554793) (lf 1126035156303265806) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046897705) (lf 7895963151853741735960) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 9298086854736732602422) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 141301338685522) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 7305649328194964455450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 3506497) (lf 945866983428735012) (lf 42333143965709)) (node (lf 33538661834789) (lf 9298059818845317169180) (lf 33538661834789) (lf 33538661834789)) (node (lf 14966972559) (lf 801729253753634828) (lf 14966972559) (lf 14966972559)) (node (lf 16175112397) (lf 8560036924712169029644) (lf 16175112397) (lf 16175112397))) (node (node (lf 1252047979033116695) (lf 3211639) (lf 945866984368259122) (lf 1252047979033116695)) (node (lf 12416639129) (lf 7896134291938117009438) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 945844442500841494) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 7748371179367729233934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014032031895) (lf 7600833256674315042832) (lf 1126034062831419496) (lf 105014032031895)) (node (lf 12819226783) (lf 7600977387255553949740) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 882803394304573490) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513306) (lf 9002749780780306956310) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 3959791627) (lf 7896125281440327368728) (lf 3959791627) (lf 3959791627)) (node (lf 7047028805) (lf 8043735281518988918842) (lf 7047028805) (lf 7047028805)) (node (lf 1827025) (lf 137453047652434) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 7231925402294775332890) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1171471) (lf 3391821) (lf 7305712385186817523750) (lf 1171471)) (node (lf 12685058213) (lf 9150566931048665137180) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 1157559254048997388) (lf 14027432137) (lf 14027432137)) (node (lf 17114734799) (lf 9002893890470824935436) (lf 17114734799) (lf 17114734799))) (node (node (lf 14563877015) (lf 3473789) (lf 8560181070686570725444) (lf 14563877015)) (node (lf 138001394393243) (lf 9298239963929923944478) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631447) (lf 1157532866709061658) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 7748434229762512535566) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1351717) (lf 9371846788543219826704) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 9371873826633658515502) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 111063828799556) (lf 6241820749) (lf 6241820749)) (node (lf 1720445434923499614) (lf 9002812831175090257942) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 11611185293) (lf 7895918118056491204636) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874766045380) (lf 8855401035659521736776) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16242229476) (lf 5534662810227242549260) (lf 16242229476) (lf 16242229476)) (node (lf 3391773) (lf 8560181047596826542106) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1237135) (lf 3326247) (lf 7305658340891777351716) (lf 1237135)) (node (lf 3288670225) (lf 7822203199355556839452) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 8855401042256591503444) (lf 121509793849485) (lf 121509793849485)) (node (lf 15503777959) (lf 8559964867118130970636) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473615) (lf 3539291) (lf 945866983562952742) (lf 3288473615)) (node (lf 135802102669491) (lf 9297942726354516951070) (lf 135802102669491) (lf 135802102669491)) (node (lf 133055538446547) (lf 891801246435426318) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175145169) (lf 9076897039547911536652) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073901723) (lf 9297843639466133225488) (lf 1044946177512767558) (lf 120409073901723)) (node (lf 8389107741) (lf 7896107275837910876200) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 111061681578020) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957162926262) (lf 1098989369283215374) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745435815) (lf 6420178589958019465240) (lf 11745435815) (lf 11745435815)) (node (lf 116561924391109) (lf 7379535399074901999670) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087583) (lf 1157540566243360838) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 9002956946363166375958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728896516) (lf 3391797) (lf 909834887874773028) (lf 1188989886728896516)) (node (lf 168228903354419) (lf 7896044218846057807900) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300559) (lf 88520082333708) (lf 114912858300559) (lf 114912858300559)) (node (lf 128108474212521) (lf 7305649320498383061004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14228357272) (lf 3408241) (lf 909834888814297138) (lf 14228357272)) (node (lf 9076653868811560468630) (lf 9297996769550045495326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 738678859641421846) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 7231817309306648477710) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 1108000970611015762) (lf 1302559)) (node (lf 4228309023) (lf 9298122875837170237480) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 111061815795750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445854497302812360920) (lf 909811797190721558) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104984289447) (lf 7600878297068635340824) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 134153975636084) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 9002749782979330211866) (lf 3178761) (lf 3178761)))) (node (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 137452510806052) (lf 81000833945388945089052676)) (node (lf 11363716799950966136882) (lf 9371864809538799108124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 891789700690919436) (lf 5436465225) (lf 5436465225)) (node (lf 16980418765) (lf 7231925394598193938444) (lf 16980418765) (lf 16980418765))) (node (node (lf 12282175639) (lf 3342711) (lf 137452510920754) (lf 12282175639)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 1107974029086474262) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 1125990076325855246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843104918) (lf 7379517363785671557136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516153) (lf 7379517380278345973806) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 141300801617970) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052310303523002) (lf 7231871356900223533078) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 483375) (lf 9371900836136794882072) (lf 483375) (lf 483375)) (node (lf 114912455614661) (lf 9298140900131284402234) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 1108013060339974248) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 9002812833374113513498) (lf 3277079) (lf 3277079)))) (node (node (node (lf 43432789811215) (lf 3457359) (lf 9002812839971183280166) (lf 43432789811215)) (node (lf 1499191) (lf 9372062967922403770396) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 137449759145996) (lf 14027399313) (lf 14027399313)) (node (lf 17114652847) (lf 7748524300655548481548) (lf 17114652847) (lf 17114652847))) (node (node (lf 17044376608779) (lf 3383707) (lf 945866985576218692) (lf 17044376608779)) (node (lf 138001260109979) (lf 7379481348182792060968) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116066455) (lf 111061480194074) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672243) (lf 1125997772907364366) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1315079681179164676) (lf 7896134284241535614992) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1515697) (lf 8855401021365870575662) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1044942876494856260) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889951) (lf 7748515298953851863062) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3154436111) (lf 9297870667660967264284) (lf 3154436111) (lf 3154436111)) (node (lf 13826097355) (lf 9150666034429723279432) (lf 13826097355) (lf 13826097355)) (node (lf 15638241445) (lf 6567680478356856487948) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 945866982757646362) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1630359) (lf 3260715) (lf 9002758795676143108132) (lf 1630359)) (node (lf 11879702697) (lf 6862999529118679597084) (lf 11879702697) (lf 11879702697)) (node (lf 14832738501) (lf 9372026969911710318676) (lf 14832738501) (lf 14832738501)) (node (lf 62129453998121) (lf 6125012663782550487052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5436219409) (lf 3440993) (lf 137452510822438) (lf 5436219409)) (node (lf 105015642841239) (lf 7600878300367170224158) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995625029) (lf 111060204920846) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 6051207674188580175886) (lf 16443662547) (lf 16443662547))) (node (node (lf 119859250954395) (lf 6862891436130552741904) (lf 8560235114981610897478) (lf 119859250954395)) (node (lf 16980091067) (lf 9298059825442386935848) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1044925282161328164) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295513) (lf 9002956941965119864846) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 1107994367903711265) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 9076843001849941131286) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106507) (lf 3424567) (lf 9076680879959936892964) (lf 106507)) (node (lf 133602945179827) (lf 9297996768450533867548) (lf 133602945179827) (lf 133602945179827)) (node (lf 13893198023) (lf 725157614727577612) (lf 13893198023) (lf 13893198023)) (node (lf 136904835670185) (lf 9002749775282748817420) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3506545) (lf 9076680887656518287410) (lf 1237015)) (node (lf 8120639543) (lf 7896107270340352737310) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 1157522970835828758) (lf 16443449557) (lf 16443449557)) (node (lf 1675405039931916340) (lf 8559982882616152113166) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52228882915343) (lf 6715371526736136437776) (lf 137454524383336) (lf 52228882915343)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 1157540564095877158) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140467) (lf 9076491721079005593622) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8560118009301034123428) (lf 8043618169236979400728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 9298239977124063477814) (lf 4899528773) (lf 4899528773)) (node (lf 761945) (lf 16778870817) (lf 761945) (lf 761945)) (node (lf 3178765) (lf 7231871359099246788634) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112710479126669) (lf 3342661) (lf 1126015366570065956) (lf 112710479126669)) (node (lf 134702591025331) (lf 7896161312436369653788) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 945832893064945676) (lf 5436448785) (lf 5436448785)) (node (lf 138554573095116) (lf 8560090967907697573900) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14429708439) (lf 3506553) (lf 9003056040948131495986) (lf 14429708439)) (node (lf 1531963) (lf 8043744273325080887326) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 747686059164614682) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150688575524852891828) (lf 7748380186566983991310) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270367) (lf 7896044212248988041232) (lf 270367) (lf 270367)) (node (lf 466993) (lf 9297978763947629002798) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 1157559256599134258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824769596) (lf 8560036930209727168534) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 7822347338732888768584) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 137454523785320) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 909834887203684378) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9961593097067841052682) (lf 3227987) (lf 909834888008990758) (lf 9961593097067841052682)) (node (lf 34638307680295) (lf 6862945487022662680606) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 725164211931660302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654084739246) (lf 1126008767889588236) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 50031738724379) (lf 3506559) (lf 137452511068228) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 9297942731852075089960) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076770979996205891734) (lf 1157540563290570778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672183) (lf 8560172033800502018062) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 98967590600869) (lf 9372026932528314974224) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 9150666020136072118318) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 1157559257807093828) (lf 16980353243) (lf 16980353243)) (node (lf 17114783967) (lf 909835986446893078) (lf 17114783967) (lf 17114783967))) (node (node (lf 12819226791) (lf 7600815248872875294748) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 9372062992111659581512) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 7748272099076415275020) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 137452510724122) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 17314168836) (lf 3309861) (lf 9003056027753991962650) (lf 17314168836)) (node (lf 3288719405) (lf 9371702679952213475356) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9372062994310682837068) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 6051207673089068548108) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892722831) (lf 3391829) (lf 1126007670122774566) (lf 13892722831)) (node (lf 65424633258007) (lf 9297915704756752678942) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092925651) (lf 747686058359308302) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200477232) (lf 137452510609420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10404224882845128286218) (lf 6420151563962208682000) (lf 9003056050843736145988) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 8855256902879259574312) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 1107974029354909722) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 7748524301755060109326) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 6346382606463792283672) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 8043618184630142189620) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16980353229) (lf 137452107366433) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 1126008768560676886) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2751668229) (lf 3457327) (lf 909824992269975588) (lf 2751668229)) (node (lf 16174686381) (lf 8043600157037493141532) (lf 16174686381) (lf 16174686381)) (node (lf 44535523106831) (lf 9372062999808240975958) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803303) (lf 8559982881516640485388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 936845490254913678) (lf 3178857) (lf 9003056034351061729318) (lf 936845490254913678)) (node (lf 135802505322663) (lf 7527109338470707314718) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879364) (lf 1157552657113350158) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315731) (lf 7748308128972945932302) (lf 16846315731) (lf 16846315731))) (node (node (lf 10478164998020239958042) (lf 6198817656675055681552) (lf 9076843028238220197958) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 9298086847040151207976) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 1157560355171254308) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 1126027459721756686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7046766631) (lf 6346436649659320827928) (lf 7046766631) (lf 7046766631)) (node (lf 179226167328839) (lf 9298059833138968330294) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 137452242346054) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 6125057707475405668378) (lf 3350935) (lf 3350935)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 9002902910864219226148) (lf 15944059559947)) (node (lf 133053390684339) (lf 7896107269240841109532) (lf 133053390684339) (lf 133053390684339)) (node (lf 14966972615) (lf 738678858970333196) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052579047833768) (lf 7305658327697637818380) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252030385236410391) (lf 3309941) (lf 9002902918560800620594) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9371846796239801221150) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 1157533965952270358) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 7231862345302922264590) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550798350) (lf 6420241635954756255760) (lf 1126027464285159506) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 1157560355305472038) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857179) (lf 909817294748942358) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 3959808045) (lf 9150485864056349065240) (lf 3959808045) (lf 3959808045)) (node (lf 7047028807) (lf 9371846811632964010042) (lf 7047028807) (lf 7047028807)) (node (lf 106390194915959185433296928) (lf 1157552661676752978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 9002758790178584969242) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112161729937549) (lf 3293511) (lf 1126034058268016676) (lf 112161729937549)) (node (lf 16443154611) (lf 9298122869240100470812) (lf 16443154611) (lf 16443154611)) (node (lf 14027448521) (lf 1157552656979132428) (lf 14027448521) (lf 14027448521)) (node (lf 17114734823) (lf 909834886264160268) (lf 17114734823) (lf 17114734823))) (node (node (lf 3825410071) (lf 3391869) (lf 1126035158719184946) (lf 3825410071)) (node (lf 11584834534455804051482) (lf 9150566932148176764958) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804250415303) (lf 801725404724740122) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511223) (lf 7231925395697705566222) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319069) (lf 7896107262643771342864) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 9150485876150976970798) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 1157533969039278148) (lf 6241869901) (lf 6241869901)) (node (lf 16980598973) (lf 7305712376390724501526) (lf 16980598973) (lf 16980598973))) (node (node (lf 11879686285) (lf 7526983236581629083676) (lf 11879686285) (lf 11879686285)) (node (lf 1044949476249747652) (lf 9150539933640156676168) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892581) (lf 141304023384180) (lf 1892581) (lf 1892581)) (node (lf 3244315) (lf 1126007669317468186) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483134469) (lf 3227943) (lf 1126035157108572186) (lf 2483134469)) (node (lf 3288703017) (lf 8043555121041219354652) (lf 3288703017) (lf 3288703017)) (node (lf 13758980293) (lf 9372026966613175435342) (lf 13758980293) (lf 13758980293)) (node (lf 1892519) (lf 7305586270103599759372) (lf 1892519) (lf 1892519))) (node (node (lf 927837191354318991) (lf 3424599) (lf 9002902911963730853926) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 6862972508620426952734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130461395) (lf 882783596853862414) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974481) (lf 1126015364959453196) (lf 1974481) (lf 1974481))) (node (node (lf 102815008792731) (lf 7600743184681767469072) (lf 1126034060415500356) (lf 102815008792731)) (node (lf 8389107765) (lf 8043618178033072422952) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 747687708901818404) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968363702) (lf 1126008768023805966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 161631833489447) (lf 7895909108658213191704) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111747322053) (lf 9371909858729212428340) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 111063963279430) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 1107996569074843670) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4899282969) (lf 3309875) (lf 9076599815166644076580) (lf 4899282969)) (node (lf 1466419) (lf 7527109337371195686940) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720590862) (lf 9372063014101892137072) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132506789388489) (lf 6125057699778824273932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295670937) (lf 3342697) (lf 1126034058402234406) (lf 14295670937)) (node (lf 9076653869361651925142) (lf 8043618172535514284062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368595) (lf 137449759162382) (lf 14564368595) (lf 14564368595)) (node (lf 2007157) (lf 6051225688587089690638) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 7379409277394614468624) (lf 1126035160061362246) (lf 12684861581)) (node (lf 4228341807) (lf 9371900844932887904296) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 891803996489564198) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 6051225692985136201750) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97318121824421) (lf 7527046284777389129752) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430052551) (lf 9371873831031705026614) (lf 14430052551) (lf 14430052551)) (node (lf 14967038111) (lf 127556906131560) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 909817295017377818) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 3522881) (lf 1044946175231066148) (lf 42334217707533)) (node (lf 64324987412517) (lf 9371846795140289593372) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 882794047046451212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517069) (lf 9002758782482003574796) (lf 16980517069) (lf 16980517069))) (node (node (lf 10671562903) (lf 3252619) (lf 1044946176170590258) (lf 10671562903)) (node (lf 16711622839) (lf 9298086841542593069086) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254295) (lf 1157540563022135318) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205973) (lf 8560027918612425900046) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 122606218076303) (lf 7895981161854204739600) (lf 1126035162343063656) (lf 122606218076303)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 111062620192801) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663513274) (lf 9076536757075279380502) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 483373) (lf 9371864807339775852568) (lf 483373) (lf 483373)) (node (lf 7047094345) (lf 9371900854828492554298) (lf 7047094345) (lf 7047094345)) (node (lf 2105567) (lf 141304023105618) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 7305712378589747757082) (lf 3457297) (lf 3457297)))) (node (node (node (lf 25839664226315) (lf 3457357) (lf 909824992404193318) (lf 25839664226315)) (node (lf 16443220149) (lf 9298140883638609985564) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 1107962482066202636) (lf 16174948557) (lf 16174948557)) (node (lf 17114734767) (lf 9076680866765797359628) (lf 17114734767) (lf 17114734767))) (node (node (lf 14564139161) (lf 3506557) (lf 9002902928456405270596) (lf 14564139161)) (node (lf 105015911276699) (lf 9372026940224896368670) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116164807) (lf 891801247240732698) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923153974) (lf 8560090969007209201678) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 29140078370853) (lf 7600977371862391160848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 7896161322331974303790) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 141300801765444) (lf 8389369941) (lf 8389369941)) (node (lf 1720445434923302974) (lf 1125997773444235286) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 12684992653) (lf 8043492070646436053020) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 9150548940839411433544) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908965) (lf 5682236762817187397644) (lf 1908965) (lf 1908965)) (node (lf 3440925) (lf 9002902905366661087258) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1368207) (lf 3162411) (lf 909818395200110628) (lf 1368207)) (node (lf 7583703081) (lf 7895990175650529263644) (lf 7583703081) (lf 7583703081)) (node (lf 13758980237) (lf 9298122900026426048596) (lf 13758980237) (lf 13758980237)) (node (lf 1908841) (lf 9002686724887965515788) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3318163) (lf 1044946175365283878) (lf 5435957263)) (node (lf 135802102669479) (lf 8043591150937750011934) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1157533965415399438) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 1126034056657403916) (lf 16175145137) (lf 16175145137))) (node (node (lf 102265185861787) (lf 5829873768000938803216) (lf 1098989373041311814) (lf 102265185861787)) (node (lf 12685107381) (lf 8043681228427855724584) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 141300801503268) (lf 8120901657) (lf 8120901657)) (node (lf 9372058511608756486326) (lf 1107996568537972750) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503532199) (lf 6862900447727854010392) (lf 15503532199) (lf 15503532199)) (node (lf 125358017413317) (lf 7896044233139708969014) (lf 125358017413317) (lf 125358017413317)) (node (lf 6376054863) (lf 1044943976006484038) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 9076743922658138800150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989886728962052) (lf 3424565) (lf 7748515306650433257508) (lf 1188989886728962052)) (node (lf 168229171789875) (lf 8043618171436002656284) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448519) (lf 141302814277665) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803273) (lf 909817294077853708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14228553880) (lf 3441009) (lf 7748515314347014651954) (lf 14228553880)) (node (lf 3825655861) (lf 9371783745845017919518) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 747686058896179222) (lf 14295916741) (lf 14295916741)) (node (lf 68727329169461) (lf 7305604285601620901902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 137453047988306) (lf 17044242358287)) (node (lf 8523341879) (lf 9371909852132142661672) (lf 8523341879) (lf 8523341879)) (node (lf 1558297154291458074) (lf 111061815533606) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 9445854497302812229816) (lf 7748326147769501958166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104984289445) (lf 7896026202248525037592) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 9298122883533751631926) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 141303620386932) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 9076536759274302636058) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 8560235096289913225252) (lf 81000834017446539126980612)) (node (lf 11363716799950966136868) (lf 7896134290838605381660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 1157533965281181708) (lf 7583965263) (lf 7583965263)) (node (lf 16980418733) (lf 7305712370893166362636) (lf 16980418733) (lf 16980418733))) (node (node (lf 14429659287) (lf 3408249) (lf 8560235103986494619698) (lf 14429659287)) (node (lf 12416524441) (lf 8855392005370522796062) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 1157560354231730198) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513108) (lf 7231871352502177021966) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140627843104910) (lf 7896026197850478526480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 7822239238048180518958) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 945853789087875122) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 385035) (lf 9372026936926361485336) (lf 385035) (lf 385035)) (node (lf 119310502125765) (lf 9371927876426256826426) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 1157560359734657128) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 9076599809669085937690) (lf 3293463) (lf 3293463)))) (node (node (node (lf 43433863553039) (lf 3539279) (lf 9076599816266155704358) (lf 43433863553039)) (node (lf 31339772796967) (lf 9372080982320913285148) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 141304022532108) (lf 16174948497) (lf 16174948497)) (node (lf 15503843503) (lf 8560181039900245147660) (lf 15503843503) (lf 15503843503))) (node (node (lf 32437673631771) (lf 3408255) (lf 1044946177378549828) (lf 32437673631771)) (node (lf 855787295844221082) (lf 7822203205952626606120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571270) (lf 111061010227226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775538359) (lf 7305793436785970806798) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1315079681447600132) (lf 9371900831738748370960) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1515681) (lf 9150548926545760272430) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1157552660737228868) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889919) (lf 9002893895968383074326) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11142112670088899641358) (lf 9371657643955939688476) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14631403723) (lf 9298239987019668127816) (lf 14631403723) (lf 14631403723)) (node (lf 2007269) (lf 7231763265011608305676) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1044946174559977498) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1630375) (lf 3309867) (lf 9076545771971115532324) (lf 1630375)) (node (lf 11879702673) (lf 8043591149838238384156) (lf 11879702673) (lf 11879702673)) (node (lf 13758931085) (lf 9372062998708729348180) (lf 13758931085) (lf 13758931085)) (node (lf 66527500509225) (lf 6567734521552385032204) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3473761) (lf 8560235097389424853030) (lf 82209907429036952849072140)) (node (lf 135802505322675) (lf 7822239229252087496734) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327672045651) (lf 141300801323022) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 6567716508253387145230) (lf 16443662515) (lf 16443662515))) (node (node (lf 119859250970779) (lf 7379400270195359711248) (lf 9002956972751445442630) (lf 119859250970779)) (node (lf 12685058221) (lf 9371846801737359360040) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 66528440295481) (lf 9076743918260092289038) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26940786663461) (lf 7895918115857467949080) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 7822320307239519846454) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 1107994370789785670) (lf 6375989279) (lf 6375989279)) (node (lf 3285391) (lf 1126027460258627606) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812062219) (lf 3522871) (lf 1126007669988556836) (lf 1812062219)) (node (lf 133603213615283) (lf 9371783744745506291740) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 1157503178955145228) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579048063176) (lf 9076536751577721241612) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 30238650343447) (lf 3539313) (lf 1126007670928080946) (lf 30238650343447)) (node (lf 3825639449) (lf 8043681222930297585694) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 882787994900373526) (lf 14832804037) (lf 14832804037)) (node (lf 1675407238955171892) (lf 9002704740385986658318) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52231030431771) (lf 7379454313390888255504) (lf 1108019662308687988) (lf 52231030431771)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 1044926383820439590) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140443) (lf 6125057705276382412822) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1044931881915957412) (lf 7600959361861928157208) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 9372026953419035902006) (lf 57729796874311) (lf 57729796874311)) (node (lf 761937) (lf 16778870945) (lf 761937) (lf 761937)) (node (lf 3244301) (lf 7305658335394219212826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552868493) (lf 3162439) (lf 9003056033251550101540) (lf 112711552868493)) (node (lf 12685058227) (lf 8043735265026314502172) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 945844441829752844) (lf 7583965257) (lf 7583965257)) (node (lf 138554573095084) (lf 9002812825677532119052) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 118209782210711) (lf 3539321) (lf 9076843017243103920178) (lf 118209782210711)) (node (lf 4094124083) (lf 8855401012569777553438) (lf 4094124083) (lf 4094124083)) (node (lf 103367511432038939215052822) (lf 747682209196195866) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298262528114529304756) (lf 8560036925811680657422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 1056825) (lf 8043618181331607306286) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029609626) (lf 1157560356110778418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711438235534327868) (lf 9002758787979561713686) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 3020201997) (lf 6346391615862070296604) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 7896134315027861192776) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 141304023285864) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 7748515301152875118618) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9961593105863934074890) (lf 3277139) (lf 7748515307749944885286) (lf 9961593105863934074890)) (node (lf 34638307680279) (lf 7379454321087469649950) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823237144659) (lf 738668406630522894) (lf 185823237144659) (lf 185823237144659)) (node (lf 131956832059566) (lf 945866981818122252) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 32437673615371) (lf 3539327) (lf 8560235113882099269700) (lf 32437673615371)) (node (lf 1126003273486450842) (lf 6863008542915004121128) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076798002144061472918) (lf 1044923634571608090) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775440087) (lf 9002893891570336563214) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1026919682631073957) (lf 9372062961325334003728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9372026949020989390894) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 1107993268392067105) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 7748524306153106620438) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745419407) (lf 7822176177757792567324) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 9372081006510169096264) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443547813) (lf 8559928838321111941132) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 8560235090792355086362) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 106501) (lf 3326245) (lf 1126027460527063066) (lf 106501)) (node (lf 3288719401) (lf 6862963500321660567580) (lf 3288719401) (lf 3288719401)) (node (lf 14027432139) (lf 9372081008709192351820) (lf 14027432139) (lf 14027432139)) (node (lf 15638257831) (lf 6124994649384040972300) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 3424597) (lf 909835987520634918) (lf 113811198713999)) (node (lf 65425170161703) (lf 6862963501421172195358) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605361361107) (lf 1157516373229092878) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161131920359472) (lf 8560235083095773691916) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404368998033204142090) (lf 6715299469142098378768) (lf 9076843027138708570180) (lf 10404368998033204142090)) (node (lf 8389107771) (lf 9150404808059149271080) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 1157560354500165658) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 8560181040999756775438) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 6715317487938654404632) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459208065542299652) (lf 9371846808334429126708) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832738461) (lf 137452108128324) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 945866982489210902) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2751668241) (lf 3162419) (lf 7748434241857140441124) (lf 2751668241)) (node (lf 11879653521) (lf 9297978754052024352796) (lf 11879653521) (lf 11879653521)) (node (lf 52232104501263) (lf 9372081014206750490710) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835915977) (lf 9002704739286475030540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 936845490254913676) (lf 3211625) (lf 9076843010646034153510) (lf 936845490254913676)) (node (lf 135802505322647) (lf 7600896314765679738910) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230532) (lf 1157559254183215118) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315699) (lf 9002686725987477143566) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020239958028) (lf 6346391609265000529936) (lf 1126027463479853126) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 9371873823335123632168) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 141304022728740) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 9076897040647423164430) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7046766629) (lf 6420223625954293252120) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 9371846809433940754486) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 141304023007302) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 6567779565245240213530) (lf 3416479) (lf 3416479)))) (node (node (node (lf 15944059559941) (lf 3440961) (lf 9076689887159191650340) (lf 15944059559941)) (node (lf 133053390700723) (lf 8043681221830785957916) (lf 133053390700723) (lf 133053390700723)) (node (lf 122609439662223) (lf 1157515273583230988) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150666052578913616040) (lf 909818393589497868) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1252047977422454807) (lf 3342709) (lf 9076689894855773044786) (lf 1252047977422454807)) (node (lf 12416639157) (lf 7896125284738862252062) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 111061480161302) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 7305649321597894688782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572614550765582) (lf 6715389541134645952528) (lf 1126034061355024466) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 137450094862374) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 7748371183765775745046) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3154485259) (lf 9298059816646293913624) (lf 3154485259) (lf 3154485259)) (node (lf 57729796874309) (lf 8043699252721969889338) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827037) (lf 1108000967859552338) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 9076545766473557393434) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112161730035853) (lf 3342663) (lf 1126035157779660836) (lf 112161730035853)) (node (lf 12416622757) (lf 9371909845535072895004) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 1098955282677243916) (lf 16174948559) (lf 16174948559)) (node (lf 16175128783) (lf 7748515293456293724172) (lf 16175128783) (lf 16175128783))) (node (node (lf 10330573028833030774806) (lf 3416479) (lf 909835989533900868) (lf 10330573028833030774806)) (node (lf 103916399648923) (lf 9298140884738121613342) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631495) (lf 1157522971104264218) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 7305712371992677990414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319065) (lf 8043681215233716191248) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 9371846805035894243374) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 111063828299809) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 909824991330451478) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103915460010125) (lf 7600770212876601507868) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258756) (lf 9298113886230101524552) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990885) (lf 137455463571574) (lf 1990885) (lf 1990885)) (node (lf 3277083) (lf 909835986715328538) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 4630618117) (lf 3260711) (lf 6567788577942053109796) (lf 4630618117)) (node (lf 3288702993) (lf 9297933718055750565916) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 9372062995410194464846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 909809597496344588) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 3359067) (lf 9076689888258703278118) (lf 1140973581)) (node (lf 101717107957927) (lf 7379481342685233922078) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055269994707) (lf 882794047180668942) (lf 133055269994707) (lf 133055269994707)) (node (lf 1974449) (lf 9076842996352382992396) (lf 1974449) (lf 1974449))) (node (node (lf 120407194837147) (lf 7895891089861657165840) (lf 1126035159927144516) (lf 120407194837147)) (node (lf 4094009373) (lf 7600959370658021179432) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 882795697723179044) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957968232630) (lf 945866981952339982) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 161631833538599) (lf 8043483061248158040088) (lf 161631833538599) (lf 161631833538599)) (node (lf 125908377247941) (lf 9372026952319524274228) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087631) (lf 141300801781830) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 137452510691350) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188972293469110276) (lf 3326259) (lf 1125997774383759396) (lf 1188972293469110276)) (node (lf 32439284441139) (lf 7600896313666168111132) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 9372081028500401651824) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 6567779557548658819084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295670941) (lf 3285391) (lf 1126035157913878566) (lf 14295670941)) (node (lf 9076626847213796245654) (lf 8855274911780210950174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330785989) (lf 141304022548494) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 6125012664882062114830) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832345229) (lf 7526983229984559317008) (lf 1044950575827714130) (lf 14832345229)) (node (lf 4228341791) (lf 8855401018067335692328) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 1157533967026012198) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 7231817313704694988822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101716168335525) (lf 7895981166252251250712) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430101703) (lf 7896161326730020814902) (lf 14430101703) (lf 14430101703)) (node (lf 17114587343) (lf 141302815080552) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 7748371185964799000602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 1098989370759610404) (lf 42334217805837)) (node (lf 11363464596172608782372) (lf 7600977378459460927516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1712209) (lf 891789696731193356) (lf 1712209) (lf 1712209)) (node (lf 16980517037) (lf 9076545758776975998988) (lf 16980517037) (lf 16980517037))) (node (node (lf 100615985504407) (lf 3277175) (lf 1098989371699134514) (lf 100615985504407)) (node (lf 12416622761) (lf 9371873817837565493278) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 1157552657650221078) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641205941) (lf 9002749776382260445198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7010483411371519295630) (lf 7379481334988652527632) (lf 1126035163148370036) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 111062621102130) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663316666) (lf 1125990076862726166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 368651) (lf 7896134288639582126104) (lf 368651) (lf 368651)) (node (lf 7047159881) (lf 8855419042361449857082) (lf 7047159881) (lf 7047159881)) (node (lf 1826977) (lf 1157559260223012968) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 909824991598886938) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43431850270731) (lf 3539277) (lf 7748434242956652068902) (lf 43431850270731)) (node (lf 16443154597) (lf 9371927859933582409756) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 1107974028415385612) (lf 14027432081) (lf 14027432081)) (node (lf 16174932143) (lf 1126007668377944076) (lf 16174932143) (lf 16174932143))) (node (node (lf 972878685320454294) (lf 3539325) (lf 9076689904751377694788) (lf 972878685320454294)) (node (lf 138001528610995) (lf 9372062969021915398174) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 1157533966220705818) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684412239320891446) (lf 9002812826777043746830) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1315079681447624741) (lf 7896125277042280857616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 9298113871936450363438) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 945863684692525124) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893308837950) (lf 7305793441184017317910) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 846773498580074636) (lf 8855148809891132719132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 9298122893429356281928) (lf 119860593524939) (lf 119860593524939)) (node (lf 16443580645) (lf 6051171644292049518604) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 9076689881661633511450) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1630351) (lf 3195179) (lf 7748380198661611896868) (lf 1630351)) (node (lf 7583703057) (lf 8043564128240474112028) (lf 7583703057) (lf 7583703057)) (node (lf 14027432133) (lf 9371909876321398472788) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642313) (lf 9076473701182937939980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 3375457) (lf 1098989370893828134) (lf 3288473613)) (node (lf 135802102669463) (lf 6863008537417445982238) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369477) (lf 111060204134414) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1126035156169048076) (lf 16577896691) (lf 16577896691))) (node (node (lf 119857371906203) (lf 6198808649475800924176) (lf 1107996572296069190) (lf 119857371906203)) (node (lf 12685107373) (lf 8855337967672552390696) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 945846092506480676) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 137452510625806) (lf 2039929) (lf 2039929))) (node (node (lf 12282355879) (lf 7379409281792660979736) (lf 12282355879) (lf 12282355879)) (node (lf 125358554284229) (lf 8043618185729653817398) (lf 125358554284229) (lf 125358554284229)) (node (lf 8523604055) (lf 1157552660871446598) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1126015365630541846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 3506485) (lf 8560172045895129923620) (lf 1006739467)) (node (lf 168229171806259) (lf 8855274910680699322396) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 141303619682337) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905372803241) (lf 7748371178268217606156) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14228553884) (lf 3457393) (lf 8560172053591711318066) (lf 14228553884)) (node (lf 3825655849) (lf 7600959365160463040542) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 1157516373765963798) (lf 16443416787) (lf 16443416787)) (node (lf 1675407239156768852) (lf 909811796653850638) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 34636696870935) (lf 9297870661063897497616) (lf 1099005865984163944) (lf 34636696870935)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439179) (lf 141300801519654) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302006923448) (lf 8559982887014198624278) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128105521160357) (lf 9297978751853001097240) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 9371909859828724056118) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 135253487526006) (lf 778329) (lf 778329)) (node (lf 3293449) (lf 1125990077131161626) (lf 3293449) (lf 3293449)))) (node (node (node (lf 81000834017453136196747268) (lf 3260741) (lf 9002956954059747770404) (lf 81000834017453136196747268)) (node (lf 101716973740197) (lf 8043708243428550230044) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 111061480079372) (lf 5436465169) (lf 5436465169)) (node (lf 15369609389) (lf 909824990659362828) (lf 15369609389) (lf 15369609389))) (node (node (lf 118209782161559) (lf 3424633) (lf 9076743938051301589042) (lf 118209782161559)) (node (lf 16711622825) (lf 9298113863140357341214) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 137449759227926) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618513076) (lf 7305658328797149446158) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843072142) (lf 9297978747454954586128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499769) (lf 7896026214343152943150) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 1157540564901183538) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711438235534524508) (lf 909818394260586518) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 483339) (lf 9372062965723380514840) (lf 483339) (lf 483339)) (node (lf 128106595147973) (lf 9372026955618059157562) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 137454523580449) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 1125997773712670746) (lf 3326231) (lf 3326231)))) (node (node (node (lf 43433863667727) (lf 3162451) (lf 1125997774517977126) (lf 43433863667727)) (node (lf 31339772796951) (lf 6346436652957855711262) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 725162012908371982) (lf 1728595) (lf 1728595)) (node (lf 17114456239) (lf 9002902897670079692812) (lf 17114456239) (lf 17114456239))) (node (node (lf 50029859676187) (lf 3441023) (lf 1098989372907094084) (lf 50029859676187)) (node (lf 1126004373065261234) (lf 8855220874082240544808) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191327264458147414166) (lf 141300801421338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672231) (lf 909834886398377998) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413531813) (lf 8043744265628499492880) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 9298122879135705120814) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1098986069003108385) (lf 14832853205) (lf 14832853205)) (node (lf 17114816735) (lf 9076680872263355498518) (lf 17114816735) (lf 17114816735))) (node (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 14631420107) (lf 9372026963314640552008) (lf 14631420107) (lf 14631420107)) (node (lf 1876165) (lf 7305550241306580729868) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 1098989370088521754) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 108862792450190) (lf 3326251) (lf 1125991177313894436) (lf 108862792450190)) (node (lf 16174686383) (lf 6863008536317934354460) (lf 16174686383) (lf 16174686383)) (node (lf 14832738445) (lf 9372081013107238862932) (lf 14832738445) (lf 14832738445)) (node (lf 1621361844068098120) (lf 7231817308207136849932) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 792721505079378060) (lf 3490145) (lf 9002956955159259398182) (lf 792721505079378060)) (node (lf 100617327796375) (lf 8043600158137004769310) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 945844441963970574) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 7231799294908138962958) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 7600761199080276983824) (lf 9076743949046417866822) (lf 1286173)) (node (lf 12685058205) (lf 9371864816135868874792) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 1098968479837356068) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 1126015365093670926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2751782949) (lf 8043492068447412797464) (lf 2751782949) (lf 2751782949)) (node (lf 1468220762757857351) (lf 7896107283534492270646) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1107994368642302022) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 9076897045045469675542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122891) (lf 3391803) (lf 909835987386417188) (lf 122891)) (node (lf 102266796671155) (lf 7527172387765978988572) (lf 102266796671155) (lf 102266796671155)) (node (lf 14966972619) (lf 725162012774154252) (lf 14966972619) (lf 14966972619)) (node (lf 9150666052579048063144) (lf 1125990076191637516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 47830836387863) (lf 3178869) (lf 909835988325941298) (lf 47830836387863)) (node (lf 8120639541) (lf 8855337962174994251806) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 882794047717539862) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028083) (lf 1125984578767634446) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 34636696838159) (lf 7600815242275805528080) (lf 137455329689716) (lf 34636696838159)) (node (lf 12819325103) (lf 7895990184446622285868) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 1157552658723962918) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067229403) (lf 6567779563046216957974) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1044936279962468516) (lf 7822320290746845429784) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416071) (lf 9372062982216054931510) (lf 5436416071) (lf 5436416071)) (node (lf 729169) (lf 16778870913) (lf 729169) (lf 729169)) (node (lf 3293453) (lf 909818394529021978) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112711552966797) (lf 3211591) (lf 9076843009546522525732) (lf 112711552966797)) (node (lf 134702859460787) (lf 9371900838335818137628) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 945832896219463692) (lf 5436416017) (lf 5436416017)) (node (lf 131956697825452) (lf 9076599801972504543244) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14429905047) (lf 3187075) (lf 1126027462137675826) (lf 14429905047)) (node (lf 4094124059) (lf 9298122870339612098590) (lf 4094124059) (lf 4094124059)) (node (lf 119311441748167) (lf 1157516374034399258) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040562678857908) (lf 9002758783581515202574) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 7600959373956556062766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224362949183415074970) (lf 137450900168754) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025498824769596) (lf 9076545764274534137878) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 4094009357) (lf 6715326497336932417564) (lf 4094009357) (lf 4094009357)) (node (lf 128107668906181) (lf 8855365006862502707272) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 1157560360539963508) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 8560172040397571784730) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9961593105864873598986) (lf 3293523) (lf 8560172046994641551398) (lf 9961593105864873598986)) (node (lf 65425170161715) (lf 7822176178857304195102) (lf 65425170161715) (lf 65425170161715)) (node (lf 185823505580115) (lf 738678859104550926) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654084542638) (lf 1044946173620453388) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50029859659787) (lf 5756068777307456864272) (lf 9002956971651933814852) (lf 50029859659787)) (node (lf 1126004372998078618) (lf 7379517376979811090472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798001593970114710) (lf 1157552657918656538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 9076680867865308987406) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125355869667493) (lf 9372080975723843518480) (lf 125355869667493) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 9372062977818008420398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1107993271278157892) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 8560181045397803286550) (lf 2105473) (lf 2105473))) (node (node (lf 12819226767) (lf 7895963154052764991516) (lf 12819226767) (lf 12819226767)) (node (lf 12249052440094493409292) (lf 9371873843126332932172) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15369543845) (lf 9002650696090946486284) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 9002956948562189631514) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 303109) (lf 3162407) (lf 9076897047244492931098) (lf 303109)) (node (lf 3288719377) (lf 7379472334386467536924) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 9298122896727891165262) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023655) (lf 6567716507153875517452) (lf 2023655) (lf 2023655))) (node (node (lf 13892837519) (lf 3490133) (lf 7748524314949199642662) (lf 13892837519)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 801729253887852558) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161131920359472) (lf 9002956940865608237068) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404369013426366930954) (lf 7379382255796850196496) (lf 1126027463345635396) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 9297978760649094119464) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 137449759260698) (lf 5973401625) (lf 5973401625)) (node (lf 135805189939383) (lf 9002902898769591320590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1324087980348211239) (lf 6862891440528599253016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1459212463588810756) (lf 9371864822732938641460) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353181) (lf 137452107866180) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 1044946174291542038) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4899151889) (lf 3195187) (lf 8560090981101837107236) (lf 4899151889)) (node (lf 16174686377) (lf 9371765730346996776988) (lf 16174686377) (lf 16174686377)) (node (lf 12322848423588720590862) (lf 9372026973210245202010) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136904835915945) (lf 9076491715581447454732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12147990681) (lf 3260777) (lf 1126027461332369446) (lf 12147990681)) (node (lf 7010591510958326464662) (lf 7822257243650597011486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 1107974028549603342) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 9076473702282449567758) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361549) (lf 6420178585559972954128) (lf 9076897071433748742214) (lf 10537361549)) (node (lf 1564735) (lf 7896161319033439420456) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1157522971909570598) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 1126034056791621646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7046832169) (lf 6715371531134182948888) (lf 7046832169) (lf 7046832169)) (node (lf 13893181639) (lf 7822347328837284118582) (lf 13893181639) (lf 13893181639)) (node (lf 14967038159) (lf 115462278226002) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 7231862351899992031258) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 3473729) (lf 1126008769500200996) (lf 24740957921293)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 747686058225090572) (lf 13893165199) (lf 13893165199)) (node (lf 16980517093) (lf 7748380185467472363532) (lf 16980517093) (lf 16980517093))) (node (node (lf 1252047979033067543) (lf 3162487) (lf 1126008770439725106) (lf 1252047979033067543)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587159) (lf 141300801388566) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028053) (lf 909817294212071438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421577519247) (lf 7379472327789397770256) (lf 1126035160866668626) (lf 87421577519247)) (node (lf 17114325175) (lf 9150485875051465343020) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 141304022745126) (lf 138003676356811) (lf 138003676356811)) (node (lf 138005018534075) (lf 8560027923010472411158) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 385069) (lf 9371846792941266337816) (lf 385069) (lf 385069)) (node (lf 5436416069) (lf 8043708259921224646714) (lf 5436416069) (lf 5436416069)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 1125991176642805786) (lf 3408145) (lf 3408145)))) (node (node (node (lf 918828892453732493) (lf 3408201) (lf 7231925408891845099558) (lf 918828892453732493)) (node (lf 134702591025317) (lf 8855419025868775440412) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448465) (lf 1098966829160628236) (lf 14027448465) (lf 14027448465)) (node (lf 16175128751) (lf 8560172032700990390284) (lf 16175128751) (lf 16175128751))) (node (node (lf 12416393367) (lf 3441021) (lf 7748524331441874059332) (lf 12416393367)) (node (lf 138001394393267) (lf 9371927861033094037534) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068499) (lf 882794047985975322) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 909824990793580558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319057) (lf 8855337954478412857360) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 9298086850338686091310) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 111063829061700) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 7748434234160559046678) (lf 2089087) (lf 2089087))) (node (node (lf 12684992677) (lf 7822131141761518780444) (lf 12684992677) (lf 12684992677)) (node (lf 1044953874766045382) (lf 9371900862525073948744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990887) (lf 141304023400566) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 7748524308352129875994) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 4630814725) (lf 3309863) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 7583703085) (lf 6862972507520915324956) (lf 7583703085) (lf 7583703085)) (node (lf 14832738507) (lf 9372081009808703979598) (lf 14832738507) (lf 14832738507)) (node (lf 16577781927) (lf 7748308127873434304524) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 3391835) (lf 1126008769634418726) (lf 26939175854093)) (node (lf 101717107957911) (lf 7895990176750040891422) (lf 101717107957911) (lf 101717107957911)) (node (lf 133055538430163) (lf 882783600947789838) (lf 133055538430163) (lf 133055538430163)) (node (lf 16175145137) (lf 1126027459587538956) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073885339) (lf 8043465042451602014224) (lf 945866985710436422) (lf 120409073885339)) (node (lf 8389107757) (lf 7822320299542938452008) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 891802896977936420) (lf 8120901705) (lf 8120901705)) (node (lf 9150697582724241866934) (lf 1044946173754671118) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059377319) (lf 6198817661073102192664) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 9372062981116543303732) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604059) (lf 945864784204152902) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 8560235088593331830806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989885655154692) (lf 3375413) (lf 7305793448880598712356) (lf 1188989885655154692)) (node (lf 1378133375436881971) (lf 7822257242551085383708) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448523) (lf 9372081032898448162936) (lf 14027448523) (lf 14027448523)) (node (lf 136904835899561) (lf 7231862344203410636812) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12080873624) (lf 3375473) (lf 7305793456577180106802) (lf 12080873624)) (node (lf 9076653869361651826838) (lf 9150422816960100646942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804051) (lf 725164212468531222) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 6567734522651896659982) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615939724) (lf 7822131135164449013776) (lf 1098993771356258386) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 9150548923247225389096) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 111061814788129) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641238745) (lf 7305604289999667413014) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128104447402149) (lf 7379517368183718068248) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865450695) (lf 9298113876334496874550) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14966972575) (lf 134153975529505) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 8560027925209495666714) (lf 3383707) (lf 3383707)))) (node (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 1107996570014367780) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337380) (lf 8043699236229295472668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 891801246301208588) (lf 5436465229) (lf 5436465229)) (node (lf 16174915757) (lf 1125991175703281676) (lf 16174915757) (lf 16174915757))) (node (node (lf 118208171548823) (lf 3309943) (lf 1107996570953891890) (lf 118208171548823)) (node (lf 12416622745) (lf 7896161313535881281566) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 1157559254720086038) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641074869) (lf 9076536752677232869390) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191075032088930599054) (lf 7895990169053459496976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516157) (lf 9372062976718496792620) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 111062620839986) (lf 120410684874907) (lf 120410684874907)) (node (lf 1135045111048782010) (lf 6567788570245471715350) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 3959808011) (lf 7896161310237346398232) (lf 3959808011) (lf 3959808011)) (node (lf 99135754527527676485877828) (lf 9150566947541339553850) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810649) (lf 1108013059601661985) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 7748434236359582302234) (lf 3211543) (lf 3211543)))) (node (node (node (lf 25840603766799) (lf 3359055) (lf 8560090982201348735014) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 9372026939125384740892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1107962482805096460) (lf 16174948553) (lf 16174948553)) (node (lf 17114652879) (lf 909835985775804428) (lf 17114652879) (lf 17114652879))) (node (node (lf 1269787) (lf 3359103) (lf 1126008771647684676) (lf 1269787)) (node (lf 138001528610971) (lf 9372080983420424912926) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164759) (lf 111061009440794) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537855774774) (lf 9076599803072016171022) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1315075283132653572) (lf 9371864802941729341456) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105533) (lf 9371900848231422787630) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157540566109143108) (lf 8389369933) (lf 8389369933)) (node (lf 17114816759) (lf 909834886935248918) (lf 17114816759) (lf 17114816759))) (node (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 119860593524939) (lf 9371909869724328706120) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638241477) (lf 6124958620587021942796) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 1126008768829112346) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1368215) (lf 3244331) (lf 8560036937906308562980) (lf 1368215)) (node (lf 11879702701) (lf 9297942725255005323292) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 9371927890719907987540) (lf 14027432077) (lf 14027432077)) (node (lf 66528037642281) (lf 6051225687487578062860) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3408225) (lf 1107996570148585510) (lf 5435957261)) (node (lf 105015642841255) (lf 7379517371482252951582) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327403610195) (lf 111061480095758) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 5682272792713718054926) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 6420169578360718196752) (lf 137452511084614) (lf 981886983952629915)) (node (lf 12685107357) (lf 9150485872852442087464) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1044925284308811812) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393833) (lf 8560235084195285319694) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981531660455) (lf 7600770210677578252312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358554316997) (lf 8855274924974350483510) (lf 125358554316997) (lf 125358554316997)) (node (lf 6376054815) (lf 1157559257941311558) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 9003056025554968707094) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812045835) (lf 3359031) (lf 9002893903664964468772) (lf 1812045835)) (node (lf 102816619602099) (lf 9150422815860589019164) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 134151224172660) (lf 122609439695047) (lf 122609439695047)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 116560313417880) (lf 3482023) (lf 9002893911361545863218) (lf 116560313417880)) (node (lf 3825655833) (lf 7822320294045380313118) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 801729254424723478) (lf 14564368581) (lf 14564368581)) (node (lf 1675407239156768820) (lf 7748326143371455447054) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52228882915351) (lf 6420223621556246741008) (lf 1108013065238921320) (lf 52228882915351)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139091) (lf 945847192018108454) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854496202495295672) (lf 9002704744784033169430) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 828759099802173604) (lf 9371765728147973521432) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259987013) (lf 9150666024534118629430) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 141303754604662) (lf 778321) (lf 778321)) (node (lf 3326217) (lf 6567788572444494970906) (lf 3326217) (lf 3326217)))) (node (node (node (lf 95118293082253) (lf 3293509) (lf 9076743930354720194596) (lf 95118293082253)) (node (lf 12416622771) (lf 9298086840443081441308) (lf 12416622771) (lf 12416622771)) (node (lf 5436448841) (lf 141300801306636) (lf 5436448841) (lf 5436448841)) (node (lf 16980222125) (lf 7748434228663000907788) (lf 16980222125) (lf 16980222125))) (node (node (lf 12282224791) (lf 3449251) (lf 1126015367509590066) (lf 12282224791)) (node (lf 16711622809) (lf 9371900839435329765406) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907479) (lf 747682203089248282) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040563618382004) (lf 909818393723715598) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1056829) (lf 9150404811357684154414) (lf 1056829) (lf 1056829)) (node (lf 8191345281055680184474) (lf 1157552659529269298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711438235534524476) (lf 7748380190965030502422) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 1342104577880981514) (lf 9372080980121890029592) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 128107132035271) (lf 9372062984415078187066) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 137454524047464) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 7305793443383040573466) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9961448981879765196810) (lf 3195219) (lf 7305793449980110340134) (lf 9961448981879765196810)) (node (lf 65424767508519) (lf 6715371534432717832222) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 1157507577135939598) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654084739278) (lf 9076689873965052117004) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 50029725442059) (lf 3473791) (lf 1107996572161851460) (lf 50029725442059)) (node (lf 9224227824150620029082) (lf 9150368779262130241576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 945844442769276954) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672215) (lf 7748515294555805351950) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 9371909838938003128336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 9371909855430677545006) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1098986069875916868) (lf 14832853197) (lf 14832853197)) (node (lf 17114816703) (lf 1126007669049032726) (lf 17114816703) (lf 17114816703))) (node (node (lf 11879702671) (lf 7379454319987958022172) (lf 11879702671) (lf 11879702671)) (node (lf 1679437) (lf 9298276015816687157320) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 909805199449767948) (lf 1876133) (lf 1876133)) (node (lf 3440927) (lf 1107996569343279130) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1677860869) (lf 3391789) (lf 7231925407792333471780) (lf 1677860869)) (node (lf 11879686313) (lf 7822239228152575868956) (lf 11879686313) (lf 11879686313)) (node (lf 8117504253868195217548) (lf 9150666042126304673878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621357445551554600) (lf 7305604284502109274124) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 936836693155233932) (lf 3514795) (lf 9076743931454231822374) (lf 936836693155233932)) (node (lf 135801968418983) (lf 9297978755151535980574) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672429731908) (lf 1157540562485264398) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880275) (lf 7305586271203111387150) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237069837) (lf 7895909104260166680592) (lf 1126015368851767366) (lf 51129237069837)) (node (lf 16980091061) (lf 7822347321140702724136) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 1157559255659610148) (lf 16711885013) (lf 16711885013)) (node (lf 66528305946681) (lf 9003056021156922195982) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 57727112241189) (lf 9297870665461944008728) (lf 57727112241189) (lf 57727112241189)) (node (lf 179225630408775) (lf 8855337975369133785142) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 1157560357452955718) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 1126034057328492566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 3350935) (lf 7748524313849688014884) (lf 221195)) (node (lf 1089973376620331187) (lf 7600959364060951412764) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609439694991) (lf 1157507577001721868) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855486620552901755048) (lf 6567788564747913576460) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447000599) (lf 3195253) (lf 7748524321546269409330) (lf 47832447000599)) (node (lf 3825541145) (lf 9150485867354883948574) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 882787998994300950) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320629) (lf 6125057700878335901710) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86441664234464075638292494) (lf 7895963147455695224848) (lf 137455463907446) (lf 86441664234464075638292494)) (node (lf 12819325087) (lf 7896044227642150830124) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139035) (lf 1157559255793827878) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067229371) (lf 7231862349700968775702) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1044936280432255142) (lf 7896107267041817853976) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57730333745223) (lf 9372080996614564446262) (lf 57730333745223) (lf 57730333745223)) (node (lf 1056857) (lf 17249026250) (lf 1056857) (lf 1056857)) (node (lf 3211535) (lf 7748380193164053757978) (lf 3211535) (lf 3211535)))) (node (node (node (lf 94568470151309) (lf 3227975) (lf 1126027461198151716) (lf 94568470151309)) (node (lf 12148170917) (lf 8043744272225569259548) (lf 12148170917) (lf 12148170917)) (node (lf 7583965201) (lf 1157540562351046668) (lf 7583965201) (lf 7583965201)) (node (lf 138554572898476) (lf 1125997772773146636) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 963870386419859607) (lf 3219847) (lf 9076897060438632464434) (lf 963870386419859607)) (node (lf 4228341787) (lf 9371909846634584522782) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 801725399423000602) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 9076545759876487626766) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 7600959357463881646096) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 7822320302841473335342) (lf 1564861) (lf 1564861)) (node (lf 9224371956382669815962) (lf 141304022843442) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 1125991176374370326) (lf 16980599029) (lf 16980599029))) (node (node (lf 11068316686594672459788) (lf 6862900449926877265948) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262142083443769540) (lf 7896161336625625464904) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 137455328985121) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 9002893898167406329882) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10671497359) (lf 3342675) (lf 9002893904764476096550) (lf 10671497359)) (node (lf 30239992635415) (lf 7895963155152276619294) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505596499) (lf 738668412871671822) (lf 185823505596499) (lf 185823505596499)) (node (lf 139653413453998) (lf 1098989369148997644) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 50031738740763) (lf 6198790635077291409424) (lf 9076743947946906239044) (lf 50031738740763)) (node (lf 4094124085) (lf 7822239234749645635624) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 1098966830100152346) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 1126007668512161806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125356406538405) (lf 5829873772398985314328) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1107993269130674244) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 9002902903167637831702) (lf 1056895) (lf 1056895))) (node (node (lf 855780697969049742) (lf 8043537106642709839900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1495245659191222284) (lf 9371900864724097204300) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1908967) (lf 9076437672385918910476) (lf 1908967) (lf 1908967)) (node (lf 3195173) (lf 9076743924857162055706) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p40175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492e3c38678a4930d9c2e58152a48f17bc1cb521d8b86487425252438686490a922c7870f1a19e2921c219031e07fa920c4bf016548fe2fa8394a47b17f40bf523b8be205fa91cc38b016948de17c92358d4a0902919c38b07c148ae42e83a08e23118c2d0922b0e2217841f592318a3a0e5a917c191036d48b61c5857d083d48ae2ba8577072d48a61f5844a96bb210c1ae471188c61c442f04ab589161234351855a951b2ad4039807115192ad655a806f16b9484e909835ca44f05d40e0471187a6112a386c70d0bce1c42912c6a1048546163d688a08f9f46143e7521f8f4e23525a3c5c30fd2239444b4b458ac2487a263cb45168e1e0c263521f8b16487a126c3290499488e0c881fea443058c2c2805d025d487e28084770b86127c90ec89724372394441489d8f5622742e148ef8b8622543d788ef0ed9486682284d320ad485e2e3844aa42b0e9c00e52139082484647888eea41f0fac2ab520b91be1f3a126c2ff056608b41ae920b049948360df801b07cd482e41888e510854826291873490f3042443c87e391961f8a903c5ef0729481625f826ea4070bb414b92018d4a09128ffc6390e6d31166228c4306f947f610f831b02ea07b28fdc16523b217641be51f9824a094c3f588d7106547de34e85e8904305d418d826e83bf1fbc0ef87ab104147d630285e8a3e717ac2f451f18a3a11a48f7c38b07d147b60b08165131d47ae19d82f2a3d309940d6817ea3cb02bc8f280b4a35311fc8d487cea3cf097c12151e58a4247628f1c25f015d47862fa85e8a3bf10e41fa51dd8d4a17a28edc1650a4a03b28ecc16501d9475e00d903e829b058419f814ca3ab46a440451d380fa4746267885ea39f18242f451c9862247228e6c6070bd1133e46587c0898f133c26385c2a3971dbc30387128edb1dfc3b651c98f0215cc1ae81251086471e47287e8a38b1a141ae88b5116e211a8e0c4b3091d46de34f8490a36b0f541d7518b84be098c71c51818bf617a28b2c6a10bd122264788888a2c71a843874d23915e3416478886e99fb09b40c0481f86ba210c3d2881f03bd333640687d1915a1f42629c69f23011e560c1878d0f0e0de41b387950cee19e404481fe90c746dc1cf47a39126218a3cbc79700051e568c585e30c0e18242ff8c530f2a33f468287890f0e1a943a4878d0f1617742ec85cb06f20dbc67a854d0cb2196c8cd841319f213cc1ef8ce903da13441db916517d61c5c680479f902211fc3d1887e8f2b181c3ca879f1b6d327e8b98806903b45a43f1479f8f2a172c304918b0d4a1e243c387490e96178c2ff8c530ba6155c6d6879f23161a943c487870e92178c2ff8c530f2a174c2e585571b5a18243c685dd06f60dbc6d987170cb2196c40e81e9025e107c12f916e903b060c3c585dd0bb20de41ba836f0372458c0f6841b07be35ac1db8b168f3f060c3c587890bba17641bc837522ca1b4c36a84b10372120411b83df1ad6458c1db8b11162e1b9457e479598a617fc30486070bc6462c3c487870d4a1d2c3a4852b03061e342ec85cb06f20d9c2a684f3103a327c3cf84d1236211fc21088770cfa1e540ff880910ba06340c483a1050e307c654c0111999307e3c6878b183d1e7e2958c9f05b2060c3c6878706f20d9c6e9803f195219f40ff879f07860e84269801119a51e7e42e88630f2a1e7c40a880f03ae06240ec8d2299531e343c491b4993f1e343c381ef0cfa108422091b103e232a240ec7890f0e462c35287490a9a314c2ff85e30e960b643c68dc3007e20740f781f10cfa110464f481d8f1a1e2432c865b2336104c1fb81d91ade317c0eb83b7001a20741c28ced8f462162629c609231633b43c487870d4a1d2c304803f0bc60b643c691c11b1a196432d919b082607646b18c5303ae003440d91c380061e763cf879ca38318243c6878703de07c433e8c93088236328dfc7a3102146f640883a323671e8c43251938f2a21741d1518b8f121e1c1b78367232617948c551a78fc21efe46f87bea3270d9c3c687890f0e0dbc8d391929a4706640cf817d1a4545fe8bf818ca34f0d9c3c4878706de46cc8d351bb8f1a1e2c31d863d076206641cf91b9831246de4318893101d46ce3c68789236646d61f58658a3670d9c3c487870ba6172c1b791b30aad2ede3c6878b0c32186c5db4c1f8c32186c60f51b38d46462a8c9d1930ced46c626891af874646b623f91ab90ba46a646f8876a34f0bcc3a651a58d4a0bca8d1c3892343213c3c8878f8f1e000a8cfc00f02e546763d18804a3371e343c4918ca33310341cb51978c02180c6ee84d11b2d46568b08874a2af000c8ab8172a327179c8c5519189a2462243ec89310f9463e456887aa31b102c32c518b85e61d2a8c4c47f046a461e43e88931055461646f8826a307067c0c551818f161e1c1ba83670e121c2c27782a6a2ff20243ca8827046945f68a88826a2f708c441387951012062a8bcc27f19a545de1408234a2eb20948b9c8dd0ff945c612582328f7323743dc516f896602d28b6c78b0f1212d4369516b915a20a28b4c8cb0f2d459e259839696fb1b9c5be51658f161e2413086d4a2c7344c0cf8daca2c32374427515f85c208d28aec2630da9456e0b891598006455e3fe88dd0f1d455646f885c902f232c40b51538e120a8427a515191be20228a7c60f0e15) (ReplayFast.packedGroup 6 0x17742ec837f07020f7c5fc52b38dde4ac641388c991be2322957c47b230e08c2956d26508f54aae3cc8002a5531e2c3c4826d254f17ec36a529187924a42937c5d90bba0f843c6878b0f1217b4321863b251a179c937520d8f161e2490652a58c362cda951c5fb02fd4a8630b8b1aa53f1e2c3c480a9014e1b5a94ec5dd0bb20fa43c6878b0f0e274c4ea9293138d4a6e3728c20a5331e2c3c48787185e1b9461252978f161e2436a80ad0da54a561bc837506de0d9c00b91faa52718546b9929187723652947c78b0bb217741f0878717f227540158b38a2f31e343c389d3166e00ac5fa4d5b9ab645e46a1528d8f1a1e2c2ee85d906f20dd40db83e10c0a18ea5c0c4bf17014a2e357830b04a21c9c944c83111ca234a943d283070948161ba836f24094a161c4928390ae05c2906c69b22b947e613f824e99fb02b40324c0582b647e2601c5dd0bb20de41ba920c980317ec67e4bff8be21e343c58605035e18f236ec22b06ea0d9c30286011a7e37741548281049d191636e86450bee49a25fec08d00263292322c7890f1a191432f4b8790ae05ba58ec78d0f122ff24b7c7e911ca1f6236ec78b0f0e300c3c48c050f1a30045ff86af170e1b744b7861716392ffe3c4878d0cbe07a43c58787180630041bc837514a2070458e86171b9a2ff62f9865894a31e243c685eb0cb1272e3d488b492df1e243c680410f0e1e2c6018c0518021df42ee837b06f21ab45ff80ad015629444e5815b0ae60c4409287e90f4a22c436e8b1d04260094343896f08a6028c0418bfc8dbb1e1c3c48c050f16300c3568bff06ea1e3432f80ad0bba0dec1bc924f00c2004c051464586f20dbc0f646438c8a178c32146d78dba179436b527d83d2196a936c37906ea06fa5dec78d0f1605dc0ba8644974b1e343c587890bda1b4c2f3863a970317e41cb49578742120e1c383cfa2c2216a127c7870f122efc3c58bbd079e17ac12785f31b9a1ab45d886af170217d42ec80ab136e17dc2ee837906ea49b21e7c24f0f0e1e2c5de878d17761e245df877d0bb2174c32d865909060f3c2dc85bd0a16143c2898bb1174a26dc1c584c10d5602a451383110eba238c3d292771162255c5dac2150d0d0f3e241878d0f12196412787870f162ef45df877d0bb2174c93e86ab0d5a1abc5d88b81098202ac056837f071626dc5138ba50ae60c441e788678f4a238c3ad43cf8f0e1e345dd845b0f162ef4161815d0efa17642e587d910ce234c07283cf0e4a02e426c86df09ee2ed293ec24f0f0e1e2c5de878d17761e245df877d0bba0dec1bc927d144e056c2b9831124f21d741ac88e311d61e943d588b10fde1a1c092845f008202944ab527d8f1a1e2432c865b049e1e1c3c58bbd17761df493e872711aa1e9c459927712ae4a0610a845f0d0d49fe185875ca4fb0b0c15e89b7014e2e0293cc3110ae61c9c3ae8b0991a6201647288e289071e1c3c58bbd100a2c2416084750f1a1e2432c865b049e2efc3be9273176249e424187270d5e2e0493b8957004a02ac4db52778bba0dec1bc927689071df43c48787177e1e2c5de824f08ea201458482c124e62ec43c686590bba1764282850f176a2e94241838b0bd20ea41f052798f0e1e345dd82130f12196432d824f0efa17741bd837911aa1e9c459868708be255c93bc05b014949ce356850b0ad61c9c8b6c4a12436234a68dc859233a05ca402c8050d3245b2676cc9f0315215e40188339126215a402c7870f162ef4419878d03321e2432c83f70cb607641278bbf06ea49cc5c0882102ea1a9c2f492770d5a2ec425992791a3635cc0b6800f100a33b41c452798f121e3432d83750c0a493a93bc5ff1b9949ce3c3878b177a1e343c4824f177e1abc6e692718bfe18ea419c78d0f12196432d87870f162ef45df837524e220cc31485e90d4e1a8c4108b810d5e378a419c7870f1a1e2432d865924e2093c3c58bbd177e37343578833170149c63c587890bba176434c86d30bd20e2c314927707bd20ce3c6878906f20dd4913865a849f1e1c3c68bbb0f162ef430a8ba50c2e2c243098789177e1df41bc837524e208ac93c865b0cb249cc1c58bb10d5a15ac0e0816902ea2e0418582bd049e1d74419927b91ae239a93cc7870f1a2eec3c58bbd0c2a2e9430985dd0bb249e2938c7870f1a2eec3c58bbd0c2a2e9430985dd0bb249c493cc5f507d149c693887870f1a2eec3c58bbd0c2a2e9430b8b090f122efc3be83750cb619644108b810d5e0c2c939837f07162ec4285856b0eba239c3d38885094949c69389272a4ef1e2c3c4837906ea17a436a861124eb05d40dc52738f0e1e2c5de878d177618545d285dd0c2617641f452718f1a1e242f986590cb61e1c5dd878b177a18545d286171612184c1bc83750716489c36e526f84da1b52936c3e903822e940158b08a4b71a8c92d526b8d4a0bc412252698f1a1e2432c526788fe4996001887b115a1e62931c6070ced49863c687890f0e19dc2f3874aa4bf0bc4089525d8062201c3d8c8dd0f61496e3c487870e9215443ca4811902246ce8d983a0a4b30de41b3801b002a07fa92bc27f22fd49561bc8367002e00440ff52538f0e16b42f052518c6a1cda927c21f02ea06da506d24f060a0c04506524f940a0c3c51c524d8f0614142c585c2a43f487c422523388d248ca5a3cb470249)) (q (ReplayFast.packedGroup 6 0xdd42828253182e1554353882117121abc15e872684a71594926419381961e343c587890f0e1df42ee85d90ba6172c1bd8379163a17cc0c984bf0816106c1ca8c1918361b4c05283e70d2a1a5c34c89730c2613cc2aa815f08be08543438c15182e22d42b287a9113649320c9c78b0f0e17742ec83e124de09340c98bf8849b4a4495c4193a4de17642ee83e10be6483458e86ab01961e343c3877d06f20dd41b7836717ea064c0e081bf02d209b49548181170a1a5c93b82bd0616094c17a896910622f0c0af82150f4a0934421824f06ba063c1958b6483271e1c2ec85dd07c22f9c25a926f163a0fdc355877d15da2c6c6ca8d731b860b040048383109e1e4443a847b0a0a134493c8dd314961a5494b41919ab234fc1ba8367199e0a9c8fc40cb81961ab424f878d0bba17641bc837507c20e043e386dd1b9a2bb40df81930322492a36ec78d0f12131e2f9865a870317741bc837b098e028c24f85d907c2032c28586ad0702124c3c3877d06ea1954528929523b2034c068824f05721b740df8a71014e2bb46ca8d7324f20ee45254aed8f1a1e1c576861525492bb63c6878725422fd2538c37506f206fc2ec85dd07c21e2c3c487870dae05fc6e68d791b2e34fc68f819d076e2c6a36ec50b0d5a124c3c6878b0f0e1df41ba8613174a18ec32192730dba465c927928b171529462ec85dd07c21e343c580b314a2190c5de928c94a317642ee83e10f0e4a744419179252625a40128b1a91070de41ba9226898f032c356849f0702124c3c6878b0f0e17742ec837b06f20dd41b7836700d2004400983e123f602c405984c7014a220c92791790c864a4c4b48b1b004a4a72441c5d90bba0f843c687890f0e0de41ba87c70cb606fc2f985f722f234fc68f9293033a2c6a263c37906ce0dbc1ba91fb0bb217741f087870082017402c87c7253a06fc8bc929312d2117c26347c78f1a1e245a244c782be142c356878d0f0e0b0c263809b004e08545fa44c782be15ac3c5877d0bb2172c3e387c90f961e943d387a91106238c3ed889b09421d740728475061e009c27a84c68197127c1c0856b09261e343c587871856294406589d50a1a02c40598a71176a0104209805d00b2049c5a7897b041e2e3c3c587870efa17742e5837b2492112c5768c0d0b3601c42e1809b08b6226a5daca710f161e1c3be85dd0ba60dec1bc836f083e04bc0778b8f176a02841fa8c0d12f604340878aed17ae166c038832d0b86050c611c86711292ed63c3878b0f1a30ac3be85cb06f60d9c1f58c29112225ec10a8683116a1ea444d85c30b1616446118aed01b205525c7c78d0f120dd4009928f24da493c5a2c5eb0cb522462ee837b06f22242538c7870f161e3461585dd06f60de4229845f24d230344bd84131123020c05045318fb6235c44c40cb94a21e2c3c3849f070215ac5c78a710622032c5a2445b8f521f2a065c78b0f0e29c43c68c2b0efa17742ec837906ea0dbc1b387f115da0f848fd8bf901a6142422d8c230b2e2d1c020853101951fc62ec837524f514c62ee85d3083e1e2c3c38131176a04541f58c0c819717742e9841f0f161e1c0658aed176a30341f58c2901ea16446748123093a1fc429887ad11212ed63c587870bba17641bd837906ea0dbc1b383e1014a47ec5fc897b01a600440388c230736324a065c5cb06f60d9c0658150968b1e2c3c3849f171e29c41888a510ad6124c3c4877d0ba6172c1b783670eba23ac3d587ef024603bc5a285f3241a1b4c34b869905ee15645eb80f918512e3e3c58787253e029c5c786b3168b365c6bc85dd0bb20f843c5878707722fe2528c78b0f0e056c0ae8a7113aa4a7c0538c350d662e3a24fc3810f161e1c2ee837b06f2106c528849f02be02944bd449f8f161e1c52884930bea0e541c0841b0bb20dd424f85b50b7a14042868c2313aa2ed407791d90f0e1e2c3c68c2b0efa17742ec837b06f202e406a80cf014a0f9c1278aed12f6184c1988b44976b1e1c528878b093e16f43c68c2b092617d41ca8381083615ac3be85dd0bb2174c1bd837906de04bc53883110eb6238c3d288b1014a0f9c4bd861317692d1610a8687028222bc433c8f10fe5127e528838108160dfc2b5877d256a219c24f92690b85127e1c0837f0816294495a84930bea0e5420d85d306f60dbc2db8b45025e127a5a2c78b0f0e1e342ee85d90b962d1461492bb15da166c606844b011219e42ff83e6a57717641ba810d016249ee06591d8968b1e2c3c385dd0b9616342c88c0d15da021c225449f8ad61e2c3c3877d0ba6172c5a28c290aae11d424f875b24f622125a2c4930f161e1c3be85cb06f60d9c5a2859118462bb40a880cf0161219e2b5877d10ce225a95ac78b0f0e15ac3be85d90b960dbc1a78311060a0c3c5388bd7169e4884077810f021630a4576859124d2170c5a28895112e308c3d787a50fe6220c0a0849f017211d427a52698f0e1e2c3c68c2b0bba172c229845f181a25ec041844a94a30dfc2b5877d0d5a142c25288850f4e239c3aa438189264adc5288b1d0c8a1e1c2ee85d906f20dd493485f70bd60f7c95a86ad1af237341c0861703822c6a95ac5dd0bb20f7c3c58787256a2fe495ccd63078635ca528cb1d0c8a124c3c6878b0f0e17742ec8c2b0d5a4adc6bc838117ea29441ef52b78bea0e5a95ac78b0f0e) (q (ReplayFast.packedGroup 6 0x334c27b929a916b1e2c3c484b10d321b4a3edc8d70fb52116422835c906317bc31d47c9a43e0d723c8c78d0f161e1c1bc83750bfe18ec2f8922f0cf1064e1bc8367244504f63c687870f16172c1bd837906ea0d9c00c8015003605540df81b715d6180c2f888310c7630841d380bd181601c463b40578f0e1e343c889d30f1230b41ba836f027a0c44185830f14de2e345a68127015a488402b8979004e00945fa8b371806493c0ba92470c62006c946413d8f0e1e2c3c68c2b0f22274c161851300821e24616877d06f6064c2dd85730ad615bc5378c190c8a049c056805d00b22e345a689790d5e0834339924915d604f43938613004e00945fa8c03166d04f60ae88d511b21e9c3d587c9108a1f7c04d835d027a0392339c7870f1a274c2ec801524660ff60138bf483271e1c3c5878d18561e444e982c30a261df41fe8193002a004c4438613116a1c9439386df0d56213c33948b58f0e1e2c3c68c2b0f22274c161851302ba01043c48c2d0efa17642e5837b06ea0d9c46988d90f4a1eac3f487df05820394537812702a22bac05e80bb1842093c27a82a708ea08ac939928b116730640568b8c910f17742ec837906ea06fc1f39178909f1e343c385d90b960dd41b384fb055e20ee61080bf049d06563c3878d0f1201fc61641938f0e1e342e583fd06ce0dec0aa8aeb0f1630ac3c889d30586144c0ae8789185a065461080bd01ca19cc3ec86ab0f4a064a0cac7870f1a172c3c58c2b0f22274c16185130efa176441884f509f611d436f81950d5612d4391916d183120de3d58886832b172c2ec87870f1a1e444e9836706f60554575883109f619cc05d824f0e0e492c0ca801c90631e343c385dd06f60de41d580a30f532fd401389788ce71e1c3c5878d18561e444e982c30a2605740208789185a333c07286ad0d5e1f6460c8b8d0f4a02b43f482c114dd0ff63c3878b0f1a30ac3c889d30586144c0ae80410f1230b43be85dd0bb2172c1bd837906ea02e400b80110032039405187d90fb625e43d287a70fd221a44228899058229bc093924915d61ea42e185910b36165c6138c0b1842112c1f580dd0c8a093c1fe833106fe0d741f0820717ea45e45bd824d036e19cc2f8863a8f531e1c3c685dd06f20dec05189790bb2172c22a845d08b2302c5fa8645089610341f0479180821e243c3878d185a1e2c615877d0bba0dec1bc83810fe20344069801104a62bac1278c21014629bc0ac82b9066214142cb89790ae60c448e48099168d1c863c487870f1a30b43c58c2b0d5a1abc60c80ab17191c7e46d828b0d0f1eb441d448791e220da129c7890f0e1e34616878b185602a494f8c190d5a094a1c0c37906ea0dbc1b391fa84a71e1c3c5878d18560344069824f0e1a30843728ddc83271df4471875c8103227c3ef407f8f1a1e2c2ee85d904a60f8403f85eb24e101fe2ec85dd04a60f840c980cb0f1a1e2c3c3837b06f209345fa8bf917ce0e046198dcd0d5e2e1405680ab14964a7416184871636084c0128969014a028c02091c900fe0204561833516c9121e129824d0bb217741f087870f162fe40c983811b9a1abc5c2878d0f120de41ba81c1110617dc32d438184a6064c2ec87870bba0f84126878b17f21e343c4837906ea2bb40e081bf0bee196432d9277110607a44b48b850d5e2ff463442538f161e1c2ee85d906f60de41ba85f504a60f9c1c9841b014a0e045fc897b00522ce40df878b0f0e009c94a89d4870317d42ee85d904a60f9c1ca84b30726106c20581930b960de41ba84870896127c0df8aed06ea0de424f81bf0bba0dec05285d907ce1e1c6e686af070225a458d8b85004a02ac4e3449f8f1a1e1c30581fb0cf10e063c687870702181c04486788703370c6ca87870bb2172c2798dd309a20e02243c5dd06f20dec2fa85d904a60f9c1c9841b014a0e54259878d0f0e172c1ba86770c0e182c27981bf15da36546e18dd309a22fbc1c0c97700522cca129c5f50f1a1e2c93885f501961e343c587890f0e176412983811835094e30980cb0f1a1e1c3be85dd0bb20dec1bc837504a6121c322841b2466029460c8c1512e6057c22f82150d0e22c445988b50f4a1e9c3d488e30fb62354423849f17121c8438f879105860ae44e8824f0f8f03548ec47918f0e1df42ec85cb0e4a1b7c27d80b901ca1e444e8471f8f0e1df42ec83750a261c7c4e891d90f23029c06780d514ba2b5c127831106620d72390c7870efa127c5c487910eba0d54188872714ba144c39047918f0e1df42dc85730e4e29741618721814e274224fc6af057a0cac2dc8726890f17d43c6878907ee1962160c3110249094e06581930582184c2fa878d0f1217641298381a4661962129c4c30f1a1e243c3877d0bba174c2e5837b06f2306495b840b083602944b9815f08be085434388b1116a1e943d487e91136094c60b848d0aaa155c3a580ef021e29742b9831102450b0630985f50f1a1e2c3c487870efa17641ba85e70c7a196432d919b246649dc60c897302be117c10a8687116222cc45a87a50f4e1ea447188d511360e0460a82530582305c352874710422f2c5c482ff0d5e1d5a1c0c7870efa17642e58375070213cc36f86a10e0620841278b8905721abc39043818f0e1df41ba84870d4e305c410856517120cae357927e85831e1c3be85d30b96) (ReplayFast.packedGroup 6 0x30ac35686af116501fe3c3878d0bba0de41bd8057014a25e404b8b1d0f1230b43c58c2b23fa2e343578c69011a329400a807e812f1e343c4865e811f015c3c487870f1a30b43c58c2b0bba0dec1bc837506de0d9c04780b9014a47ec4bc89d3012e19140248025166e2c7463486af171a47f432f40978f0e1e2c3c68c2b06f20d9c1b78375011e02e48fd89d30bba0dec02b80a512f202843c48c2d012e1ab460c922d07f9025e04b85dd00ae02843c3878b0f1a30ac1bc836706de0dd404780b923f6274c161851306f602944bc811d0f1230b43be927918d2009c0128613008e2fd459b8b4d245a220c05b40978bba015c05085d3083e17d43c3878b0f1a30ac1bc836706de0dd404780b923f6274c161851306f602944bc8789185a0c442b9815b0efa17642e586ab116a1d7447187a5112e234c39186df09ee308426a84d718be025c2e143538f4e0d4a050c08f0e061e343c380a101de143c3c58c2b06f20d9c1b78375011e02e48fd89d30586144c2ee837b00ae02944bc850b184e153c2a98789185a0c442b9815b0efa17642e5802502462cdc3f487a511a6300c30987270e4a1aac35786df171a1aa427b82391075143e3c3878d06f20d9c1b78375011e02e48fd89d30bba0dec02b80a512f202842858c270a9e17642e58703004a2cdc601813d0c5213d42878c21017a2baa381c7870f1a0de41b3836f06ea02e48fd89d30bba0dec02b80a50f51142e295850a8a1f172c05c836706f605543c6878b0f0e17643f880150026274c27a8709109d142e2e5808f01720d9c1bd80a1023a04540aa808707e902863c687870142309c3c3878d06ce172c04780b906f60544575859101ea1e2461683110ae6056c09187e7027f1ebc446853281431e243c3878d185a0c442b9815b0efa028409f89d30e420e06091822f8fde1eac475875c827f02843c3878d06ce172c04780b906f605445758789185a1e2c61585d90ba602f405d8c21049e08bc09f8c190902156427b87030e9504fe1618513062215cc0ad878b0f121df41ba836709261ab468081230dae098c3f4813f055508be04787870f1a0d9c2e580b906f6054457580bb017a1e2c6158513014214ac3c48c2d062215cc0ad82d9045e30643568d0102461b5c13187eb19ca1e9c8c48353910a1282117c7870f1a0d9c2e5808f01720dec0a88aeb0f1230b43c58c2b0efa17642e98513058602f405d8c21049e120427b86df0e0e1c0c2f4822f0d561abc2608b8d0bfa08dc902422f862215cc3ac8b090e4504fe3d286df11a61c8a050c7870f1a0d9c2e5808f01720dec0a88aeb0266015c1bc837506de028409f864507e222444bc80491876004c8fd81b7070104fe3c6878707d604fc60540a1811e02e42ec837506a647643c68787011e03c42ee837906f6015c0508979026630ec02280030f321e6c41480f3023a274c05780bb048e097c1178c8886a702e43c6878706f20dd41b78367002a004c8fd89d3110e02f405d884f0be2308412786010e0617a209fc7870f1a0d9c2e5808f01720dec0a88aeb01e62f5407881370266015c2ee837906ea0dbc09f88e111c61ebc3d2886f112e0d4c00980a523f606dc4bc8381819e274a1a9c7890f0e1e34616857302b6015c3c58c2b0efa17741bd8379014230ec64089790016115400185c3084e1e84282850f236504fe3c3878d06ce172c04780b906f60544575808f0f121e1c3c68c2d062215cc3c58c2b0efa0dd41b7832b0eba2e34355826f046e1c8412780bb13a5023e3c687870f1230b4188808f0f4a238c2b9877d0eb503562fe8394819f009459b40cd862215cc049c15b0249023e3c3878d02b61e2c61587d9011e274c28982c301c9023e1bc837506de0d9c8fd80570f0e1e342ee837b06f2023c0528978811f1e1c3c5878d1856033c6108505112e1fd43c48c2d0ae6056c3be808f06a20ae412780cd15d6165c2e180930289023e46987870f1a023c5c6878b1856033c610850501aa225c42187f50f1230b4188857302b61df41b7836706ba1c8439186e5049e03345758597065a170c5ea823705e603bc049813e81ab1e343c383590422083459b8b4d0f0e1e2c3c68c2b0efa1c841a98726819f1e1c3c6808f171a234c4218789185a0c440ad80570f1630ac3be85dd06f60de406780d515d6093c15c833106ba1c8405580a5183225e42858211041a1c9c59b8b4d06a7184c441408f90861fd43ec87890f0e1e34616831102b6015c3c58c2b0efa17741bd8379057a25cc4e988d50b6a14146108381019e0354575824f06620d740a28069014225e44bb878d0f0e17641ba8353011e051457580cf23b125de3c3878d0f1630ac46a8505184216d43ec897313a60af442187f50f1230b4188815b00ae1df461f80cf01aa2bac127833106ba02440a248d58f0e1e2c3c68c2b057a1e2461686af0efa234c39186df0e4e1f644b989d312ee1e243c3878d185a1e2c61586af048e0dd41b3897b199e1b5c25a88d50be6093c9069295054d25ee30987870f161e346158247023a015c2ee837b06f20dd40528979009219144bd8aed002e06fa4bdc5dd0bb248e41f449778c261e1c3c5878d18560af43c48c2d0d5e0c442b9837906ea30140b481c1034a2cda4b9c2bd02b6144c07249698f161e1c307829f0d421c2a46ac7870f161e3461585d90b96)))) (q (q (ReplayFast.packedGroup 6 0x1b844bc4057912217fc1bc8367011e01a40ff824f0fea25f44598057012d25f60f88d3c9173178c3c687890cb6178c3c68789110f0de41b781ed08261962371c4d11b951b863c586e1183e221a02bc78b00ae1b8c37388b8812f1e2c3c3897d00ae025c58d497d8dc61b9c5f5497b904e237c42e839e92f31b845f58617162125de431818c8ffb23743fe816e92e7454442848e38f1a1e2c471487b831a1e76001879d101d1e563ca887b1b3d1e563ca8972811f181c04748b9983e2cba43dcd9109aa330a3cac4d109b2332a370c78d0dc1023e305808e832b134c441408f832a25dc3c385e70f121d24295874b05b2178c3c68609011e0bc43ca8cdd1a8634b445c803f0a9a110469c867d09a207bc23f887b115a20640eb81d90cb522e63c385e70f121d2c17887951a69023e30485ff0f0e179c3c487490a561d2c16c837506de0d9c15482f30aa2213c936808f1166004445c8cb51ab60a0c693408f9aae36546e9808f2322370a4bbc7870bce1e240ca8749190a1e542a98c9a92e7371c2698cd28dc32cb460f8be880af1e2c3c3805715da1b8430c8bf891e3185c30c8b6291c72de457a861b16c1235626c8883874621be001885d11be1e4a0cac60b0c12181c2ff8dbf0f1a1e1c65684410cfa0fd40f781950a9e351c2ec85cb09e6213c93683f50a56220c46a8d9f10de0a1c0088cc291ab0fd4295886f00221e343c588d5050e332c268879f0312307c5f4861717d523566698dc709a61e7c23f818910ee307c45ac8df245521be1ba836710de22ce3c6878b11662edc5cf86171741220e6e98d951b8613443cf818d050e32a20cac1950c16181c2f3837506de0d9c17c8882832b11041fa860b032a153c6a386091b4a181c295878d0f0e19f40f78de71abe372c14084d10f3e06320cac60b06ce181c1ba82a906de0bd43c687870cfa07bc2ff8195116a238c46a8d4691c7182c2ff878d0f162e5c5cc861724da2bea46ac6070c16004445ccd5b05020a1c65c48b59a7a023c8bf8d5691671e343c58b03160a185457e48918c1217fc42747f58c1617fc93646e18f161e1c5768b38849f1e2c3c387f5049e1b8c3708b54849f1e1c3c587f5049e1b945bb488da37a0632443c615165d220e122886f80220aba427c5dd0bb20f9a421c5e3072520ee12f80b4906317742e587fb0c12112a414ca8d12bd207609987c180fa000c8b487c08ff71e343c3837906ce19f433b860b03fd1fd65ab8b7d16e50f96239822901450f8e1f185d707c91fce23092288fe311a42bb85e08d0b1e1434247ef84121a0a368c6d10afe1d923f4c78905a21b2439947df86221d6a3ecc69d0ce51f362fa83928f97145c2d384630bc11f162e18c2302891ebe32b92b6824b057c024857102491eb60ad830d008e04923bec003103a040a390c699096a123a298c2c30a26064e2e1853101c903b607681930f121e1c2ee85d9002a0f845fd879104990ff634e874a86f720440c540ed86f60dd40c980110bb203b400987ad0f5617bc3c6878b0b960de41b3877d07fa0abc30086a10c7a1c840db84f504be12cc05943fd8f0e1e241bd8375032600442ec80ed13ae1eb43d5878b177e0ff43c587870bb2172c27a84fb0d4e1804385477d8f0e1e241bd8375032600442ec80ed13ae004c3d687ab0c261e2c61785cb06ce0a9c5df877d017e309427a84fb0c02314a3bec513058605743be80e5197232d43ef8281113e236439247ad8f5a064c3c4878706f617742ec837906ea004c00883e7037e03b45fd8b3b0056275a3d6c01503251eae3c6878b0c061ea61ea88308f4f07b420f865e8f3317fc31e42c1881a01820c9c7890f0e064c5fd837b0bba17641bc8375014625f4160801901da009c4eb42c180ae1e243c3878b185e064c5fd86150f320b046d6479983261e42160c7870f1217741bc837b014625f402b878b185e064c5fd861519460b04126808d0bfa0e4c2068c628f231e343c587910c85064e3c685dd0bb2064c1d383e70bfe492c3c6878b0bba17641bc836707ce0f842f792230c79064e0c992550f0e1e3433e41938f121e1c3cc897d0f1a0dec2ec837501da275c012867d03262cea3d2c8b90f37227c3e6479986f617741bc80a28eb3085422f809a8e431e2c3c386010e111c1e24081148e0712fc1ca43fd8e1a0ff2357c6950bda19ce30085e88c8b18a42f4412182be01c42cd809b0f8a1f2c47888b70fe61fb40a1834f02410b063c487870bba17641bc837503820f9c59d802917f508be2b9822f05810ff63c4878725320ff461243818ae60c441c0450f913e1fba285c6950bd10ff605f8cd284a717e42f440cf819e29b451d80ff13e5033e0678ab301ea2f4a0cacd0905c2357a0c8c7890f0e1d3209ec7ad0ff5033e07c80f315cd02863048676812f061469e408f9a7a374c1408d5680ff09b40f64057812e015c047807f18d1023e3c3878d011e29bc94f81950f0e1e344e985dd06f20dec02b80a512f204f4067407f8f0e1e342ee837906f6015c0528979012e023465287870f1a17741bc837b00ae02944bc80970142274c0128b3700fe0dd40098673002206440db825f016502863c3878d011e29bc2ec8375014101fe3c3878d0bba0de41bd8057014a25e40478a6f0bb20dd403f8b37004a274c050c25323b1025e3c3878d011e29bc3c48c2d0f16) (q (ReplayFast.packedGroup 6 0x20145ae51c989aa11ea8ddc281031546e635191c0a3670a1c0c5519789864646249848ca30b130c8c0c551187d2e660ec8b98a2f345ac8bac283046945b618d821706f9317e62f8c5b06f933e667c8cf706f9348e2158d230d0945a638b8620a2a70a0411846b78e2e1ada6eec1990311374e123817e9b970a0461ac18b033230d26adc375101930d661a817e9ab30ee47584d5787723b8a60fc4d5183d350e26883a09a7f484c3b54d3d859a06fa69cc26502fd099e0da8267254534b6295847c9a4f130c1d14d1f8036005476c4d0989661232680c271048133a6141915e99cb45ac9554cdda2b205ba669c2cb0e65333e351848c970f2e1c1c242b1981a200a156c2b106c20ab2264c2e122ed0ed61da84c90741332e351848e9987068c0c54cb98bde0f541c94cb5895e123a654c3d5194712cc9034c9385aa1cca644c6a3190b17fc2f44c818d4617a22a1c5370a86178263bd1731609318e83d81f11ded314e258848c987f1a8c2484ae7824e25f408a80b1016a0ba4177816115cd30ee8d08384986b091c1184c3380121e5a617c2f112f930ae1d8838e98531ccc3214c278d2e17b42f44c238e6618f2610c2831785307e14380c8960b06745824c1b8926463c23d4c1788c20e4a606c0072385302e00a80191d3930160f88c03850e06325fed20b01912fee3fc835c9497292c4674bf58d4a2f2a142c1f1031909de142827710952fbe438889697af092c0b94bd58a321cca5e9c52b08fd2f2e2f785e89787092c1184bbd8762124c1ca4bb78dda186c0c54bb5876e0e825d2c6ed0dd21dfc1998ab395661daa5cfc3c307412e660cc817c971f091c5c6c7170d712e2e1c98b89872e0ec42498b8587422df68d5847a96f709b48f480b30db2149c39a4b47968e03525bcc00923852dce8e1882b04612d8e1748b6296e317f40c04b6588da028a5b1c2ef06f92d5e29380b296ab1ce42f44b4f913620925a6c34502a92d1e1d883a0968b08c42498b39848e1b62597c3b907412c760048f3e9637134426a8f4096130694582c00702dd08261048844960707bc57bc6810cf5014e04680050f2e1eec0294af584622bb68ba817295cf0b3c1be4ad7853a49aa129c69704a52b0e24e847a9567227447c4a7187620352537c12700c929b62fe839694a31a941788242949721f423d4a3b916a1e4a472c47b232a0e2246fc697230123763b386e891af098c12148cb8d4a090a460c127016922f634188b79396225a456c6ef08fe1d9c29587508a63056c5a3412188aa04821c0c15d0a6108be0ad822e81db056c1c040cb819603b2452c15b2391227e02b91ba8fdf1e143f747df8f021f7a195c7830655224e3c59250907f1e2c8ff47278f061c9a392c7830e49048e0ad81228ed71dfc3b547698efe1da2391c7830e451d5e3c087568137057c04d40e582ba03923aec7810eb91d563c087548eb71e043ad46838f0a1a0a3fcc89f0ff1000e41f8002905b20fc41647d5907e1f523dbc83f0f6d1f4e44987d28f7b224c3de47b591261ed2438c8b710e121ae45b886a904722dc411488b91ae222a442c8d7110920e646b8838911f2394447486991ca21a241ec8e51079228e45688c08fcb22b43f247bb91961eea450c8df11491ece46f87b29137237445e489991ba228a2e1c8a10b85225e44d85c2912b22642e14849912e170a423c8950b850d76424835c8f43211c1ae40038f42000a3c9c7930005275e3c680570f0e19da0a0c1590281050e0ac8142828b05640a247f38b421fca368c7890da127563c592088eb3057c3ac49d38f0a4a024e8c51d246520861668820814b059c052409f82ce027a04ec1670139028e0b380a2825f058c097415582c205520a8c16102a11cde3c587368e6b1e2c39a47338f161cca398c78b0e61053e0b0814e82a705840a9477b8f0e1dea3b2c7890ec90f960b383e4938f0c84910484b86ba170c8c2884a92fb049c08c47fd8ffa201a4bccced02dd23c600a903c908321041ae484d86ba2134425481d80762072471c6990bd123368aa87fe90bb36dc2688da88fc3217446f87e0811f015c3c587870bb2172c04743fd8f121e1c1fe484f8f121e1c2a9869d0e9120c68aa88268feb09c4261888c8f87224c3e1409789b20e8a047c6a122a61c2a02bc7f50c16015a034d25b1a69015e04b808f00d217fc41880571bb5025e04780691062182402b861306f20d9c047806903fe213c04b81f11a8d22e638b86ec9167153c1fa405780ae179c448c7890f0e15343a446e387461b86376886106eb22b446640578c12182c02b417b80e601d449840578c0e015a04bc78b0dc1015e02b808f00d2179c3c4878710621b8c3a5824f00ae023c034837906ce07fc2ff8375055217642e584f302f625f40df884f012d1b8e2f387890f0e0dbc1b382f505e6154c3a4424f9b4a1b8c6f3417b8bfe1e343c3824f0cfa367c6a18dd3084205ea404cd951ba613446e140578c0e015a3fdc1a30311015e02b808f1a8607c41bc836700d207fc3c585ff1ba6224493686e191c623c457b861515e105ee3c6878b16e22dcc1d186172371015e04780690bb2172c27985e70bfe20c43fd84211122015c138926d0dc200f445981f1031a202446f88151172479c2f182d9046e075c0ec817a916734b42688d388dc3025c0478d951a7a25f444640978f16) (ReplayFast.packedGroup 6 0xf403d436f848e23021b3c7c3100509362a783f2811f2aa454a80bf132501f620683f080d312d424640578d4e3422029c07d1b7e0d9c029922f00ae01a46a886a50bd217d42e5406980fa01a46db8dbf245e07bc04786a313ae108412686171b1a0dbc69a83fd85022232126c06900fa48bc92c824c811f015c8f0807d06ce014c2e5922e80d301f46df83fd011e01a22e5d25924a1127e007838886f3067c0c4436f80fa17742e5849f08950d9e02983b10f21014e917837906ce014c3d5836f0f1a1e242fa865b0cb2106c0f68bff13ae108403e81ef1a6a227c6c6405380fa014c6d6436780a60d9c03e8dac86cf015c3c6878b0bba17642f5863b0c2e0f82044c00f170d014e029807d0112023c1fe8dbe811f08ac03e80570f161e243c3836f06ce0b6417a82f30d3a1d24384870b0a5615442618271231236a2044c053245e0de41b783670d6601a417a896903fe02244eb406980fa1e9c4b48069011d1e9e03e8d508d67014c1fe922f03de015c3c587871abe25a43508d470d661c2438589d71b4a130c13884211119023e4b486b3011d1e5693982328ed3327c0c445d3a37e22aa0c8c5f30bd1014e03e80531ad636fc6db922f03de015c3c687890f0e174c2e5836f06ce06446d486a30e961d2494582d90aa2344c67a800f0bd217cc6d98717088e20cc1c2838707ee124c32f8ab503b20bcc261803f03ae205440988c922e61bb40b9871d84e2091c12044478e2e0a76454824f834a18820c8c07d1ad61e243c385d30b9611d4127829d1a26003c2238859233a20b40c88d510d4a1d2c3a482f10aad064603e87890f0e064416c81cb0e9605cc34b824b1b65111e03e878d0f120e141c383f7093a19642f98db2832301f43c58789046645c41238db30be61a5c36a405380fa36fc3c387891b6e1e342fa865b0cb2106c6528db30e2e1c743a586a51aa21a8c0c8852b18ae0fdc0ec837906de00e40f6926100a621dc43f88a1105a18840cc817f048e1da2029cda908fe0934223805319351da603e922f04620a0c92a8cc68e3b01f43c687890bea196c32c841b18ae076491781ef00ae0de41b782d903da00e42f481d70d4a205440c8d51114245ac31082330dbb06646e946b3a45e015c3c6878706f20d9c0ff84470ced185e92c922e853b1e343c485f724f9093e03e878d0f1217742e9841f249e1e9a126c85d1b19032e1fb838480fb213c44385d90bba466c36e924907be093c35585d30b96093403e8ddb1122130427988091b862f7a03ed19b049e1b749248887109e09345fb89d7084217642ee83df245e07bc3c6878b0f0e032c4488de70e2e11045f88bf9195a00f41cf885b10be2264267862100fa01ec10983390b3a117c3b5925b0d05032e126884f245e1b746b181830bb217748cd924907be093c355878d0f161e1c2e985cb098213cc0658bdf17ce2f8c5f087950b2a1c5c38e861701721da458788f5031e20e45cd83330515032e2e5884f0bb21b7427985d32336093c35584c12492221c1268bf713ae10849178d630bba0f7c3c5849d1b8e032c38b8beb0f2a1b9c5d0829d073e3554430916b0d652fde2ec85dd07be1aac3c585d31b4a36546cf88910e2e13045fb8d90849b1b74924919b04992f5e5be83a2909f48bc36e8d632492466c4b4884f249a275c210922f0dba358c4b4884f110e357c6d2839f10b645cc8b08bd707ee104c1c2800d18e52f5e12788870f1a1e2432f865903b217dc692800f17ad358e02b878d0f0e0de41b381ff088219da5fbc49d17c51ace2e585d909e61e2c3c487871b220edc6e3871717ee2fac5f18bf90d661b9c118484f86de0d9c1fe884f05e5221e8cd86dd0f1a1e241bc836f1ae6221c2f28d790cbe07b492583f30a5610846b187890f0e0dbc1b38d8911221d2c2a98d6f05e6023c8d88d809af335cc44385e523361e243c38d890e920fac4eb4d73849e466c36e92491ae6358c2ec85dd07be015c3c585cb25163624448869d1ade13cc6c084d10e2e09345f546e98e2e1ba2448c6a31121346e20981ec910f1e343c488870cb531a668d83848dbb015c3c68787087219da127d19b00ae1e343c4878718d217cc36e8659082632946c48c73001a35e434c8695007219dc21084391b4a093c4414d798f121e342f9865908261b7402b837906de4a2c0f64ca580ae0de41b788df03d931a66f1919b1af248bc0f780570f1a1e243c386770882108421c8ca52492365c01e8dcd076e0e7c42d885f22c2205c634865f0cb207642f281d705b21d2a634d19b1af20fdc2098385001a31a2948c4c315854a3e01d91c2a51b130405b528b8bee17a2940c805109149fe8ec80b29b87370c24e8dcca4f7203c4198384a4f3003c0b75277806a014a939d18708f922be3f788af24e348443b5526f8f3a062a936c005238549a611b8180a4b7272c47b52519b5a36341db8d6aa49f17dc32c524d9b4a36241db8dda8f4f1e343c485dd0ba60de41b787a6a497104c1f85249a336015c3c6878b0bba17642f583e10c75466e2fa919aa48b0edc91cc38524670f3c1cf522f80ae4912916c2cb0e6948ae097831d016548a62c08317025d488e2ba855aa3cf1a948f352218a3a14541d7521f87a60e52909c6a30aa2123a906c86f073d48261d8863ea40b1c5437651ff89a20e8a8fdc831046147e64078188a3d3))) (q (ReplayFast.packedGroup 6 0x1a540c852f186464bbe10b81eca5db1a743a852eb87e611841fa52e98d2e1d7c3a752e791421ffa368c1e90bee4aec20d865d0da21982972c69925154b862fe91669b6700246d94b8d893a2e328f1c57701aa11a48f14d8d867606046c692a2995b11843518b0f0d4630fc656848ea5bf129c90352d38956138424552c385da0a6c1224cf7928e16841f947e78c022f2a3cfc5d50b9a1f9c23a879f0aae155467b92c89aab180c1ea85ef0c7d33de0b3816300be058c0b0811303d20b641788d5525a634423cfc16702c61e7c1f5806110ba1e7c1f5816302ce018467b5193a32621da67bc01125861e7c21087e70a5646bc2698cf6a5874b0c3cf83eb08764b4442e52c38f3e0fac96892e28f3f4b7c2ed87e72586005400883770f3e0dcc00981bf0bbe0f9c92592e0a4c71dbc93152e18bb611d42e684f519ee4b8c26983c325c14b8e01c8c4ea5c3059c0b28963137e009458852df8f3e00fc67d85531bad4b0e925885c99ef00e461e479fa5be492c3cf4cd189aa4622660c0df003213ca3cfc7e702ce0584295885d002a022c0f780130f3d217601c92c28f3f004442e8cd108ea176c2e684f30f3e11fc43b915502ce05941d080290056243242ec36506e60abc23a85db0b9a13cc0b38163189e366c6608d2b09aa0a1c67b479f88ea176c2e684f310ba366c6608d2b09aa1e7c0c4485d86ca0dcc157816719a211fc43b9155241645440c48c47196621741d08953004e031a668c4d109a6334296fc60123e61f9c35085d50b9a11d434e92dd0ab14936000924ca5bb058c0b0836d06ca354242ec16702c2058c0b2885ca5b70b64089485d90ba010c95452d98786370267bc95300862882634c19d01111f9e634803f25b233dc2a987e6a5b300fc2a6854f1a0d4b5e0b3816300bd4b5601e8c96a5a7059c0b1816500be07645768247015d2bb60008aeca5a3059c0b1806095db2bb41194c6998d24b3e01f8cf0a59b181c965c69f0bd14b2601c8c5498d305840b18da7103236ea3f3c54f1b91048e091814110ce1f9a4b7c00f18d121161b9837703810d4607287db10890d3e1a7835112de024a0a1c59d0672050a963c69b04814b166728234a58700f461c52c18926091c05b52bf80de30e295ec6a505ce1d2a94dc3c90e2e0e1c94d8620a57707a40c052b984be48ea95ac3b910114aa649880bb121932162f58c84a54b0b142fb817e89fb0edc1cf44f989fa171c27c418f858e08640c781be868b16c40aa40db8d4e036c122814d067e054c27492a481b71a9c1a280db02a64a962d284909087103442152a18e261c2c2718736a53f079c0f082fca53b11ec8cad195070d4a6e41988a8887710ec1f8529984da05fa94bc6050c7d1ebe3d786d6a52b183c8fb529388820fc2941c5190e6149f63d88030a4e7134c23d526f892602c204ec09d035608840be5261824e044a92dc41303d2018a92cc34d0b62054a92ac493016549460d785f105a205fa285c5fb0a15493e1db8384a49b12746b152498b5a48be1a3877aa3c7167c1be85170a2a03528cdc7110b4e035428a837ca2db17f453683f3072614742d0857508c60df26cac59f1b29379e940875c9bc70604166817c9bb70f241c24dd3811a00c26e6c7b70061371e86083b92169370e2be837c9b7f05f418d817e9b6f1c2c38985190e6d1ede3db88589b670ee41c24dad85aa18bc0e04da98e2e369666386209b3f0edc1c34d978a9a30fa6cac5170f951bce165922d0e6e1bcc0c84d9188120f4c1be4d8d858e362206dc34501b616ac0aa4d89843e0c5417e4d81835e18143204d79835e05f26b9c16302ca478a6b1cd63071135be43f847a9ad700f40014d63a32a11f26afc4d3235d35560b3816306da0ddc0f68d4d082601826a8c2f50225351e0ce818918ef31dc4034d3582c605940584d2582ce05840b289cd121a01c44cd4d138d4e1232368c31f0c961b445364d098cb6197418f8cf58b061d92663c7a3115132b628a8ca58b4e0df264fc6070ede1c223a2c7450489326e19f85a502220542372d15122aa0e84372818a8bb3003c2ec4c7384fe49ba62bc2cb19a61cdc37986fd23e52ffe37f8cd297f3146439a4bf78a2a120427b4bf18bfe309a5f5c4ef0d3e123241fc2d5107d0ace19482b316b9281e2b988050eb5251e20583f08c8b1914024804d128d1916503804b123508a611480a48ba7068c31085d3031518c6318864492df25bc0724be78a4e1cda5f1c54d07e52e8634e91cc9737106c1c94b878d1217fc5b1834b0ced2d8e2ff86890cf52c3e2bb857d091d2b9e03280610442028a257c4af016a02c416791d8956b1a2432e405380a645b2544c05315cd150e02985428fe3014c5b147cb80a61fc2388c0530f951786029871086fb014c2f042fd80a60df217dc2fb06be0bf2542c52b08420fd2535c3f7149f10841f8478b8f162b9251cc0f51471275e01a91c2930b21f44614969801e4a0c1c348ef833205fa472c6a70921227e2ce833911dd224619c876a910f1274472485d93d202ec4c5485793ba02f44c2484f949e2b1c0798bc49033154408a481393b62a2407c8a8490131364143837a8f5709fc11847a785622c123c8c833070d1e3634d85e88f172f440798a6a8f131efc03d4787801e0e12359c49d070d185e8b582308bbb0fdc29583ec8bb30e1c42b92788b97) (q (ReplayFast.packedGroup 6 0x26e408b85db06e6055c98d834f186e1cdc3098a8106b22f321a7c117263604dc09a80f102ce256c0b289b902c22aac0ab81630be64ba453480cf0efe0d3c5e68215010221342dc850d11da2f243ae86c717a10d3e2f98bce826f04d4078816712b605944dc81611556045c0ab816306b60adc16182bb09fa28745c186f9019e167409b86c90d9e1e2c5e485730a1a1d7411788eb008e012444e8b41109e117c3278bcc826f05944dc82c3143a0adc27e85db18ad04d60b289b90bb61aac09a82b7058613f462b8a1c826b059c4ad81371682083407881651372045c0ab81350b7e16e428987ad143a143c98d835c826b0db42ea86ab069e2f443b2816712b605944dc81170bb605840b185df004e2f0409a85710ada213c5e4802507162c2c1f484c10d4618c209ac16712b605944dc81371682009c5e0820d0d5603c40b08aab022e176c0ab87ad0fd6143c01287db1616039441f8135143a1e0c1ae434f82ce256c09b8b41008e08340b289b902c22aac08b85730a62287428982c3114a04d41a745318d56059c4ad8137168208343608bcd02ca26e42ed837306b32e5439b41378d5603c40b3895b02ca26e40b08aab022e176c1b983090f161e042b9816d06b2084410a8b0b179a224c3278a1d178a144c22c8049012614c43f581370fb603920b6c3090f1615cc0b3895b0d822f343278bc508b201240b6816712b60c243c586c1179a193c5e280f10fda0492360c5730f0203c40b3895b02ca26e40b08aab022e176c1b9815702c60d4422f8a1d0e6e4c6c30989d31176272c4268025056e2c2c27e883f0df22f0406785110b3a225a184c0f102ce256c3268657179a2f14024857106121fb4049430982ce256c22f816d90d60ffa078c11702c22aac078816712b605944dc837306da17541bb830d06120c445a08b8317a20094013816d16162f04355817510421d940e086a50c6105b65a08b8302ce256c0b289b906e60ddc0128027003e2c2c5e091c302ea200c0e0816d0c621b0468e4a81842a117c8e24a698b9a0d9454a877a916f117c45b89d290d31164024884910d20ffa3abc1170eae4ba4355816102c6059453480cf262605840b189df0672164451c856515c21d523abd2e90d56045c0b0816301f203fc53480cf0b1e0cbc54089f1060a1d5c570d27111c12a060b281632625299e0b0816314ce03cc5704965822e176c1b98735133a059c31a8633150200940158964950305840b189ff01e62a025e7ca950bb60dcc39a816712b605944dc8b958c6a00945854a958d2a4732534c5cd06ca1dec37a92f2943b045c50e8bce8f17045c0b081630f1528760b0816314d113f608b816102c62e5454a80f51439045e0b08163022e13f4620931f19e1332e26080b08eb313445c544fd82c2058c08b8cf107e613f40b08163022e1d649748cff06e60db41bb836507ee102c673800d19960e2442a918f19f61a8c34e8cf91a060fd423d84d124f710e46754cfb8e9e1d443058b558ca22d5266cc60f0bd113f6999816102c6045c3ac92e919fe336467d84fd25ee339a27ec00d19960fcc1fb838910a245541fa8421087213f46754cd9a66605840b1811725ee339c0068cd899970dcc1b6837706ca124c24e8ccb19f133660b08163022e1d6497b8ce70bd64ba41f983f70d120fd42ff8cd90bb60dcc1bb8365088231e40ff867903e21dbc399863d0c7606641d8927b03114cbe2f5932ea66705840b1811719e14cc632c87390ced4cbe3448c8526561ce432c532d8bfe2f2a995c6890bfe19e2994c60725e54c9e34f84eb09214c9622083f4a647085434148bd842a117c45e531f88260fca46bc69b11ad22462588699091d1e6e1fb83f287fb13441fe475982c2058c08b8d068c2b05841d28439154218546d5413b8b3a2242040c13b08be0854425835d023e1e6c04087590266039209dc21502750d4610a851305860c4498f813b827604dc1a853218102039298fc3110ae6117c10a85130586212c09a8380a63b15cc3ef531b82c22aac0b183390662033c37c8b94a63315cc3ae53158bb6058415f82bb15022a4c367883ea5ff176c1b9816111f623b43b686df0e661aac36393148def176c2e6837306ca1bdc39a92ff0e654c5e0b080f302ce24cc18185db06e61fa439a8cd317f62b9430986ab0eba23a44e589d28df3176c2e6837306ca1be439a92ff19a54c563ae8ae4a6271b2436380b6a6231b3c52d530f82ce05844948215155928de0b08163155e03d451b4a3982c2058c51c4ae382ce0584494845f08aa2ab43348aa4930f05840b18165130e03d44c94a6994d203cc5714bfb81e615cc572499d82c2058c0b2899d01e62632558c0bb056e2fec0a24a3994722ac2986c6cb0e6d08fe14f86a104821a8414f876f047e182c38591cb05a24c44986874905da4c4c98786cd0bd14c4e2cf82d10a32182c0cb801b002e07d427a82fd090234d2988c60b0ede0a7c35091cb0e16146436491f30e6d4c3e305829f0d421dbc38591cb0a321cdc31785e8a61b0a7c95ec6a1048908fe17392bd063e08fa985c2c5055d4c261728242a60f076c0b741058fc60412982c15b02be00e402751a782b6057c0ac81cb038e040c8d38076a6070434980c57b025d4bfe5f8877aa5fb0b443678736a5f7088405252f98076000a97bc40b07e54bd601f8002a5e7) (ReplayFast.packedGroup 6 0x59444e88eb0fbe28e43b292ed0ea21a94351838101720aac27b808e823f05840b3892902ae184c31b813881e302040b0816313be159c0b389290122045c4c385130f06055c078811f0c261a2409cc8b71559047e0b081671252176c0ab85df026e2ab43348ae30cd62a944238a8b1a0a01cc21580270732047a09bc157117903c60b081170102261c048858d0b162a9455480f10cd22ab40b081671252176c2ef8615004e047e1f38aa081e305842db861301e21a143448aac81e305842c68aa502c6277c2b381671252261c1b685d51162009c4028aa10fbe18a451c876516aa19d499740918102045c2ed816702c2059404880f501f224a44c98aaf01e2047c41f80271541047e0488117010203e407a8161155e03c42f9816102ca264c0b389290bb60dcc0138aa10c722a5439a40f18102045c04880f502c203e40b2899302ce24a404ac02514f102460408117012202544c3816702c6246401289f4812b020408b816702c2058c0b280ff122625fc01289d88123045c04080910bb61d5c41f809502ce058c4c38919004e28a204ac081022e059c0b0816302ca03fc489897f004e2782048c16102c628dc07f89ee81030204078811702c628cc0b38921042a299c0b18167124208444ff8207142a08345058165131a0dcc1bb8027012a02445228637038206fc0f481fb187103c60b08163010227ac0b2898d02ce2484519811701e207cc099806f00e2285452a8675026e0d5417f8a1b023e287428980e502c602040f9816113d6059c490806f142a01c452a86751466045c0678139065a49c43eb413782c602040b089eb02ce24840f9806f142a045c09c80f114660cb40b2898d06e6055c1bb8025004e27fc5228137143a1e0c1618841242205b43b580cf0e7219c4318928b038107ce0b180811466045c16e816502c602044c680f102ce248401289ff004e291409b8a1d05861e0c519816113d60cb42ed837302ae177c1bb835d10821fe4908816d03e61ce431883e7037e0704308928a83e7058c0408a3302c227ac1968165131a045c1b9815706ca033c97687510b3a1a940a28ab101720aac511416d82c60204519816113d60cb408b836d0baa1d942f98a69019e16743b5413782ca058c2ed9313107d049637a85e881e3058c0408a33022e05844f580fb0f1604942b7856b109e296c078874d02ca058c4c681671242009c00f8a45187604d61c58d8481e3058c0b0808113d6059c49080f114aa04d40378675142904d6040816301e229543c581250ad6296c0b081170ade213c2d98a33060a1e044f5832d02ca26340b3892102ae2ac451186f9143a0b0c1ae87f9028a009c05e8a4514be0e944e840f182c602043c581250ad6296c0b081170ade213c2d98a33060a1e0407889eb065a05944c681671242055c0388ab114461be450e82c30f4221c40138a4513a20e6421341258f16058c0408a33060a1e04078816113d60cb40b2898d022e176c1b981570eb6238447588ed2422213415b82c30576288c50e8a1b0df2033c2ce876d113a1b7c28693110e6503c60b18081146605844f5832d02ca26340b38921022e176c0ab85c10b76116422f8455109e299c52a864f0c961e2c506875b11da213415f82b7058627fc5118a1d0c6a19943794081822e0204092813505be03c209ac16702c2045c04080f31266058c3c2878114ce2b94325864d158e019c0248c30824b059c0b08117010203cc499821514ce058c10688130c9e2b1c3268bfb0f160c0c3ef88eb0a1e0492078c161022e02040798303133a055c0b180f10b6a16e4283850d0a26144456c8ad1143a2aec37b9315019e213497f40f182c2045c04080f3133a058c07882b705860aec54e8a1d15261be4067811f0f162fec3ef88eb11c2484409a859515b21bfc4b2931714cd04d60b38161022e0204079893302ae227422f876d14ce1b7c4b2411f8bb60db42ea87e90d924bb43b240f182ce058408b808101e624cc181899d0bb6055c0b185df0f4221345ae89cb11da471c0138abb01e2047c4258bfb0ae215b44278ad10c960e2c53383e90c262a0208fc11701020c0c2d9868314ce047c0b38161022e0204079893302c619343d68812823f1d6c3c540f182ce058408b808101e624cc181816308b2117c4278a670c96281c3c54081822e0dcc0b3816102ae058c1b28165155626e44ad80f1026e0d3c50e87830a2605b42f992e914d2033c19c859d01022f3408f8bc70cda19945ad92f30bd2081c037869b0f422ac441184fd03e6060c154411f82ae045c0b08aab02ce256c0b289b9069e28743c18513026e03c40b1816d0be64ba453480cf067202045e6859d026a1154038811f041a2d04326878b0ae6379a08fc7a11096116c08f809a82db05944dc834f143a144c3c1813701e2059c4ad81611556045c0ab816306da17540b68bcd06a202045e88339066a0cc43b280cf16b613f439c8025004e2c2c5e08631031d05b60b08aab022e058c0b68339066a033c3358b5a86b31804184c69d23e505b61a78a1d0f0604dc09a80f102ce256c0ab8163061221340b688ed1682011c63380670c964c643c5430982ca26e41a78a1d0a261e0c09a80f102ce256c0b08aab022e055c0b1820d040e2d045ad83090c9e19ac3c58bc5019e15cc3ae84590b3a4a021a7c137026a03c40b3895b02ca))))) (q (q (q (ReplayFast.packedGroup 6 0xfd2372c715069d1b268b9882522e11b1e8ea847a8d83482c063468584961eaa341c4eb091919d60b886b10c4119c64b983868cdb00fc1708ce522e119ae138870e8ca70ee40ce89688c9b10840f7867e8c5310441be46158ab20202308c9850d71170e91084c08b8347648ed85bf8a360eba2ddc52b0f3516de26992f51add16ce24e847b10ee21d48aa9161071229ac1d1459180124a6a2b8c15f1179159e01f91a68abf1834950455d82b2227a298c3c918c114462fd8d8c85670bfc159450787a2364227ed16d07e108be188822e82db17fc0b644f78d32314a09ac21502691296005930688e70b1c9524427881633da076c78101d9100622f9322837b17e438141bb837a0dc40dd43ff87ba4b7a1c0c59f17ed0d6e2f88d7886ab17c46c043518d3a472a1a7c69d193d02462fb8090868b147c97e43378bee4aea196c34d06890cae291883e86070b5c5f343018a322ffa114c47304510b7e2fa8b9a85bb1a9c12242bb8bfa0e4a15bc6a704850a263728620840f12740f9cd4309a22df20c7c00907920e1a0b6c6890c79055e1db8786827315a41ff413588be026c3d29322823f157c2e2855c822f13641d040f98d420a8412040f78d361b62078c5790ec9033e10b81fe81330c6439f8764812307a40be408f8bc6100c1c9846307e102060b08163022e020404780f901fe03c406780990b6616dc2c689e5012227c4182875b11d2272c0b1816702c2244c334932313d902460b08163022e03c40678081011e03fc07c80990b1a279433785b70b6602440b2897f0586059c489878302ae03dc39c8b550bd2278c329881300960ffc43682df023d03de1b685d50eca17cc5344099822e023c16f816102c6045c0488081011e03e40b280ff12fe144c0b389130f0603dc45d813510260c0410680990b7615942b189f113c6192c34189ec826f18341ef409991da05840ab81630b861d6c04c89f0826b058c0b381611226055c09a85c308b2117c4f1864f13d904d60b08163026903de04881170102023c07c816102ca058c07f897f0586059c489878302ae047c40980f7026b15942b189f10cae278a07bc11702c60584040808f01fe055c048878301f2059c489816512fe0b0c08f88130a2603dc4f8864d117a27b208fc301041a213207bc091022e020404780f902c205940b180ff12fe0b0c289816712261e0c0ab83050eb621344758215041a22744f6881308b2193c4f140f18122045c040808f01f205840b2816301fe25fc161851302ce244c3c181570b1e0cbc07889f10aca0c143ad88eb11da2274426845908be08344f189ed0c9e204a078c08f065e02042c78091022e03e40b0816502c603fc4bf82c302ce244c3c1815701e2158c4f1864b0cae27b44098215060234fa078c1170102023c07c80ff01320cbc2c7809102c205940b1897f0a261e0c0ab8ab28133058c0b381611226116422f89e30c9627b2047c081022e059c0b08987013203d44948027010205840b18117011e17cc974809901ea29a4067858f02ce24a42b38091130e144c3c1815710d2020408b809901ea05840b1808f0be64ba453480cf0b1e03dc2b386ab0122261c0b08aa31542059c49485130f06176c2ef8025003e29e48e18c3b023e03c41f488d30716486c2528aa68133023c97481170102261c0b3816102c624644ef80fd004e007c51480990ac615845158c3b026a28ba04cc081022e05840b189df02ce24644c3801f01fa470c0138025011e17cc9748a69019e0ce42c886ab01220b0c289878302ae026407888d911b62274426845908be28ac51a864f0c962832078c8a90586144c3c181570e4e22f430f409982c6059c48c81170102261c0138a29004a27d40b089df011e17cc9748a69019e0ce42c880910a261e0c0ab8215041a081c04c8a35140a283c423889d0c6e193424388eb14720cac078409587124bd442c408f82ce058c0408117011e03d448c80fd130e0db42ea80950aca158c2b0852d147228bc3b2802513ea058c51581671232009c00f8137145230ec318838b0d4635b209bc16702c624642ed85df004e47bc514409582ce058c0408117011e03d448c8095146a164404889870a261e0c09b40f182c6020408b80f502ce246407e8091130e0b0c1b98377003e06fc0c791c3030613f441580bb04660a2204ac1630102045c04780f50b2202444c385130f06055c078813913ea025444b889d10d623ac15b8a0503e605b451542b781e2059c0b18919130e0dcc1bb864d14720cac50c8175004e070431b8a2883e7059c0b189190bb6177c0258401004e0dfc514863707d105b607881630c9e192c506875b147102560408117011e03d40b18167123202444c382c30f06058422c8455145628b43278a050cd208340678339012904e608b808101ea058c0b38919004a261a078c1630aca158c51c864b145502560b381631232055c2dd84591456193c3258a0d14722134476875a811f045c040898702ce0584494809502c2059c494811702c603c4987820d040e204c545864f15461164335808e81e302040b0816313be159c0b389290122045c4c382c30f06055c07880cf011e116422f845515462ab4552864f0c9619b44098a3915160c343ad833723d1023e08b808102c2058c067858f13be159c04889870a261e0c2ed85cd06e6055c1b685d506ca) (ReplayFast.packedGroup 6 0x4d6e28a870ea6b338b49259022a6af066431f535589a241929a9c4d108f54d462208b6296cb00345b24cd98d2a3362668c28319a14d3e26a87ea994b32948e1534d8d1218fa9a5c1d503a645fa904c19924114d2619b809122f7091c0cc917a994b13546525347801e4d12652c7d310fa32929a2c03f26870b84919534189aa0a0c95592670fa245ac06480ff22e94cfe14184d5255d4ce61709338a67b1d7c36d533b8e7a198299cc28119b920be01c8e00827f04fc41753378332062a988c4d508f609fc98853358aae0202999c0391bed4c8e01d8f0ca63715e432c41098266042298bc03b246535be05f8032986730cc95592670fc645ac6b746159112136a17bc3650baa0db417b86148f931f24391531584fe0a0c84f4ca5994a307a989c03b02664c3e98792aa9a4f00ec0998d2725551b1e60184d50d8d4c4643b887f22a220b40c586dd22a52a060068a8096731c5459c530f8fa203222e8c49d14950fbe2e885c908d215641f753078012286a97fc4d5130e45d2976c69525d94bf63b68145027a23ea976c7290db14b7e3948708a57723bc0c552b38db61b4c5fcc2d117f1481690286d881970ec4065487b84fe21ea952c5eb22214a862f59118993f327c2fd85f122414a6e2f285e309e21c3a938c27f16e5495e0068e34a46709fc962521b83e220728f7c3c91875474e2498386883b105c20e51cb8be63a1a8e3c5f321394716007866ca35717ac7394f1f8be617ac78f51a787ee1e1a8cac5f3211511162f985eb224110d6222843506f9464e2a9931ea3131274007824b1b21457e13f915ea30f154c1f9517d81c202da8b6c5f32129379e123811d08ee02dc07080c49b3f192433d4d918c361e3a6c6c5f31fd5360601c8e5493ff203c0c549ed93da151c29d89fe9af300ec61d4d6f8212030411a4d278fca0422525c4d50506292c45c4d1d90fa233a4f6c3f513da0fca682c1ff0cf5340e1a181fe90f321e423e4cff99ee0e2267dc49f19ef16ec23e4ad185c22b4266ec1f122fd329607e847e993f41042f6904298cf17ac8654c5785961cda0a6c5e50299314e0cf8cdc8d8b1b1441f4aa58bea17dc8184897908e3414214486b90d6225a550c5f51549053e5508234829b053c0a6832d0ea130de23f80c901fe08d2618cc31226a17bc87a4c318bda17e48794bff8bee17cc2f5905a97fb17cc2f590a297f7072c11941c9839208ca5fbc3b714192f4e2fb8bd297cf21bc5064bd38bd6412a5e8c5eb1fe52f3e2f585f322692f36007800d1c652f2601c803f1c352f1e2fb85f51c5d2b1e0998ac68dc31b8408b4bc5801600e40ed9156978317cc2fa90fc973710846934b958ede1d425c1c19f09491ff60cf87fd06f12df624e927296cb00dc0014b5d941a46ac9394b5b89a612745be8a0c96ab0b2c1534a358bee28d25a7c5f51c112d062f58e48961712746cf4a81806e470a342c68522fa2a02572d17d04612b8e3df807895c3474c1cf4ad98b461562568c1f124ad05e60df8178958f13640644abb8aa60fd2558c27f155f0674556cced02e128e61dc8a389557002461d4aa9807a470a527c3f7149e0e7a553c3b710ca21641cf8a6b02ad2a962f985eb22052a8e7f182e121752a060cf8a8095432ff44134a9d87e60edc0654a938ede19e2545c19923752a0613f818a94f303840634a69848e05c2533c00314b7219443f872694ab0a041bd4a4589a646b45064a39a46636ca51bd0270346403233ac1a50ce928d62fa85eb206928ce43b9189241603ec0644a2f85064aca516c3b9093a283a515c3b9073d28a61db923302ad288e26983a28eaf134c3ab4a1d89a6464c9394a1ba342063a50cc3f507e214ac1fb8d62942b49949394a0f870e0f3c506c4d30741282e362874a8b8b17142e784f4883b10741be4a078b42488a502c127016127fe203837d085a0fc24fac4c11a6927be1fa83f10b3e15dc2ac49ed886e101a032c05f16ca019218ec26f063a02c24f5c2d10e6d279632f83e500c52786167851b23b125a61e481a512d1277e1dc86fe93a70c4c16e4933863a0c6c499836b063a0c6c051805e93a31ed440149b987e216842ac461b801e186a4cec29f032d264e93980090772465241fc5e50bc620fa4c6c2a124d5261e8c3847a930b0ee44b4412d825a01924bdc97b046525961dc8c3a92b73c1c24e8f0292670194236805e8c530cec17e4407880e18a2490c74106321d9248cc1a50b2123b61fa92eb1949236e3b7874891a717942f186770c8e1d220a7c5a5029d22f66728232917717ac2f285e30b8e1de438986f30e1122de1a48154916305940b180ae8437086c051489f89be0df230bc1710c2e2002449c1130ab521b60f581e305f921a600b8ea0909f14ac426c47d109721d48b0818e8c3745cc8b0889b02e20e1c30d86b890832d3c35d483f8ede1c2a412c29f0481208e2ba857d07e520860cf87ea9027203c419818e8fdb006475047eb850e062c3f4cd5b117118ae2f1862a8fbf14ac98f47db8496454a3ebc1c7031118ae1ec862b06fa168c33b47ad89c212ac24647aba2a246ca3d2c52b07e51e8607080b28f37034c059478b8a9a123a3b5c42f080e0fc23aec0b301c200ca3abc52b235d1c9e1d1842117a60fd2381c387079e350a37fd233070d1be642d889903461882103c3b7040d1bde2a68be3195a)) (q (ReplayFast.packedGroup 6 0x1a8414f860f0e254c2e16e930b056d4eb61478257047923ee35382408b0f161c09746878d0e23ea9d5c585025d098634d82610482144412153a98d3212342fc9390a74f08c44139155022d4e9634b86db0da6148c168873481070184233808315cd4dee2f5937aa74717ac34487658cba1964191857f0ec94e862f383f3091e12442be939f8a2a23b29cec3c324194e6e2ba85150b3e0df29c8d39107292d5e5ab86d8a73311bc32c5397a5d6494c1fa539385ea0cfc08a4d959b2a102438883f4a7230e5c6ca848ea71f127494e4dc3872a0e4c28a8dc2a71b19fc1a182a68f1b17b43c6538980124d8a9c2c49d19fd4e0e13692a2a6cb021c08d4065824e01929b1c27f269603f29a4c3b9033a0dea1f7c46307dd15c63c285708abb1dfc2ae51e3a3c629b2117c781045d4a160079284a6871a7c412416d8bd605b29a0c2d9023516fe29285bea62f499c61d92b189860ec41d752338f26469e8a8828487b30f643e5517d8a56046a67bc1f1007a21ea2ddc0c70b7608c2080c0e124a903f691981d110f50256080809517ee219400492f4812b002407e8cf7020202540098f0f1bcf00ec6f38a1481fb040407e8cf7012a424a67bc00919ed45ee2698a6699ef040497a85d189a6296a18cc18122f605f2080c00902020c6400d85d08d8b04748be45d1812a1b149b29345212e135414185d105c24d0c97f90990d2e124c8b692b08d8b33dc9c9934505c22e8401d92ab22d608d41388d270a56426434e92f9118a1dbc362883f0e92425438a8753093a1ad267bd345270921e618a82f286330c6408080952222445c88a84d505061744889869705c24bfc24985f325610c6643c860f19ee00ec955916b020203bc05c822b08ea445c34e82e11a4e08d429582710ede1d443a487130e160c6428c82f309ea07e42d3867ea3131d7c3a44cf790f204049c44879820221e23bec81319850406080801b0ef9256e1d891a68efb256c01d82e10efa33da4adc1010c1646244ad8101012a004c7848f050ba23c1a8c4d189232b1a5c0c85189807e256c9a0912a92b7040400d895a99a30f240d28dd29417012c018495b807e04046688a0b08ea0b8467b877d12b63b1267bc00319ed334601f80950202282c66891890c1e33ec170877d25e63c1a67dc00319f5379e170877c99a3183c33692f32241282e009810092b7256c2fd8cd8820304049a28a0b007e4d0400a8edf25f20b8443f877d2719282e9a2810119a110ee0cf897882030254505843b268a04042af85f7203930ce2f9901882034d1421d860d23ee005477092f910fe2a54080938c8877282c04a843b268a422480885fb2116127401f8a1a88772e8421d4a0b812a379c61991950abf178c00a85e50abd1df601d92ab22d61f4424981330ef9157e21c876f24c619fc10e81ff06c20d0c19e855f141620fa8cacde7012a4d14844803f23124652362c76f00764aac8b585e51a4e08d429582710d8a1d22619cde702d24c5c00a82e10cda17cc61951a98c1a47da6f3c60723ee2a54336938e946709fc9a4414f89a6000c93388650a560ee461d83f7073a10841f640fd801203f204ac0090129040624e90aa81ff11bc28b83e081fb134c13f80ff1466040407e814e81ff09fc26992ab24ce03fc9194095812a00fc1dc8be68b77091c3d040958012025400d85ba8efb349c3be8de7046532963028c268b774d8c65285bb012a1814613912a994b16ec04a912705c200fc8e1866d1056411411987a5835e4e0a04ac009012a16ec3d29363272103ee26a8ca5268220ac8ba80fb020246a29c8d3450c06309c85652bba2b22c123d2c5bb0f4921e69a290848f4b4d14668443ba68a423a04ac009272e4e4424e85bb012a4aec9a29096812b127495d849d268a00fc170809507ee10ec76f81330f4a21e267bd1a310fe33da9cbc009272212742dd92bb268a423207dcc1f01f64d029c8c5bb00124d8c9c853958be217a29c9d34521314e469a290a8a71f4d148555387a3b2173c0975343807e4d0c84a45bb86b216ea9a3c729069d33fe43f885919fd457e15382c70c8533ee43f885919f516ee2dd9117268e20ac8af9381803642629a3c015270e3c522ddc6af0b754c5e9a3908e8b7716ec00d9381093a4c5a9c0c015271a21fc1709380a71b10e423e938b8a560fd29c0c82d046a09fc770800925f14c5e9c090aa986742ac8318f27001e4c5a2ddc2e1225212749c5908f0012004c785803b234616ec619538b85c209fc11a882b106621f423e852b07e60fdc0048388a713004c780538780762de29c2c0151dad4e0e123923aa70300249a2537f8ebe19829bec28105094dee344863aa6f3134494e53778cb2198c3a4537581c2037a0f9c3b703e54dce2108bd6a6e30edc6a1936f90c221948b58dcba37e372a4c3c4d1130d48268aa9151073e48240c4536d87ea1d0c33b536b893a2e1294ec00f25394da60ec8660a6cf074411a4a9d876e2fdc522885b0a56458454e5365a68a424a07fc7d101fe0322519c4d3146611fa241c3b709062fda958c75f25614d8e01f9340a5631b6c36982470e2a08c495886eca5770b8497f4cd1a11a0b8426a828319a24c4c2958ed5264a42124c3c98708f621dc43f9151105a4aec8a95361876e067c1bd535f84fe30d29aec6bd0cb54aee123822d2575261e268898722ed) (q (ReplayFast.packedGroup 6 0x4fa6937847c91b3144c16187232642236296ecd3509264a343ca52858456176c2e6816102ca4b74942822b123932861e18ca09b6b08ac41483990bb617340b0816509e636d406f52dd9b6a3302942c5f317410bde8fb82f69b6b0dcc1b280170551343e2958114905300640b18165016236d44148d0f097e3584458800f0926059c0b18247002e00446958c91033a4a140b883f7100601844eb8c4e9b6b36d4115837302c2058c1b6836502ca252405888b10926091c13785fd002e006496e84c301be09c41548231105621f423e852b1742045417b52dd8b9a059c0b081630baa11ec43f882d04660b6404081130a561e7c2ab92670582001462752db87aa481a6dac0191b1d25262ed85d513e9247696e82f78b9a0bda449c01909de366a40ac16702c62524026891c803f205400f860f1b6a2e848b288929b6b205400f860f0bca4fb2011c0231b152e7634e928a936705840b28953135e265406089be92a7254c5ce80bd152d254e05f80bb1571007e40a8013003d156e2e6816102c617542ad85550229007e9f7801e9273134c26c8dc4920b4b6c5468d608557182c945401f902a005c40a801b06ca0dcc15585db0b9a13ec6c58cc51a9a4b549f488151b6a059c0b2828309b224144d98953003e1e4a011c0231b5524168aa88c90dda1c541d083b107860d546d540238bb617342ef83990786112c1f386548043059c0b280211272007c4d3402182ce0594011802112094c2e38b85d2a5b72a341e18d70932302f4441481593224fc49f4816702c2058c6c58d31002220540f7808b08424b6c662837302c605946b991e5016235341238493143a49c46d380090966359a40ac9911a62004466293e9261620548a8818d04fe4ffa985c1d927fa36ec0eb82d902c2058c089930aa7fb07a496452db8f3e04549674991a7e24fa40ec836525aa033c6c58d31192e07c496d855b19e226449fe881503ae0b849ffcd731a994ff60f8816702c205948aa9151050a062413893fc932333c469881f102ce05840b28cc502662644493930b1036007c8e1530b99e217342ea836503ae0b6417085f7010235345d0930b0aad4b6e64b8d3103e24b540ec816102c64ffc96d81d6a7ff325c69881f127e2362c1b280cf02ce05840b2881522aa4544142818904e200749fec0df09860e84015802912054fee0b0816302254fe61b6836527c94fde0b0816302294fd630491dca7e34fbc9f8855b266a1a8c30493ec8ab717341b685d506ca156a9f8d3e91ae64fc29f9d15118094fc66a8860902c2058c08a874727d94cd62e6836d0baa0d9499a4d5182c2058c1b68365103235422adc2f90ab602029f7cd7327d14fb694593e8912717340b0816306da17541b282f5112602023fec1f10ff94fa69f4837706da4b440f653eb890202c268dc36d06ee346a9f4c53106da0ddc0f6841b1acd4cd61799334a533002495d528d848e22c246dc69d11b548e61dc92389a1706940d18d0a8477176c0b185d502ca1a6c11d86a725192aae6248c3d18820b84693482984da22c2298c3f7011217542ef837f083e0db41bb81ed02c2058c1b2853110520fac040811527c920a61fa879f155519560b38161105114c6044865507ee2a3400a885d0a620034614c16302ca02c424991a28cab02241bf836d06ee1954327929903da4fa42ed83730bbe4fac301860107c230a29f5c5db06e64a2c31e87330d3e364a94cc37706da07b494c93e982ea22c29f3c1f1031102260f48088a7cb35cc17953d5a3420e0a6c9c5db02c617540b288b1016209b42604a8d87920ee46c94829951a20a44a68075125520a60b38161105102261fb84130caa193c0444c698a560b6404047478b9a05840b185d50aae15543a38112811307646888c690036022294bc2f3010102261bf85db0bbe0f846c583b9011206640d292971b5531a6688837306ee06dc6988c6907620f241dc8dab27aa362a392c4b709760df238fc71f0e4903ae07580b2a7c71a8412053e185aa4f7e10f81bea7b30d0417c4255835a09549ec817ea7bb17bc32053d18be24f4207bc4bf0bf203da663c3c30c42331c1d053db8c1e458a9ecc5e504814f5e1db8956a7ab180c31f45218a42037a9e8d3d124754f4e91e93d19b1206024e9c29f13a64d0a669c52319a52676307899ca79f23949dc85150b4e13ea9e6c51f09194f2e28d852109194f26350914f275e4f1e28c89ea904b1a844124225844a02922bfc5150afe0df29e2c461111f107c2c1865a85cf0b9c46545339092223c299442b873610aa9e1c5f702f90c8619081eca75717f40be405980b24eaa4ffc9d713fd4f0611b93b9015a04623e3c7170792174a164c2c90f8d04b696b837d080e04b29dfc1a307862022314c2c50c512ede3468d0886bb1d7c974874b0b4615d42ab42db919245448aa84d105022edc6a14291899200fc67241a18522095c12041018f6a20cc0198101070d03f60f8803d000a02348e1879701fa203c40d84cf050a06240eb85cb00ee09cc13c81a105c20b6c2cd835d0ff205029dec0af016616040974a5589a229529ddc6030bd11f1e28d87c68ed315d42d1837c83eb001c0ce876902e106c60fa81b1032d042601d8108a43348647a553b98d4e123a9cfc823273d4ede12f80f8a76b15dc1f5855aa7672fac27782a101f24ec605580dea75f) (ReplayFast.packedGroup 6 0x34c40bbc1f102ed008e011816102c60454011817ba7f2020207ac5ff23b9009e0138d730bb600642ef8011004e008c040836506da05840b1811505f21a9464283e706e6005c1bb81bf03fe4bdc48280f5008b01146858d3a81eb05840b18a7b13ee2c4c0bd80f518f105ee0b3816115e229ec037893a81e721841ba88b881bb2be45918075150501160ce81a31a2d009e96e80238022008c022836d06ca009c35380190a9e153417c82451b4605ec06e80f282f7009c00b80230a9a3512079cd1309261a9c2a7836506da153417c824504e20adc12380f31ae6370463e8653191903ce3cf8285101e05ec936854d18e1009e022801702c2059401384c301be0a8400c80f31a6e35042688d2a81e705940b08045004e130c00c80df054209c400b802301e619544378ca709a23242437c79f10dd19560b381630582022432a486f82ca0584261801901be0a84138886f18da0a14481d26d101d21be2688285189e203c405c00513ad19566be84d11ac105ee0b185df08262b9a079c37706ca07fc3cf85cd02ce058c2ea8c9d03e20a14405881702f61564352865501e60b040448d6c8cab363c2ed837302ce0db42ef837706ca075c0ec92d7190a317c1f392d9011a25320bdc5531b9105de04681db128503ce1b9816702c2058c1b6837706ca327462f8cf903e2023448b80f3124d009e1bb8365008a005c0ff80230f3e176c2e6816102ca009c13880df198213c407c817702f6311c002886f1a560ddc1b281ff12a105ee0228017004605942ed85cd02c2009c1388cc101be13c407c837706ca07fc0bb817b0d42059c2ef8959189e07c404689030caa2532481c16706ee0d940ff816512061a841b9802b129606fc49b4959808a005c01181650bb617340b0802704e2330406f84f101f20ddc1b281ff02ee05ec4ac895192a20e8a4acc04504e205942ed85cd02c23304350802306ee0d9400b81ff01f2037c27881770f3e256443291bf03e206246b9819d0346321471b4959947a21920bdc6a10f3e30e464880051476252c650402786ee0d94022801703fe008c3cf8027054203e400c817702f630e4648800511062546210860722ca367c1f8417b8d42176c2ef817b0cab0f843f383e682f70ddc1b281ff0caa05ec2fa894f8c0e45924a5c60123e505ee0bd89048cab059c0b0895116a201bc54b417b8bb6175435789f482ef176c0b381630bbe0b0457392d701120f8468d83eb02ee323432a91650c022412013c37706ca005c0ff80230bb617340b3816102c6177c0b28cc102f60b04030808907d6006406e8d29191a0f8469281f10caa009c4a7417b86ee01141b6817b1ae607b22aac52b24cd05ee0b285db0b9a0584660837706ca005c0ff802302ce058c2aa8c83188e05ec1f580dd011a247e48f894b009a25b20bdc16702c20374547808d02f625c22aac1650bb617340b08cc106ee0d94022801703fe006406e81670aaa324461c8a8f1462252c0e181db12b22f6c63e4a3182ca28c44d68027004a0dea518c1630386076c0238c7d14622f6e2fb9268951f059c0b18a13129e011c59e455582ce05840b181f114262a3c4a78b3d00e2011c4468c4e804701142e6816102c61754011855724be15525a1cd731a29008e00880450d4e00641bb8365002e07fc64b8c85004519160078170808b011432288931a9928f6002800292bb17d433048938a9e154c48e4645808a059c0b18893266a2574160864488f3499423c495d912614ac0228c49000a01146708d5302c6059405880110926321c23e92f910fd224e0228d4d008a15346ae46459a92022696b808925a10bde1608211803e4b5a090c36d06ca15340408d5105e5011600b8019008a34ac0908011192208448d38826842300640228d2b0c8a048602282f702c2059413882811126037a022c373250a0bdc00c9395002e24149f8879f045605841b28165008a130c06f827105522fac24982112386000c4078859070e0482108c211104e191694682308423454400481219a52330c6b840458bbe176c94282f700324e541ef86450b9a0044225801706e60ddc0df890527e21e7c0b3816102c605941d08a3b10c245ac4ae84ef01be2c444b18bdb14862ae41388211008a0484079823492bb005c17b93f104560dcc0b0816306ca05949fe464585ee4fc40b0816302ca4fac1bb836505ee004400b81ff27e24e542ef85db250a00641ef854d120a153c2e6816702c632ac32a93b500c20bdc1158373002e0d941548beb272a0064942890527e215342ef85db07be0db496684b5116209bc0bb8c7102ce058c3228a3d12ba011c5a15395a7e20bdc0b0816302ca4fac00b82f704560dcc1b282a917d6180434f822b06e60db425a88b1272a09ba9fec2a927d74fac06f53f184564b761b6836501024fdc17952859b820bda45ac8b5104d37060b18165096602c26dac4b317d520a620587cc85ef08ac41492851b6a0bdc00b8949116200446e0837306da09bc3008b9d1b91370664e8d370732176c2e6837302ce05840b185df06ee370496c83e7037e068c49d8a7b011a01c462d8b0d0582112a17bd28504564b7417b53ef800e06748ad4985893a261296ec37306da22c44a485fd04dd0bde6da816102c60bdc089811505b214ac96e53eda2e2001c672526f82c60594123926f0f290bde115860705ed)))) (q (q (ReplayFast.packedGroup 6 0xf9c1e180d509262d72096c91d008617f48fb40899b8213d203cc00706e60db41bb8365000a3112033ca0d10c2463c058849324e5010e11d860900ce01e402185310bb617342ef812d01120bcc021800d18e102262ef85db07d60f7c01185cd00f202244ac84f500ce05840b182f3022a1e7c92f8b5100860fdc4a88165151a26cc11b80b709264f523abc1f1004d0fae2ff823b8baa01e40b0816301120bcc4ac925f16a2176c0b2823b0bd217cc66542f380f2224c044417b90061292044c08900860024021806707ee30a2090c3b71875022601f8089020700e462040c387ee468a044c089008501e603380430baa177c044841e8087019c2ef85d50242040c03c80430a5602041b683650186312c4b5889305e5040e01f810319cd01e603385df0baa01e4090c211083d01e603c84212716010a03cc0430a5605840b18079022a010c295817a80f3000c43280430a5602044a8836d06ca040c03c80151ac2220c51184c31ada2394179410398ea010a03ccc8d1a1a04843cb84cf0f1e45cc625895106da05946738103026601e40238173048e4ef2090c0c31acd010e033804318964b5c209801e808700140218d6d0baa177c0338041083e25640908d61002a252c16c8d850a9a0202090cd85008635b42ea85df00ce010420f895919ce00dc2a68d9709862f6c1fa40438baa177c03381210082107c4a884750046176c2e6816702c205943ab80151ac213d4269800500860fd4045879f002607bc00187931a5221948a880270742063401492a880872544269816702c60fac9338a5f008625d23abc121000a048402084750eae339c4a582e11a9224b469a475782c2058c3ab8112824304841088c4a8eaf0b6423a85db02c617540b288b10162091c24984c10f2a098c6a441219896030e209806781862a1c3ab8121230e019c1b6837706ca01043f2852b01024f940f647e5818624046a4800501861f943ab8121230e339c170894a9203030c3f28c8d0eae04848c38ce70076019c0ec896b12960b646b988cb185634323f2d2930241019e06187570242461c673895100ce04cc9498c8c809b013448041c382ce058c0b281051306012c47e40678186059c0b180671212312a081c95125561f9408141219ace030e061800d190e030c006816702c631f43ab81210186003400792d11b26310a061c95106da0ddc48980c30082070c4a48133121207b46c987571ae604824a4c75712262f8c3ab8913230e070c061803512a20d941b6837306ee33e41f883f30a562524269927a92930d941b6837306ee499c67c41c381861d5c489918712a20dcc1b6837706ca070c63c801507e600e45f18ceb0a562d2467c492d8bb60db42ea81650982098c9de41c3818600dc3ab891317c60fc421081c3193a00544fa8d8e8387244c1f88439122625440e184d3252632423a2c69d275e0a7c3a241c392260fcc29580c3006e499a061c75712264b4406192931871030e8c3802307e614ac0618c3d1555030e620803f12a21e4c90587bf0f1e45cc09980230a562aac69386a505b2232c122824704e205c48ab80c30386009403b4913803e329c3ab816102c633c465088191291242648989da820b058c0b2898902ce05944d580471211040e099810318d20412489c16702c2058c48989e3008e24b2489c16702c2058c026804b1225329e69a801f190e124c6538ab58bd62ad2653c037143636aa650c5f326fd321e0b38163003e019c62a4a69a33a29a2638c00f187930ae12391569693134c9334af186da0d94547c2f916a12a1e9688c4a8eaf1d5c6c24a4d89aa499a4edc16702c2058c54389db009224924b5c00b185524160b3816312d62d240238a4c8eaf1d5c6dd484582c605944c1804913551d5e6389293108a003465583f112a205840b18421087220746d18d0712b204543ab8dc8908b4a4c638800d00722a3c0f78cab03e2351430583f1084210e46d18af1108a368c0f789510046176c2e685df06ca1dec27d8de5265613646eb83df076e2412578c95125161a9c3508af09907363c4ac8cea908b1a844ce8c85108931c60448c7098fb003c0308c3c98eb05840b18d0e987b35cc6214c2b9ae63432082c133020a1e5a5edc42111052d4604085cd02c2058c2ea81130ab12be69608232951f0db41b282f502c2058c0898d5d1b0a0db41b282f501021e7c5478b7910564a341194af19272220a547c2e11a0d28c623e839f092630aa4fac00310ca28aa4b6c1a3004d2546011896d187a008c0b3816301124b5c4a88cbc92db008c662802312da31d44588247146232c422089f49463008c5188caf006e22c41238d73196e0b84119926d105528c601188b127ee4fec4ac852b05b23324518926f196d27d6011816702c2022c0f7801303ea32ca4b6c005004627d46b98cb7116200d4123896d195e0b8445e496d93ea35cc4b6889382c2058c449811493eb008c658800b116200d412389f522ad28c6011816102c6497c66a49f58046076c65849718016455a4b6c023198925662a793f692a30b0400f494b8046339c6468d271979250e24980d4926f1ec43c74927a4ba062a48bc4931a2524160b3816112c601bc55c486f8d321232408c4c324cd1956408818c804f1e740c440238046009c00f92d718a9008e0088023004e007c0b3837706ca325c688801703fe) (q (ReplayFast.packedGroup 6 0x1b6a487ca37033a069483749099b8e24161e183c9215d24067a98f5d09a23d5a47fc433020923b62728104804f06740038026916314ec1f9489f8d12196244ace5f05c238a21a9c50106a62252449c6690e9121b6259863e90bb154493593c114a110d62d08575094e10d40828161182d0c5e9d984ef008e044447242f5822a0c5c17a48458072391240ac18d199a03223f8d19900fa124c9b947e58d3a2e523e5c46107b60e4a3cfc48d140e12423cac699096218fa3b4c6a323e51d1e1b482cd277913ce28a84f28e4b02bc058824709264aba31fc63f09191c468de81888def1dac29d81048c87068c2c842618012277a00fc01f04c118fe00f93908c5b007c6e1462b803e1c922bfc01f0afd18a600f939e8bc3007c9cb45df803e23b22edc01f2751173600f93a08aab007c3b44543803e4e6a288c01f0c51141e00f93d289fb007c6ca4485803e4f421ecc01f07b1107600f841c886b007c21a4479803e27b2203c01f0ded0e7600f840686fb007c3154377803e21b21b9c01f253d0db600f91e286cb007c28842fd803e32b217bc01f1b110bce00f919a8583007c283423b803e13f2029c01f00a5070e00f854282cf007c3f84165803e1f2a0b1c01f0e21058600f85e0825b007c9294105803e0df2081c01f05f9022600f85750bc60df43b485a10e2608441d782cb0c5a4c32040c01f0d3e0fd49758491087a227a03cc0091459019e00f805f07e20fd41c5939b075d013600f805f009a0b0202fc40307e101369cd83f48097102c95b4049801a4f5a023c2a12579010e02d92fa80434eac91e85f105760e54327863f0c86180428f86cf05a21cca00fc04302c6059c17b82f30096007c033816102c6013416c804924be35344a880470042470c415816302ca2be450a404d85e6254402584d3008e020429584788097007c033816102c6012440c8da6809336ec00fc0430816007a022c5f919b1008e3079164803f019c0818365003e008c4ac8c96804732440238951193a134c11d852b00f1007e00f812d18b60d94627895109a6011c01085550475007e1b2810300ce010c01185db0b9a059c0b0816306da0ddc00f8959230e08ec27a852b008a012c0f68947084201340448ac513d20124498404d80860aec1d8816702ca0134044805f121902264a884d31b91017e0b18165131601244e4404d808e00844a880bd000621941ce404b808a011c01089511212013403889910095007e02180230bb617342ef801f0896242402f8071011201364a88909009a02f40b38163123d01360b38165020a01340e1436587320bce022852b0475040e033816102c60454949804712a214ac022812d1b4e134c23c404b820a012c422405f82c6241440a804b00922822022c045008f1e7c11d40458042000c081804510fe010c0b181651b824fa46c7404592a20bcc05e87e50036010c0b3837302c2058c1bb801f090a06fc9d5805f008a248c4ec8a75008e3152179c0150fca121400d801f06ee0d940ff82f2890b019c021816102c64b6c08a8c85090a1d1a179c1650086059c1b9816306ee06fc02f93ab008a260447f89a3134a47b402392be8583180c8da42118c1a1c22081c06701de040c1088c830086058c0b382c125c611e2108c06702062564021816302ce0b0400a885d00f20bcc108808d1126019c4a8816702c2058c1b6837702ca497c5a88479168602bc6b981db046e07b44a280bb12490bce03389590086058c0b382c100420dcc1b6837706ca499c62f421180ce256400a804302ce058c160885d00f20234021816302ce0b0400a885d02ca019c010890f0aa6499c03389591b91040e179806702c2058c08182112592206400a802124ce363a081c12d25aa058c0b280b10926040c6d345d5905645d22adc4eb230111e6010926685e704b42ad423ba7ee019a081c02108f101e601092671939019e02180670b9a0db42ea836505f208ec04040678086058c0b380790582040c17985db0046173403384fb004225446cb87951b8a366c2698bdb128e010a3cac2f30bb6008c2e6806709f601e46cb89510086058c0b382c10206008445889390f2922c617985db0046173403384fb00f2365c021816302ce0b0408189511b1e13546c780430042499c29592f68f2b220c210894680f308440218dc100f112261238b7080f3040c03c849300ce12246c54103807e040a244c2f312a224e401092ab231e11ec6d3407986da0d9403c8081234a12242f188b089130bcc2ed80230b9a019c27d80790912362c967895105e6008449c879322aa010c1d083b107291226351848880cf1e541b68365252e010c2e685d50fca019a458d1e100851f960218439128d01e603c80428f2b04b40218af10bea4fd2298c60323e50bce179804307d717d45d042f386da0d940968a8e847737042ac412d9b82010a03cc5cd0baa019e6e085568043010c0b1816705ee00840028067000e310a033c04306e60db41bb83651b8235cc0028c4918be019c0de80790086035424985ef12a2176c1b98c6d0e664c441aa8c4680cf0d941b980431b820db41bb800518be25441ea8c4f0762058c0b2806680f318040964021800a01e40b4823b189e30f400d8c4912a2008c1b9837706ca311c15381bf04fe008211dc04300f20dcc1b6837706ca370462f8c610732010c4a885db0bbe) (ReplayFast.packedGroup 6 0x142428681b90eaa239c47488eb110a116c28784a306fe107c02080cd026e029c02c89ad133627344868071041a026a09bca430bd2263c319813683730b445f68cab131d04ee6928cd504da09ac65085f30ebe196c23586970da60b443558d2b0aee041439785270a3212342f48d310e9634d42ab84130c161a3433393010372040c193833f040a04ec187c56d0ad6298a09dc13b094108165b5899918262b3c60a8b27139e2d2c102830f0b3a0afc675413b910220dc90888eb0eaa2b7409d8c249a6b043c0584d318be61d7c331865a9a57335413585f30ebe196c34b86d305a2330497483411a531a340814d258b8e17cc3af865b0d2e1b4c66a82d10bd2188c9948734846f08dc18991ea9a47183427583ae8243003409049e191f61a9c6898cc50e2618041a242a38ede4f62149c2a30526040a12ec9e10919096612c825d0205346e2a683ec90830b84125884122e1345e20585f5246220a268ac5f50816251c2138d11872e0e4c231862a991b21648ce885122a2062c32282711919343e30183d50bde18ec28f92da9a1b2fc49d2494980121ec48b99161006603844a44d0b886e10b43158c2905820e5a263c75f098d26de5f1854d07ee0fd42109244934326dc06089a0933305640ae89989a0f0ba43a54cf983f219fa678c33513bd06e611381b899db40d40d1900e99d71dfc69f42d78a4e0b5c39a4ce7a01e405c1db901086730ce43b64ce18b92175c27a43cfa49e0f3c5da44038806041266ac6970be64cf2666d1e704be0bdc91a4ccb833e2ab2664c51f068a48b41204301869e4ca48e6830106a13316303870e99831a5c8c4494b8bfe252a02fc42d00bd1bce1368c0127064f8436c43018bd617942f18301279a1bca65ec5ef10d90b9e12d82e6996f124424784e5095a0412659c5fd04be0bdc12049838c120ebc4c183f09227153439047418d321d044894cb18d4632be2fc886c995b178c2f386d899571a743ec85e90c1a0f9a653c5e5158b0edc5628bb4993b10c41f84c978d4e21b22d5c6a310d905562d5815499230e5447fc5e50919119e0cc923c8887110c47f408588ce0212646c247258d321e2c084c0990705740ac84d30f26482c0624c7d84c64b1a371c4d10dc60e8c5eb86b123f50876931867f043a340a63cc25f244924ce131882484df24cc1374a79904e1c949058a7898eb183c5ce4c7184be0cda636c269020531a614193a68dc31c5c26c82830dc1318614f93da98bf0edc6a14c5b8bee492c20981e924b611041f2c3e50cb92b8e0d9817c84ab0a3412a483d8bde1f6217fc5d7242d0b8e01a808d15c61e4a159c2ff045a0acc41e82e28a230c4c2884c558b4211840824c4f8a461cca21ac3d50c0617bc275869f075e4b6c21a84908b771f448b585ba989717c48fa42f7867606040bf82c705ed312628f935a9527180496f4a7186be0dac0ff49d58c0e2a4a418c49314e1189604b883122e916be34f848f091a14d426f8104871712cc8e085e507e60e2c1ca44fd8b5e22ca1c5c38b09fa122a165c2cb0dfa189236dc69b0bf21b640de80b304820b5c06891da8c4b18944ea421b8d4a098c2f9875f09721b6a042c0850435311e925841301052bd6125800b03b62bd2622c219036e0d840ff4c43843207fc1b081be98830b14154835f04dd27d64fa8188987b0a046614c3985a606fa615c40b252530a61c9839508c218aa60bc0b3058a0c725edc0e914112e5659783cf1b650c7618e80b296a3067c1408ced0c892d0e1e48af8961f04540aa811896030f240d2864525ce188257cc28126152bc62f285e309de1c3a562c4c323220e1a555c5f720c52a3e1b5837104dd2a361dc819d250d2a1e1e481a5250d29fe55d918708420fdc9224a77833e191253ac7a310660e7c535838494bf40fc125911a8f23330c2e9880f0d621e42282c42115750b0e0d283c302e21ffc8aa87b311420e8401980310c3e188428282c301ca10043eec9cb0fb918a62f2854f0c52124251bd197117128be2599212945b12d49094a09a45602c24f0c9e1016118a62f2854f0c52123a503c51b016127d603980308107049c04149ed806e001495549e38b421fcc1c8839708c61794225848d0a6a058a373c8e50c524ee2040c3f30d3e2c3c040434d862e036c9d94151869a0542238c5950dcd028e23880a285170ad40c2828a93bf167403a92fc93b7114c69149d98662166c0a249c986961dea4d5c4ad13560e5a4d9c65925e219724d5c5e5196926a624e847b25620e1a4d3c33b05ed269616a810280d31a6403449a386224c624c8c15b0ae64a0498e498f8c6627524c5c3dd240d0c7e1b4831e88ab056422a80711313166c3e245b185ae149c8ec4155867e05520a8c5b102a1260e2be84690209260629382d70e651b9e373876c8c7318e44c089a90182269a4c0c0bb017a2c0231cca7f131e02fc53b442b8b2610aa104c7850411048e2cb80c102450cae31c832b0e6a1a542f986da92eb47cc39e80f0863f0dac18f8323030206da4b5c737037606fc10f8c0092b30c4c19e810292a302d4058801713c1252e3448676929305c41c3824724a925164a385f525ee058441443a7874e118c1f3493987e224c60b083f2925b103411d4925894e14949e585e50729176e25885da924728bc8ba491f8bfe17ac9a6491d8a46118c08249138902))) (q (ReplayFast.packedGroup 6 0x960128be112c22f7c5ec8be516be2adc3c2857300e900962b6802512ce2fa45f98bdd16c22af43c08075866a02f422a40258f0a00944a6895f1256114c19a807512c605742c980bd0f8902fe48d8a47147e290c5248a4100e7117c2c9807280e30374038893b16322c4458a8b0d0ae602fa038c071018211743c089a3132223a44e58401165a164c5904071927e24f4038894081bb27e44fb891513f627f4500859308a2057c1ef40c196522cc45918b350ada02fe2c985708137243447e890b120e01c4488405d80b206f4251805d016101fe03786970cde0642037c75f0d2e1d2c66085f30da63354168805b0e6a175c2e793a517f2196402c806f06c6078c2508553037a107a037c75f0d2e1d2c66085c70b9e33542f986d305a2059c0378413091a155a037ccd500b20c6c03f405b8ebe17cc32c8cd500b20c6c34b86d30e56026c037805b083a01fa02dccd50d2e17cc3af86d305a2016466c86590e56026c03792750636040c3b9874b05de271c660857718aa0cfc4ac8511064e1b7c35585890b3e03b406e805b0246030405f80b90b6102fe28080bf02b615b4092813715de2dfc61680750f0a114c4c441378efe1db447a88f911161fe444e84db0846114c0a28ae8824b2ea46078b670eda1a1c14540c18a020d5c470921110ce121c444876d026e04940ac80c1028a0f7c26d828b08462da2092c78113e62bac0928acc826f1e045d58a27024a2eea091c31b05a2040c19386ab0b6202e4091835711c24844433876d18122b7c5bb80750289048e5ba8add184a33c4603405b86360b4408183270d56048c02d8acf182630445d68a5902b21e044d18213056a0c448f4412382460ad409b876d14ba2dbc60e8c1906220a2c41c815b041104de47988f5100a20e41458a11263a2db2091cbb115362d4c6788ba680b70c6c1688103064e1aac13681ed0082016c0918a1f045e2eba091c0c1056a24bc4f38ad515a6085445240dd81ba2c9c57f8a7d0182048a06ec1370eda23cc47c88050ff20d5c5988b071506037459180c113b104de5998b3b164a2cdc50185010f020496229899082472cac53e8af319e22c7a076ccd50d2e17cc3af86d300b20c6c16886590e56026c03781030ee6335434b85f30ebe1b4c168874b00b20c6c08182ef138e02c204dc405081e04142a38771198101be02c83630d2e17cc3af86d30e56196466a806f0832105408287710e9633042a584a080df1a5c2f9875f0da601bc092874a80e714041ef406f8d2e17cc2f4807300de016410b81e30d2e17cc3af86d30e561b7c32c86ab0dea183437e86fb198204dc22d853f021e3154077841f089a026c6098bed184a0c3c284855c813703b45298a2114c2284c532859b066222ba039c06f00b2078c34b85f30ebe1b4c3958659232a1bd430686fb198204dc22d853f0222043c62a841f15b62b244f48adf15722b74567844d0f0a1664284899080df1a5c2f9875f0da61964261845b024a016434b85f30ebe1b4c90980ef0442087c10b82010e561b7c32c86ab1982081429f854b021e041462a8165089a01bc37e85e880df143c280812300de050404d833308e223cc47b880510e20d5c5608a91159624d4039842a80df14040ac859701820f7c5d18b0717522d645dc8955073601bc30c89da82471404091809b02b2165c1ef8ba916b233c45df409b81362772091c12302820ccc23885950a0223cc47a88051116136c1ab8ac107362b2a1abc56b0ea9050657780ed13e5048e28081590b2e0cc41ef8141017e219c2b6812306ae211a287c50f0b2e149c060833102821fdc3fc883911f211c4595828b16dd149e50f80ed175d143e4f380ed15a90f7e3c0856b07bd116e02c81e306c61a5c2f9875f0da621e4689916508b61bd466044a38b9e175c20f4137826e11a49cc44a184c621e222dc5770aae172420f43df909220143aa43398696014a135c75f0d2e088c0b38103041b1ddc3a542058ebe1a5c3a58cc10aee16940888556837315dc2cf8104826f148c1ef40598be61d7c32d86970da6016431191f280b301642f9875f0d2e1b4c66a82d117421cd205fca5714e627c450b8a250666277a02cc6970be61d7c3698ca1017e33043a5805908ea196c23585270b8e15dc09b85570826282205fc5f30ebe196c34b86d319aa0b4405f413b80122a1a02cc5f30d2e01642f441378a96043c0828527016102fe3bb868d04d6040a02cc75f0d2e0164698874a80b31a5c2f9875f0da6196c311805926520b5a02cc05909861a5c2468cd504da098c18985f30ebe1b4c32d862319420b44123813706820bbc19f93290cca3304686860b0e6a15dc0de85c70aae104c980833b0986037c05f8f671e8a3e3c7c98f5716a23dc209bccd506261a5c2f9875f0da6196c1688d28817f13fc29180be819b15dc2d0920e817f033406080bf132e26544bf8071133d033642b809b0b2e02f44d089af136226d43bf84511321026e54c8a97153e01c62c984510f02264202cc5f30ebe196c34b86d319aa0b44135813b09fe016466092e90682040c34981250e69016609d85b90b6a13fc66a826b194217cc3af865b08d61a5c36982d10d5615dc08285a30b4a167c02c8c13159e30543aa85e911c2188c90887350dbe0ce202cc46b09fe15dc08285470b3e16942a58c550b7a16e416886970d56) (q (ReplayFast.packedGroup 6 0x216c1d08e450986365a3bfc00f093a36423aac1570eaa17cc138800f033e17943bf82411cb6394c1db875b0ffe21440b88b0b040a395c3588da5194d1dfe007819f048e19143ff88030eb6394c73c926b0ee7136c8e1475ba2a206240f788a122aa178c1db839f0c3e108457b475584e21402397c5e50482091418986130bc60a8c6db4675a4d639b2280c19f02ae179400385f51ca20904123915b02e21ffc8a881d30311113e41684c8839f2b0c68e88b882af055c0048157000e2f1a0abc72f02ae1bd412585eb0cea17d42278e41033e05c43ff8803100245448b591710312073c8e1444f82ae1bd439785eb0cea17d420e844f002637ca227caa91005055e0ab85eb0cea1cbc3aa875b0be61dcc7258013007a37f20abc7550be617ac33a872f0eb61dcc72580030f1e21943d880170036384c73a8bb5076e06946b7413990b221941db839f0742055c1028593089e04e42b4850110d51dce13f8e13003239d41db8773033e200c40787d702dd1dce53a8e7e8eb717ac33a87550be61d6c725872f033e062c4038771879225223b6c4c3232208123adc7550bd619d42f9801b1cea3a4c73f8a7f1c4a00fc17092c48eab17ac33a872f034a1d523abce050032390a3aac72f049605c4401824b08be3032397c5eb0cea1cbc5e34735803638c2397c5e30bca4a2c2f98e390e5e38ac39a801b1c6238cc4db8e3c8e6b0f242f985e30bca4a2c71c8e350d6612748b087351c621e3c2f185e52516005401e8dec8e6b0f2437f8421143238ca397c3c90bca178c0d18af91c761cac40788a903161884138827f0e2a380c94d870f15e238c4261936b1c691cae1e485e50f4620cc0c786b3092638d4653848d09d638c238fc1cb22ad1bf60e68b048df707c43fd46f7a2aa2ed237ac5f30bea39a2159c26305651b6e1dc936a8da718a44a746cd880e3a3a349c4d114b51a3e56185b48d0f04cc26980c88ceb19d473e85f51cce18542da882d1056003c9c28e850c52388c01f91c28ceb19d42fa8e670c2a003c8ce85b50cda388c73e8629270a16f233ac5b50c2a092c11985f51cce072c8cf41c9801e467441680030392467a333c24b007a4aac8ab916b17f5157e70880151bf600f42af801b1c91157e00a8dfb03e2060c30a800f2386203c6018e8d0abe3a3a320c5530235189e00b8e108c470c043b7926309be234c34581c28c2b17942f185eb251638da2dec5eb1d090ca62f58e5885731ae419482b90e3d0c2e35c86b506161d6a2dcc7810f061ad22dac445179d16c60ed92ba888b16d478f8bff1542003c2228bfd0b3706742b544458b36006c222459b8b3621644328bff0b622a822dac59b10b221945ff8aa1002a11142d8c3b90b4b293c3c3459b97fe2a84007919d237e166c5fe8b05033a06240e280028b37166c0098f1e8b4346fc8ce85e50c8a1c740c5459b97fe2a840078d6a8b2f17942f180f90542155a2cac4d5110d146e28d81b888db0b344ac409f88da027a2c4c5e5048e34043c8457388264a4a2b8c6c9083915b61e48dd28ad700f43ab455d8bee17ac82045578ede0d445d083390e150a3e146810284af0b9c0818257051e48d229fc421075d149e97583f3081e0412288c0052559143e411851d0a0f10fc08244ff8d621bb226dc03f0072387a251c40d2525128621e8104890f24dc0194471807a3b9a22fc1d5039a2bb222ec7cf22e9116e26a828301910ac6158833e88ab1f941a8834f05de2d52229c8c9231e22b2226c28107ad02ae2fe80ab04ca476c1ca425d84ba02d2215c53502091076125833e880318248ca43df8786068c450828887af001c557437d8d1e1e621b2c51d0aa90d766fc81db1d910d5e12182f727c505762f8825f18f24ae49f1815d03010d2e320846f07c10cfe0d2800702e10ce636693c681131794044433586ba0092199c4b916ad036e06d88fa866310e44c143278d3e3312188c00912c90b8e00282e2861f0b544b542d7853e4f2215ac5e726d90ace25f86da8517151c37b40eb84ca03aa135c5fd0a0d00a61668028845f153c1c542218d2a2a4a10ac6a30f15084e2f787ca841b09b41b242098bea4632102c00f070d08062ff937a81ef098c07b41b18b424ed20b2c6050361057e2f692ec82bb0b1c4d3415b8aee31520acc579124105460038674828b0f5c1be41418bd21af432c40db8022344c06d93b0826f49740c4412599c2150a091d1550742454490580c70056062a088c5a70b5219da076c76f1b6d037628a8a0681830ee451d40bf88822aea04dc329056501fe007936280eb240403a908d09a6427a03ac4d509b2421a039cf9305023d9a038c00f151901760e18c3e80b3185442340258d2e17cc01280590cca17a202cc059004a17cc66a831b0d2e1d7c36982d10446040c0388341198201bc135805d0d2e17cc3af86d3004a188c61340718ebe1a5c106406f86960cf43a5405d8cfe181c39a8bf90b9e171c18d826d091a07b49258556804b1a5c642802480b7169419f811102a5014e2f986970c4e17a2021c33d00a500963af85f30cb2335402c86970da60b44355805b0e6a0b5c5fc93a50bae13fc037833900fe01742098abb138e010c01291fd00e100a610f9226804b271c012802b0052026a012c9c7004a026c4de89c5137e27044dd815f00e500960ae89c7017e00940a8801124b1) (ReplayFast.packedGroup 6 0x135441083ce8b23001c2f285d30c4209c44558a690481155600c806c8a03056424e85f50be602f403685910a0215522c8c49d0b2202f20acc159017a1e148e58e89001e1c5c1e481a5160218841238101115116f644c9173079206940a8859082b302f40d28158879f006c7204159817a01b42de80190bea17cc2f2862702b209c41208247053a1c5c1e78b011c810f3e05e87170bca09c4120824700da00641438b01169d0a7670982871c950566313806d053a02f41e785bd0bca123c26180190bea17cc3a286f51c26392c8d9880f100e20cc8b988990eaa1e1c1fb81588eab0f2437a47458e2e22e446388d1113246fc310818b07923902313c01b00d916f600d85f51cd6003c726819f002a15ac6ff45898316091c2afc27111f50f3e249829d098601b400c85f50be602f41e7819f0a02157c37a8e13102646ca2afc0bd1042190c5a743cf80da0f3c2aac01b1c990f3e03684930be60f3c00d8e4a879f02f42fa806d00362464720429d80da17d42f980bd1a26006c249829d079d14067358e91001e10b61e4858912d10f3e7318e7f1c8a190c740429d8bca124468985750a820a74082842d0a010a762558d128273127426a92ac817b17ac03680bd0032384205ec5eb053a01b405c855f1cf901b605e806d027216f414e800f235616d414e849d0bd6189c50e8421143239f214ec5eb0bea399a09cc06d017a0a741e781390f0a155400b8b4f09a61d1414f85f51cd51d162aa85e50482091c383c33f0adf23345cf4139879e01b405e85f3076e04e474380171c262fdc26bc85b034a252209cc3cf053a01b405e81570bca135c72b8c5d18b23a2414f8241048e0cfc8ce813889af0edc309849d16b6135c00b8e0689af179400b8e15053e09041238744879f0a7403680bd02ae17947298e771ce217cc2fa829f1cea3984120849d048e25a214ec06d017a055c14e8e531ce217cc2fa80171cea39847058717093a13548e4887710ea23248b986ed04e21dca14ec06d053a1bd43c28717078b134430d429d80da02f42f9800f076e0a7418580170e0e383a185c49d26f10a761db8e87002e134470983cf148a0fdc29583f31cfd01b605e81570bca01b43aa85f3001e0a742da8e5b1cea3a441db80171c26136426583cf12ae200c45483f70926123c0d28159801e17940b892790c3e091c0ec86810486056432f429d8eaa01b405e829d1cee17ac7468c6f18d6003c09c80131bfe4be471386291d010a762f58755017a055c18586270e2e0f1472983b7053a132e2f287a310661db41d043c5802e382c1db83c50f4620cc1d082050986245a1e2c3b7088d0c2e2f58755001e02f41858e7309b2004c6fd83b9007a28ea185c7550e2e0c2c26c83b7176a216c44c824e86171c5c3aa800f02ae31446268e530f16000c8e188d10f1e200c3b982711172130c26b84cb1a26124c8d1916111361ad4102856f078a2124402830a8f17136c3148e6e8f031a3433c47738bca0904123833e8eab01b405e86f5002e2d3c2f585f51cc2399c73587078e2e136430dc1a5198d01b6036861b0bea398230dc0bd00da155400993430dea1aac00b8b4f048e0a7c2f585f507c60b5c733832d034a0cfc1e180070ffe45543d983a10066130c4a9455582ae17d472843298a9a3952036c61b001e0dfc0ab85550652394c48281a5031e1bfc42887b3114200c430f930700da04d22aac0bd2686274c2aa823f0e0d1d164b48e108e0f179405e829f048a17cc9ec85eb05ad1b364e98481275e1d149ec4555817a4d0c2aa80ad053e17942f18c49002617cc00b85eb05ae27ac19687070e1d186e24985558bca123424785f3017a17ac1d18555053e4d0c4e9824505ae0a8c08789508aab055c72f43a382ae085411f8e54817b02f430d86cd02ae38fc2fa85f31c960e8c7238e431c820edc2aa8e4d0e2e093c2f288a9114e20cc1ba8a37040915560ab8e3f0be617940d086130eaa124c25587370aa91d563c08e4e8aab055c71f85f51c820edc00785e50bc6081437f885122aa2ed42618d1309221c2425585550842140472243a39c82003c72183b7093a283c702861302d206ec1f181a50b222bf41508e4c817b1b3430d8157017a394c8c1880f0bea3984007819f0bca201c8b98645048e090c73c82f10ee502f6366861b2306203c3d18833074602f40078ca6817b0e8c366861b2306201c44c880f0f46067c0ab86f50bea39445cf80bd1cd61c5c1e18620817b067c8c185f50986344c25585e509221aac40787b50c2605a42f181a10e6e1c3c1508e0903760f8c1eb83c3000e00cc12380bd0486326c53d4501880a0fc21d1c61b0d9a1d543c29183101e21f43d185f50a020e8c23f84210a560fd473145018c361b343aa81571ca21e1426984d1169e14041508e6a8f0b17d47324755a306201c44c9173101e20cc8df819f0be60edc32282050c3e18843c286b118ca04e2366cb410bd639f42f585f51cce1d5436685b50b7a1dfe24e800f19f51d562f585f51cce003c2da815706521d542de9385033a16823aac5eb0c5200fc711461b8c362d043aa85eb1d1e101c73e47558bd617d413885e502ae0ca412085b50b7a399c7398247093a194a30dc27102ae1d5471f8e430be617d47258e411c9e1794120824724d6386401f877f1c8e186c2498781842a391230dc3b70c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c30485590cea16fc06e867f0ef60d840df817d0166002412386f5085a04ec84d8f1702ee414a09dc3c91bb604ec37b885120ae1eac80a40dd88720fc433a80a10c92473c325864f056a0fdc00c801b03721a0c0f7845901ba3d5c7c787fb001225cc6ed40dd898610e41f880a10c9e0ad492583f7003606e4341801501ba00241e48ddb10a21ecc8a887fb1a3e391c84f8cd10c3a4054600909c81bb426c8a08e851e2e00240468c03006a037222cc015116e182421c85bf01421a3415a924b03721a0c03383af0762148c22c86ef1a06310c175823d02fa091c00486f50c721bdc84d819d20a51bde1c281a510a23b2480a91510df51bd67c7813b1e89116635486d7048e3004216845920b110b6742813b1c69028603384390c1219ec050842d13911bbe3bd81ff0cfd06e621c86ef0dea1bdc02f81b907a610ac1fa46f78032019c7bb442b8a8210aa0dcc4390c120ebc26e83f503720fc237ac6ef00ce00647ca46ef8872182400a924b056a1a0c2aa840b080a3bdc73290fb0dde006c1d7907b07620fa4002808d0346148c4938271050e09fc87f916321651bbe2aa8439080a1bbc0dc83f48ddf0054341855508163bdc21c924b1cca00d415a90fb07ee138c00d90ff20f60a1c6618005011a037640787bd00a2047406e4675881e19d2341c683087222cc925860907ea0fc42a08535080a04142df8a088d0710e4304922107ea0fc441185410ceb1014082466b850e46cc6ad86ee8c3b232445087170dd218743b386810141191600292668c4f499c30ac005000e38ba033c4392496019a308c03d007e3ac22e0c03d007e3aaa2d8cee303e2419a23cc1a30c3d019e304843908f200642d48abb00ce0fd429d8a088b530b3c2e0459195c6040a2c2c19d0c8911e621c860908f20da403380b30b7e00648ec455588720fc2033c6090872019a23cc4390c1211e4033d221080e019c41184010981148600385b088f310e455d80b3016a16fc23c812f260216141f6445983b625ba15ac4390bd62d8c4a58689085a11644e482b5239d116621c894b085a17ac1fa83f1239e0f643788200885b10e42d183f4879f3dfc24e8f7a874714542904329941a2ef4939429d826607c440a4157904614740824135807637ba072c1331be902f624e8611158501b6036806b178e17942f1928b017638d424e80bd026a38c42698e03002e0394715413582ae01ac2f185e5251604d20abc06b0c2a178c2f2928b017638d45e3806d093a213a05ec06b178e01b42f185e5251602ec71a849d0c2a212c56140bb80d6178c2f2928b017a38ac05d8734826b477c71940bb8bc61794945806b017a38ac05d829d0a2a055c7168017026a0e041cc93cf09f616a44698e3c853b01ac7198d971c7902ee03581351c76055c71680171c0601b45e385f30c2a17ac2f2848d091e4a0c39a859f09861c5c2f28399076e2ed427d88612796145c1ba89c3117202ec1388abf1936091209ac06b02ae38b45e386150bd6006c9a18e31026a0e8c71e413589260d140c78c6110a2130c37b40bd82ae01ac2f185e5251638b405e8e03026a38ec008834c826b01ac5e386150bc6179494580bd1c06006471883b700da1c5c09a8493091a130c37c8bb4826b01ac0368bc70c86185205ec06b0bc61794945806d178e185405e8e3b026a124c321429b850e1364079c0f3176904d6035806d0c2a179424684c30213068c3f540bd82ae01ac2f185e5251638b45e38615017a38c41db829d091a123c261852b176a217c3f181091bda38cc2f2848d09ce16bc2028c9c8213178c2f2928b05360b640848134853717940d084c30bc6090c122825b04e20a6c3828655020607bc3c0429d8bc61794945806b017a38c424980e4826b385c3148e3281cb01ac5e386150346063c3ad8850817b01ac30a81571c5a01b42f98bc70bd617942f184eb1a2600240d1872b101e0684255818b0e6e19aa036c06b0be617942f1928b1c7101ae0ab806d017a17cc03586f51cb617cc00d8e4b033e003c0728271079e062a072c5f30036392c0cf800f0bca0904123864522b61ffc8a881d306f101ae07280bd00da055c14e801b00d617d4720819f0bca001c0d0813504e20f3c66141358bea17cc33a872e80d701b405e80e502ae0a7400c801b0732003c22c806b0eae383c2758d13092610b2035c06d017a03940ab829d08b2155419488ab0a02067c00783c9031e187c0a887ff22e61ecc8a8803106f21e3c0358134865346748df83288aab02e4007801b0bca391c99384eb002a344c6f78493031e25a442c824703424be412191e5021e3862280c85110b245448ce832888b312741e481a5260e07342ec43298bca067c8c1871d0c890a762fa8e51053a003c1e481a50bb217d4728818f22c207343c7429d8bca124c24e86831cad03962fa85f3017a055c2f280e51cb6394472e829d1cae2464249848f0652397a14ece511cb6127448c40e5817a0694072415990b21aca072c5f3017a01b40ab85e502b21bd4748800f0792006c72585910e361c6414e80b90a0209c4120824702e204ec3ff87b322a22284018803306f2187c22c80e50fba1fba280c3c9001e330c4bc8aad101e0c1c3da825100664c8441a429d8be6392c37a800f1c260a748d983cf92f2203c0e68c0c82b305642fa80bd00da140473585551c12) (ReplayFast.packedGroup 6 0x13742fc84b107b20e0c082450180361bd47f88fbd0a021cd239bc25f056d1cd67f987351f9a01a47fa80191e6209fc00483c919861e4457247359a26124c00a8eb50e0307c438d45018c123ef47f884ed1e6213ac7fb84c30dea3fcc28092e5021304247fa45018a023f347d586f51fe63fc400d8fbd0e021cbe0348ff50d0a1cae00c8f308e033ef427687008e37063c4b987fa8a0318247d5801b1fe2006479886a70dea3fcc7de85e90a021c6c7fa872b091a124c0c7472b898613ac4108ff68e373fc435381908e33066495c46f59fe21bd47e687098d4e3212382cbd127751bd67f886f50def1a8c7fc46f58dea3eac2f893ba8deb3fc437a86f719523f6237bc4ed0dee1c0600793631e611bd637a824b00323cc437b86f9800e2ac237bc01b1f791bd67f882f780d23fd215bc8fb05ee0ada377c5ed27751b5e2598fd88d8712c47fa46838ede252a338c20112961c5446e464b86ea4812322c6070ede0d3c28f85868c73062c1db86708c5f0f0c1e48e608c5b076c00587fc8c4f0a0413f8f8a85eb0bd408d4143821602c209ec873027a050a124c783049609243e4461d8786218c3fd45c98c16061a19cc62f067117160088eb48b5f07a455a45878e12315c3894507864a161a250c69f0b5e1504247443187da0f4e21784a0871f11944a341638bf212c427b8163071d0ea62e284b302c60e42078c5f504124bdc078865c874b10c428340f1864603c2198c5c507a612cc27284ed07220e5c1e883a50752179465b83310209171625988ff072d0abe1e982ae81bb172406e45c3a33a0cfa21bc535135510b61f883f3085e10aa1e9c4a707a60e42157c05f085a10ac21b82ae8b7f12cc95b45a98036443a2cfc46b091612342a285e50706487c082457d89663242235c57708d515562f18c968a7b129c21545379fde0b8486344e38966122a23cc3dd185111ae2be848a88b3178c2f3886c885b017c21583ec875b0eb403e44038b8a103403e83f302c604941c843ef820a208c2d743318af60cc21ecc5f90d324acc2bc8890875717e4050438387a20e521c0c2d117a90d960cc93828593180c61342c58812100a160c67507e108a63018768844b1a8c29b8cb4814b0294112822906e2308a15ac40b0bea344492542af9356041211cc5610a65061e34c819082af17f42d5410d8bea16aa065c6a3020a070c274849081431a7c43640678a9e173202ac019005310e4925843907ea10e4014805500be17e4033859f0c5a0b041f840678872182400a83af081624e202ac0290a56032c0288067087218242aa801b0aee01541d782c908d215240ab810507b217cc994852301421a34327864b0dae34f40be8615221a39b47bb84d50072499a02ac01500a2032c29584390aaa130c02a801b0aee167c1b28029007a130c29584050a8602cc136862680ab37cc01c86448053014423a8067087200a44f78439128e0b22014c52b00a211d421c8609002a152429e801b07e20d9420585c30162043c08682b50c1210e402884750816170c00a83650162047405980cb00ce0e041d581870bd208e402a8029176e34f211cc2c5054e08e49c6418787ee192403681870cf501567bb83f70c720abc0c38d9f00a90abe72081a31ccd01567bb83f7030e0154327867a80ab015431c42a78e0248ba02ac039033200140be878f19da1ee40ed8054830f00e462180051eee1e4c3c791510f7201540ec81db030e4f0c676418783de18e413882c50686061c15782a718f2403a1c0c6090872014423a840b0b8600541b280b3075e19d426180cb00a211d40338609002a138c05086490bd21aa412f8615070200f4933438198163bec7698ef91dfa208476143658c1216fc8ec810506c20dc42358d04866302d42d480b0819710e41f883f707ea14ac00d8051002a0cc40658365249a00e46f78de91bfa4e2400f8df086cb0024028843907e20fdc1fa852b0c124c5a198c01b00ce00540658e011da23b8401c81db2531032e004843907ea14ac1f880510c1200f46b58859019620441d74313892616ea164c05108ea019c21c8609075e0fbc1fa83f10aee156415a80dc8373097c9f14051887201441fa41778d42091412082a313d61c2a09dc2450626090204fc00f24ad01460dc868306fe019c21c8609002a006c00c83f107ee15dc0288493244213040bb82c90d5e17b41c080a10bd20ebc198846b0d860ec41b286370a9205fc33f800903de0e0c09d809e85930144304843924420fc48f883af0b3e19d20bbc43907e2019c304878d0d36235c13191f104820ebc16489ef021e02ba09dc85902763a8c97c8f3282771e1c4289151027635e478e413b9f7e3f3c0ce827f030d027e7648d791f59014621c83f107ee006400d81b90d060dfc304801524960ad420280dd0cea027c27183af076201447ab8ea31c1e3e3c0d1808d001237346ed40518c1210e41f881b906fe0ad420280dd0cea027c27183af076216fc92583f70d06005409d81b908720fc41fb801b0d0618240048ddb10a24544450817700a2347c1f4c7fb160611e20bbc06d1c8e253c661827f1cad01460048ddb10a61eec01a808d00a20474058413b9d0a3c5c0048035011a0e1442980b10f76047402840dd8b8e167c1f483ae813f10e41f880a10c9e192434680152496027c15a857707ee006400d81b90d06)) (q (ReplayFast.packedGroup 6 0x470a02bc19d0066002402b8f3109aa0a1c8d9866b07ae25e440783070fa621f460f80c723922b0c23f859d01c6126409f825080af00cc02b8ff501fe0a3e00c8fe481ff0ee418540579f9a1a6c02b8fe50c12064202bc03309a21162019c0ff1fe2015c34f803300d2123425591b7051e178c2c385a30c8a488a147cff1259a015a07fcff101fe015c084c69f01b717c433940579fe2015c07f85fd0b563fe202bc28f1fee00cc02b8fe51fe23f641dc80db02123fcc14b8f310dc20bda14bc01701b5042602b8fe507720a3c07f80171e621e9463440db9fb23fdc14780331fe23ef414081091fe6036c3be8ff5092621ba084cfd902120a3c7fb8fbd00ae3f941dc800901fe3fc41aa849309560e1c4289151237606642ff829686ab3fc40198ccf1ff10a5e2f8923b04ca1ccc14b428f81fe3fc47e6820f8bee1cda06dc0571fca0f0c06d930a81ff3fc407f869f0066123424983551fe6083c7d580331fe201a42598ff51fb2092c4b4420f81fe3eac01980571fca3fc47e68d1311ca124c1478fbd069609c41aa8ff3033e12cc1078fd886ab3fc42f680fe8697239468989e10b461dbc911428f853e1b3416e40ff9f560a3c7fb81091fea015c7f280ff056f001c125828309b230846348617104e00ac36040ff9e62005c07f4297869618f2147c0ff1f563fdc7f880331f9a344c36b800700ae3f947f880331f9a344c24983b912ae13642aa40ff9fee3eac07f8fbc841f003c31c41099fe200cc03440ff80ae3f940198ff1033a036c0c5880f106604247e68d1301fe124c7f9877d07863f6498586c2821300cc7f880690e8a3fd207fc03300ae3f947f886a71a26124c26e80f38772081206dc0331fe209c414382811e62036c7e6403382123fcc02b8fe5051e3f347f880ff09de3cc4079860f0d3e083c01984c3173e216c43091610bd216ec2fe8493031e3f62147c0ff01e60a7c15b40ff8066130c02b8fe51fee0eac7fa80ff1fe622e446787a3173d03fe10780ff1fb217f41d58ff7006603cc02b8fe50c0a06bc1ad8017247a36fc7988247070218f41aa822307620a3c9d38fcc851f03cc15b8297051d03fe1d58ff506fe3fdc107803301e6130c02b8fe500120ee4597895710c2124c1ba88b90e5e3fcc2f880fe87573fc41d585db1fb10eae1bf820f0bf63fc434c80571fca3fdc01980f309862cbc42d886122c245ac1ba83ab0dda1c5407f8ff3168a063a07fc605035e18f407f83548757083c00f8fcc841f03cc26180571fca3fc47d581091fe6083c1d58ff50e0e091c12593431f990eae7f8820f0db20eac7ec46d980ae3f947f8820f0d3e04247f98fab09861b6213ac5f304f5083e7d581091fe600cc2618ff704ea3f641078ff51172234441686f517863f3237ac0f31fe2144e35384b18c164782107c275041d09ee30d8b390e0d09d62618fab02123fcc7fb80571fca3fc430d87171fea1a6436c410981e618143098ff10dee1cd2019c03304e20adc7e680f31fe218fc7fb869f0c1e4a2a019c271056e3f3426180571fca3eac13a8ff5049612c40198fd91fe217bc08480f304e20adc31f8fcc84eb00cc107cfd90bb63fc2019cfab0dea3fcc3aa80571fca0edc0078271056e3f342618ff119de1b7c2778f31176a09ec13a885b0f6245cc44c81a50c361c1c0198b090c3e144c10782488eab09c415b8fcd01e618fc7fb46d9876e003c30d870712ae1c5412384930be61b6237ac271056e3f3407986130c7e3fdc5e88ff10d3e47d231fc2830aab005c79842b79fe223ec12f8fab1fe223ec12384c300ae3f9415b84b18e0e3fca15bcff10d4e03cc30986050e6903ce2618ff11f7a12c47f9855501e63f3415b8fd90c7e3eac2fe86f51fea042402b8fe51fe222e446787a309662d1a37ac2b71fb2130c7de84b11fe615540798fcd0c7e3eac2fe87951fe118fe02b8fe5033e460c1bd880d076245ac0de8bc31fe90ade0798fcd0aaa12c47f980571fca3ef426183b7176a1954430916b26cd03ce2aa84b11fe63ef426182b71f563fc40798ff70d4e097c2fb8356856f130c7de84b11fe6155402b8fe5033e0f0c1bd40f39fe21a9c02b8fe50dea3eac00f8ff501e622e47ec88c70bfa226c31f82b709262e3a37acff10d4e015c7f2936123063f644068375117232bc7fa45559f7a3fc413886f51f9a23ec12f80571fca130c7de84b11fe609c47f886f51f9a23ec3aa8fd90aaa3fc43ad8ff7096209c47de86f51f9a23ec2618ff300ae3f943aa8fd90edb17d48b2475b898612c47f982711fe23ef437a8fcd00ae3f947d58c7d1fea1d5e38b861a8eab091c5da885b22e629dc12f8faa8e8b092c1eb44b189623fc42f88c891ff11bd6140827f1fee13bc79844b189621bd47fb473597a217a237acff10bdb1a7c64244b19f7a17b425886f48e5f26041c080b28deb3fd47d58fcd049611322f6c7091fe1140659788cd0b0912c62ff84b089db007c7d544e584da057a26eccbd1fb112c62f688e31fe111669a483d984e231f202bc01b00ad04260508ff680af14047ec8ff108b23fc437a85011fb23ef40848ff30bb63fd402b85fd07b23f3425892cb1fed12c657c83b10af90f662fe86a70bd1015e37a8ff31fe214047ec8fbd02123eac02b872f1f99015e7f885011fb21bd402b810989d63fdc2768f3109863fcc08484eb09ca) (q (ReplayFast.packedGroup 6 0x1dbc0c5818904e207bc1a88b9b0cfd137620d92b689af176c275869f264e123425384d724450d2e350834b0276137c0bb44d78b46161a266d3a3248d0376275869f264e1e7c06e848c88770b6421d40dd81ba488a071c24701c6342224ac24712f5120e249849d004a3ec2232c1ef13a9070e323846503861d2222cc69d0c4510ee123922487af163c67543cd80323f2a1e5d2070402247c25b8c9286b735543d48d0f19250cbe268829685872d8c924932a856f1a6c0c8427583b2247c4ad8ab481c707648cf4057831a062c0f78199265605b43b387150dd500ce02b860b056e015c7fc8c75056e015c7fb82c31fb217f412985e91fea1a947e680e31fca00cc7f983c30dc21552019cff905863f640718fe5056e17f40198ff709a217a43528fcd00ae2e2c0d7835b002e48f413a89c701561c92161c0331fee0adc02b82c31fe6038c7f281f3092612747fa85fb0d2e2dea161c0570066006c6138fe5002e0b0c7fa42b7865e015c7fc82b7057b17d494a42b787963fd415b8ff31fee1c5c7d582bd00650ade19785ef056e1f647fc42b79f560cbc02b860507963fd47fb80e31fca3fe45fa8fcd056e15521e5cff900ae0cbc1e2c60b04a50eae25f8024865f3f641978ff50066038c7f2805700f21552197c32f00ae0e0630792f2865f0cbc7fb436589260092197cfd9065e3eaa1aac2830b762182197c0570066006c7f2832f01fe3fd2197c03300ae006c7f2832f1fe60edc26b8248865f015c3028c271ff10c2e2fe83731a122dc217bc26d180212fc3d742c380f23cc215ec0e3078a3f9214bc41b171509d631f80568493134459740e38036015a06dc91f19a605b202bcff900ae036c2fe8ba101c507d63bc932a83731a846598c7881b73eac7de8033000e07d479880db1fe64d8c7e681b91fea09247f283c309a62d7430d86b10e0d092607180570c1a1db206dc1f51e623ef47d580e301b63f343578ff504961be20facfab04923f347de819d03ea3fcc13a8ff50ae210743ff915103a2062213ac0570bf206f425f839708d200641f385cf0a4a106c50441f5800e3ef40ce80e30d5e3fd4125817103ea20048b581d1046509267d580e301f2091c35080b9000e09247f9801905863f92124c0e30fce015a0afcda91a85038e0198ff71f7a015c6778cf302be09247fa80e31f9a0a041018fe504ea3fcc61e8af90e2e203c403880d07620f2c1e6887d113645ac1ba80d522ee22e43758493065e133423e86b50aca2aca101c5fd26de080a147c4d1078636a45cf40e381c6015c12f923d16e2087c0df836106d20b1c91b823c81c73ef4019805704ea3f94268871901c63cc41438123101221dc1d8894308f5038e02b825f257206d45b883730532038a13ac0571f7a00cc96d80190926005479886c703e23ad2124c0570bfa3ef40dc8fcd05020c641248ff3187a20348b59153048e48f410f81bf05a64902124c0571f7a00cc12481992376203c3d1887d04063f9496d801909264724798424980ae3ef4019923d048e454c413915504063f941ea92db0c061b3c9ee42038bfa261c4188d4283730acc02b415f9f56001c7de819d1fee015c0af8fcd2376203c40687b522d6454c123824b1fea12fc0de83b10eb9057e02b8fab000e3ef40ce80331fee0acc7fa811f1e62036c7f98717078a0a3a08fc4d5050e46cc556880f101a21f41ba84ff2391038e91a8ff881b7015c2f780f51ff1031e1408b732386091c4078a8b2545015e7ec8fbd0066015c07180c7023e3fd424e80db1fe61df413f8f310406057c7f240db81b61a747fc411f818e00cc07180571fb200247de8695023e3fcc0dc8fe50492120c1018f30849317ec1aa420383460f24004818f0dfe21443d9915113ea17120dcc60d0a15057e13f872a823f17ec34a803300121804394811f02be3f941dc8b8509861c3c138838710a221648a8882d1869057e2fd86952775047e24984e4818f00cc0718fd91f7a3eac0ce80c71fea092c4c286f90e563f92063cfd91f563ef407180570012057c7f981bb023e031c661411f9fb2057c7f983c90d2a067401986df08ea33bc138827f04f209cc79880191fca0f8c0dc849304ea130c23b8b1306a2047a0dcc3c9033a194c0c7871b253a176442884c504062284124862082bf067400481b90c2e091c0af8493052e3f940c5897301e50a5e34a86ee84a30da48f241b98e52180434a803304e209fc3878f31098613c47f283b90a024a74123849302bd038e02b8fd91f7a00cc7e680e31fea12741288fab037209c43be815d1fe506e612881b91f550946019849d0d42094413882a11e6201e47f2877d0e0a3fca128c19d0066127435093e3048e16144c2880310023f9443e88a30c1a1ae438a92910e1d038e7e680571fb2007c3558fcd0dbe00247de80331f5631f413880e31fe60f243be843b1996174c24a8307057a1c8c944825081c731f41508f310d4200cc071899305ed038e249826302bd015e7ec8fbd00663fdc0718fcd00ae3fd409f8fe500124d8c39540579f7a0a0402b8fab0bf60c2c14b8ff30efa0d5624986f286171a5c7fc4297852e0bde3778fe4852f015c7d5803307720d9452a40e39fb2015c7d5803301c63fd424e86431fe617c409f8fe527761a947fc413f89a21b6a071c4ed00af00240ce8057050246ec063c80f2696) (ReplayFast.packedGroup 6 0x1064a28040860f21fc4328780808311140ef86c10c92010413982e10f223374105827104f32e841a8883f0a320a2c1f984110bbd09ce0048ec28417002481c404180821b0401f82e10f224bd48e18a5b103620ac2618235046609c413c82730f761ea401f81f10ad6075c2b3820b060e207a3ddc3511a41192632487b580121852324c1df05c21b0432484450006470c148882b046a09c43da44ff86b22fc448f84ff20c11ed63248a5b09861e563c587948f530d44767479586a240e471d859320b91e2e1a8903917e24e14830444583be1114360855d0d824ce42fa86ea8df7108403d44458d82111402a902e888b002436081df0aba00ec97c91c3101e4ce437586fb08891bae02a86ea8e4f015471846eb97424112324c037007637b22c9c3b70f4a04820efc6c10b26024c0ef8c2b2065164e049857303be164c68a86148b2f21f43d184d10e4d164e049830d03be4bd434986c118560ed61da90388a1f001471d4499877229d223bd05d076b181c5d0876f25261104324867683bf077c186c0930d820c3400a9020861b024c00a830d0d8230ac817430d876a1b041868009007e4a4c1fb91ee876b1b043098015207e002401f800301ea4e1464f430d80aa410204fc4410dd5024e360809f076a164c0498ec11d92077c761840d00fa143c1f9842123ba14ac8d88d5f1d9e165c74c41df807e0772049c3b50d82024c0ef8945203d077e01d81dd80121eaa049c593076a027c360809303ba251481941dd83be07c4360830d03ba01f4210861c861b1a4c8df86fa83bf1b044a290348127164c1da809f0d82024c8298009076e29d43ca40938d4a0104360800903e200ec8e180030f2e15ac407881b0fc60a141388a5b19fe091424c847705b2075c083820b061a077c0494593876a027c02086c10f0640949ac85eb263e10843ec852b236240aa1dac6c1076a157602a8ec48aaf015481043b58d821ed436083b50012155a1dac6c1076a155e02a8945205d0ed602a8d6b270a1dcc821409f8d821eec04f8ec91c6a0014360829d20a50ece0d1808d026d0a760d1856a813f027c2ae86c1053a407c3b683eb20550a7604f855d0d820a74761876d07d63b3a14ec09f0aba1b0414e8e2f076638ec5e38ba08767134403683b4853b157404f87bb0765077681c81dd04e20a8479f84d305390ece00283b2876b102c5c48828876700fc8e1880f050a09c4001887f10ca1b04391878103bb1a943c59038813f1eec2ae81dd013e1b047649053076e00ec3d441dd8f76157436081dd204e3b0471683b7007600345b28a3b10b21344585902b265240a20eec6c1007e07747658c7b18fe37b409083b7001a0fec1fc920d1476164c21484c517dd07760ee8e3707661e8c62f8bf71c7609dc70143b39c6e1a9440788c3050a09c491a82472316155c5c68e3a84ef165c5d041dd807e07c4352800d16ca2a042b5886510b2203c40d828504e2091491a82d903ae07642b3820b03ba155c3de8d1920ba17146a183b50a5e14b41d982768f7b00340908c5f16160fdc65090608f771b043de87bb007e157436087c51c5a407c2f787d9205628f434947c58d82184c51a80f48f77157436087bb0f7b1e0c81247bb8f0638b45b2887f0bd61f6481584d126a62b0c24980252051157602a855d0d823454817455d8d8215743dac055207d15762ae86c100aa00fc82090211d8a38c43528b65150207c4462880f10360a141388245246a0b6417682470aae075c82281d9171a410c12cc2590d1a131a2aec6c10c260154810855d01e914c635285308f5f4bd455347ab87721ea618887a594d648323cfc79f07e20fd42a3839c8f3f10fc1d2839d11611e5640786fa8dcb1b943104791889e1a4a3c5c55704811e1635292c28f071a9464247818bea102c97b89470a561084518477d8262037a3b9c36519fd1db697b89470a5610848d8467387722c1453a88028b0b06741dc8a751006203c33985848ebb002c3c987b3033a0ee43d38a0b0621155e30385568eb74be443247558f4621f439a47458a9a46e239ad353177a350a36dc40b0db51cbe01f872b83e2009a392c0070b351c8e00186928e3b091c91a435d86ba1e9a38cc4c309264f5a382c60709c90a26001879311560a2237cc247178911169c28444809b17bc96d8d0b00991bde0f8837908891ac60cf800f0d611b2636481728deb092c4b8443b83b6275c0f89157103610ec0eb4393a7de000c1259385215d0586206807d07e617bc0b083928ddf000c9c246eb893a286236dc6890bd61b664d9932e8daf35ac9c246cd804a39d2365c1db18a51b0e932847c8d83001c01f819d0d731e9c8e181c723f11ad60cf86b1a386456c4078673848e062c1389234811f023c287c5e310861034498807c811f178c421919900fa023c287466ba1a6395c3168ee88ca7067c2b5463f833e31ca256c5bd22350e361c684ad086118f60cf83c30e0e1c741bd46398c123fa2311c6070c163f1230dc6070c123fb230bc60b1f8117b63af8025199245722e9c60b0c123eea2e2c4d124cd1676344865a849f1c5c127458f8e2e2e922b7c56f1611161e09c8fea8ae31a948f94565a2aa28aa04dc22d19c6337c04d455588420ec43384099813208f2285d1c3119d14061418b7289ff0ec435944f1891a1b2c1a744ed8bf22a52272d15122aa)))) (q (q (ReplayFast.packedGroup 6 0xad68c98fcf0d4a01447f3809b801e35ac55382b4808300a404d8abb230e154c17e80411bf200e41ae40418052010404d85531576461c17e83cd081639921e6c0290082026c10d85531576461c17e8307081642ca04dc0290d82026a10dc00b0799026e203809a808300a4007804104362aec8c3855308420fdc17e843b08ee49142418df91d463c5c13f8bf115ea3c62241cabb230e154c17e81f1007a21ec1e68e0e88ef00a4020821b0876461c2a98abb05fa11dc0288f0288ef2aec8c3855305fa003c1e680511ce110ee8c38553060e2aec17e84211ece19ac77481f100a242fc1ac90d509b20a1c446409b9c42026c75b40418082086c1c9cabb230e108421d421b8d8200a41c9840704363ada1c9c6c10052101c7108eb71f9e18b435282b5990a3fea020c0290082154c55d918705fa0ad400c8f02856b00640148041056a154c55d918705fa39c4316911906b22fc488e8a5f08990ad62a98abb230e0bf41838019217d086e00783cd1c4101063608029080e0102035cd971a3613842748674808301447f340298052464c014804100d60ad402a8fa904363e9c206807d07e61084008852b1abe3caa10dc04100d601547d48029056a1e7c0088f2b271201e47d2821b1f610ad6035802900823aac02a8fa9056a01f40b084211f5e07c430e42b580d601047d385c100aa07747d4406b805201ac20683f30a8e0ad20e2c00f0ce607343d5406b805215cc0038041005201ac0e286111d621e4c0f8856b033e3f742ff924b0d1217ac2109208838b010403583931ab229d40ce86730f56203c0e28188872700f40ee406b80d610e4241803d03e235ac3c98cff270a4544249937d06f200941c9900280d701ac21c84770907015475944778d4a00f40f88d6b0f264e148a883790dee17a407a8638887301547eb406b80aa3f2a014c06b017e00a402084391a2a3e9a21cc0410052385c01c800d0006120c67f406b9a2a00a421c8ded1c5e00f4004806a887300e4035800d0c2901ae014806b0872461c1fb8abb0842220c26184d108ee3b0c767924506b23b2a23bc06b2386203c0018029050a09c43ca4439805201047558fa70052010470b800d00d635ac2b5887f10b2066424193531f6613fc9948faf16163ec2035c439017e01aa21cc43906ce01aa21cc0290e4e01ac8c38abb060e154c01480390aae10e42ae902f001a470c407937d0dd6411432888da80d700a402080551f5100a668a8029017e01aa21dc3f7147110462a98abb05e24d92035c0290082104470e800f002a387c1dc819d0b0a386c52a806b1742389a208c0290082002c20880390876000c8e18a5b100613445c18fe11fba1104341443b83b6002c33944118052010400a84108337076c0ce8c7727cd035e0ce87108053066c8c3840b0336461c1fb8abb0842035c0148477087600f451c8df2887710ec3958df3145237ea23bc00f0c2910ee44184d100d61f6451c8e6a8337035c02087251bd5035e0cd836703362aec06b80290072108400580032386220c40184d1079a2e0c21d8f211df24e142da8ba08877002c1e683590eba3bf20cdc0d70082066a1c9c3591fc21dcc803419b8016076c01c83cd2386200c5c18eb917e21bd475d40d78336461c20580d6860f154c1838aba81af066c0148abb0842154c00581db0072220c26980d7087611dc74d40d783b6002c01c8abb084248342a980d708ee355a183c0d70875066e020800b0072470c4018b8301363abc3c18eb88137002c01c91c31036203c0ed81f10ad60a140eb819b04e20b645e29201013500a6020830700520d9c02a8392879b00e40ed89d703e2203c40d818d03ae08b48ab43938726387a014c30700520d9e205918680530d9c0148367060e010470f8eb31f963cbc00580350f2645443168c051fd2186c5fa4367860e010400c8e1f1d663f2c352862d265a3fa2183c367060e0f340148e611de63db40058cf6879b0f341838367001e4d8c014800f157610842a98e9f0a42382a1e6c36700820f3418383670082003c9b180291e5d0c1e1b383071576154c2ef843b005242ba2efcabb0842154c007843b00523b94729852183b611da21dc6a505e210ec2d6875088ef00e44eb81f1088a206c098934103ad10ee93582f1169a046a183c36700820c1c1e6c0291fad0c1e020800f00523acc7e584db1e5e1e4c9f9830686cf01041b383cd08760064730443ba30e076c00c83f724ee3bca1dac80f26f90e4e75983b50c5a092c7f48bf11fd50d9e1b3843b230e0fdc23b8019001e08ac6fa803d23460e4c24986cc88ef076c01c87a6888b00f40f887c08877010400c84119c3e136c29043cd80323f5a1b3c041079a2aec06b842100323b94729819d011a07c425283670b950f361e686a50032387c759862d190a3fa206bc55324d60bc406b811a876b2f1470f43079c3e3acc26d843b1fd9048e01c8dea808311d4360804103be0c1c1da8411088a2c7413f84d314b6048c3ea882d10ee30da208c01108210c1e23a8041060e1e7c2e382b4888b11d40088040860f345418384750082077c3608011000a380c04a8e2e860f11141da92f5060d0ed6222847503be0104360803f05c20a4497a91c310b2296c41584c3046a09c43c583b508ee159e1db87a5249d111668a86c108ea010400881df0823005481780951e81) (q (ReplayFast.packedGroup 6 0x11b20d0c6a103410406004810086570b54195421d8c0e0872257c5fb0de50c0634f8300825304a42574581820a14e42458581161d17b60028e348bbf068c9a7445988b24b322c9c4931a5a236a290c00b00721b2a013c02703a607346a3436f89260dba061c0251942124c0614275800609d221dc0250ebe124c0618658804f1e9c0e3802686b3092c364423989a2134c7ba40f58bde03d206bc423084a142411c407f83de0ff202bc0d70052015c019807f0e4a0d6421d85210b2517062d58f168b2728bc78645219e1e14841f58f128a430a0416d934b0f2510ee1ac872500fe035c014843b0bde3224786443b805217bc21d8ba11e2510ee2f78281269610ea1acc0290e4a035c1ac8f00893f0a043f4937c86f3106c16f812707b62b9a110c0191f09075e01e816b8f3a4df203fc02900ae00cc06b816b1dea01fc78082211e1e067c1db837903ae3c321bcca551e261c143ff8793039a49e2110c37904423c321bcc19d0772295478987050ffe1bf43c9407f9dea01fc3f64359803208b69b18ea083af460438c921282d7035c014816b03e200f48e1880f26fa0de487b835921e50556093815482d700f48e1882b1036203c40181f127ce063424f816b045a075a24fcbfb233d05562a89181103225f406c815488af20cc43e849f040a11ec22b847c89ff04c48be44578b16158c28184570a650d7612386c481af001c06b411fa4c2036e2a58b4c81af035c01480db1dce194c86540db8052015c0198a5124d6091c1388ccb06ba3c3a037c6970ebe01ba06bc2210052015c019811f01ae3c347738a5124d60bc41238271155a0664352932d1dea247c0b683b109fe3c4406d8b5b008e3a8227fc6cf0049035e08f802909fe035c86441df8c02077a06bc61318ce07c406b437da486036a06bc39903062e845f890cf09a214841be81ff170e108406b437d84320dc41be8c4f123d14869958b63265e1dd4230844a89ff00a402b803324d609c41aec03d2465047e014811f1dce14c4780411f8bd600a408f90c90a62443a08fc02900ae00cc1ae8ba117e2433c86684ff1eca067408f44ff803242f21aec6a514a2091c99693f521ca00f46b58275a2ae456c42c827485131f6488a40578052015c397835d0a4200fc78785931dea0f0c003819d0b8213fc1448db51e25170600386b48b271a8c01f85568b0b1a8c2abc3b9000e000c51d88590986464407945218442015a282c66d1e210d7639780291e02141400c800706ba00fc27f45058052015c39782291e0113fe7508f0f0c7e3b9a272c72100d217cc46b82630e81128e3ce91b286bb13fc7874145828a348a165c5f510d908863518c8481ef03dc63e81bd0596094a0efc72904421fd43854057800e128c01480571e1903ee35285f30bd9015e07d802909460d74991805721920a440ef913080af4c8c02b81df8c021e4c2f581df0d124d5c2724057a2624c8c35280030f261e5c42c88d122a2205c996805721e209c412281f10ad60b640eb8275833209d2251c0fb0e5e00a42518f0f007e067c35c44ff807e1ad2251c4a306b23c4a251c4d11932325401f85c5110628ec95684838a5e14b42288509112d10ee2688003255a219443f8493004a3c4424e87351de9077e1d8920d1476108426192630c660d3a07dc1df01f600a478641df805203ec0ef835d8ca644b20efd10f0a620b24864866d225d03ee01481df08763c041ae8029007e03ec77a86b11e1d10ee780853106bb3b9c9a287ec83bf00a40ef835d087617d401d91c3101e4fd4241443b8052077c21d835c890707c41bc90cb0cda100489a443b80764aac8c7878f22c2470c40781f106f243cc3048401226a26a42108019103a3e1a1aec6532221077e0ef82790bd61f6416485310076470c415835d099219b489d435da1620cd686690cf027200647b241df8bd600ec8e181de81f70c342fa8f1327ea3b9c07d87ec861b1a7430691e084f317d430182c90fb21a241ad41df905603bc3ec911501ea42f43ed917722260b6434b8334812700647064041804a444a014c407008200a4049843b03be024c020802904f2128c819427980520104049803f002a077481f409383be0104014809323263eb2049c0410052077c764809303e20b848bf933904e209e482b41df805201040ef90531c6a00141868039002a40fc9ce835d0842251c81941df8052010418681df087702fc7d641df808200a41868015207e38d400281df00720a4482b869d0fce1eac819435d801a164a0efc041005240940ef84111f590c3601480411c6a00e476481f1061a024c002808d0876415c1ae9053078611de0d1813686bb1a74020802906ba1f9c819443b83e20104014829126fa3eb44078abb0f861bea1aec005008200a41dc85eb0fb2415c14882811f5a14144bb4093808200a4812809306b90c3602080291d9238d481f830d008200a40f88039000a21ec00c8f44861b01040149025061a0d761838fac856b00149ce41c5800a02341e181a3013749f43c74041813602fc020409b880e01043608029013630ac7ed409b8d8200a40208015038a3f9a020c40700821b04014809b23263ada04dc0290d8201048c982b5007a0d7400780511fce026c8e1869d101e4df47ff43cd901e4f9a15ac2b51d6e0c1c77442b5856a0d748c38307081a42ca1aec9451fb5) (ReplayFast.packedGroup 6 0x38ca253c035094d1c3e30287688c97461401944918a9e123c248851509f6169c45945ab8c0217ac8b244e58c0a15c2263d1d100f509be4608a05059e09ba253c005011a1e243c94465802e3d2a1a5c4d125590c0e1d283f485cf00143a042a1802e3d2213bc5f90f15096e2058b808377328c1ff83db086e041421584e909c5068612d91e482ef005c7a24163881a020c03e40fb881610dc0b14047808e03de81e90110052411a023c0472046404c07b81bb2062412482583b720a20b9c07d86070f0a0684081868d13aa498c0f7821703ee108417f875d098e25dc138817681f7412c1db904f01f613449b5904c8377404c828885d09ca09dc2f181bb0ede1164180834b0842130c26f8271111a070c23241bb89ca4134353904b20620edc0dd901284ef139482686a7209640c41db9013174206ee827871705363d0c3d687312026412c0dd879081ef011c811837f2026412c55290511742413c0e7904901ee4134108c1a3051d073e82880bd86fe16aa02ec4a700b9011e023900d0542339c150900f0422405480e80bd20324ca407d40bda02e2d6c79d8277203613440e7871704e21c7405e42a1842240542fa894f04c71db480d4047805240b4014879520be4164023869b056640ec63e826304e20edc99485f320ca134462f8b8510c2124c325414390fe1cd2023c02920b2417c831879f20760edc9b58b5b098613447a69065008e03e415086a10c0e1c3c38983450606037c008814324b11e7e0149059005217d4205894f0eb241923cac0290f2a417c014903b076e02247da86a7007e1e7c925857308261084768842d03e21eb457081331e991e7e01480891f6a40ec1db803f028a1cba3cec67508591e56353802920be4784205808f252638f40e28ed08f230f8c0d18b168f1712fc8cc47838772002453a4773885612ac250416382c6251a3b8c3b70e5d1d76935898d04e23d0c26986548b572a942d54747874a0b021d3c9471a2e0e9c4144741878628ea397c78f147645842618917070d1cb61fb872b83b649da393c689111e2ad2392cd6b10b11bd637a909486270a0c26a92ab06264ab238cc60d17391c460598c87015d16ee26a85ba8e0b17dc61946e7a37e231236ec9ff0dba2dca329c82d1b9501ce98a80731ead015e00a80568c7f003c0068e2a8ab7015487c45398496428a233cb631392252a157c00d0f25055e01f8032815726cc67a865a80af015415780570a7217f464b80aa81bb001423340ab8a72055c06e913f02ae434429c815700ae17f400c8283003602ac84c41578a72055c02b42af855e1bca29cc60900ae14e4353928a8a730abc3798539055e43e49c490d08a730abc9c0450191a222e2157c60900ae08a6351928a80af015c157822920a208a402b837f0c122a946404229804e08a221ac5db21290abe20582ae845301549c080570d4618248f04211880e40720a2d03b001a38f2044c54f0dcd015e02a8057028a3b1c82890310036022480980191e862174019803b209e30145bc880e828b051478a8145086a006c29c414580ae1a9c642801b00ae05141089139001e194c84c4211a1f2051642e8027000e00cc01d801b20f2084484b808981120512108c78f004e4fd48b682290b7a424a02bc05700aa408c00d802720d5015e02a805700361b3202bc0570036015400c858080af015c02a821120a201542ad904f007a14048e1880f26fa006c809450182aa1b3a108c211000e33da108c05700aa140400d821121311406003805527020154280801b212d140602a801b007a14041258a2d2129015e02a805720a2015402b80330036404c1089339209d015e0138055006600ec02a8007003642641088057212e130c31f46fd834a1dc237dd33922191bde2a787208de700647c646eb99ca45d202bd1c31056015c84b906b00d2308484a46cf979a398c00590308d9b3b5c0138ec68b033d0c0138f548a733b5c02b8ec689d7002481844359dea003c763433180120cc2108c01b0c1a0064108814487a3403c0058e4081bb183421a80dd09d61a7c00c9327091a14e42a284a70b020f442218d228d97001470e46c9801200147204639800e18e2139c00704e51b160068e148d830a0418c46b98012001470446b5800a3812358c0051c7d0cc60028e5081570c6425992e10662271c8b780ab01611a0e00280091cd919ce34c866b896a12ba324c005001239aa322c0051c3118e6004900e8aeb031c753446798e6119c93844f182fe4f7c0c044d78d120d6a233c24708cd10ce5cc856a868f099491d41458c12320435184eb09e218e2044c609190213ac99381451a2610cc25580888147078c05142118d3e17a4275869f264e12342ba8145242a110c3968c4904220d1c334915e828b4c9c34f84eb091a15d40a240dd89ae03722cfc1db16110e0e6368180866312cc1988129243e0e0c476859e8c7f0a0c98946398d3e100c246448983b212222ddc2830b75099e2f8869904da099c25a833324fd18ce0d9806483871a8c0e1456d801a15b20a0c5f3028108763b7821c8253173c09441c5806a07121c6c4a70719100e34e8644879706f41e543ad875a100a078c40b01e10d5e35083568c5b0b4c3a340898a86022230ec00d19a10d6e301835a8c37102c4ae4437881210da30ac0091bb50496240812488231044183446d8432))) (q (ReplayFast.packedGroup 6 0x14bc86f459387720f02282c765274613fe1c783e6808b17e40228fd309a21a4c3f88003006a386a127c3c3049d117e01d92f910ca21fc86784d11a864d4c3a083b10926481c865441d8772219442c85a48783468435943a1878613fa05dc00701750d4e4a2803284eb17d42059166817702ec13a83531d761b6475e43538496117c1d042758176050413a85051e2a4bd442c838d07563bd213ac0bb04ea0f0420e8141007e0d4a20ec91301f63bfa1e0c2750176050436c92f50782219478e85f319b2092479443c184b63bfa13ac0bb028209d41e0803f0cda0c441fb8be31e4d0f06170803f27da251477d427584ea0dfc33680170e5909d6170803f27da3c9c3368efb1e3217d43b692951e4902ee13a85c901750d4e34c8556817709d40a080bb00660d4c1e091330066025400b8f8c8783050405d803304ea0d4c97c885902820e363d2802486a70d4c89992f910fe21943558db91b7a0f04994913e86a70d4c1e290f086a71aac97c887f10ca0f146b28d69078200943af859321ed09d60a080bb006600ec13a8475071a16141a9438d8cda44f433686a3096243d213ac0bb006609d4336912f006619b404a80171f1109d60a080bb006619b487a82750cda44f213ac66d225e4be443f88651b6236bc2fa83c1252a44ea05dc2750b9202ec13a8141071a00f4955916b083a15a6125871f22e1107601e831107ee2f8c804438d807a1e3c8b9838d1fbe10747f1870f1fb90e3601e878f22e60e34804824b27da10745e2900502c222521d0c24b0e3e4fb205dc275028202ec2e8803b06220fdc5f1847506a700ec18892f910b203cc2b483b90cda219451583a11bc2377c212842306a502ee2e4928f0cda200c3058945221615343b48c81263e440c2cf80ba8ba31a6401d85568b8b182c2f44275828225142e285d11fb61c8401e80171e6635ac43281171ffe2a9c7fd86af1ffa092c13a45d18b8a25140a0803d1ad6219442c80170ba20ee412486b30f8a2a9c0a78f350d5e3ce23e2c14f1e6d17466b585d11e59121e1e181a51a86121a1aac9930926134c1aa82488b8b25140a080170b8a00ec95587d10cda1eac87e8bc11ee22a5438b90fe8b8b005c01d866d0f564be443f88650b8a379c65f8cbb07824ca47ba45c5a5f221fc4328d771aea3dcc30583c109a6442c8848b9f0fcd14be24e80f2890f0f0c310848717ce23621e0c03b0b8a47fc6a193530a5a14bc21183c124391cb677d8f19012a3a92390c3b91fb51bf61dc90f88db7442c8808cd90d26443213bc3b9220d05ee882869321f505060a0801b02f6411a0a0c17b0036431c0a0801b02f63c2a0a0c17b0036445c396814102f6006c00384750db61c84170852b002e349c7c141418e5a050400d817b04ee1bf23bfc28309aa29e411846fd800e447c877803d0f1e005c37e8f83224a0c4c357912a8e5b006c0bd814122521cb47f7877f223e153c98f477f807a34543bf90ee8e5b00f417093ec8db73fbc37b911e8283006c0bd8e79006a1b6c3028c0d1006076c93b83f7178a1294125819922521a240a0816c8db705ec00d9125000e00f436d8e788a4b14941f3400b806a002c3eb46db83b61f2227fc1a501350ac616c84fe813700d404d417b82f60ac400d9020856305ec00d8ee5056242bc39690bd0db63294861800f0dad1e86249849d0f891cb60bd801b1dca0ac4860803d0fc51b6e20390be8563006c0bd894521790a2623e84bb0a5610c20bdc01b02f640f40bd801b1e020a245f882b085130ac40bd801b0c2600f48898c0d002e20ac7bc92a518420a22158c6db007a05ec00d910f22220ac43ee90e4856300f42ed82b08db7006c0bd803d22221b6c872800f0083010450d46dba22200f41e282b1a226092c158417b803605ec76286db0db23c1a36dc24b080e3c0c00389451de607249c2417b803605ec36c9043080e40fc4a2902f00121b5a0bdc6d902f6006c003872d0db6101c88d866d23263f9a36dc70f0db51cb601e840714be0ac488c438d8f9615341c682148db7297c5e28e7082f705ec36cc60b2329026e046809a82f7006c0bd86d9000e1b6c6b5872d0f424e148c984388f4343ac7f58cff0aa6124c4608a8f15111cb60038d6b0e5a092c5e293851cc11cb67f58e750e5a461a36dc0070c26182c36d473da63e104c39e86588db70b8401e8c0d0cda20ac3f49175002e3dfa36cc1610db50dbe34486d882f700f44a280070f4205ec6068d6b10061f549c28cff1fd60dbc3ed47a1800e00f497c866d10b243ac89087db031e06941e482470f4105ee01e817b04960ac45e28e7282f700f48908e75034a30340bd47e9a24e1f9e2da91f68f43124c3d084868fc742bc3eec00f0dfa1e3a377cf690dde3d823edc2b122411f5e49b861c8fab43a420e90ea8f9f24241cf4147828e044a3e5c60b19011f268ac8b08888f0edc24c84468f8b009486147c1879e3db2020c493093a01023a3d0f521e61d1c87b47bd8ec6341a3a3c4d111710c0e01284b9097a1d1c2a383028f7705cc0ed833f1d091ea626888ac8f4b124c079479f88362e0230ac61522490b1616283f08f2b17d44d947918bee0dcc32e44ff89aa4c3c27f8a4c8f17108425347898c7e403a3c2c00920751d762a780808e6b124c24e802520991cc61d88493247d1c761b2904c8e2f0a0c5634713800a) (q (ReplayFast.packedGroup 6 0xe441d68523069e357c7a542bd80160af42f6845f090d141620584cd9052345c5c08505072d121e00580051c79117e15e800b0e26050400585f50eda2e8428742bd80160af4828803d0016117c82c42bd8282002c68a90491c6600d424382bd209d121e1bf8aa50511117e955812ba31e345c095439da63e492c2958421220246c4886428b85160fcc1fa843d07390e0624980251e210d763af88da864b134c2688f8a8513000c0a14123807e048a095c40b256e124c144400b800e002a027c41b0999002e02783251dce002c0a0835d1aae3bc40958ee286bb013c192800b1de20d9c7734325864a0504027800b06ba172422f83b90702433424392cd18ce069426588031152054430f86ff0d02108493190d0890f17241c090cd219e43443e5921318ce124c48c445fa162101c85d435d864a0504027835d08be121c99490c90772433c268861d12ad117e36c90ba86bb0504005804f064a0d7424390c908be4332243c141009e002c2438c471cbe435c01a814f002e3daa243c3b902572aec095918686bb42c485d90b31576108401e819506b9117e03c845e828721940a143258016121c0278a2f0a5d09463448ab50cb6342467a832504a1121e027800b0282121c297c94521a1121e2fa80ef252a0d9c6a58d4f219e432401e845f09a22d245f3819501ae4ab2033d1a101e5013e02784870016019c37b8a2d1e29121e033804f0282121c2978f0d1dea159424980251e2915964c988688a5f1b6477f93290f56126479481d5105645d420e4487809e019c24383c51e29121e033804f090e0f1478e4487809e019c0a086d90bf22a543b68f2880cf013c033800b0282176c37b8a2d007a1a6424344c5878643ca243c55721f10de631485c480cf0504027837900ce00f436c91330f564402033c487098a1aac9948066898b121c01e8d6b0d5617cc3d586da890f00f48e1882b1ad6216443f86970be61d7c012849308fa4d4c29592e919820b6411982470daa147c24388db01e643da243c8230bc10de60a0804f06f20eac68a913286f335ac43f88650d560f14994878100cf35ac4688865007a44fc0339139017713448ff85551a85019e3c99155238622a4243404f8176013c033800b06f2050220ec0171d510de6788824b1e2a4604261870704df1c3c78740bb807a35ac8e18859105615a402780670016050405d90f501e6124c909913c8177002c517913c809f05040058067009e02ea10ac421129502ee0c18f111e1a092c10a8ef5178a37dc00b8ea109a61c1c1bc8f0e809f05040058067017600f48e1882b0ad235ac42c803d21ea03cc1dc8493009e09bc73f40bb807a470c415856901750e8603681c99d022e8474140bb8282019c00580bb002e35ac432912f1f12134c5cf8379226902ee1bf8e7f07421cac89e8c31226a0fdc1b74067801605044a280bb00ce131412584071dfe10740e48858898b101c7934067807a1314125854f00ce470c8ad8b73105606641389171032e005c16c811b09fa22da262c4071ad62164885841d87721e1c1fb824c87030ee4459824d025710841fb812b0f0d0d4e0938b0e81772514005814101760d4c0c18f271dfe085478e4353a30e0fdc1a9824b07020ee40e488590f0d0e065e291931be50d4e8c383f71df60c4401c91931bf902ee33380ba857339b43389106842b0ee412589850a5e127403c80ff271e069442c8855098a20b4451917105722f0a05dc0bb028225146b5841d221502ee33380ba8257159442840bb8016461c1fb89450282464c01e872b062239a2005c007001501163b98080801702ec0058eaf028200cc09580451f9200f43d540458bf2011434c85c4808b3abc0228fce82573abc01e8141000621640198fd106a63f2429780f31f9e124c10a8fd4801702ec2e88ee7017617440058141025600fc07d859f1dc504ae01f8ee9000621940958d571a860e04777412b807e000c09545d1801617240a0800b0176174497c88590c0a42c4079861d892600948684605878a43422e8c00b017605042e886050702050497c88650c3919c62098ab48c3b42ec86b824921c5181636c800a8ba34be4095c87f10ca0f143c090d6801702ec0058ee7001602ec0a0812b0ba200fc858858521a1174605d812b0016050497c8859219a432429790b0825704ac00580bb21a216962fa87ca8257002c05d81410256434222fc0171ec904ae2fa929508be4322005c0bb0282002c09589451dc600fc2cfc31107ee2f8c778412b801602ec0a089450255081630e89d1161104ae97c812b040a18142f5931f08262ad40f58975113d08164328399249610843e7412ba5f222ac42c803f025642ec72f83b90b3e03ca095c39902561f243878909216a3964102859f8926013a095c1db1cb61c3c095435d802e3d82095ce5900da093c9668e5c801700fc05d8141128a002c7768ee91aae0f04771400b817625140a0800b21660ee401f92f9187621641fb80f30c16124c0278e57263e1dac3d78ae721a604ac34485eb12ea1962027c78f0f721ec404681db178a013c1ae802e801700fc8e192f9119e219442c859f00164c7c2958b49002e1bba005c03f25f221640058c850d3a438429790ba80170e64484800b078239441d090b48017436485b800b1cb5167e1cc859f09a247fc6a18421076219c4484459fa172) (ReplayFast.packedGroup 6 0x111c7c843bf882200f400784d9083a480416c83bf1a4e2a14441441d89b21044007827126260efe30584e51ff61d5c15b8ffc85cb01540f5800b05ca447411f911e85cb01540f580810016447c01e80550c16003c8ee878f25420adc25642b98b862a9a071c95710b6124c8b9916101c61e1c11e88c107ee0b940f68ab483d7020415c83bf03d61074005800f0c162a7403c8f230f1a3c9a0f5c3bf05720204005800f0dae07ac3058017056e3e7a0f5c00f03d50efe15c80551e160ae4040800b00aa182c00786d703410ae630580810016104411f91dd002e0ae41f7845d1d4e3a5c00792f510ca21fc1df445d801e108e2698a9d0b6616d21f7c60b23ba0df40078d6b10ca21fc42c83bf0c16005c11f84e5056e3e645858f9c877f134462f868e86fb003c6b582bd90ca21fc5fb8b7d0b690ae63058017047e104402a82b91e123acc74f803f001e04e415e42b98c16005c02a82b9001e0dfc6b582b70f8233fa15cc0550822182c01e91dd0572041e0078139020e363215cc00f00aa08fc30582b70dae449a083c00f09aa04e498985b504e2184c63e9235048e1f6a040c081057243c415c80811dea0ae4040810706fa002c00b86a11ede134c41282470e0e3214879437d800e041c15c8081002e08e47b790f7007a1e4c464915519064ab452691ff1a8614242b08d69084a108c1d88ba50e2a08041aa90f285730204083800b05723bdc003837d047e44021bed0ff22021a942088fdb0076005c7b884d9262609c494788830482200c210824709ca492c3dd42b98102041c00582b904e60df477e823f1dfd0df60058eff1916323c2088eb10c22005c74e8a4d032a2f9c24185b68573001c005837d053e020411f93e3048e0ae2081c16502050ae601e8bc50f1e455c8b981d9067e0ae21bec00706f90e761ce87b486fb02041be8106875b18bc733437d807a005c11c8a6686ab0efc2c7921c8103001c04042c3a28e40043ad81168103002c1618081128a44ca1a9c0171d450b0e00582c3128a002c1a980811e290d4e0838945007a002c25885f50d4a0a2489f42c38d4212c2105c79322aa4aac8c78780820f001c083801b1de6082c00542bd856e3c1a105c0811e15058635291e0820f006c083816121dd068615b912882c3251488b414f864207b41b481a082830df416141078016041c00d808121c9041e0058055047e005c04084110872439c7b690ed0076135452693130a5609c498f92350df23982040c6a50961002e0058081204602040058107080e40b2083c00b0102041c80f80090282002c0408107203e0ee48128ec11ad6219442c82490d6640ac81480170d5e3cf45fb9026820f002c04089452045020600580811d8e0204083894504e5041e0a0800b0102005c74c89451d86041c76484071da1041e03c8a9d1d9a3b2c35783551d9d0206005810720a2053c0b080810a9e22cc21e820b002e0d4c3da420b8282002c0a78081049a0fdc4598421020e058491c903a81030504005814f02c20af41d6820b01021ed42a0876b094212ac1f743ad80123e9a105c2e1002e2c7422e820a857b002c0a78107057a005c7da82e1010214ac6938f4c857b041c00580171f6a00ec1708f4d0dd64192150c3c30789053e15e80090016041c828814100160af408383ad20b2053c22f86af1ad6216415083b90d65117e0a78d6b0d2611921e2c4d9116a45d21d6c14100160af40839059029e0eb43058d6b10b20f1458592f320c50eb682c814f007a0eb41e2c0171e8d0eb61db93551475053e01e814e857b002c0838161207507ae2698d6b14b5041e083870f02c207ac15e800902c2041c0a0800b03d60af4351838ba09635ac162c85910ca2b1215ec00b206107ae20381078282002c0b0810703d6412415e8009057a05040058161020e07ac162436fa09e0c266b580bb90ca234405d42c5877235ac5f888590d66413215ec14100160584083903103d70af416281eb1f5a461c1fb803d062107ae652860b00760c441fb85eb0d120dbc55a8659263e07ac4ba42c5994a182c1848009058a1b5c83042c59ad61a4a15ecca50c1640cc81b82bd1f4e2aec2a98421007a0c2481c84d10dc62f5c44182710926059454487b4857b0af42f58c850d121cf43da42bd8c164a3c97c88cf10ca17ac8fb80bb2071047608e9048820f041c0a0800b02c213ac81890492096047639283b70e6a0e1a083c141001605840838abb232610843da803d241a1eac1e19034820f0504005860b232a058401e82bd00121ed47d390350ed64c7c209924b15ce0b841e1852b084204741cf87e1020d0af601e8d6b2386219441582bd058a414c2c9905a858b00f46b58865238620ac15e88590acd0af68198fa7206a0b841e18741046a350c261827106a240e20b1d049209a412c8278f4314961cc4370416182c2058c005905082c305840a08399057a10343b5807d07e614f44f142bd82c208bc0b08141073212cc21b8a0909660e2c4f189250a820b120b1c5a502c3002c0b0905102c20af4206876b00fa0fcc573843d0af6058c2ac4161857a0eb400590490282002c1e29055081a0a2c0b084b720a60e4400b83c30a2e148c7a286e1069e415a1d6c141057a0eb400585f508362e843ac904e88bb117438b43ad8282002c206876b051601f41f985c7084214ac31580172362))))) (q (q (q (ReplayFast.packedGroup 6 0x11c818904b209e0edc14093390c961952060d00f202e404c2a6931f0c7e26da040c02320a24074832902d26724df47da880f0a9e22cc3d18421087a025c3ce92d31e9900ee203901280471a9c1158057190a011a005c081004600ec0058ec91da2101c763400b804600ec060800b23ad0306005802300ae40f42039046801700ec011800b206640c4203903a8017008c01d800b02ee005c7a184071e99002e01180e30016030408180090d4e182c083840723e60e2a083c03d0d4e3ed497c879310ca482c832860b012e2b1c2108271048a04ec9ec8cf905f1040e353885d06f24142060c02301c600ec82b84d9007a002406040e38046002c071823f1da1038e005823f01c600ec01191d700ae411a071c00b004608fc81d800b0076008c1cc80e3020e06840a640e3807a08fc07186d320b1038e82483b900121cba01dc023001600ec00b80e31d863a6400d8ec500f224cc76640e3847e40ec0718103001235ac432887f17ee2df4092414d853e1a8409d8245047e005c30793d905f21c2c9d7836106c607e428c899d09ea07042d386350cf904962da894e820f08fc82840e3847e038a081c23f0036411a01dc023001600ec76180171d32041c35281031d8e09cc21185c48207008c0814107804600ec76841038aba3b1a01dc60b0046002c01d90390206041c7d980171e9641948ee800925f20af2083c00b004600ec827830720c9040e00d9044807711d40118107206211d4083860b0016008c01d810320a21a948ee8191209a2d6c1db8bd28207005c7a1403b88ea041c0119051020e0204011800b0076005c7a19031001249ac13882f10d4a059201dc00b020e020401180170076006c7a0403b8066006c26a803b020640ba083c12509a2041c0408a5b1ad600241ce412580460154823810780aa0204011800b0822005c58d8107024a3cac01d8f3f163a0302092c00b00460204305801723ba10440a6810700aa182c00b8b1b09f2477420886a5024a3e9c0998055146a32141e183e3157104960048422820f015400b8b1b082240bc7d48f41007a040e004813926260f6482140e3802e3d32040c081004603164a290508103182c0b0800a8057058482840238016008c015934313a60a7c16e80c505d6040c015802300164d0c1a680c509ce0a7c16e86a701021204071402b8056002c01180c510ba3c543538057002e1242062c02b018a3c540058023018a00cc0838241005609cc35392f51dea0b141374107804600ac02b8f00818b0904015800b00461a9c13980c5024a32140834125804600ac06280571e15041e77f8ebd1e464bd416240c5880e008a015c00b00461a9c02b801700564d0c14f82dd018a172464282d7032e1de4040812501c7043c12e40c58016008c015829f05ba08fc4e9860b0d4e0a8c17c870b06c607e44ce8dad259900ae0058023002e1a9c015885d06f23e3400580230056217407186a706f244fc3538c8506f2136430581eb0eae44e2015c00b0046182c07186a70056090408385c9190a17a400b8f8b1ede3e1c0628f88820f005c3538c85080e17242e28fa11eee3e7c7cd80c5876e132c454824e8057002c01180e30482041c01986a7190a00ac26c8007007a44dc3b890f68057001c099803d26261e4c138920b11f6031451d82470056456a083c6a7080e041c26c8007190a402c97a910d058a452a083c6a7080e17246428107201640243ab9004820f00f400381068483002c28980228207344c19382d102060d12040c0812771065e6898345064d041e353931304e223ec16e813b048e0b6417c915b1a4e0cf40cc852b0b9a065a071c00b0046015c0718107047e445c0d0c29f05ba08fc4e993430d4e0de42e282f9054607e49d7914f06722672083c057222a101c89540e38016008c0718107007a003c3c786a70c16015c0d08c850b7a4492083c00b0046038c3538057096243ba071c85d080e00cc01d84070f961a9c02b84b121ca001c3c792a50b9216f48894081815a2c3a011c02301c63c3401180e32266020401180e3001608fc89840818482020401180e32265020601180e3007a041c26c860b0102003c0058a3b076e15c489642418046038c00b8f84820f038c2d480238046038c78a802301c621a401180e30016041c11f8f12820f041c26980b90016020490183990046038c00786df09f209040ab926b05e20a3499981d5039a0ddc59f424189a604e41c092ac820f008c071801b1e01008e120808101c6002c0838017047e3e341be8022820f038c0838241001602041f7913e8483041c071800b048208fc00d9114820f00f408384d10102003c060410781c6041c120c01b222d07ae15b913c820f038c00b810700363de2083c00b0d4a0204007810724d60bc41388165807a0592083c00b0c160204071801b02ae041c8ee416589aa1e4c22992aa81c7020400581eb01c6059478d823f1e39059602a8f03001e0ee41a9811710ca4bd475b83071e39038e005808103d60b940718165048216ac8a3424182ca451c350829f0482091c15c914282cb003c208823f1ffe4be42728aa72281038e071800b010207ac17283bf002e3e52071c08103d60b9400583bf0c1610743c686df0282059434485eb09b21b7c00783b9165e038c161441d89b20adc8a2875722850efe3058017077e13940078f8f056e) (q (ReplayFast.packedGroup 6 0x28c04085f5190a1a24027879f015616b49958a71039e05b435e92ef0cb502ae3448b8716c6033c0e781c2809f1a2464285f5009e1aa40fa8a7125de02aa0a7cd1502be053c131c24522721484741415f85be0ec40a782b3048a17d44a78263227a44cc89f9139033e057a131c14f05be137425b82b3083617d43b2868b0336253c24991331e2a445c89f801904c5066e00a83e6829f34541598245009e053c741819b1e29053e008814e851b067452a4275a37e4f9a0dcc01502ed0306060825f247a066413a81b902c2445c899913d227e3e3489c83250fd509d605182730102109c08e816101821b4488b91331f1a3a0c34484d3007200141858275110505860b0828d018217f42058d17052f20a495b84ff0ec90a360b086d1222e44e47418011038a3c52139c41507b61f3211fc11d04be08fc0c0823d05320dca0b0cd15023a030436885fd04e6445c8689133265a1a2410181c9227e0c2c01c8005170e10840b040c1897e30040de9383170209b417b8657018109d62108b8684e704742fe825f0302079c1b98299047a0cf411f93d9265509be089811b015a029c1b680de84b70014144425180aa006412d82508483097c12042518da209bc00a817721a23c5413981a304a23a0a139cf9b1d1e37546ec827f000a03f42448b7284df005412f923d0bfa06e40c191331e2a44fc27882d30166124c131c1f10d8e3e3212ec0050db9096e65c92db097612dc1ea81bd082a18ac30184d70d12110c3bc867684a300142b54213814617d45b1932b0892084c23c812c848b3454828414f814617bc027894f07960f6c1ee8251029e04140fb844916c5090e008802a848332cc121423f84be0bac0cb416b98024e0c0b5821f187108764058e6e83f318cc0be4073845601ca04dc005013507ce00486ca83d718fc1e841df81c231020e7c00b1889065e08e8484813b02740054177807a4cca0b5c26d248105160709014823b06d41a340e18026002a06dc5f3087503162fa82968183148c195403b96ca0b12015c03b0056002c75f80290d9900ee768802b80760314015903f00aa4122015c02b0016031480880552025028e2fa814480570314071802b08020154828402b818a00ac060811c80c30b7c20d812700c2028c537402b823a00a4826802b20621274005803d03e2036c81180090e3605ac001904b209e21fc301847d08f605dc29584c301c200ca06dc609023a00a40f8802b2062413400580db1c661b3c0bb803324d6065c3c5821c832f49ac1388a51048e00a4826904f0a62412c14286e71719036e08e860900524134015903101b600cc0048177807a127400183c110fe00641d8847b1e86130c29f921a823f0bc4935811f185d038600c845481b749ac1788c2f24c2006406d402b823a05dc0148e33006a182401580e12046413c389816a82ef04743048029209a00ac811830d05be413c26b83b115f2412a0a6cba10795051620c84bb072d020e419887d07120e1c23d83f70762130c04183ae823b03148288055208d031601d800b018a40540cb9058818b03140a2811d00162fc480b814d201e05dc80d81a186ca07ca0bbc6ab0e0a2a520a6c00b202613b41314145823a002c80e411d818a0e640058145005207c408e80f5008e05341b7802909d505362ff86970ede053208ec1450052031434b811d209e0a049be8cdd101e203416c887d06ea1ea208ec1450052002c06281f10d2e181c3b7811d2096053639481df0e16108410e411d828a031401484ed206200ec004811c828b03141cc800b029a06840a280470bfe05da0e1d35d02d905168288145263e492c2958421236241920a2c03d028a05ac83241a1a65203120bbc78d20590536828825b018b00ec00580c5034205dc062800b029a404c01e900f203212740e1901b09a22f5c956842124961e220e1d0190c0e1a7480791f3202e18e400181c190b22c2a0a6c0c5005205dc1cc800b209a40c40e080470c262f4c5d0904f09a202ec9b591bf02990706062802902ee07c48269031093a0704827935323aa4df20e0c029209a12745d0871b17a505de062803b001605dc0d0d015032f00a48244177801605dc0cb901b0eda404a0cbc3eb018905de00580c5005205dc07a41858bea0cba07ac399008e03d48114177818a00a482680e1209e13449be849f237e02ec82540e180520dfc5528ba081af134c3d187d310fa288c506868708f6035c23f40c58076416482880c52076418c3c286d6806305dc642402d898609c43c787b10f2e133c046802d073600c4017818501c21df403b402d84e200d4002878f0f62023425382e3030a04c49ba802c832321f41944177a386203c0b0842112962d8c37881ef02cb37740b641618f261a24303920d0762482410081ef0de24caa0a6c3b1123e06649f3413b887a1a242f5816d123e148c48e86752636149a092c0351456023426341078b46252a040c62b1316041201dc08104ea00ea081c68901e103de1e18af88103073c01dc00b00ae03dc040869f239a3214303805702060c043b78459098613bc26f8421038619e40f78047007600a4446827f0b01040e040869f190a47343038057203a07c402390510c523ed41708ad122fe3d3413884ef17d622ec624879c8103015c04080f681c7411c060c0292079020602b80810d46321406081f10052) (ReplayFast.packedGroup 6 0x108417f87e50a56056c050d1af0f22130c1a1835081271a2499580cf16c61ddc22584610f21022e03e932a8103003436e4043823a17c419e819708da010c0be407d823a17c40fe81f706e60e0a030c04b002208e452d91bf105a194c9af8f7480bf194c349404f893a261a025c04f004e012c3a280bc8097013c013804b005600a403088f080973454025404d97424312025c04b0306013c03e80a1009a017c38c90c90032433c8668f650bbe432a02fc04f04f20136025804f0142018485e404b81020054040804f0bfa0134685805f0096102c315854707d901360c1804d020e022c1408081037201342fe80dd0306013c03e8c3d0346203c8e180051cfe39ec9a7809281bb3c3c12e8e7c8117022c07580190101021e6e78f211ba2021c746404d810201340408183009e01f4045835b1972193c00c85fd0c4e0c62040c0dd0102022c0308d15222a0a049a58e6f2222240c61e41078bfa06f2040cd15009e02040b0808b00c24454780821d076903d63c5894a818b36746cc8f091cee021e002843301f90186027802700c2021c0c1802901e9018668a804f0142021c86480611a2a022c04380c50306013c03e80a10bfa433c86683251eca0a1c3aa8081119e22e486540c580220182043c04f004e041c0149049025601840438011004e041c1cc818524320312083c08701bb137420d81e919fa0cda043c04f07560184008804f004e021c01485f501022e840b14087809e018408380870022050c73d8f85007203720a1c04f00c2041c04380110406022c075cf8b01823a02043c5fd0aa6461c55d92eb0812108421f8087074a30a4315811b076203ac16c82ef092a09aa083c04f004e041c0148033025617d4824904f089e050a040c0a304e602043ba8449129504ae1f5804e820f345404585fd00c200cc095912f22620a042648319104e041c464819b1172004426c8f84825700cc170808b0bfa018410180110c4e3e2c11a8827105645540c84107823a084c0fe83728117053402740618116018408340a98152037a083c183009e009c015807d020e04ac4a2804f004e00ac0508ee6825734540958183009e009c015807d020e070c05090cb219e433410890c88257013c013802b030601f4083804f004e00ac08e81c3030601f40508e55011a00140f880a304e602042e38733079605b41d88111833204da03ec69700fa06ea083c0270056070c0a5814f009e041c0e1814b0222009c015808b1576108409582031bfe00e415a414b8386041c013802b128a066c0a581cfa26203dc897414b8406052a0e1c04f004e00ac0a6c5fd1741035e13f828501ae203a083c04f0116041c1b381c31e1a009c0a6802a8387041c0278027005604742fe80a304e60f2c34480810762313c3ba879912960664210886327cd06ee25f84ae8117009c015808b037617f40c181bd883607a40488de30cba089c0df41bb8116009c0158161883616ba095c1611e3504a609589ec8223009c01585fd0b82080c790408b81160e9c094808b009e009c01580a10221066e8968203226d058607b8f18829744dc0e28e808253013c0458033004e00ac2fe81291e1a2e840a64129a67207245d081c5226d04468658e55038a3b9a045c12902220ec44a28157009e009c015811d014217f40458033025e313c0a5814f9e1a05361018f1282974ce4740816d0332026a097d0c91caa096c8674129907a013a088c04f004e00ac2fe814c820f013c013802b0bfa1f62052c3730b210286352824081171a5c03ec1bd0c624e0a027c07d0da2013c03e85fd096603541d892e108d21cdc05085db00ae041c088808b029e02cc1238011222e44f4868913f0c4e31a49858f868117013c03e92e1096603542fe80a108d2041c1ff886d0bce176c052808b0146066a045c4b301aa4b8423485fd0e6e004409480810296151417a811b09160cf4179808a820f01f42fe804f0966015c06a92e108d2041c1f380eb03061cdc050814f0166145c27185cf141202c408782692606007413782a90222171c43682a705fe179c1a1867e822312cc21b822f141204bc0a781bb23b501f6027807d0bea325a03ec04f09661374027816100fa4144027816100fa12cc02b8111059616fc20a923f0d3e1494059824721a2113489f4111809e058465183ff07b6028c082819b0296151400882f506c204420cdc4b3141204bc00891da80fb12cc21b8011045e0444097840d075201f2097c369141204bc16780b482c3013c2ed84b300ae16fc26e8415247e0584083814f07ce0c7460b80b125a6145c1b4930301bd041e083804e82c3013c02b815f830600720a7c4b300ae14942be83950722179428d91c08223176c259831d124a4762083cca307b6028c0408cbd0bce12cc92380570d12044427187f3020d039e07380b2819f2d8c2d6932a815709cc040404f9a2a013c12880ab02c21b448688e831f1a030600293628157013c1288d150181013e68a9133009e02ac13185f505be137420d879f096e1d94345819a8157053c12280cf0f3e02aa067c14f048a02ac02785f505be137420d84b70eca1a2c067839907cd033e122814f009e44f4868911722721a14379404f809e00540a782730146020412285ff0d12112433b877907960ec4868913f051a445a027c14f0306013a055d0d11e2a086c741404f84e6))) (q (ReplayFast.packedGroup 6 0x10e021804d8bee3332021c081009e17dc021808b01260c0c05087a12182430c321804c8143316c05f8bc903b9024e02780810086022c0c190bd01da432c1db90cd26d62d6c26184d11eca433c1a882950141010e040804f0086033c04987a11dca1c0486040938bee316c0c180ed01263bac77683b717424dac2688eee8127012c0f8803d174203d41db833101260ecc72d40f5a1b2396486d849d001a0d2a067c04f0102010c0c18ee703e203b486590cd0127127438d40438bee013c08e809318b6010c7728e5303e21a2464280cf01e9052e48f8c4f02d9010e2fb811d0096060c19885ff0d123214067932b129607bc02180bd06921084320920917921e4a049c04f010204740c190bd012602f40378b87219a108406e412b84da0ccc14540818102013c02585f7199a01548584081809e012c09580810bee333485790b9216213441818011216e3d841438a5b0b2e46fc467818d117207bc9a890b48103013c095804b030617dc66690b9216216c47718c5b1ca242bc19880811212023423b90b481030cc4184407b84be0d5a027c081009e01ec00a85f703d228cc110841307ca496a03dc04f002a013c040807b00a23c3203dc081009e052c02a803d030603142fb814f1cf644c489781f126fa02345a186092516203c89687c3023a1a2403d80cf0429053e025805521e1052e38c804e818b0b240764081809e0154040408383460f240804081809e0314041804b0101030601e8ea0810303040048719002a02040eb822c81833dbc9b180051466398a041c0550182180c08e814b029e189c0ad8001007e00cc09391e5048e09b4118882b010612747c4877f2275056e313811d0012470c5b9880f048e48ec8f28199024e46ec01980951f15053e2f891a8829703040258a331edd030602a80c0824300f401c8de881af00f401c8df28183012c06080090e320054313817723862dcc4078247266e48ea060cf6f0182398a062c019009d020689b8f1300120a72039c62d037d018687b80f721e9014e004896c809f014c0258183009e04ac076806121ce447488c8b43223501860c18053025603b402785f7009601cc040806127123e045a18f7e810343a487590ed1eda0a0426a815a80e7060c029812b01da013c0398081010e17dc0088c5b018a2d0c00481d71e0d021e8898b43222902068918281222217dc0088f0518b600f40408e7280e7012c87690e5009600447798c5b03ae00147304061a7123df2027c5f700a6060c09580ed009e018404383b701ae01cc18c934b03d2053c0a5812109b20f140e886548243383c090808107ee4a4c751414b9d12052c7c9414f9f0a44c4370912e81af018404383b7039e004462d80d705022d0c00481a3124e3a1c0468f1881af00447448f1b001a00e40f8896c810f45048968c5b029e004478b937d0f06203a030c04b21fe43ec07b90fc809f014c095818301da17dc0308087009e0edc9b880d727123e7462d86c50285035e192936b2275013e9c48f99009e3e5a043c18300a603b42fb808726e2035c0088c5b02c63c940e28e9082c7012c3248143893a0edc098c1430dfd035e2fb937122761274004818f0e3621640e98002810f17dc06b801100be316c04340d7a26a013c89b406180a604ac0c180ed0bee012c0b1817b00c2316c098805f1afe35ec77e80d71ee904c62fb80610262091c0c282db104e454a0c2c04b1cd6071477e41318bee01840c180ed009605fc27884730c5a0b4c3888abb0166017c1d184211dfa1924098844482f743dc140865311a21d1a0b1c5f700964414879865302f5056e3298500829f3e3c0a58e8481d700f498340a18d3a17dc050819902fa0dcc15280ea829b3e1c73e814b801a4d8a0a1c421143103ae34e80ea825717dc5d040ed8d2e4e0c136875f004a4a9c25c830e81d7181c07640a1876e181c3b780a104e20d4438584c30e2a36945da40a183160dec40384c311321b9203fc039001a000a029c07f0d2e4e0c136875f00a64a9a03fc08b00fe17fc08e85f1030603ac8fb85e90d12316c067894b265610840f78043017a0d2432085f10096028409581431bea3acc006829082870a0426d93390102387a095cf09094e39da050cef321da4ce47eb407f8116028403f85ff023a17c4025818301d647dc2f4868918b6033c4a5932b084207bc02180bd24120d24413812b050213244bb86410e4104ae78d81251d1103ae08e804b030603ac04980bd170e0bfc399820108c60f82075c5f117410286045807f0bfe04742f88183014247dc2f4868918b6033c4a5932b084210bc21e81ef14e2010c05e920907fa0d2443b88bf0c8203ac7928e91007a0aba075c11d093a11f4295874d0ea61d8428386bb020a091c8f280e92779028603f811d03061a2404981ef0086028405e8b8708420ff489d80dd893a098205ec5f106e62b8c0ff40a1a4c61f94210852b0fe6028203fc04b00fe022c2ff85f10306318c77b803d21e247dc87f937d2672203c7ed87c31576461c210841300f60234732407f80fe022e08e85f101161ddc1b9817d030206cc636407f8bfe04742f880bd23ee17a43448c5b019e19e44a5842100fe012c77e8e6b03e2129a067c7770e720dcc32d40bd823a17c402580bd012607bc87b828109a2194c1fe865511a2155205ec11d0ede1a24049894b0086) (q (ReplayFast.packedGroup 6 0x4b3488690ef221603dc883401d809e00b401d804b030643e4084801d1fc61bec77f404f80a6013c01d8ef1007600f402890dc80a7013c01680570076431c01d804f1de20474027802d0076012c0f890d10212316c2ff86831cbe4b9403f404f830600b4027867300be00ec03080531e463c9c9668b431e51014e0f8803d2672014c966914a80c3401480492cd1686402a027c02d009e017c08e802d0076012c0848061010207a4360408198b644fa030c68300c23af41488f2880c301842b5407f811a0ee4088814a80c306640a5405f80be01fc016803b0306024c043854f00763c5401e806080ff060c01d802d003a017c0bb803b1e2a0186028913880bf017c0f481f880bf00b4027803b0306007401d805f21a1013e027826680bf00b402b803b222e0474016803b00123c541dc92cd227e0a040a58199124e0234741404f896a09b43cd8068803b015c2a7801d25a6149c2a784e909fa122c17a811b022a0cec054404984ca039a021c04f277900c6132862d02fd00b60308055008600ec0259101008600ec02590ef006200b4021807f003e00ec025815f0092442c88382112219012603e80608063010c01d804b21de00b403080430076012c0c18031002201fc01d804b0be2316c11f8eff1fc6443434192f90175010e0308055009200b412f808100be01fc041911d22323dec1438042810700ec0419147277e450a041c03b1f29017e01680490102018401d92b902ba066402f807d1e063c6c95a8ea2810300b401d804b030600c401d802d0092018400892b90332017c0408f0280bf316c02f911e81030ee412f85f1023a4ae40c081990202203c0c4818b03de09c41b9932b068208f2024c06100aa012203fc25f0bee0d5a024c02d00c2012412f818300fa17dc62d817f09e218b416982c7015e08f408793248093060c00e802d04be00ec03f8f0b001217dc024407f805a4edc01d804b030601fc018c5f7006101fe01d825f003e01fc95c819904be00ec1dc813f02020f34794407f82d23c9c8a68aab049205fc432819904e900c600f825f02fe13c41b0836905a60b1c9d682f90e2202bc059810b074500b60188081005a0154030402d806200ec86b8031005a004401d800926c63e52016c031007600b488f405f801207c4745808d018900b60308c5b006200ec78e8031001200ec9b183b903e200f48e18a3b101e3a2c7ca802d0319016634485f11a1205d404183728063018401880590076012c85d8c5b009600ec2fd8c0103b201fc0c18011002a028402f8f750c924d8a02fc05f21dd01fe7368d831b0e03f477f40598062018402c826d066e031c9c181990076060c00480a10ad6033c00a8f6b218e134c52d91bf00fe46cc72e40cf9d3637c477780390945031e136833700224e0c0cc803b0012397c7788055011a07c486380c5877204da02cc061006209b402c833727124e0c0cc803b030600242b580a1018a00547d085fb00be031c01c8e0a818b04842ba40a198024e0c13685fb0d2a4bcc35783330c1a12bc18784bd0daa00741d2865707e10166018826d066e00449c181990bf600ec02586830ad6380454a8039018e3ca2018c0610076012c02c855b18b642ec87780311eee1a0c9b140318076012c73680390bee004477f8683038a075c883803122190166030803b00b2438402a8c5b0012431c0628e5e80b300ec025938901423e7c02a8c5b00123e0c02c814300fa3e6a050c0110142316c34180112712006402cc0591e163804062c3b900fe056202cc49d007a35ac0eb91a310fe21644628ac308fa1acc2dc85030b16158c1e383b91b420162050c1691e4e2aac02a8c5b007a00248948e9307721b740168a3a81270dac1b4826903ca05e203ec07d26a1020e09d8b8680c3020c00f8083180207a404193830332018401d8e8321a2003401c8c730ad63e340088f14810717dc041803b01220cdc0f481831a122edc3448d3c810f049c9c9897c810717dc01d913300763a0c030808300f6003401c8087007644f47c68139227d021e030808300f600ec89e913f027e006488b408380764344030808300763a0c01d800d222e4d8c3794083807644f4030803b226600ec741849d0076012c006807f10b21bf41c340818076012c8804061809600ec87c404fa70e4792021ccc30106203a01dc043080e00ea024c8ef0ad500ee021820f0bee010c02b803b217a012c02180571912060c3518ba10cd600ec8728087222100ee0c180430d4632245d0866b0076013c86590cd219e018414d921323023d9424984c3002201240aa8e5480c3055c6448ba121964334867829b1eca01840088ee680c3432c028c1f100a5013e01d804b216100ee01d804319122e840c186a30cd6484c8c080510986124c1dc800912ad00ee02186a319122e84030803300760024148403b808632243518ba1044a44dc01d83a1146607a47c587ad009e032a030c1830cd60146025806121e5013e34584170cb900ee006803a808701342fb8043009e02040498051217d024e02780810096010c8598ba121aa024c949801107ee3d9c26c8b948127010c027808118b63ba40f88e57009642cc00683b9024a023421081370332068c0bf817d21a609945c383728103010c02790c8808701340218081009e0054049803d00aa00240c18719018a0cd2049c0551dcd) (ReplayFast.packedGroup 6 0x3de02a908f080e421a063c01302ed02ee0d7923d055600840b692510d7e313a04fc59d19ea2ad2006c00d0096023e071800d011e00ac61580e3011e182c809408f818e0424071809f001a17fc30585e70bc6043c04780f72125023e05186090bfe023c20588291a2e0f9c21883d3071e08243ca80ba821f181c3058d15212d042e2f385e326ed031e304860b018e4212084c00d0212102c30485e309990426305909881ef13443ab8b9f212a218460d827a81c7038c30580ed213103d621e854907e903b6076800d013e182430385ff0c16179c2f180f5212e424c69784d1173e216c430889b22d6463c1ba935308fe124c1ca839708d21494120906b02d602cc84a8247051e1adc45c86e9046606a40d3830504fa0f5a07ac0ed013e003430385ff0c1624b407a8e491c9a13445cf8861231e181c305892d1c9a178c9a9849308160e5a07ac00d013e03b43058039125a0d9c09485e30c46191414440ed8c12182c84280e380a2003204fc60b013e4244063cd150019027e025800d801a009c04f800d003a031c818409f801a009c303809f001a007482b85ff20a600ac304903f00120f7c4288ddb07ee4a4c824409f813e003430380e3003a413c00e802920c9038e013800c813f0034304809f004e036e00e80e2813f003400e809f0c1217fc30584d101b60edc62f8b8510b621842499173113245ac1ba80ed01ea091c8a9804681eb007465687150dda0a0402340ed94ee067c12386210e2a32b206dc00d0bfe036c00e80270052412a06dc01d004e417a063c00d003a00a481d400f804e40f2006c0c701b6181c305800d0bfe027c84084d120f2420c012849326a62f5c43f842124962aec7dc92f501da07aa006c0c701b603d407b809f0c0e17fc30585e70bc60424852810b001a003c726812b2035042e1db83650261042626881a10216043c43f8108821f17fc30592f51ad6185c05f8eda821717fc30585e70bc600340078e490256405a084c36508f503de30385ff0c1642b48538109001a03dc3ef8e4e821317fc30590a7076e181c85684d1147603dc01e852b264a3b8207ac60b2132036c063809f0c0e17fc30590972126134407a80ed202503d61db83652539036e04f86090c16036c2e9908f01ea154c84240f58c12182c8479085157619bc66040db807e031c304860b20ee027c847908501ea14ac98f8cc11c86198c00680da81eb182c30486ab0bfe422407a8493109903de26891ad18bd031e305907b01ee0424006800f018d0426305809f20f603dc30490870bfe426c1db81091db20c0c85041099ad621641c38365214103de3059090813f182c07b809f2122182c07b809f20f642743058607213e17fc84d8609210e1e0c45481dd049e00e4063c14518b6391a04fc60b0bfe03dc30385e70bc6042404f907f210241f426890790eae2e7c147900f10c206641ba817d02fe420c37481e104ca07a43b380c700e61b243a0409f8bfe182c04f90a3076e042c303860b2152134451d8039007a425472585731db9042e006800f1c96406462d9094813f181c2ff860b093a027c852935310ee4554124409f8012081c303860b1616216484b809f1ad63b7a084c60b0bfe03dc30486070bc641dc844908d211612748478109202233348348a4b1ea641dc00880eb1da90426845849d211a246484440f78c12007407b8109004e40ba084c0f7003a04240139036821303dc2ff801d0212009c81a41098c0e03dc084801d004e084481c4109803a009c81940f781ee007401390630052413207bc10901ee009c24e801d0c12181c08586432089042e00e802b0c0e0edc9b58b5b09a200447a540f78bfe007408486090c0e182c085802720ae03dc023410b803a1824013903e821300742ff8109004e414a084c5ff0c0e182400e8027208204fc82e410793720fca081c05721210406125843481fb009484a40f5a1160094847403581ea3ab401a8e1881eb00dc09a40e7888207dc33d40df807a3c02067c00f033e0b148ce91bf0b1205c2063c55302ce1d42062d3291d2902f601e812281771cec33e40a9800621646ed8c3b07724462050c2ed05324802049c23914b5021e01e882e810700fc01c8e2081030584083407fa3a6009203ecba11fd90116170804480e700fc01c8e1c80c32d8c5c380bd06e207fa02fc40b1a2e040c14b4053990a11049929351129607bc2d189c90de20592028c40b047500b601683f4808b00fc45e402d8a92119a00ec02d041e007201dc76b0089007601d804b00a242ec028801d005a015c01d804b21a2316c03e929308824c9419890dd07ee15dc20288b3120a10ac1c284ab10a228248a888a12796179c1f440518bee014401680570076012c0c1805f00a64b341568f7704fe0c6487c90ef009600ec0f080511eee09fc00e802d00ae060c03e844125260f8c459864f05f601cc5518b9715f62e4430c827680bf014401d8a3318b63e32029c051003a00b402b803b00a600249b18f8280a7017c0c1802d00a600ec030913d259a44fc14087c70299018602f802d00764e2402586b908824a4c9928405081e10ac2558f9b116628241db93cb14ea179c40788a907d1017e01d938900fa3e32029c2670ce50146008801d8bee0072027c0df01d210b42358104803b013c01d804b2176013c01680570076012c0c1801d0ce6)))) (q (q (ReplayFast.packedGroup 6 0x2ca038c071002e015405b800d11bd02de0a2804900a21b242fb8011006a000c5d0806f0f56421c9c2908a80df1b24039907700de41ea038c1ed062a0c8c18d836906be0c8446580e1036e01c40088407028a0124070814d006a00ac2a381d922ae470c401816f161203840a2800d01f2465429c890e80e3012407083f507e64bac3a6874f081e04b434e82a9088249641d180e9016d0126024807101b203ac2a9919301c607b419082e90231038e03880d901d60124071800701c2087c008805523262aec1b38407028a003409d919500ca057207ac0f509323b540468e4281eb3b4c0468e4081d7038c06c804901c203d40758199034a067485380f98bd61a2448f87990276148c16040eb81c6001c03881d902de200c554807103b2038c003816f1006036402a80111e161e0c4a28efe81c7012412140d98092090c06c819d00e2076458287ff22a20624003880303a6470a06cc04901c2404c02480e1000e01c40ec80492132036405586a514a221744c68247001a424484b817323c21ffc83c915501fa25a412480ac81b301c40ec80ef0112023c04fc475001a34cc6979099004a094c249907908ae200c5849093013e1004842409f88ea00341299079004a124c00383b9253a1c0c2619347212d023e1158007212a050c12581d522ad022684c8103212242143519181190a130c2b7909280e30124038808901c2036484c9013000e023c0819091210a1a8c8c09213190a130c249909307861c1c4ab810120f1023e03880890092038406c9013213203bc04788451c8a076c04f83ab0de9027e72281db000e34cc697907901fa115c40184a502e62c240cc824b212616d448f8ab508d21c9a047c0710112012411580e101b2404c003909914de0fdc20d801920f242141dc80fd06221c0c6b181d5039a425c295835d028502260248055002203840158007011205142038367230e464c04783f7232a0194769872b1c81022602480110056038402a80891166153c126842125ee0fdc013815a8113001c01390a11dc2423c01e87ab0416420a038c07100920044005802b000e015404c8089211e166c785408980e2027c044800d056e0124008800b0056001c04c80d9214242ac68a9083093203fc40190ad01f216ac123833f214d036602480cf80220286013802a813f012403880110056015404c80e120ea06748638ef127ce25144078783217502660a2836708220384833839300aa41a2038c049048601240558071004e0282038c019009202ac00880172132067488b80cf2266003406c85eb156a0fdc04c8bcb21f20ee40388787048e3234984809e81332ad42f5859d0b061a24350869b0282342404c40d9a22e44e406c86a10d3644fc108913c81b3445c89c819d000e478487c82b70bd244f42d081c0819f005c84c819d000e1a9c3848317227244fc067863d07860f7c87c84c30ffe13dc0b8913d048e157c98540a195ae1a94528885d014226341239091011e09648f09079212e425407e896901fe02b68498531210902ae811802701c241aa053c55720f1012600b8048810f004c04340498092316c00880a500aa007402880872106077484740a580aa316c00e80510d9217dc07784071742038c8ca80650222047406b806f8e464202032c4070726421c76a86d721150126024801d2132036403781e9012206cc0b38127028e0192037c0d9003a426402480a503c20dcc0b381490236044c2a5857b00de041400c8b8701160bfa037c01d21320124052837303c2059c0a4811b0aa2424406c854b022615ec05586c90a5621142fb85d70d2217fc5c3877701164cac231863b1a0601bc399881106a1029600e884501b2426402485f7030205f40d9816704d202940a4811b022614ac2a5857b0aa202b40539091015603ac348865b0cba1cec9e2894a81d7007436485f7083e041432e86370c6a204429440d981d6007484c80490bee13c4006918124260364056881881d7007407580111dad03ae00e909904524244024810b212641e407e80ea8217007484c8229212217dc1bf808123c2094c5ce84f1108a1a947228019048e41ac002878f117a1ee40e593051a6642548499097021642120aac00d23b9012600e8159033206b416681b50022012476b801d21260cdc00e8e45003205548424049809201440ac918707ee00441668337036a06b42fb801d0032378c0ec815d0726390c93b8ed482bb2aec21080ef0222390483e80d705690126028815900220b3419b81b5035a066400e80490926420c72790a71dc215b43db818e82b7420c51c908e82b317dc69c41558786026a0a7c3c30dc105364a287b4828b00740144143a0d60d6484a413f8142095a09bc50b117104d630092ca819f1a9c0674131a59a44fa095c1cb02e504a602a85f70b8a06bc48f816d24a2148c62783e10de210bc4a5410b89a2042c9568a3b24ce220c24b849b07761634299405f80aa17dc02f41258d4a0aaa091cc4b0d3a312c0d7869702da49440a540fd8926127407e405d8d4601742464121a30215443518c852126015c84284e909ce1dd47aa909719821d4484a82f10dc241aa08ec40706ce41ea08acd152105044683b83671f75043e2f98a952159042e26892f91476220c93392ad11a20eec212852d06a904260c380fb21061534012875f198212a408587750ce9) (q (ReplayFast.packedGroup 6 0x5c28a909309f60f0c0904029803a42648098007000621640188401004a00a40078493212203cc658907880630074047909503964fb2014c475001a001c00e8253013e41e40ec80c2800300740008029005e404c0ab803f03aa0734044809f028500be016801d007a00fc01c802f1bde02fc70c402f803a464c92584411d5900b600e803d005e15cc77040298052316c016802f803a00e4727402d98b6014401680a5017900b600e9293264a02fc1fb852b0a9a00348ca80730072020c9268e4a805305a400e801100ba41ac7aa8845007a075404083371dae41e412380150466005c41383b9078a45541cf8a0d212e108422c9090804f00447c6401d804e00c402a80db003a00ac01885730882251c3da802f26c600c400e802b005211044a39293264a15dc0c180470bd6014c035880f005a1e0c4a7901e80630074015818300223d0c0259031001241449b190230046412447880111e8601e438e8992805f00740088f4d028a3d0a00cc5f5128e03ec2f4866501e1005e842801d001d00460088031004e00da008c02f03b2006400b8035002217ac3448ab50b3a1c9c9e2846916c62e1c48f820104320c7c4d24037805e076400c8017006a004484c8e4503b600c480985eb0d122ad404593c500c100be00b8011005e00c401b9099006a004483c90930792069458485d90ffe124c07e88a1004a424484a8beb22d2425a01bc011009200bc01881570f4d00c60348011002e017400c8049202617dc0188ccd09e241ac1238017006a0064364801100920114019402f802201240ab8017006a00dc02e8069202641e4045802f007501a600e824280bb414400e9098806f0044024816902ae005c02e80370e1201a43d3909880d3001c01385312122019c8424037802e05a402e8011009200cc00385eb02ae02ac3d3909919120b84848814300ce1004007402f802e00d400c86c9002202e47228d2f1a6600bc76b4019806e005c02e80090031017601a801120f2009c8184019809200440198037002e00fc00c800f00ba404c84c80670b0a4242033c0fd00cd017601b80ce801f003c8424059a132100484a4037802e00d40088049003a0cdc123825f20d600cc83c8009008900d600880350832105402c805d009600dc00b9090806f012400880330096016400c8035083617d400b8e45210a001401b82891742425a031c0452191017606584e100b900d62fa8397006a01660258011002e4262027c46f08c64cc201ac10d0bea2e840258011009200cc01a80172122020484b8e45000a00dc144803b8032421201ac049002200cc086800d232a17d48ee804b09260384809909520d6001c42082e10ea64da41ac402f811a0ee43c980030622026c90687b310b20fe41fd8425005e0e1c28682bf032500460088945009e002c01d803521060284027c03b006a00740288017210500ee01a804900c60fc41f99293085e00ec00681070b9e208c2bc857b15ce013c01585f7251620ec01880b50cb202c4136805913d619a406880d30e1a1aa2027c063252601241f8842f07e600d401d81070af62b9c05e801700aa00243d58027211d00ee031842d09c20fc4217843d252601240368c5b00761eb425580e900d21a9c059831d03be0d840a9804e80db018c1f98535085a01242558bda80c7004420983f70012015401a8049017a018c036911f000630ec8d188590762124c30a8201123e2fac2ff82d5030e1ccc5ea85c7091606c4233406d8826012405e83f7062101ae2f5894b170e168c2ac81350ef5018e01a840f07ee012423a806300d628e421083f515b2252a035c05508260fdc0048f0b1cf249dc39586d703b200ac600912880c7104c02480bd07ee00d4188800900aa468430a4035802e00d202dcef71de61c8c77e403580e20124035800d00b60fc41f988b100da0f4c2f4803500de191c39d8679010a018c5ed406fa52622c402483f107a627945ed405b806a104c2078049141203a41e98413081e00d41fa85470cea03a40248a08806b00d44a3803507e201c4035800d232a012401a83f50a76130428e851f040214541a7852b2496124c02a814507ee1b240378d63010602a201ac05500e201ac0a284410926012402d85e50d3a01b498f8035016e1d841e9851d0a3e08041d380af07e502de30d8661015f1b2406c406d8bca033499d405b80aa01c4035843d085e02dc2208493001a46540a2804923c232142f4928b005618e420180dd0a7603341e980e900da197c4f286690e96016c91483a3046e02ba036c055028a110421091950ea61d8c323873b0cf207bc042806300da4ef40ed824702e61ffc40188010f7e03d445185cb0d763b7206ec06b001a17a406e865107e50376220931f0092051401a806b001a4a2c8f0863900aa1d24334865f01b30fdc8d1806e816f150c279857f11b501ae2a686a300d630fc24782fd087a10bc2bf88930cbd028e20585f5072e345c00691e1014610c41e985470e8618ac1c7867680e30124203807103c2087c10b822303c6076468a837101c2051402a800d01ce27548ca802b029601bc01a81dd1c8642241028ed480e3101c0ec8145009201c462d924b263e345407084210a5618e4008802b00aa00341459195016e3efc83d909d238a04fc83640b7809202dc7dc8fc301ba3eea05bc03f22ae1b0c123849301d2) (ReplayFast.packedGroup 6 0x38462d85f705f614dc7c18e791fde004c3058005013a3c2c3c9808d02661efc49482e300ee0cb4326400b8002002c012803901c2316c043403986ce464c01483930026035a014c03d0072004c6fa40258016000401480250026037a014c0010022004c060402580520094005803d006e000463a80131e2500a6012800b01de00a41e183bd00760a0c26c803d03aa45d43128923104e16649058429027a032201dc0370002048c865402989b21b7c01280370bee002c0008011022e21848b581d303aa07348ba8d8108e21f2c0f481fb09f22cf2012c0370016000488b90d1004e008401281d50789008601b800107620ee41e190f9227206bc0104025a27e009487c86d1018d00962fb92cd226601e4994913c8017002c01280370bee00a487c911700120ee40138a3b17ce13640989132806f03840004029804a002c0008029024600dc872910f2222002402040378002048c008803b006e00240028f6f21e2398c5228b5d012214ac24981ab151100ee1dc84c4806f004401d80371edd00ee0008be7225a4e7451d842109861364898869d0ede498c1a887bd0d1a0a4a01bc0111f0a0f040018f8910b201fa014c5f70f960002012c00b004a28bc2fa80010022445c86892cd0b92038489f80bb227a44e40a78f8c804b17d40058011002e106c012911722663a0c00287930006455443f83291f19009600580170836000407085f500224a540129131221e3e1473d812309b20b9c8964025800217d494a800b002e106c07080110052124c012923f0762048c01a8f79217a444c88a8e6f22220a0c26a8005026d00d600085f5252a004419280351eca39540028be6806b17d40088a3b000a072473f8e0d029e39f2014c035000217d494a800b002e106c070801102460eac01483c31f0e39f40028a14806b00042fa92950016005c20d80e10022048c1d58029064a2d742888e0c805300447bc90bd222644545259110802f000407082bb14da0ec42498017057629b428e85f50962182c091804f07cd005e008911722662d747c6400b8002002c02880e08017000400b8029006a00440148f8321de0024001885916f220ac009800b0bee00dc2e48cd9223e44ac14182b122e900de0098f0b21de002400581292252185436b83f7049a447a01ac01101c2077462d8f7705561a0c8bd91010eba1a643c9915501c20aac0ee86a9025222cc210939d012e4412014c011080e2aec8c986d901c2108463a802903ba00d47b88e6521fe001446a4035802208e444180050d72192473482830dc500a620380e118ea461c1fb86d92326004401490e71eda43b47308005062500a60708009006a00a409480a8806b002400883cf234500a600480032556468c9c284930b76449a00bc001002200a42038abb230e464c36c809908420fdc1988c75002e3d8c85f90af21861654862401783ba005c0ca90b28053431c0ee90ba802f00447b083931ed5000600080170052015401b8c5b003a0144364803503ba420c05f80a4806f000400b80550052316c2fb801d002200dc83a803b211e393c7af82e124da20ac8ba90ad152a4b34855805f214201e484140378002005c02a802918b617dc00e80110092012c01b8f531a2a3d4435a8ba100a500de62d85f7003a2e8401886c900ba470c7dd80372119017600e86c9238620ac0298fb919d24202029c79322aa007400883b9062228ac51d83f70842346c03a404b803a41a4358906d0e8a322483389b720dd0126000801700aa00a462d85f7003a012c02490690d622e845f3907307720a24833404b802200747a98d151ea21ad43d540498002005c01485f71742004423a8001002e0154014801d055a01d427c80491f8a02540519080809311d462d801d01da4a2c8ca80491f76335c66d86451f86499c9568be7032a126c24b858d08a214ca024c283003a0b848ba92ff1726209c8b5873f119227b45d986ed0d5a392a01bc2e10ba900a602a801d002200a47a990692022001c8e1882b006a3eec170866d22ea422c994908c806b007484780ef080e02fc088800d232a0192014c029006e00d400e81dd022900ee00e8fc6806b007401d8fa3000e470c001880310b200d47e1824b02564fb201dc01d00220d9c2038abb23260e4c05f814d20f610840ca8f50806f007483a80991f6d00a600e801100523d3c83a900d000e1e4c001915510b200d4838803120ce28ac188807908420fdc68d906c806b007401291950926003407981088053007400880291e760b840038f5f27da000c68a8f5b10b20e347a84029803a00a4170901d003a303441593ed22ea043c855402985c200a4018c745014500a600e863923861e4c415915522ea08d41388029077228ac04a8311147610841fb84c31a360d4498a4029803a18e480790810cda4ca483f4017800200748359099002e404c0038031000610040128859001e124c25f80f320f1005e00e802900660b840088f55213217dc01a909100ae4b346448017212e0a848494035802200747aa8095007641e484280810e32391484b917913d900a6008801d1eaa426407780290bee00d4848803b210a1c6484b8313001200da01dc011003a3d54269803b092603f483c808101aa39141d88005147500ee008801d1eaa264c50a8037a0f200140408e44806b007484c801100ae460490992cd1912))) (q (ReplayFast.packedGroup 5 0x3d7c0048f831f3e3e84094828f1f3500561f1808d12c5003e2fb87370001002e0268000801300447ca40058002007400280090d4a013407090132122015c42e82cb001e055c0534009800a000400e909922661a9c15580e0800b11d4000801d0022001400480e121323d5400b80fd132600548424009803a17dc666801321310016000800b000e0024002802b154a333412f83371d05002e23a801b0002007400586ab11ae31f410680e12026426402c801700ce003a00dc001003a004401f81770066047c84c8c7101c1002e000801d002200840058f5500363e32010c001003a425489e801b824a0382005c00310fe11d4000801d0016006c0709099002e03f403c93070159006e2fb8ccd00f644fa00bc001003a005a005c475000200748e481390926002c0708017a13241e4352800d23c1002e000801d002217dc666825f213243e4059825523b60352000c00b00360002005c00b004a00dc01985f7002e445c868802700420b841e2913f259a44cc04a8a0d21f221943688e83000a4bd200bc0370bee00043e5803b007200940058037000200443058123232a005c0ab803100123dbc87290b121ee43cc0a790f4802f000401c860b232a009401b81230bee002c00880170836055c0208035221e3e14898912f029e44b2020c12f217900d6012800b02ae00043059195006e048c01d8039006600d47378005008900d6008803507620f0c91f8f87226e124c99f403b848e000401b800b066e17dc008817f030206b40f38042807300dc63a800080630044012800b006601140318f65217a24245f340258016000401280e10062010401f805118ea316c2fb80130f96048c01d87ab007e004497a805b012600fc0088e6500723dc2020c05118ea316c2fb81f300821f2c0ee80031fb61a4c7f04041802602f2018cc5b09b6014462d85f7003a004401885d31e5e01f40f98439045246542c38fe68063004c0288c5b0bee00440188e9f1eda1ae430587cb25f246547bd93851efd00c662d80311dca394c0028038806331d462d82e1008202540189175104e45ac90589ed01ca116a018c03121d9010663a8c5b0bee010441591750f964472020d1c316f2001473887451cc100ee0088009000a0cc435c8649075a0b841e240258016000407085f718b6021c012803d007601440ee8fe28077004462d8087007601440ee8f768077316c04391c3105600ec2fb80131de20b848ba8f29152a4b3402f8f271e3a01e477f403d8a0a1a0a01dcc5b0bee1e4c90580391cbe1c5c0628e9500be3a4c9668e6d00f23a2a01cc7930f7e04cc04682e300ee10840e381d124ee177469340258022) (q (ReplayFast.packedGroup 4 0x38400586a5190a011c003800d08ea05542fa800f00063d4483e84d3005e1d02001c00500120384017800f07720004002800b001a11d40aa85f30012038400e801100aa08ac3528c85008e001c0018be710b23d6c5858f58801f0004002800b001a11d40aa85f30bea0024070801d00aa08ac3528c85008e10447dd908920ee422c01783c9001d0036002800901c2007407b8009000a015407080010456002c3528c85008e104400e800d02aa3efc84d85f5238e0f0c83d802f001f001c8e1880325ea22ac0a89306801b0014203800b800a00240708001003a00b4005802b001e003485086a70aae0064841400f800a00240708055003a423a006c00d0012002c0158007000a0384016917a801b0024070801d00223d7a005c0050012038401680550002007400892930816420c00590a1001a0adc8558f5f00f2423a005c00500120384000801d08ea1a9c011855701ed002600285f70002002c007807b04be05fc00f819918b617dc00e801100aa017c27c8009002e447c85091011d16451c0098129013a0ee426c80151e39005e02a85f718b600f402f801d002e423c8779129005204e4895401780be134c00d8079002e443200dc05f18b600748558e930252021c1739148802f017c00e8079051e420c09491068013017c02a801d0022) (ReplayFast.packedGroup 0 0xe8011000208ac002800900aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40175 : (runProg 6 (evenMask 217) (s40175,get4 s40175 0) p40175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s40175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7473 u61 61),(R u1 Z4 1)⟩,⟨Z1201,Z5086,Z1201,Z1201⟩,⟨(R Z1950 u54 54),Z5813,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2603 113),(R Z6900 u61 61),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u67 Z332 67),Z3707,Z7595,(R u67 Z332 67)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2110,Z6116,Z2110,Z2110⟩,⟨Z2840,(R Z7014 u37 37),Z2840,Z2840⟩⟩,⟨⟨Z638,Z4736,(R Z7753 u61 61),Z638⟩,⟨(R u32 Z1521 32),Z5357,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6340,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3038,(R Z7137 u37 37),Z3038,Z3038⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4905,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,Z5597,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z6564,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7368,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3533,Z7513,(R u4 Z153 4)⟩,⟨(R u96 Z1241 96),Z5132,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R (R Z2652 u50 50) u51 51),Z6939,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3764,(R Z7617 u61 61),Z403⟩,⟨Z1402,Z5258,Z1402,Z1402⟩,⟨(R Z2159 u10 10),Z6146,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2934 113),(R Z7060 u37 37),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4763,Z7784,(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z5393,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6395,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3074,Z7161,Z3074,Z3074⟩⟩,⟨⟨(R u4 Z995 4),Z4936,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5669,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z6597 u61 61),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3327,(R Z7397 u61 61),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z247,Z3614,Z7533,Z247⟩,⟨(R (R Z1304 u73 73) u81 81),Z5150,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2019 119),Z6042,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2678,Z6961,Z2678,Z2678⟩⟩,⟨⟨Z531,Z3847,Z7699,Z531⟩,⟨(R u32 Z1431 32),Z5275,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z6258,Z2183,Z2183⟩,⟨Z2979,Z7084,Z2979,Z2979⟩⟩,⟨⟨Z747,Z4797,Z7821,Z747⟩,⟨(R u96 Z1602 96),Z5459,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,⟨Z3141,Z7311,Z3141,Z3141⟩⟩,⟨⟨(R Z1041 u68 68),Z5017,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u4 Z1827 4),Z5712,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2468 48),Z6630,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3385,Z7417,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3647,Z7564,(R (R Z295 u66 66) u69 69)⟩,⟨Z1342,Z5179,Z1342,Z1342⟩,⟨(R u112 Z2058 112),Z6078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6992,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z565,Z3873,(R Z7731 u61 61),Z565⟩,⟨(R u21 Z1483 21),Z5303,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2219,Z6306,Z2219,Z2219⟩,⟨Z3005,(R Z7106 u61 61),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5547,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6534,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3192 118),Z7343,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u118 Z1134 118),Z5063,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1866 u68 68),Z5770,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2487 112),(R Z6707 u61 61),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3443,Z7451,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,(R Z7487 u61 61),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1210 32),Z5094,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5827,Z1955,Z1955⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6922,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u67 Z345 67),Z3716,Z7599,(R u67 Z345 67)⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨(R Z2130 u97 97),Z6128,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7020,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R Z644 u9 9),Z4742,Z7766,(R Z644 u9 9)⟩,⟨(R u32 Z1531 32),Z5362,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R Z6348 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3046,Z7143,Z3046,Z3046⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4912,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5637,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2401,(R Z6568 u61 61),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7374 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3559,Z7519,(R u4 Z160 4)⟩,⟨(R u96 Z1247 96),Z5138,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5867,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2664,(R Z6945 u61 61),Z2664,Z2664⟩⟩,⟨⟨(R u74 Z498 74),Z3799,Z7630,(R u74 Z498 74)⟩,⟨Z1408,Z5262,Z1408,Z1408⟩,⟨Z2165,Z6164,Z2165,Z2165⟩,⟨Z2942,(R Z7067 u61 61),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z704 74),Z4773,(R Z7795 u61 61),(R u74 Z704 74)⟩,⟨(R u32 Z1573 32),Z5401,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2292,Z6410,Z2292,Z2292⟩,⟨Z3080,(R Z7172 u61 61),Z3080,Z3080⟩⟩,⟨⟨(R u4 Z1009 4),Z4946,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨(R u112 Z2433 112),(R Z6604 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,Z7402,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z262,Z3618,(R Z7539 u37 37),Z262⟩,⟨Z1312,Z5155,Z1312,Z1312⟩,⟨(R u119 Z2023 119),Z6058,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 Z2772 118),Z6965,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3852,(R Z7705 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5286,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,Z6266,Z2197,Z2197⟩,⟨Z2985,Z7088,Z2985,Z2985⟩⟩,⟨⟨Z762,Z4805,(R Z7841 u61 61),Z762⟩,⟨(R u96 Z1606 96),Z5473,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z6494,Z2336,Z2336⟩,⟨(R Z3152 u117 117),Z7317,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u21 Z1050 21),Z5023,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u4 Z1834 4),Z5733,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u112 Z2474 112),(R Z6650 u61 61),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,Z7434,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z300,Z3672,Z7579,Z300⟩,⟨(R u74 Z1350 74),Z5184,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z6092,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2821 119),Z6998,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 Z595 74),Z3877,Z7735,(R u74 Z595 74)⟩,⟨Z1502,Z5308,Z1502,Z1502⟩,⟨Z2228,Z6312,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),Z7121,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4867,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5565,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),(R Z6539 u37 37),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R Z3232 u55 55) u61 61),Z7350,(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R u118 Z1140 118),Z5067,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1870 u68 68),Z5775,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6885,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3452,Z7455,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3506,Z7492,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1218 32),Z5108,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,Z5839,Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z6926,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3741,(R Z7605 u37 37),(R u4 Z359 4)⟩,⟨Z1390,Z5233,Z1390,Z1390⟩,⟨(R (R Z2135 u73 73) u97 97),Z6134,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u118 Z2878 118),Z7034,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z660,Z4749,(R Z7770 u37 37),Z660⟩,⟨(R u32 Z1535 32),Z5376,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R Z6370 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3050,(R Z7149 u37 37),Z3050,Z3050⟩⟩,⟨⟨(R u67 Z968 67),Z4923,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5653,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2405 48),Z6576,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z7380,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3564,(R Z7523 u37 37),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5142,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z5879,Z2007,Z2007⟩,⟨Z2670,Z6950,Z2670,Z2670⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3827,(R Z7689 u37 37),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨Z2170,Z6238,Z2170,Z2170⟩,⟨Z2962,Z7072,Z2962,Z2962⟩⟩,⟨⟨Z724,Z4778,(R Z7801 u37 37),Z724⟩,⟨(R u32 Z1578 32),Z5406,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2317 u37 37),(R Z6418 u37 37),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3099,(R Z7299 u37 37),Z3099,Z3099⟩⟩,⟨⟨Z1022,Z4994,Z1022,Z1022⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R Z6619 u37 37),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3351,Z7408,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z269,Z3633,(R (R Z7545 u37 37) u61 61),Z269⟩,⟨(R Z1330 u10 10),Z5164,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z6067,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2777 118),Z6982,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u67 Z546 67),Z3857,(R (R Z7711 u37 37) u61 61),(R u67 Z546 67)⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z6286,Z2203,Z2203⟩,⟨Z2991,(R Z7094 u61 61),Z2991,Z2991⟩⟩,⟨⟨Z773,Z4839,Z773,Z773⟩,⟨(R u32 Z1628 32),Z5522,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,(R Z6504 u37 37),Z2340,Z2340⟩,⟨(R Z3157 u117 117),Z7322,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5041,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z6667,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,Z7441,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z309,Z3684,Z7585,Z309⟩,⟨Z1360,Z5191,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R Z6098 u61 61),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2831 119),Z7002,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z620,Z3881,(R Z7741 u37 37),Z620⟩,⟨Z1511,Z5330,Z1511,Z1511⟩,⟨Z2235,(R Z6318 u37 37),Z2235,Z2235⟩,⟨Z3026,(R Z7127 u61 61),Z3026,Z3026⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4877,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5573,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6546,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3249,Z7355,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1160 21),Z5071,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5783,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2552 113),Z6890,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z7461 u37 37),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3522,Z7498,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1232 96),Z5116,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1967 118),Z5849,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2647,Z6933,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z372 4),Z3760,(R (R Z7611 u37 37) u61 61),(R u4 Z372 4)⟩,⟨Z1398,Z5250,Z1398,Z1398⟩,⟨Z2141,(R Z6139 u37 37),Z2141,Z2141⟩,⟨(R u113 Z2927 113),Z7054,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4757,Z7776,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6379,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3060,Z7155,Z3060,Z3060⟩⟩,⟨⟨Z989,Z4930,Z989,Z989⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨(R u48 Z2409 48),Z6593,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3323,Z7386,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3575,Z7529,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1284,Z5146,Z1284,Z1284⟩,⟨(R u119 Z2015 119),Z6030,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2674,Z6956,Z2674,Z2674⟩⟩,⟨⟨Z512,Z3831,Z7695,Z512⟩,⟨(R u32 Z1420 32),Z5271,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),Z6252,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7076,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4787,(R (R Z7807 u37 37) u61 61),Z739⟩,⟨(R u32 Z1582 32),Z5416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2328,Z6424,Z2328,Z2328⟩,⟨Z3132,Z7305,Z3132,Z3132⟩⟩,⟨⟨Z1037,Z5007,Z1037,Z1037⟩,⟨(R u4 Z1822 4),Z5703,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u48 Z2461 48),(R (R Z6625 u37 37) u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3372,Z7413,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z288,Z3641,(R Z7551 u61 61),Z288⟩,⟨Z1337,Z5172,Z1337,Z1337⟩,⟨(R u48 Z2045 48),Z6073,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6986,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u67 Z556 67),Z3863,Z7720,(R u67 Z556 67)⟩,⟨Z1466,Z5298,Z1466,Z1466⟩,⟨Z2209,Z6298,Z2209,Z2209⟩,⟨Z2996,Z7100,Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4853,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5530,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨(R Z3181 u61 61),Z7326,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z1095,Z5057,Z1095,Z1095⟩,⟨Z1852,Z5761,Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z6671 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,(R Z7445 u37 37),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3701,(R Z7589 u37 37),(R Z322 u3 3)⟩,⟨Z1371,Z5197,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),Z6110,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7008 u61 61),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z628,Z3885,(R (R Z7747 u37 37) u61 61),Z628⟩,⟨(R Z1516 u85 85),Z5338,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2239,Z6324,Z2239,Z2239⟩,⟨Z3032,Z7131,Z3032,Z3032⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4900,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5581,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6560,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u119 Z3254 119),(R Z7362 u37 37),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u119 Z1192 119),Z5080,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1937,Z5787,Z1937,Z1937⟩,⟨(R u113 Z2556 113),Z6894,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,(R (R Z7467 u37 37) u61 61),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3495,Z7476,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1203 32),Z5087,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5815,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z6918,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u67 Z333 67),Z3708,(R Z7596 u61 61),(R u67 Z333 67)⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7015 u37 37) u61 61),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z639 u9 9),Z4737,Z7756,(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z5359,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6342,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3041,Z7138,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4906,Z936,Z936⟩,⟨(R Z1734 u33 33),Z5603,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2388 112),(R Z6565 u61 61),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7369 u61 61),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3540,(R Z7514 u37 37),(R u4 Z155 4)⟩,⟨(R u96 Z1242 96),Z5133,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1984,Z5861,Z1984,Z1984⟩,⟨Z2659,Z6940,Z2659,Z2659⟩⟩,⟨⟨(R Z404 u68 68),Z3793,Z7620,(R Z404 u68 68)⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨(R Z2161 u10 10),Z6148,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u113 Z2936 113),Z7061,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4768,Z7785,(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5395,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6396,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,(R Z7162 u61 61),Z3075,Z3075⟩⟩,⟨⟨(R u4 Z999 4),Z4937,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5670,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z6598 u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z249,Z3615,Z7536,Z249⟩,⟨(R (R Z1305 u73 73) u81 81),Z5151,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 Z2020 119),Z6046,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2679,Z6962,Z2679,Z2679⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3848,Z7702,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5276,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z2982,Z7085,Z2982,Z2982⟩⟩,⟨⟨Z748,Z4799,(R Z7822 u61 61),Z748⟩,⟨(R u96 Z1603 96),Z5464,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,Z6444,Z2333,Z2333⟩,⟨Z3143,(R Z7312 u37 37),Z3143,Z3143⟩⟩,⟨⟨(R u21 Z1044 21),Z5018,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u4 Z1828 4),Z5716,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2471 48),Z6632,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,Z7420,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3649,(R Z7565 u61 61),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1343 74),Z5181,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2061 112),Z6080,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2818 119),(R Z6993 u37 37),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u4 Z573 4),Z3874,(R Z7732 u61 61),(R u4 Z573 4)⟩,⟨(R Z1489 u61 61),Z5304,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2223,Z6307,Z2223,Z2223⟩,⟨Z3006,Z7118,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5548,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z6536,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3193 118),Z7344,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u118 Z1137 118),Z5064,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1867 u68 68),Z5771,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2506 113),(R Z6708 u61 61),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3445,(R Z7452 u61 61),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7488 u61 61),(R u1 Z41 1)⟩,⟨(R u32 Z1212 32),Z5097,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1956 118),Z5834,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6923,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3719,Z7602,(R Z350 u69 69)⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R (R Z2131 u73 73) u97 97),Z6129,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7021 u61 61),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z647,Z4743,(R Z7767 u61 61),Z647⟩,⟨(R u32 Z1532 32),Z5368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6350,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3047,(R Z7144 u61 61),Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4915,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5642,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z6570 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7375 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3560,Z7520,(R u4 Z161 4)⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨(R Z2002 u55 55),Z5870,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2666,Z6946,Z2666,Z2666⟩⟩,⟨⟨(R u74 Z501 74),Z3800,(R Z7631 u61 61),(R u74 Z501 74)⟩,⟨Z1409,Z5263,Z1409,Z1409⟩,⟨(R u74 Z2166 74),(R Z6166 u61 61),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2946,Z7068,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z714 74),Z4774,(R Z7796 u61 61),(R u74 Z714 74)⟩,⟨(R u32 Z1574 32),Z5402,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3081,Z7293,Z3081,Z3081⟩⟩,⟨⟨Z1016,Z4957,Z1016,Z1016⟩,⟨(R u67 Z1800 67),Z5686,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2434 112),(R Z6606 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,(R Z7403 u37 37),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z263,Z3619,(R Z7540 u37 37),Z263⟩,⟨Z1316,Z5156,Z1316,Z1316⟩,⟨Z2025,Z6062,Z2025,Z2025⟩,⟨(R u118 Z2774 118),Z6968,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u67 Z543 67),Z3854,(R Z7706 u37 37),(R u67 Z543 67)⟩,⟨(R u96 Z1446 96),Z5290,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2199,Z6268,Z2199,Z2199⟩,⟨Z2986,Z7089,Z2986,Z2986⟩⟩,⟨⟨Z765,Z4807,(R Z7842 u61 61),Z765⟩,⟨(R u96 Z1607 96),Z5488,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,(R Z6501 u37 37),Z2337,Z2337⟩,⟨(R Z3153 u117 117),Z7318,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5028,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u4 Z1837 4),Z5737,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u112 Z2475 112),(R Z6652 u61 61),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,Z7435,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z303,Z3675,(R Z7580 u37 37),Z303⟩,⟨(R u74 Z1352 74),Z5185,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),Z6093,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2822 119),Z6999,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 Z607 74),Z3878,Z7738,(R u74 Z607 74)⟩,⟨Z1504,Z5309,Z1504,Z1504⟩,⟨Z2229,Z6314,Z2229,Z2229⟩,⟨(R (R Z3021 u51 51) u57 57),Z7122,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z4868,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5566,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R Z6540 u37 37),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7352 u61 61),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u118 Z1141 118),Z5068,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1899,Z5776,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6886,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3454,Z7458,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3517,(R Z7493 u37 37),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1219 32),Z5109,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1960 118),Z5841,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2628,Z6929,Z2628,Z2628⟩⟩,⟨⟨(R u4 Z360 4),Z3756,(R Z7606 u37 37),(R u4 Z360 4)⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u118 Z2879 118),(R Z7035 u61 61),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4751,(R Z7773 u37 37),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5377,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z6372 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3051,(R Z7150 u37 37),Z3051,Z3051⟩⟩,⟨⟨(R u67 Z972 67),Z4926,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5657,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2406 48),Z6578,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,Z7381,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3566,Z7524,(R u4 (R Z165 u3 3) 4)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5143,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2009 119),Z5930,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2671,(R Z6951 u37 37),Z2671,Z2671⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3828,Z7690,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5267,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2171 74),Z6242,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2965,Z7073,Z2965,Z2965⟩⟩,⟨⟨Z735,Z4779,(R (R Z7802 u37 37) u61 61),Z735⟩,⟨(R u32 Z1579 32),Z5407,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6419 u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3101,Z7300,Z3101,Z3101⟩⟩,⟨⟨Z1028,Z4996,Z1028,Z1028⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R u48 Z2456 48),(R Z6620 u37 37),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3352,Z7409,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z270,Z3635,Z7546,Z270⟩,⟨(R Z1333 u10 10),Z5166,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z6068,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2778 118),Z6983,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u67 Z547 67),Z3859,Z7712,(R u67 Z547 67)⟩,⟨(R u96 Z1456 96),Z5294,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6288,Z2204,Z2204⟩,⟨Z2993,Z7097,Z2993,Z2993⟩⟩,⟨⟨Z774,Z4843,Z774,Z774⟩,⟨(R u32 Z1629 32),Z5525,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6506,Z2341,Z2341⟩,⟨Z3158,Z7323,Z3158,Z3158⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5053,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1846,Z5746,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z6668,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,Z7442,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z310,Z3688,Z7586,Z310⟩,⟨Z1362,Z5192,Z1362,Z1362⟩,⟨(R u112 Z2076 112),(R Z6100 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2832 119),Z7003,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z621,Z3882,(R Z7742 u37 37),Z621⟩,⟨(R Z1513 u85 85),Z5333,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2236,(R Z6319 u37 37),Z2236,Z2236⟩,⟨Z3029,Z7128,Z3029,Z3029⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4888,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5574,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6548,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3250,Z7359,Z3250,Z3250⟩⟩,⟨⟨(R Z1173 u55 55),Z5072,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5784,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6891,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3460,(R Z7462 u37 37),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3524,Z7499,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1235 96),Z5122,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1969 118),Z5851,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2648,Z6935,Z2648,Z2648⟩⟩,⟨⟨Z377,Z3761,Z7612,Z377⟩,⟨Z1399,Z5251,Z1399,Z1399⟩,⟨Z2142,(R Z6140 u37 37),Z2142,Z2142⟩,⟨(R u113 Z2928 113),Z7057,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4758,Z7779,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3061,Z7156,Z3061,Z3061⟩⟩,⟨⟨Z990,Z4931,Z990,Z990⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z6594,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3324,(R Z7387 u61 61),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3579,(R Z7530 u61 61),(R u1 Z205 1)⟩,⟨Z1287,Z5147,Z1287,Z1287⟩,⟨Z2016,Z6032,Z2016,Z2016⟩,⟨Z2675,Z6957,Z2675,Z2675⟩⟩,⟨⟨Z518,Z3832,(R Z7696 u61 61),Z518⟩,⟨(R u32 Z1425 32),Z5272,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2180 74),Z6253,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7079,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z4789,(R Z7815 u37 37),Z740⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,Z6426,Z2329,Z2329⟩,⟨Z3134,Z7307,Z3134,Z3134⟩⟩,⟨⟨(R Z1038 u68 68),Z5013,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1824,Z5704,Z1824,Z1824⟩,⟨(R u48 Z2462 48),(R (R Z6626 u37 37) u61 61),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z289,Z3642,Z7554,Z289⟩,⟨(R u74 Z1339 74),Z5173,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),Z6074,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6989,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z557,Z3864,Z7721,Z557⟩,⟨(R u21 Z1471 21),Z5299,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2214,Z6299,Z2214,Z2214⟩,⟨Z2997,Z7101,Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1638 32),Z5537,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2345,Z6528,Z2345,Z2345⟩,⟨(R (R Z3182 u54 54) u61 61),Z7329,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u21 Z1101 21),Z5058,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1856,Z5762,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z6672 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,Z7446,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3703,Z7590,(R Z323 u3 3)⟩,⟨Z1372,Z5198,Z1372,Z1372⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6113,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7009 u37 37),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z632,Z3886,Z7748,Z632⟩,⟨(R Z1517 u85 85),Z5352,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨Z3033,Z7134,Z3033,Z3033⟩⟩,⟨⟨(R Z931 u81 81),Z4902,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5583,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z6561,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,Z7363,Z3260,Z3260⟩⟩,⟨⟨(R u119 Z1193 119),Z5081,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1942,Z5788,Z1942,Z1942⟩,⟨(R u113 Z2557 113),Z6895,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,Z7468,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3496,(R Z7478 u61 61),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1206 32),Z5091,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1953 118),Z5816,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2605 113),Z6919,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z3710,(R Z7597 u37 37),Z336⟩,⟨Z1378,Z5211,Z1378,Z1378⟩,⟨Z2115,Z6120,Z2115,Z2115⟩,⟨(R Z2865 u55 55),Z7016,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z640 u9 9),Z4739,Z7757,(R Z640 u9 9)⟩,⟨(R u32 Z1523 32),Z5360,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6344,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3044,Z7139,Z3044,Z3044⟩⟩,⟨⟨Z941,Z4909,Z941,Z941⟩,⟨(R (R Z1735 u33 33) u50 50),Z5616,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6566 u61 61),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7370 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3553,Z7515,(R u4 Z158 4)⟩,⟨(R u96 Z1244 96),Z5136,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1995,Z5862,Z1995,Z1995⟩,⟨Z2662,Z6943,Z2662,Z2662⟩⟩,⟨⟨(R Z405 u68 68),Z3794,Z7621,(R Z405 u68 68)⟩,⟨Z1405,Z5260,Z1405,Z1405⟩,⟨(R Z2162 u10 10),Z6160,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2937 113),Z7065,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4769,(R Z7786 u61 61),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z5396,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R Z6400 u61 61),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,Z7170,Z3077,Z3077⟩⟩,⟨⟨(R u4 Z1005 4),Z4938,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1796,Z5671,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R Z6600 u61 61),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,Z7400,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z258,Z3616,Z7537,Z258⟩,⟨(R (R Z1306 u73 73) u81 81),Z5152,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2021,Z6048,Z2021,Z2021⟩,⟨Z2680,(R Z6963 u37 37),Z2680,Z2680⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3849,Z7703,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5279,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2191,(R Z6262 u37 37),Z2191,Z2191⟩,⟨Z2983,Z7086,Z2983,Z2983⟩⟩,⟨⟨Z749,Z4801,(R Z7831 u61 61),Z749⟩,⟨(R u96 Z1604 96),Z5467,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,(R Z6446 u61 61),Z2334,Z2334⟩,⟨Z3147,Z7313,Z3147,Z3147⟩⟩,⟨⟨(R u21 Z1045 21),Z5019,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1830,Z5720,Z1830,Z1830⟩,⟨(R u112 Z2472 112),Z6646,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,Z7421,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3651,(R Z7566 u61 61),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z5182,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2064 112),Z6089,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2819 119),Z6994,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3875,(R Z7733 u37 37),(R Z588 u10 10)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨Z2226,Z6308,Z2226,Z2226⟩,⟨Z3009,Z7119,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4863,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5550,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R Z6537 u37 37),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,(R Z7345 u37 37),Z3207,Z3207⟩⟩,⟨⟨Z1138,Z5065,Z1138,Z1138⟩,⟨(R Z1868 u68 68),Z5772,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2508 113),(R Z6710 u61 61),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3446,(R Z7453 u37 37),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3503,Z7490,(R u1 Z42 1)⟩,⟨(R u32 Z1215 32),Z5100,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z5836,Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R Z6924 u37 37),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u4 Z354 4),Z3733,Z7603,(R u4 Z354 4)⟩,⟨Z1388,Z5225,Z1388,Z1388⟩,⟨(R (R Z2133 u73 73) u97 97),Z6130,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7025,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z648,Z4745,(R Z7768 u61 61),Z648⟩,⟨(R u32 Z1533 32),Z5374,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6362,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3048,(R Z7145 u37 37),Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4916,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1755,Z5649,Z1755,Z1755⟩,⟨(R u48 Z2403 48),(R Z6572 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7376 u37 37) u61 61),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3561,(R Z7521 u61 61),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1255,Z5140,Z1255,Z1255⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨Z2668,Z6948,Z2668,Z2668⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R Z7632 u61 61),(R u74 Z504 74)⟩,⟨Z1410,Z5264,Z1410,Z1410⟩,⟨Z2167,(R Z6168 u61 61),Z2167,Z2167⟩,⟨Z2958,Z7069,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z715 74),Z4775,(R Z7797 u37 37),(R u74 Z715 74)⟩,⟨(R u32 Z1575 32),Z5404,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z6416,Z2302,Z2302⟩,⟨Z3086,Z7297,Z3086,Z3086⟩⟩,⟨⟨Z1017,Z4960,Z1017,Z1017⟩,⟨(R u67 Z1809 67),Z5687,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2435 112),(R Z6608 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,Z7404,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z267,Z3620,(R Z7543 u37 37),Z267⟩,⟨(R Z1328 u10 10),Z5157,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2030,Z6065,Z2030,Z2030⟩,⟨(R u118 Z2775 118),Z6969,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z544,Z3855,(R Z7709 u37 37),Z544⟩,⟨(R u96 Z1450 96),Z5291,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z6272,Z2201,Z2201⟩,⟨Z2987,Z7092,Z2987,Z2987⟩⟩,⟨⟨Z771,Z4816,(R Z7852 u61 61),Z771⟩,⟨(R u96 Z1608 96),Z5505,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,(R Z6502 u37 37),Z2338,Z2338⟩,⟨(R Z3155 u117 117),(R Z7319 u61 61),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5030,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R u4 Z1838 4),Z5743,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u112 Z2476 112),Z6664,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,(R Z7436 u37 37),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z304,Z3679,Z7581,Z304⟩,⟨(R u74 Z1353 74),Z5186,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6094,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2823 119),(R Z7000 u61 61),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z616 u68 68),Z3879,Z7739,(R Z616 u68 68)⟩,⟨Z1505,Z5311,Z1505,Z1505⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨(R (R Z3023 u51 51) u57 57),Z7125,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4870,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5570,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6542,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3236 u55 55),Z7353,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z1142 u85 85),Z5069,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5777,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2550 113),Z6887,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z7459,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3519,Z7494,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1221 32),Z5110,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1962 118),Z5842,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2645,Z6930,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z365 4),Z3758,(R Z7609 u37 37),(R u4 Z365 4)⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨Z2138,(R Z6137 u37 37),Z2138,Z2138⟩,⟨(R u113 Z2921 113),(R Z7036 u61 61),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4752,(R Z7774 u37 37),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5378,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6374,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3052,(R (R Z7151 u37 37) u61 61),Z3052,Z3052⟩⟩,⟨⟨(R u67 Z979 67),Z4927,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5658,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2407 48),Z6580,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R Z7382 u61 61),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3569,Z7525,(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5144,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z5942,Z2010,Z2010⟩,⟨Z2672,Z6952,Z2672,Z2672⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3829,Z7691,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5269,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),Z6244,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7074 u37 37),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z736,Z4782,(R Z7805 u37 37),Z736⟩,⟨(R u32 Z1580 32),Z5413,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2326,(R Z6420 u37 37),Z2326,Z2326⟩,⟨Z3103,Z7301,Z3103,Z3103⟩⟩,⟨⟨Z1030,Z5000,Z1030,Z1030⟩,⟨Z1820,Z5697,Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R Z6622 u37 37),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3357,(R Z7410 u61 61),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z272,Z3637,Z7549,Z272⟩,⟨Z1335,Z5167,Z1335,Z1335⟩,⟨(R u48 Z2039 48),(R Z6070 u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2779 118),(R Z6984 u37 37),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z548,Z3860,Z7716,Z548⟩,⟨(R u96 Z1457 96),Z5296,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,(R Z6290 u61 61),Z2205,Z2205⟩,⟨Z2994,Z7098,Z2994,Z2994⟩⟩,⟨⟨Z775,Z4847,Z775,Z775⟩,⟨(R u32 Z1632 32),Z5526,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,Z6508,Z2342,Z2342⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7324 u37 37),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5055,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1847,Z5749,Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R Z6669 u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,(R Z7443 u61 61),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z320,Z3697,(R Z7587 u61 61),Z320⟩,⟨Z1363,Z5193,Z1363,Z1363⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u119 Z2833 119),Z7006,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z622,Z3883,(R Z7745 u37 37),Z622⟩,⟨(R Z1514 u85 85),Z5336,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2237,(R Z6320 u37 37),Z2237,Z2237⟩,⟨Z3030,(R Z7129 u37 37),Z3030,Z3030⟩⟩,⟨⟨Z920,Z4889,Z920,Z920⟩,⟨(R u96 Z1654 96),Z5575,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6557,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u119 Z3251 119),Z7360,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u119 Z1181 119),Z5077,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5785,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6892,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3462,(R Z7465 u37 37),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3525,(R Z7500 u61 61),(R (R u67 Z139 67) u68 68)⟩,⟨(R u96 Z1236 96),Z5127,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1970 118),Z5852,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6936,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z400 u68 68),Z3762,Z7615,(R Z400 u68 68)⟩,⟨Z1400,Z5253,Z1400,Z1400⟩,⟨Z2144,Z6142,Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z7058,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z4760,Z7780,Z671⟩,⟨(R u96 Z1557 96),Z5389,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6390,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3067,(R Z7157 u61 61),Z3067,Z3067⟩⟩,⟨⟨(R u4 Z992 4),Z4932,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5666,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6595,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3325,Z7395,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3591,(R Z7531 u37 37),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5148,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2017 119),Z6038,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2676,(R Z6958 u61 61),Z2676,Z2676⟩⟩,⟨⟨Z519,Z3842,(R Z7697 u37 37),Z519⟩,⟨(R u32 Z1426 32),Z5273,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2181 74),Z6254,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2973,(R Z7081 u61 61),Z2973,Z2973⟩⟩,⟨⟨Z741,Z4791,(R (R Z7816 u37 37) u61 61),Z741⟩,⟨(R u96 Z1600 96),Z5425,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,Z6428,Z2330,Z2330⟩,⟨Z3137,Z7309,Z3137,Z3137⟩⟩,⟨⟨(R Z1039 u68 68),Z5014,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1825 4),Z5706,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2465 48),(R (R Z6627 u37 37) u61 61),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3378,(R Z7415 u37 37),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z293,Z3644,Z7555,Z293⟩,⟨Z1340,Z5177,Z1340,Z1340⟩,⟨(R u48 Z2048 48),Z6075,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6990,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u67 Z558 67),Z3866,(R Z7722 u61 61),(R u67 Z558 67)⟩,⟨(R u21 Z1474 21),Z5301,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2217,Z6300,Z2217,Z2217⟩,⟨Z2998,Z7104,Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5543,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2346,(R Z6530 u61 61),Z2346,Z2346⟩,⟨(R Z3184 u54 54),Z7330,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u21 Z1103 21),Z5061,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1858,Z5764,Z1858,Z1858⟩,⟨(R u112 Z2484 112),Z6704,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,Z7447,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3704,Z7591,(R Z326 u3 3)⟩,⟨Z1373,Z5201,Z1373,Z1373⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6114,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7010 u37 37),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z633,Z4733,Z7751,Z633⟩,⟨(R Z1518 u85 85),Z5353,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨Z3034,Z7135,Z3034,Z3034⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4903,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5585,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6562,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z7364,Z3264,Z3264⟩⟩,⟨⟨(R u119 Z1194 119),Z5082,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1946 u37 37),Z5795,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 Z2558 113),Z6898,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7471,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,Z7486,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1209 32),Z5092,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6921,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u67 Z344 67),Z3713,Z7598,(R u67 Z344 67)⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨Z2121,Z6126,Z2121,Z2121⟩,⟨(R Z2866 u54 54),Z7019,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z643 u9 9),Z4741,(R Z7758 u61 61),(R Z643 u9 9)⟩,⟨(R u32 Z1530 32),Z5361,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R Z6346 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3045,Z7142,Z3045,Z3045⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4910,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5624,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),(R Z6567 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7371 u37 37),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3555,Z7516,(R u4 Z159 4)⟩,⟨(R u96 Z1245 96),Z5137,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1999 u37 37),Z5865,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2663,Z6944,Z2663,Z2663⟩⟩,⟨⟨(R u74 Z497 74),Z3797,(R Z7622 u61 61),(R u74 Z497 74)⟩,⟨Z1407,Z5261,Z1407,Z1407⟩,⟨Z2164,Z6162,Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z7066,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4770,Z7794,(R u74 Z702 74)⟩,⟨Z1572,Z5397,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z6408,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,(R Z7171 u61 61),Z3078,Z3078⟩⟩,⟨⟨(R u4 Z1008 4),Z4940,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u67 Z1798 67),Z5680,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2432 112),(R Z6602 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,Z7401,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z261,Z3617,(R Z7538 u61 61),Z261⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨(R u119 Z2022 119),Z6050,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 Z2771 118),Z6964,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3850,(R Z7704 u61 61),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2193,(R Z6264 u37 37),Z2193,Z2193⟩,⟨Z2984,(R Z7087 u37 37),Z2984,Z2984⟩⟩,⟨⟨Z761,Z4803,(R Z7832 u61 61),Z761⟩,⟨(R u96 Z1605 96),Z5470,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,(R Z6448 u61 61),Z2335,Z2335⟩,⟨Z3150,Z7314,Z3150,Z3150⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5020,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u4 Z1831 4),Z5727,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,(R Z7422 u61 61),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3653,Z7578,(R Z299 u66 66)⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨(R u112 Z2065 112),Z6090,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2820 119),Z6995,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 Z594 74),Z3876,Z7734,(R u74 Z594 74)⟩,⟨Z1499,Z5306,Z1499,Z1499⟩,⟨Z2227,Z6310,Z2227,Z2227⟩,⟨Z3018,(R Z7120 u37 37),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4864,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5564,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R Z6538 u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7346,Z3211,Z3211⟩⟩,⟨⟨(R u118 Z1139 118),Z5066,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1869 u68 68),Z5773,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2512 113),(R Z6712 u61 61),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z7454,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3505,Z7491,(R u1 Z45 1)⟩,⟨(R u32 Z1216 32),Z5104,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1958 118),Z5837,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2616 113),Z6925,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z3735,(R Z7604 u61 61),Z356⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨(R (R Z2134 u73 73) u97 97),Z6131,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u119 Z2873 119),(R Z7026 u61 61),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z654,Z4746,(R Z7769 u37 37),Z654⟩,⟨(R u32 Z1534 32),Z5375,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6366,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3049,(R Z7146 u37 37),Z3049,Z3049⟩⟩,⟨⟨Z967,Z4921,Z967,Z967⟩,⟨(R Z1759 u97 97),Z5651,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2404 48),Z6574,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z7377,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3563,Z7522,(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5141,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2006 119),Z5872,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2669,Z6949,Z2669,Z2669⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3826,Z7688,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨(R u74 Z2169 74),Z6234,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2959,Z7071,Z2959,Z2959⟩⟩,⟨⟨Z721,Z4777,(R Z7800 u37 37),Z721⟩,⟨(R u32 Z1576 32),Z5405,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,(R Z6417 u37 37),Z2308,Z2308⟩,⟨Z3092,Z7298,Z3092,Z3092⟩⟩,⟨⟨Z1019,Z4992,Z1019,Z1019⟩,⟨(R Z1812 u97 97),Z5691,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2436 112),(R Z6617 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,Z7405,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z268,Z3632,(R Z7544 u37 37),Z268⟩,⟨Z1329,Z5160,Z1329,Z1329⟩,⟨(R u48 Z2032 48),Z6066,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2776 118),(R Z6970 u61 61),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z545,Z3856,(R Z7710 u37 37),Z545⟩,⟨(R u96 Z1451 96),Z5292,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z6284,Z2202,Z2202⟩,⟨Z2988,Z7093,Z2988,Z2988⟩⟩,⟨⟨Z772,Z4820,Z772,Z772⟩,⟨(R u32 Z1627 32),Z5507,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,(R Z6503 u37 37),Z2339,Z2339⟩,⟨(R Z3156 u117 117),Z7321,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u21 Z1056 21),Z5036,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1839,Z5744,Z1839,Z1839⟩,⟨(R u112 Z2477 112),Z6665,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3424,Z7437,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z308,Z3680,Z7582,Z308⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6095,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2830 119),(R Z7001 u37 37),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z618,Z3880,(R Z7740 u61 61),Z618⟩,⟨Z1508,Z5312,Z1508,Z1508⟩,⟨Z2231,(R Z6317 u37 37),Z2231,Z2231⟩,⟨(R (R Z3025 u51 51) u57 57),Z7126,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4875,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5571,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6544,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3248 119),(R Z7354 u37 37),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1148,Z5070,Z1148,Z1148⟩,⟨(R (R Z1919 u69 69) u97 97),Z5778,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2551 113),Z6888,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,(R Z7460 u61 61),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3521,Z7495,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1229 96),Z5113,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1966 118),Z5846,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2646,Z6932,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z366 4),Z3759,(R Z7610 u37 37),(R u4 Z366 4)⟩,⟨Z1397,Z5248,Z1397,Z1397⟩,⟨Z2139,(R Z6138 u37 37),Z2139,Z2139⟩,⟨(R u113 Z2924 113),Z7053,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z668 u69 69),Z4754,(R (R Z7775 u37 37) u61 61),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5379,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6378,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3054,Z7152,Z3054,Z3054⟩⟩,⟨⟨(R Z984 u81 81),Z4929,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5659,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2408 48),Z6592,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3572,Z7528,(R u1 Z199 1)⟩,⟨Z1281,Z5145,Z1281,Z1281⟩,⟨Z2014,Z5943,Z2014,Z2014⟩,⟨Z2673,Z6953,Z2673,Z2673⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3830,Z7694,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1419 32),Z5270,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z6250,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7075,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z4785,(R Z7806 u37 37),Z737⟩,⟨(R u32 Z1581 32),Z5414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2327,Z6422,Z2327,Z2327⟩,⟨Z3104,Z7304,Z3104,Z3104⟩⟩,⟨⟨(R Z1036 u68 68),Z5001,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1821,Z5702,Z1821,Z1821⟩,⟨(R u48 Z2458 48),(R Z6624 u37 37),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3359,Z7412,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z287,Z3639,Z7550,Z287⟩,⟨(R u74 Z1336 74),Z5170,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2041 48),(R Z6072 u37 37),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2780 118),Z6985,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u67 Z555 67),Z3861,(R Z7717 u61 61),(R u67 Z555 67)⟩,⟨(R u96 Z1458 96),Z5297,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2208,Z6297,Z2208,Z2208⟩,⟨Z2995,(R Z7099 u37 37),Z2995,Z2995⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R u32 Z1635 32),Z5529,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2343,Z6512,Z2343,Z2343⟩,⟨(R (R Z3180 u54 54) u61 61),Z7325,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5056,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1850,Z5751,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R Z6670 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,Z7444,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3699,Z7588,(R Z321 u3 3)⟩,⟨Z1369,Z5196,Z1369,Z1369⟩,⟨Z2084,Z6108,Z2084,Z2084⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7007,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z627,Z3884,(R Z7746 u37 37),Z627⟩,⟨Z1515,Z5337,Z1515,Z1515⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨Z3031,Z7130,Z3031,Z3031⟩⟩,⟨⟨Z927,Z4893,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5576,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6559,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u119 Z3252 119),(R Z7361 u61 61),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u119 Z1184 119),Z5078,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6893 u37 37),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3463,(R Z7466 u37 37),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3528,Z7512,(R u4 Z152 4)⟩,⟨(R u96 Z1238 96),Z5131,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1972,Z5857,Z1972,Z1972⟩,⟨(R (R Z2651 u50 50) u51 51),Z6937,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z401 u68 68),Z3763,Z7616,(R Z401 u68 68)⟩,⟨Z1401,Z5256,Z1401,Z1401⟩,⟨(R Z2158 u10 10),Z6144,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2933 113),Z7059,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z680,Z4762,(R Z7781 u61 61),Z680⟩,⟨(R u96 Z1558 96),Z5390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6392,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3068,Z7160,Z3068,Z3068⟩⟩,⟨⟨Z993,Z4935,Z993,Z993⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5668,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6596,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R Z7396 u61 61),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3613,Z7532,(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1302 u81 81),Z5149,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2018,Z6040,Z2018,Z2018⟩,⟨Z2677,Z6960,Z2677,Z2677⟩⟩,⟨⟨Z522,Z3843,Z7698,Z522⟩,⟨(R u32 Z1430 32),Z5274,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2182 74),Z6255,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2976,Z7082,Z2976,Z2976⟩⟩,⟨⟨Z746,Z4793,(R (R Z7817 u37 37) u61 61),Z746⟩,⟨(R u96 Z1601 96),Z5458,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2331,Z6440,Z2331,Z2331⟩,⟨Z3138,Z7310,Z3138,Z3138⟩⟩,⟨⟨(R Z1040 u68 68),Z5015,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1826,Z5707,Z1826,Z1826⟩,⟨(R u48 Z2466 48),(R (R Z6628 u37 37) u61 61),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3384,Z7416,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3645,(R Z7556 u61 61),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1341 74),Z5178,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2050 48),Z6076,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6991 u61 61),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z561 u73 73),Z3868,Z7730,(R Z561 u73 73)⟩,⟨(R u21 Z1480 21),Z5302,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2218,Z6305,Z2218,Z2218⟩,⟨Z2999,Z7105,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4860,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5544,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2347,(R Z6532 u61 61),Z2347,Z2347⟩,⟨(R u118 Z3189 118),(R Z7331 u61 61),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z1121 u54 54),Z5062,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1865,Z5768,Z1865,Z1865⟩,⟨(R u112 Z2485 112),(R Z6705 u61 61),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,Z7450,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3706,Z7594,(R u67 Z331 67)⟩,⟨Z1374,Z5202,Z1374,Z1374⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6115,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7013 u37 37),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z634,Z4735,Z7752,Z634⟩,⟨(R u32 Z1520 32),Z5356,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6338,Z2242,Z2242⟩,⟨Z3035,(R Z7136 u61 61),Z3035,Z3035⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4904,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z6563,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7367,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1195 u85 85),Z5083,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5801,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6899,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3489,Z7472,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40175 ok40175)
