import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s25352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297933711458680799248) (lf 57349) (lf 57349)) (node (lf 104465417232550) (lf 9298239990318203011150) (lf 104465417232550) (lf 104465417232550)) (node (lf 1728595) (lf 1098956382323769358) (lf 1728595) (lf 1728595)) (lf 9298276040563618513108)) (node (node (lf 25839664226311) (lf 8855220867485170778140) (lf 25839664226311) (lf 25839664226311)) (node (lf 16711622837) (lf 88520216461326) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 747687705479266340) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 12416393353) (lf 9298239963929923944478) (lf 12416393353) (lf 12416393353)) (node (lf 2105521) (lf 91270270599206) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 909835983762571334) (lf 14967038159) (lf 14967038159)) (lf 3162411)) (node (node (lf 99517145063557) (lf 9150666020136072118318) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314784459) (lf 639585921796259848) (lf 129207314784459) (lf 129207314784459)) (lf 16846266603) (lf 3178869))) (node (node (node (lf 1351813) (lf 8043744265628499492880) (lf 1351813) (lf 1351813)) (node (lf 16174686383) (lf 9372081028500401651824) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 8707745990788493377558) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445950812216)) (node (node (lf 927837191354310794) (lf 8043699236229295472668) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 747686059164614682) (lf 4094124077) (lf 4094124077)) (node (lf 104575551798932480008470554) (lf 945846089083928612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3318163)) (node (node (lf 120409073868939) (lf 7379535393577343860780) (lf 120409073868939) (lf 120409073868939)) (node (lf 112713432342661) (lf 1157536168196784198) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 1126010965705211978) (lf 1827025) (lf 1827025)) (lf 3178821)) (node (node (lf 11678318759) (lf 7896134305132256542774) (lf 11678318759) (lf 11678318759)) (node (lf 7315497029) (lf 7305793433487435923464) (lf 7315497029) (lf 7315497029)) (lf 130307900154029) (lf 3391869))) (node (node (node (lf 13745036271621) (lf 8043744270026546003992) (lf 13745036271621) (lf 13745036271621)) (node (lf 11363716799950966136868) (lf 1157532865501102088) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804037) (lf 82471291830294) (lf 14832804037) (lf 14832804037)) (lf 9372081034555501134010)) (node (node (lf 14295441541) (lf 8043555122140730982430) (lf 14295441541) (lf 14295441541)) (node (lf 4228341807) (lf 1157562553523453978) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 909818392113397798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 34636696870935) (lf 9298086849239174463532) (lf 34636696870935) (lf 34636696870935)) (node (lf 12027664488512367419398) (lf 1062960573539254346) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1990891) (lf 3227987)) (node (node (lf 101716168319113) (lf 8855364999165921312826) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556239) (lf 1125974681821560840) (lf 61028197556239) (lf 61028197556239)) (lf 7584210991) (lf 1144052856904466556))) (node (node (node (lf 900812294652502148) (lf 9371657643955939688476) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282290327) (lf 1157509776159227918) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 9224254827052323602458) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131196)) (node (node (lf 47830836371463) (lf 9297996769550045495326) (lf 47830836371463) (lf 47830836371463)) (node (lf 499761) (lf 141298250989604) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 9224263857341322543172) (lf 16980353237) (lf 16980353237)) (lf 3326235)) (node (node (lf 270367) (lf 7600896323561772761134) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 141303082827884) (lf 110514274869385) (lf 110514274869385)) (lf 909351) (lf 3473761)) (node (node (lf 7315365933) (lf 8855401037858544992332) (lf 7315365933) (lf 7315365933)) (node (lf 5436465169) (lf 8707745986390446866446) (lf 5436465169) (lf 5436465169)) (lf 16443662547) (lf 6346391609265000529936)))) (node (node (node (node (lf 1597579) (lf 8855220860888101011472) (lf 1597579) (lf 1597579)) (node (lf 104465350049934) (lf 9298239993616737894484) (lf 104465350049934) (lf 104465350049934)) (node (lf 185823505580115) (lf 7231862349700968775702) (lf 185823505580115) (lf 185823505580115)) (lf 9298276040562678857908)) (node (node (lf 43433863536647) (lf 9371765730346996776988) (lf 43433863536647) (lf 43433863536647)) (node (lf 4094124059) (lf 882794047717539862) (lf 4094124059) (lf 4094124059)) (node (lf 16711885001) (lf 7748515306650433257508) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 50029859676187) (lf 7527046293573482151976) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630403) (lf 1157533969039278148) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 1062958371093446726) (lf 14966972575) (lf 14966972575)) (lf 3326251)) (node (node (lf 810742502202318980) (lf 9372062977818008420398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8634058124478226456770) (lf 675614718278418440) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1941613) (lf 3408249))) (node (node (node (lf 1543577607) (lf 6346382606463792283672) (lf 1543577607) (lf 1543577607)) (node (lf 16174686377) (lf 141303082745889) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230532) (lf 8707754997987748134934) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 16712114361)) (node (node (lf 5435957263) (lf 8855419025868775440412) (lf 5435957263) (lf 5435957263)) (node (lf 8389107765) (lf 909815645750247450) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 9003074047650059616292) (lf 121510733439131) (lf 121510733439131)) (lf 3449251)) (node (node (lf 981886983818403978) (lf 9150422824656682041388) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907840311429) (lf 1157554859894734918) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810641) (lf 1126015363751788626) (lf 1810641) (lf 1810641)) (lf 3342661)) (node (node (lf 22542605918217) (lf 9371909859828724056118) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 882780301674709000) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 6198817663272125448220) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443220149) (lf 945844441561317384) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254355) (lf 7453223280784909303834) (lf 65426915254355) (lf 65426915254355)) (lf 9372076526007534436538)) (node (node (lf 14295670941) (lf 8043564129339985739806) (lf 14295670941) (lf 14295670941)) (node (lf 8523341871) (lf 891802896977936420) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1062940778907402278) (lf 6241869901) (lf 6241869901)) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 9298113870836938735660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661167575234) (lf 111061479899210) (lf 117661167575234) (lf 117661167575234)) (lf 1941733) (lf 3391829)) (node (node (lf 6789194545579406164104) (lf 8855419042361449857082) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300559) (lf 675618016813301774) (lf 114912858300559) (lf 114912858300559)) (lf 8523735119) (lf 7526956208386795044880))) (node (node (node (lf 13624369291) (lf 6862963500321660567580) (lf 13624369291) (lf 13624369291)) (node (lf 3825639465) (lf 1157516373229092878) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 909811795043631130) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089087)) (node (node (lf 118208171548823) (lf 7896125284738862252062) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 1157532867514368038) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9224281871739832057924) (lf 6376087631) (lf 6376087631)) (lf 3473693)) (node (node (lf 1319071) (lf 9371783754641110941742) (lf 1319071) (lf 1319071)) (node (lf 14027399365) (lf 10805493870) (lf 14027399365) (lf 14027399365)) (lf 16175112393) (lf 3178861)) (node (node (lf 1062952877965025444) (lf 9150666036628746534988) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436416017) (lf 891790799464349710) (lf 5436416017) (lf 5436416017)) (lf 1990867) (lf 8043492064049366286352)))) (node (node (node (node (lf 2483101701) (lf 9371783738148436525072) (lf 2483101701) (lf 2483101701)) (node (lf 3288702993) (lf 9372026971011221946454) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056162730178) (lf 9002749780780306956310) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8121147479)) (node (node (lf 9961593105864873598982) (lf 8043618171436002656284) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8254873627) (lf 88520753266710) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978123) (lf 8707755005684329529380) (lf 67626206978123) (lf 67626206978123)) (lf 2105585)) (node (node (lf 1270064574955225115) (lf 9372080988917983051816) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 46734412161093) (lf 1157554859760517188) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 108859570896966) (lf 761937) (lf 761937)) (lf 3350935)) (node (node (lf 1026919682631049348) (lf 9371864822732938641460) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058124478159274122) (lf 7231862342004387381256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68726792233005) (lf 3506553))) (node (node (node (lf 2617368583) (lf 6862900447727854010392) (lf 2617368583) (lf 2617368583)) (node (lf 16308986037) (lf 1157503178686709768) (lf 16308986037) (lf 16308986037)) (node (lf 134705007206611) (lf 909809595483504662) (lf 134705007206611) (lf 134705007206611)) (lf 69827377979451)) (node (node (lf 936836693155233928) (lf 9372026939125384740892) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685107373) (lf 1157554856941944858) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1125990074984284196) (lf 122610245066907) (lf 122610245066907)) (lf 3383707)) (node (node (lf 6241361947) (lf 8043681230626878980140) (lf 6241361947) (lf 6241361947)) (node (lf 8412634141899923931268) (lf 141300532625478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105561) (lf 134148338385006) (lf 2105561) (lf 2105561)) (lf 3490121)) (node (node (lf 101716168335525) (lf 9372062982216054931510) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769924) (lf 909801898902110216) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104127393965) (lf 3473791))) (node (node (node (lf 110510650499205) (lf 6862900449926877265948) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416622757) (lf 88519813742600) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 9224110711864247484442) (lf 65426780905495) (lf 65426780905495)) (lf 68727329366077)) (node (node (lf 116560313417880) (lf 8043591150937750011934) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325087) (lf 945846092506480676) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 91267384852518) (lf 6241820701) (lf 6241820701)) (lf 3375385)) (node (node (lf 105014032031895) (lf 9371927868729675431980) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 141301337931858) (lf 40136939708425) (lf 40136939708425)) (lf 16443613413) (lf 3359063)) (node (node (lf 19998916652) (lf 9298239979323086733370) (lf 19998916652) (lf 19998916652)) (node (lf 122609439694991) (lf 6125057700878335901710) (lf 122609439694991) (lf 122609439694991)) (lf 111225898279995991998988336) (lf 6420169578360718196752))) (node (node (node (lf 5167620113) (lf 7895981168451274506268) (lf 5167620113) (lf 5167620113)) (node (lf 8120639529) (lf 909815644944941070) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1062934182374506522) (lf 8120901717) (lf 8120901717)) (lf 69827243663455)) (node (node (lf 117658348617879) (lf 8855364983772758523934) (lf 117658348617879) (lf 117658348617879)) (node (lf 1548473) (lf 1157536166049300518) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 1062957271581818948) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 1351717) (lf 7896134300734210031662) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1157562559563251828) (lf 1663051) (lf 1663051)) (lf 16174882985) (lf 3285391)) (node (node (lf 1433647) (lf 9372062994310682837068) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 945833994992893966) (lf 16174948559) (lf 16174948559)) (lf 66528305913909) (lf 6420241635954756255760)))) (node (node (node (node (lf 4630814725) (lf 7896125277042280857616) (lf 4630814725) (lf 4630814725)) (node (lf 7583703057) (lf 9372026973210245202010) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954113218) (lf 747680008897871894) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69826975031351)) (node (node (lf 783713206245908618) (lf 9371783744745506291740) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16845889723) (lf 141297311465494) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694859) (lf 7748542328248197529636) (lf 67626072694859) (lf 67626072694859)) (lf 3227907)) (node (node (lf 102814874558603) (lf 8855220876281263800364) (lf 102814874558603) (lf 102814874558603)) (node (lf 1459212463588810756) (lf 141300398473284) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056849) (lf 945866980341727306) (lf 1056849) (lf 1056849)) (lf 3473729)) (node (node (lf 3154436103) (lf 9372080995515052818484) (lf 3154436103) (lf 3154436103)) (node (lf 5167996997) (lf 738665113598590984) (lf 5167996997) (lf 5167996997)) (lf 1639378441399271468) (lf 3244411))) (node (node (node (lf 4765048839) (lf 8043555118842196099096) (lf 4765048839) (lf 4765048839)) (node (lf 16241868980) (lf 1157515273314795528) (lf 16241868980) (lf 16241868980)) (node (lf 16443416787) (lf 1062931982814380054) (lf 16443416787) (lf 16443416787)) (lf 140204713140467)) (node (node (lf 10537345157) (lf 6420241643651337650206) (lf 10537345157) (lf 10537345157)) (node (lf 16980091061) (lf 1157559254988521498) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 882796794349125670) (lf 138003407790235) (lf 138003407790235)) (lf 3244301)) (node (node (lf 14832607389) (lf 9150503889449974857772) (lf 14832607389) (lf 14832607389)) (node (lf 43435608825863) (lf 1126008769299300422) (lf 43435608825863) (lf 43435608825863)) (lf 9445732885817342951584) (lf 3260747)) (node (node (lf 11879653543) (lf 8855355991966666555450) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298815684) (lf 9224434961141814099976) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 9298240007368015970476) (lf 981891931754414110))) (node (node (node (lf 110512261243017) (lf 8043492070646436053020) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639143) (lf 141296371941384) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748119) (lf 7453367395972985421850) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792889672121417788)) (node (node (lf 17044108140551) (lf 7822257243650597011486) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325175) (lf 141298250924068) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 7453376426261984362564) (lf 14832853197) (lf 14832853197)) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 9298276000423524368428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101460473106039078920) (lf 1126015366369067090) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16443547813) (lf 3342687)) (node (node (lf 368677) (lf 9372081006510169096264) (lf 368677) (lf 368677)) (node (lf 999913480378728590) (lf 738668412133474318) (lf 999913480378728590) (lf 999913480378728590)) (lf 16175177905) (lf 7895909104260166680592))) (node (node (node (lf 1207006484530069508) (lf 6862972507520915324956) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 12416639129) (lf 1157554856136638478) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1098962979393536026) (lf 8120901657) (lf 8120901657)) (lf 140204578693311)) (node (node (lf 10330573028833030774806) (lf 8855419026968287068190) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515697) (lf 91270270533670) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 107760059269188) (lf 14967070935) (lf 14967070935)) (lf 3211559)) (node (node (lf 1315079681179164676) (lf 9371873826633658515502) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181425459019851) (lf 6051171642093026263048) (lf 181425459019851) (lf 181425459019851)) (lf 131956697792680) (lf 3457393)) (node (node (lf 7449468943) (lf 8855419053356566134862) (lf 7449468943) (lf 7449468943)) (node (lf 14027432081) (lf 9224434964440348983310) (lf 14027432081) (lf 14027432081)) (lf 139104933028021) (lf 7527046280379342618640))))) (node (node (node (node (node (lf 17314136068) (lf 9371720687753653223440) (lf 17314136068) (lf 17314136068)) (node (lf 96768768655502) (lf 9372026966613175435342) (lf 96768768655502) (lf 96768768655502)) (node (lf 50033618231379) (lf 1125977980356444174) (lf 50033618231379) (lf 50033618231379)) (lf 9298276040563618513076)) (node (node (lf 25840603766799) (lf 9371729701549977747484) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 141296774594574) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 747687706016137252) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 7969822190145161576584) (lf 9372026940224896368670) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105505) (lf 141298385207334) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 909835984299442246) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 125906229469349) (lf 9298239972726016966702) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410282221707) (lf 6051207670890045292552) (lf 120410282221707) (lf 120410282221707)) (lf 15906726091) (lf 3309941))) (node (node (node (lf 1613957) (lf 9372026932528314974224) (lf 1613957) (lf 1613957)) (node (lf 11879686313) (lf 9372081032898448162936) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 882787997719232534) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259286072)) (node (node (lf 1187857) (lf 9371864809538799108124) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 882794047985975322) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 945846089620799524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326211)) (node (node (lf 837756402579759242) (lf 7527109346167288709164) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111478853765) (lf 945864784204152902) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105567) (lf 1126010965705277514) (lf 2105567) (lf 2105567)) (lf 3227973)) (node (node (lf 12215189671) (lf 9150512902146787754038) (lf 12215189671) (lf 12215189671)) (node (lf 114912724082885) (lf 7453367386077380771848) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823917) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 9372026936926361485336) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515701) (lf 891801246032773128) (lf 1515701) (lf 1515701)) (node (lf 16443416773) (lf 1098960780370280470) (lf 16443416773) (lf 16443416773)) (lf 9372081034555501002938)) (node (node (lf 14295670937) (lf 9297933719155262193694) (lf 14295670937) (lf 14295670937)) (node (lf 4228341791) (lf 747687708901818404) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 8707809049979369701414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408145)) (node (node (lf 52228882915351) (lf 9371873825534146887724) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393167559) (lf 111061479833674) (lf 118211393167559) (lf 118211393167559)) (lf 1925315) (lf 3277139)) (node (node (lf 12416524453) (lf 9298086856935755857978) (lf 12416524453) (lf 12416524453)) (node (lf 61029271330887) (lf 6051207674188580175886) (lf 61029271330887) (lf 61029271330887)) (lf 69826572574799) (lf 5756068777307456864272))) (node (node (node (lf 900812294652559497) (lf 6862945485923151052828) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855785096552431766) (lf 738678859104550926) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976533143) (lf 891797395997245466) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345000124)) (node (node (lf 10256777044238889312262) (lf 9371783745845017919518) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 466993) (lf 1125990077601628196) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 7748542345840383574084) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 14027399367) (lf 1126029660020228204) (lf 14027399367) (lf 14027399367)) (lf 974919) (lf 3490145)) (node (node (lf 130304007577765) (lf 8855419052257054507084) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 882783599672721422) (lf 7583965261) (lf 7583965261)) (lf 2007283) (lf 6862900443329807499280)))) (node (node (node (node (lf 13020250244) (lf 9371729694952907980816) (lf 13020250244) (lf 13020250244)) (node (lf 3288719401) (lf 9372026969911710318676) (lf 3288719401) (lf 3288719401)) (node (lf 185823505596499) (lf 7453223278585886048278) (lf 185823505596499) (lf 185823505596499)) (lf 8523817079)) (node (node (lf 43433863667727) (lf 7379535384781250838556) (lf 43433863667727) (lf 43433863667727)) (node (lf 8254890043) (lf 1157533965952270358) (lf 8254890043) (lf 8254890043)) (node (lf 1794139) (lf 882795694300626980) (lf 1794139) (lf 1794139)) (lf 2105599)) (node (node (lf 50031738724379) (lf 9371765736944066543656) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 909834887673495620) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 9003074066341757288518) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 1026919682631073957) (lf 9372080992216517935150) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8043708269824413548682) (lf 675614718815289352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 2617319431) (lf 6862891440528599253016) (lf 2617319431) (lf 2617319431)) (node (lf 16174686353) (lf 17247879201) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 891795196973989910) (lf 119311307530437) (lf 119311307530437)) (lf 1153058410180837560)) (node (node (lf 3288473609) (lf 9150566931048665137180) (lf 3288473609) (lf 3288473609)) (node (lf 8389107757) (lf 945844442769276954) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 1062939679932645412) (lf 121510733373595) (lf 121510733373595)) (lf 3482023)) (node (node (lf 981886983952621706) (lf 9297996777246626889772) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125908377182341) (lf 108859033698337) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105565) (lf 129750291824748) (lf 2105565) (lf 2105565)) (lf 3342663)) (node (node (lf 10920724719606218145800) (lf 9371927874227233570870) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130306960629963) (lf 891787500392595464) (lf 130306960629963) (lf 130306960629963)) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 6346391615862070296604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482917) (lf 1157540562082611208) (lf 1482917) (lf 1482917)) (node (lf 65426781003847) (lf 7748371185964799000602) (lf 65426781003847) (lf 65426781003847)) (lf 2072701)) (node (node (lf 14295670917) (lf 8855220868584682405918) (lf 14295670917) (lf 14295670917)) (node (lf 8523341855) (lf 1157533966891794468) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 9003074048749571244070) (lf 8389369947) (lf 8389369947)) (lf 3522833)) (node (node (lf 86441664369572614550798350) (lf 9371900847131911159852) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570228418) (lf 141300801126474) (lf 117661570228418) (lf 117661570228418)) (lf 2007269) (lf 3424597)) (node (node (lf 163831125229612) (lf 9150566947541339553850) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858267791) (lf 675618017350172686) (lf 114912858267791) (lf 114912858267791)) (lf 8523735087) (lf 8043465042451602014224))) (node (node (node (lf 111061010333835) (lf 7379472334386467536924) (lf 111061010333835) (lf 111061010333835)) (node (lf 3825639449) (lf 882794047180668942) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962077846) (lf 945840591525789722) (lf 999917878962077846) (lf 999917878962077846)) (lf 69827243729007)) (node (node (lf 118209782161559) (lf 8043699237328807100446) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564849) (lf 891803996489564198) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 945863681269973060) (lf 8523604059) (lf 8523604059)) (lf 3490077)) (node (node (lf 1319069) (lf 9371846805035894243374) (lf 1319069) (lf 1319069)) (node (lf 13490495625) (lf 17247944814) (lf 13490495625) (lf 13490495625)) (lf 15369576617) (lf 3244397)) (node (node (lf 129754184655012) (lf 9298239989218691383372) (lf 129754184655012) (lf 129754184655012)) (node (lf 7583965201) (lf 909805197436993550) (lf 7583965201) (lf 7583965201)) (lf 2007157) (lf 9371657637358869921808)))) (node (node (node (node (lf 4630585349) (lf 7527172381168909221904) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 9298276023513268551766) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739748034) (lf 738672810179985430) (lf 981902380739748034) (lf 981902380739748034)) (lf 66528440148023)) (node (node (lf 96216999387275) (lf 8855274910680699322396) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685107355) (lf 141297311399958) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978075) (lf 891802893555384356) (lf 67626206978075) (lf 67626206978075)) (lf 3162371)) (node (node (lf 1270064576834289691) (lf 6862972516317008347180) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1459212463857270853) (lf 107762944950340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 1126008766681956422) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 1368103) (lf 9298239976024551850036) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (lf 1639378441600868428) (lf 3539321))) (node (node (node (lf 4764852231) (lf 8043492068447412797464) (lf 4764852231) (lf 4764852231)) (node (lf 16308986039) (lf 1157507576733286408) (lf 16308986039) (lf 16308986039)) (node (lf 14832804051) (lf 909809596020375574) (lf 14832804051) (lf 14832804051)) (lf 68727731871803)) (node (node (lf 936845490254913678) (lf 9372080982320913285148) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685107357) (lf 88521021702170) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 1098968476951674916) (lf 138003407855819) (lf 138003407855819)) (lf 3211529)) (node (node (lf 10478164998020239958042) (lf 7600977387255553949740) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670170696942895236) (lf 1157559257941311558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777825) (lf 137447141720174) (lf 1777825) (lf 1777825)) (lf 3162443)) (node (node (lf 92919941079177) (lf 9372080996614564446262) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697860) (lf 909801899438981128) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298240007368016167116) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 7526983236581629083676) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443154597) (lf 141296371875848) (lf 16443154597) (lf 16443154597)) (node (lf 103366625961301253300994070) (lf 8707610884998695272474) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672658419804)) (node (node (lf 116560313385092) (lf 8043600158137004769310) (lf 116560313385092) (lf 116560313385092)) (node (lf 17114325179) (lf 1062939682818326564) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1125991174495911974) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 122606218076303) (lf 9150666019036560490540) (lf 122606218076303) (lf 122606218076303)) (node (lf 48933166948361) (lf 1157559258746617938) (lf 48933166948361) (lf 48933166948361)) (lf 15906676933) (lf 3359067)) (node (node (lf 19998916654) (lf 9372026955618059157562) (lf 19998916654) (lf 19998916654)) (node (lf 122609439662223) (lf 7231862345302922264590) (lf 122609439662223) (lf 122609439662223)) (lf 13577380161132323012656) (lf 6862891436130552741904))) (node (node (node (lf 5167751185) (lf 8043555121041219354652) (lf 5167751185) (lf 5167751185)) (node (lf 8120639513) (lf 945844441963970574) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1098962979259269146) (lf 5973385241) (lf 5973385241)) (lf 69826975227999)) (node (node (lf 117659959230615) (lf 9371873817837565493278) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548465) (lf 945847192018108454) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 9003074065242245660740) (lf 6375989279) (lf 6375989279)) (lf 3227941)) (node (node (lf 10773132750418941878276) (lf 8043708253324154880046) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 50033081294923) (lf 137449758998646) (lf 50033081294923) (lf 50033081294923)) (lf 16711753897) (lf 3375473)) (node (node (lf 3288719399) (lf 9372081008709192351820) (lf 3288719399) (lf 3288719399)) (node (lf 14027448465) (lf 1062927584767868942) (lf 14027448465) (lf 14027448465)) (lf 68727329169461) (lf 6715389541134645952528)))) (node (node (node (node (lf 1122437) (lf 9371864802941729341456) (lf 1122437) (lf 1122437)) (node (lf 11879702701) (lf 9372081016405773746266) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 747680009434742806) (lf 1744981) (lf 1744981)) (lf 13798732086666477617206)) (node (node (lf 927828394321764490) (lf 7527172387765978988572) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845856923) (lf 1157562553255018518) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 909817292064899108) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 120407060603019) (lf 9297942734051098345516) (lf 120407060603019) (lf 120407060603019)) (node (lf 1459212463857246212) (lf 1126007669787672644) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 106390194915959185433296928) (lf 9003074068540780544074) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497)) (node (node (lf 10846928735012546469894) (lf 9371846809433940754486) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6241755211) (lf 9224110701968642834440) (lf 6241755211) (lf 6241755211)) (lf 132507057873069) (lf 3277179))) (node (node (node (lf 1122313) (lf 9371729699350954491928) (lf 1122313) (lf 1122313)) (node (lf 16241868982) (lf 747686057956655112) (lf 16241868982) (lf 16241868982)) (node (lf 134704738771141) (lf 9003074039953478221846) (lf 134704738771141) (lf 134704738771141)) (lf 140204713140459)) (node (node (lf 12147990681) (lf 6862963501421172195358) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 88521021767706) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 891803993067012134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 990895282853224602) (lf 9298077842039919706156) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5839069255) (lf 1157562556476244038) (lf 5839069255) (lf 5839069255)) (lf 1925349) (lf 3293515)) (node (node (lf 12416524455) (lf 9298077849736501100602) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 74774710435848) (lf 1695823) (lf 1695823)) (lf 9298226494919463764140) (lf 1144021519950659638))) (node (node (node (lf 756688309946753156) (lf 8855148809891132719132) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101717107859607) (lf 1125988426656464904) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 7748515301152875118618) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792886373586534460)) (node (node (lf 30238650343447) (lf 8043618172535514284062) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 1098968479837356068) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 8707755023276515573828) (lf 16980353243) (lf 16980353243)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 9372062976718496792620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 1157562557281550418) (lf 114912455614661) (lf 114912455614661)) (lf 15369543845) (lf 3375457)) (node (node (lf 7315234853) (lf 8855365009061525962828) (lf 7315234853) (lf 7315234853)) (node (lf 999913480378695822) (lf 9224110705267177717774) (lf 999913480378695822) (lf 999913480378695822)) (lf 16174948529) (lf 8043483056850111528976))) (node (node (node (lf 1207006484530167812) (lf 7527055294175667142684) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 16711622839) (lf 88520216395790) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 1125984577426210842) (lf 14564384981) (lf 14564384981)) (lf 140754603163870)) (node (node (lf 84628054252200188107210760) (lf 9150566932148176764958) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 91268123050022) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1126007667170328644) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 1315079681447600132) (lf 8855419035764380090414) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 120410416455883) (lf 6124958618387998687240) (lf 120410416455883) (lf 120410416455883)) (lf 136354744303784) (lf 3482023)) (node (node (lf 91277957943850287122137102) (lf 9298140911126400680014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 1098956382189502478) (lf 16174948553) (lf 16174948553)) (lf 136905641074869) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 1138821) (lf 7379481334988652527632) (lf 1138821) (lf 1138821)) (node (lf 104465417232526) (lf 9372062995410194464846) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846528083) (lf 693636813369327638) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9298276040563618382004)) (node (node (lf 43432789811215) (lf 8043591149838238384156) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 1125988427059118094) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 7305793448880598712356) (lf 16711885013) (lf 16711885013)) (lf 1056893)) (node (node (lf 1269787) (lf 9298275992726942973982) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 1157562554328760358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 945864780781600838) (lf 14967038111) (lf 14967038111)) (lf 3260715)) (node (node (lf 99517413499013) (lf 9372026949020989390894) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314800843) (lf 6124994647185017716744) (lf 129207314800843) (lf 129207314800843)) (lf 16846250187) (lf 3211639))) (node (node (node (lf 13221798021) (lf 9372080975723843518480) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 88521021857818) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045637) (lf 882787998256103446) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710125068344)) (node (node (lf 1140973577) (lf 8043735265026314502172) (lf 1140973577) (lf 1140973577)) (node (lf 8389107771) (lf 891801247240732698) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 9224317882944665042980) (lf 121510733439179) (lf 121510733439179)) (lf 3350935)) (node (node (lf 981871590655615114) (lf 8043618180232095678508) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377247941) (lf 1157540566243360838) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 115456640663634) (lf 1826977) (lf 1826977)) (lf 3260741)) (node (node (lf 12215238823) (lf 9371900852629469298742) (lf 12215238823) (lf 12215238823)) (node (lf 130306155323595) (lf 8707745983091911983112) (lf 130306155323595) (lf 130306155323595)) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 9298275989428408090648) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443187381) (lf 1157533965012746248) (lf 16443187381) (lf 16443187381)) (node (lf 9003002018649834406084) (lf 1125982378402955286) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372081034554964132026)) (node (node (lf 12147990661) (lf 9371720695450234617886) (lf 12147990661) (lf 12147990661)) (node (lf 8523341883) (lf 882795697723179044) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 945847188595556390) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440913)) (node (node (lf 52228882915343) (lf 8855392013067104190508) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 141300801060938) (lf 963883583378350274) (lf 963883583378350274)) (lf 1990851) (lf 3293523)) (node (node (lf 11342749833) (lf 9371873833230728282170) (lf 11342749833) (lf 11342749833)) (node (lf 61028197523471) (lf 6124994650483552600078) (lf 61028197523471) (lf 61028197523471)) (lf 69826572574767) (lf 6346364587667236257808))) (node (node (node (lf 10403045515) (lf 8043537106642709839900) (lf 10403045515) (lf 10403045515)) (node (lf 3825655833) (lf 1157515273717448718) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 891797396534116378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513899808129212)) (node (node (lf 10256777044239291965446) (lf 8043681222930297585694) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056817) (lf 1157562554194542628) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 909834884250943556) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 270361) (lf 8855274920576303972398) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1157562559026380908) (lf 14564270279) (lf 14564270279)) (lf 974887) (lf 3514795)) (node (node (lf 130304812884133) (lf 9298140910026889052236) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448785) (lf 882783600209592334) (lf 5436448785) (lf 5436448785)) (lf 16846315731) (lf 7526983229984559317008)))) (node (node (node (node (lf 1089541) (lf 9371765723749927010320) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 9372081013107238862932) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 8707601875600417259542) (lf 120410953392339) (lf 120410953392339)) (lf 69827109511255)) (node (node (lf 9961593097067841052678) (lf 7527109337371195686940) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 67624059232283) (lf 1157540563022135318) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278219) (lf 882795694837497892) (lf 51133398278219) (lf 51133398278219)) (lf 2105597)) (node (node (lf 50031738740763) (lf 8043618178033072422952) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 945863684692525124) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 1062958371630317638) (lf 778329) (lf 778329)) (lf 3391797)) (node (node (lf 1026915284316102788) (lf 9371765743541136310324) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8634004080183119200394) (lf 693629116787933192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 4764803079) (lf 7526974227183351070744) (lf 4764803079) (lf 4764803079)) (node (lf 12550856885) (lf 137449759055994) (lf 12550856885) (lf 12550856885)) (node (lf 14564368595) (lf 891795197510860822) (lf 14564368595) (lf 14564368595)) (lf 2056315)) (node (node (lf 5435957257) (lf 9298140883638609985564) (lf 5435957257) (lf 5435957257)) (node (lf 8389107741) (lf 1157540563290570778) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 1098968476817408036) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 1286173) (lf 9371783753541599313964) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 108862456578118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810593) (lf 1126029657402884204) (lf 1810593) (lf 1810593)) (lf 3408201)) (node (node (lf 10920724719606218129416) (lf 9372026953419035902006) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130306960629957) (lf 891787500929466376) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 79791760605869319544422404) (lf 6641539521041959993372) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443154597) (lf 1062938031873163272) (lf 16443154597) (lf 16443154597)) (node (lf 47834326425623) (lf 738675008666370074) (lf 47834326425623) (lf 47834326425623)) (lf 68727732084845)) (node (node (lf 98966516727940) (lf 9371729702649489375262) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819325111) (lf 909817295487451172) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1062940779444273190) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 86441664369572614550765582) (lf 8855419034664868462636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 1062964971585765458) (lf 1646665) (lf 1646665)) (lf 1876165) (lf 3473749)) (node (node (lf 163831125229612) (lf 9298140900131284402234) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439695047) (lf 693632415322816526) (lf 122609439695047) (lf 122609439695047)) (lf 69826438094895) (lf 5829873768000938803216))) (node (node (node (lf 1946296325) (lf 7527046286976412385308) (lf 1946296325) (lf 1946296325)) (node (lf 8120639541) (lf 1157532865903755278) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 945840592062660634) (lf 999917328870719638) (lf 999917328870719638)) (lf 69827243728991)) (node (node (lf 118209782210711) (lf 8855355976573503766558) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564833) (lf 1157533967026012198) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 945863681806843972) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 1319065) (lf 9371864819434403758126) (lf 1319065) (lf 1319065)) (node (lf 14027399305) (lf 141304022384750) (lf 14027399305) (lf 14027399305)) (lf 16712081609) (lf 3309933)) (node (node (lf 129754989985965) (lf 9372026965513663807564) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027448525) (lf 909805197973864462) (lf 14027448525) (lf 14027448525)) (lf 68727597867093) (lf 6346436645261274316816)))) (node (node (node (node (lf 303109) (lf 8043681215233716191248) (lf 303109) (lf 303109)) (node (lf 3288670225) (lf 9372081014206750490710) (lf 3288670225) (lf 3288670225)) (node (lf 1089988771796639938) (lf 9224110709665224228886) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 8523800663)) (node (node (lf 113809185431691) (lf 9150422815860589019164) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845873339) (lf 1157559254720086038) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905995) (lf 891802894092255268) (lf 52232909905995) (lf 52232909905995)) (lf 3187075)) (node (node (lf 87421711769739) (lf 7527055302971760164908) (lf 87421711769739) (lf 87421711769739)) (node (lf 11953868503918762827780) (lf 141300398407748) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1056857) (lf 1126008766682021958) (lf 1056857) (lf 1056857)) (lf 3408193)) (node (node (lf 3154452519) (lf 9372026952319524274228) (lf 3154452519) (lf 3154452519)) (node (lf 5436448843) (lf 7748371176069194350600) (lf 5436448843) (lf 5436448843)) (lf 1639378441600868396) (lf 3187075))) (node (node (node (lf 2617434119) (lf 6862963498122637312024) (lf 2617434119) (lf 2617434119)) (node (lf 12483739828) (lf 725164211529007112) (lf 12483739828) (lf 12483739828)) (node (lf 134704470319301) (lf 945838392502534166) (lf 134704470319301) (lf 134704470319301)) (lf 69827243499579)) (node (node (lf 7674638256168252850312) (lf 6862945487022662680606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091067) (lf 141297579835418) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 1125990074984349732) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 12684861595) (lf 8043699245025388494892) (lf 12684861595) (lf 12684861595)) (node (lf 8412670172895966150788) (lf 108862456643654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105553) (lf 1126034055449460852) (lf 2105553) (lf 2105553)) (lf 3195211)) (node (node (lf 11342766245) (lf 8043681238323460374586) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472298815690) (lf 945830695921139720) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9298240007368016167084) (lf 878304192388087836))) (node (node (node (lf 110511187435657) (lf 7600770212876601507868) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 1157559253780561928) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 747682207921127450) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658419772)) (node (node (lf 116560313417860) (lf 7379535385880762466334) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819292335) (lf 1157554857613033508) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1098969576463302694) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 105014031999119) (lf 9298239971626505338924) (lf 105014031999119) (lf 105014031999119)) (node (lf 12101460473106039095364) (lf 115459526410322) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15906676901) (lf 3391835)) (node (node (lf 1417261) (lf 9298276008120105762874) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 8707601871202370748430) (lf 999913480378728646) (lf 999913480378728646)) (lf 13577380161132188794928) (lf 7379400270195359711248))) (node (node (node (lf 5167751197) (lf 9297933718055750565916) (lf 5167751197) (lf 5167751197)) (node (lf 12416639157) (lf 1157540562485264398) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 84670315085850) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634616894)) (node (node (lf 117659959279767) (lf 8043735266125826129950) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548449) (lf 1062940782329954342) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1062957272118689860) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 1315079681447624741) (lf 9150512897748741242926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 141304022384758) (lf 181424653697099) (lf 181424653697099)) (lf 136355549839560) (lf 3408241)) (node (node (lf 3154436111) (lf 9150548944137946316878) (lf 3154436111) (lf 3154436111)) (node (lf 14027432137) (lf 9003074035555431710734) (lf 14027432137) (lf 14027432137)) (lf 1675407238955171892) (lf 6862963493724590800912)))) (node (node (node (node (lf 11074084997) (lf 7896134284241535614992) (lf 11074084997) (lf 11074084997)) (node (lf 11879702697) (lf 9298276037806919712880) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 7305793441184017317910) (lf 48933972369477) (lf 48933972369477)) (lf 2039929)) (node (node (lf 927837190414786698) (lf 8043681221830785957916) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1126004373065261210) (lf 738678859909857306) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 909817292601770020) (lf 67626072694811) (lf 67626072694811)) (lf 3260675)) (node (node (lf 120409073885339) (lf 9371729710346070769708) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 1157562556342026308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 1062960570653573194) (lf 1827037) (lf 1827037)) (lf 3522881)) (node (node (lf 100617059377319) (lf 9298077847537477845046) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315497035) (lf 747672312316477448) (lf 7315497035) (lf 7315497035)) (lf 139104127639757) (lf 3309947))) (node (node (node (lf 13745036271623) (lf 9371765728147973521432) (lf 13745036271623) (lf 13745036271623)) (node (lf 1482805) (lf 1157516372826439688) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 1062931983351250966) (lf 14564368581) (lf 14564368581)) (lf 139105067163835)) (node (node (lf 14295474329) (lf 7527046288075924013086) (lf 14295474329) (lf 14295474329)) (node (lf 16980091053) (lf 141297579900954) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 891803993603883046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326221)) (node (node (lf 1302559) (lf 9371864818334892130348) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 945866983227408458) (lf 4899528711) (lf 4899528711)) (lf 1990885) (lf 3342667)) (node (node (lf 11342766217) (lf 9371864826031473524794) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 1125974681821495304) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007367613317292) (lf 981891933633462330))) (node (node (node (lf 900803498022609028) (lf 9150296715071022415900) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819292327) (lf 1157507577135939598) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 882790196742488090) (lf 122609976631495) (lf 122609976631495)) (lf 139105067245805)) (node (node (lf 47830836387863) (lf 8855274911780210950174) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 1157559255659610148) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 891820485741428804) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 8191210140627843072142) (lf 9372080991117006307372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 141303082762348) (lf 119310502125765) (lf 119310502125765)) (lf 974959) (lf 3408225)) (node (node (lf 892973) (lf 9298086866831360507980) (lf 892973) (lf 892973)) (node (lf 5436465225) (lf 747675610851360782) (lf 5436465225) (lf 5436465225)) (lf 1153054011597390000) (lf 9150287701274697891856))) (node (node (node (lf 1171471) (lf 7600842270470639566876) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 141296774529038) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 7231871364596804927524) (lf 14564384969) (lf 14564384969)) (lf 1153061709118423230)) (node (node (lf 10330573028833030774792) (lf 9298140884738121613342) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 141298385141798) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 1126007667170394180) (lf 17114587355) (lf 17114587355)) (lf 3506473)) (node (node (lf 99517413531813) (lf 9298140893534214635566) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509478091) (lf 7231763262812585050120) (lf 129206509478091) (lf 129206509478091)) (lf 136355549610152) (lf 3506545)) (node (node (lf 97318524477583) (lf 9371927887421373104206) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 78073245319182) (lf 14027399313) (lf 14027399313)) (lf 139104664461493) (lf 7895981161854204739600))))) (node (node (node (node (node (lf 1597573) (lf 7527055287578597376016) (lf 1597573) (lf 1597573)) (node (lf 855780697969049742) (lf 9372081009808703979598) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823237144659) (lf 693636813906198550) (lf 185823237144659) (lf 185823237144659)) (lf 9298262528114529304756)) (node (node (lf 43433863553039) (lf 8043600157037493141532) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 1157562552718147598) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7453367401470543560740) (lf 14564368537) (lf 14564368537)) (lf 1056889)) (node (node (lf 32437673631771) (lf 9372080983420424912926) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 891820489163980868) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 945864781318471750) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 125906229502117) (lf 9298276001523035996206) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439435) (lf 7231799291609604079624) (lf 120410416439435) (lf 120410416439435)) (lf 137454793089226) (lf 3252619))) (node (node (node (lf 1006706695) (lf 5829873772398985314328) (lf 1006706695) (lf 1006706695)) (node (lf 11879653521) (lf 107762945105988) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230546) (lf 7453376400973216923670) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16712114393)) (node (node (lf 3288473615) (lf 8043744272225569259548) (lf 3288473615) (lf 3288473615)) (node (lf 4094074909) (lf 1157533966220705818) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 1062939679395774500) (lf 138003542139091) (lf 138003542139091)) (lf 3416479)) (node (node (lf 981886983952629915) (lf 8855274919476792344620) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111747289221) (lf 1062958374515998790) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 1126015363751723090) (lf 1810649) (lf 1810649)) (lf 3293509)) (node (node (lf 1384489) (lf 8043744286519220420662) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 882780301137838088) (lf 121509793849541) (lf 121509793849541)) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 9372080980121890029592) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548469) (lf 909815644542287880) (lf 1548469) (lf 1548469)) (node (lf 1761367) (lf 7231862351899992031258) (lf 1761367) (lf 1761367)) (lf 9298289549712696230074)) (node (node (lf 14295474309) (lf 6862972508620426952734) (lf 14295474309) (lf 14295474309)) (node (lf 4228309023) (lf 1157532867380150308) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 945847189132427302) (lf 6241869909) (lf 6241869909)) (lf 3457297)) (node (node (lf 52231030431771) (lf 9150539918246993887276) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 1157559258209747018) (lf 113263121064130) (lf 113263121064130)) (lf 133056612303042) (lf 3342675)) (node (node (lf 11879653513) (lf 8043735281518988918842) (lf 11879653513) (lf 11879653513)) (node (lf 114912858300615) (lf 7231799294908138962958) (lf 114912858300615) (lf 114912858300615)) (lf 62129856700463) (lf 6420151563962208682000))) (node (node (node (lf 13624270987) (lf 6420241642551826022428) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 747686058359308302) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176150) (lf 909811794506760218) (lf 999917878962176150) (lf 999917878962176150)) (lf 9445872510601273245884)) (node (node (lf 100615985504407) (lf 7600977379558972555294) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 882796797234806822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 909834884787814468) (lf 6376087639) (lf 6376087639)) (lf 3440925)) (node (node (lf 270353) (lf 9297996778346138517550) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 141303619682414) (lf 13490512009) (lf 13490512009)) (lf 581671) (lf 3539297)) (node (node (lf 103365905588388) (lf 9371927886321861476428) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965257) (lf 891790798927478798) (lf 7583965257) (lf 7583965257)) (lf 2056435) (lf 7895918111459421437968)))) (node (node (node (node (lf 73733) (lf 8043618164838932889616) (lf 73733) (lf 73733)) (node (lf 7583703087) (lf 9298239994716249522262) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 738672809643114518) (lf 133605361377491) (lf 133605361377491)) (lf 69827109511223)) (node (node (lf 9961593105863934074886) (lf 7822257242551085383708) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4228341787) (lf 1157554856673509398) (lf 4228341787) (lf 4228341787)) (node (lf 51133398278171) (lf 9224254832549881741348) (lf 51133398278171) (lf 51133398278171)) (lf 2105593)) (node (node (lf 1270046982769180699) (lf 9372026945722454507560) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1613893) (lf 1062957275004371012) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 1098987168515080262) (lf 761945) (lf 761945)) (lf 3424565)) (node (node (lf 1026919682362613892) (lf 8043618184630142189620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634058123378647646346) (lf 693629117324804104) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129722466349) (lf 3473785))) (node (node (node (lf 1543626759) (lf 8043483061248158040088) (lf 1543626759) (lf 1543626759)) (node (lf 16308953269) (lf 725157614459142152) (lf 16308953269) (lf 16308953269)) (node (lf 121510330785989) (lf 9224263832052555104278) (lf 121510330785989) (lf 121510330785989)) (lf 69827377979483)) (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 1062938033081122842) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 90167873224740) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 4093878299) (lf 7527172396562072010796) (lf 4093878299) (lf 4093878299)) (node (lf 7822338331541218279556) (lf 108860309094470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777873) (lf 1126029657402949740) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 97318121824421) (lf 9298276005921082507318) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132676) (lf 9224263824355973709832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 6715326497336932417564) (lf 84122371432581) (lf 84122371432581)) (node (lf 2007221) (lf 1157554855733985288) (lf 2007221) (lf 2007221)) (node (lf 65426781003799) (lf 738675009203240986) (lf 65426781003799) (lf 65426781003799)) (lf 68727329366109)) (node (node (lf 116558702772356) (lf 6862999530218191224862) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325103) (lf 1157536165915082788) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1098969576329035814) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 87421577519247) (lf 9298140892434703007788) (lf 87421577519247) (lf 87421577519247)) (node (lf 48933166964805) (lf 115459526344786) (lf 48933166964805) (lf 48933166964805)) (lf 1876133) (lf 3539285)) (node (node (lf 19998818348) (lf 9371927876426256826426) (lf 19998818348) (lf 19998818348)) (node (lf 113813078204559) (lf 693632415859687438) (lf 113813078204559) (lf 113813078204559)) (lf 1974385) (lf 6346382602065745772560))) (node (node (node (lf 3020136465) (lf 7600833263271384809500) (lf 3020136465) (lf 3020136465)) (node (lf 3825541145) (lf 891801246435426318) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 1062934181837635610) (lf 8120901719) (lf 8120901719)) (lf 69827243728959)) (node (node (lf 100066162573463) (lf 7896134291938117009438) (lf 100066162573463) (lf 100066162573463)) (node (lf 2105535) (lf 909818394999078950) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 9224317900536851087428) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 1319057) (lf 7822347324439237607470) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 141303619698804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16712081577) (lf 3342701)) (node (node (lf 1062952877965025444) (lf 9298276018015710412876) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448521) (lf 945833994456023054) (lf 14027448521) (lf 14027448521)) (lf 68727597867061) (lf 6420223621556246741008)))) (node (node (node (node (lf 565253) (lf 7600977371862391160848) (lf 565253) (lf 565253)) (node (lf 7583703081) (lf 9298239996915272777818) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970819895490) (lf 8707610882799672016918) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 8523800631)) (node (node (lf 113811198713999) (lf 9297996768450533867548) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325083) (lf 88520753332246) (lf 12819325083) (lf 12819325083)) (node (lf 67626341195851) (lf 9224263839749136498724) (lf 67626341195851) (lf 67626341195851)) (lf 3195139)) (node (node (lf 120407194837147) (lf 7600842279266732589100) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459208065542299652) (lf 1157559257807093828) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729121) (lf 945866979804856394) (lf 729121) (lf 729121)) (lf 3440961)) (node (node (lf 2751782919) (lf 9298276004821570879540) (lf 2751782919) (lf 2751782919)) (node (lf 59928551710789) (lf 738665113061720072) (lf 59928551710789) (lf 59928551710789)) (lf 1639371844329504812) (lf 3219847))) (node (node (node (lf 4764917767) (lf 7527046284777389129752) (lf 4764917767) (lf 4764917767)) (node (lf 16241836212) (lf 738678858701897736) (lf 16241836212) (lf 16241836212)) (node (lf 14295916741) (lf 945838393039405078) (lf 14295916741) (lf 14295916741)) (lf 1702429936633724986)) (node (node (lf 936845490254913672) (lf 8043537107742221467678) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685058221) (lf 1098966830100152346) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 882796793812254758) (lf 138003407855771) (lf 138003407855771)) (lf 3178765)) (node (node (lf 14832345243) (lf 8855355984270085161004) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 141300532691014) (lf 1630279) (lf 1630279)) (lf 1712289) (lf 3244363)) (node (node (lf 97318121824393) (lf 8043699252721969889338) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097464516) (lf 9003074032256896827400) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8855504637150434525356) (lf 981891931620196380))) (node (node (node (lf 110512261177481) (lf 7822131141761518780444) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633159703) (lf 88519813808136) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 747682208457998362) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 1237015) (lf 7527109338470707314718) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 90170758905892) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1125991174495977510) (lf 14832853205) (lf 14832853205)) (lf 3473689)) (node (node (lf 7010483411371519295630) (lf 9372026947921477763116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101460473106039095304) (lf 141301337997394) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16443547845) (lf 3318163)) (node (node (lf 401453) (lf 9372026963314640552008) (lf 401453) (lf 401453)) (node (lf 8191291231262545068174) (lf 738668411596603406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175177937) (lf 7600761199080276983824))) (node (node (node (lf 1206988891270283268) (lf 9371720694350722990108) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 12416639145) (lf 1062938032275816462) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1125984577426145306) (lf 5973286937) (lf 5973286937)) (lf 115457138711701987074490430)) (node (node (lf 1253401) (lf 8043744273325080887326) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 91266847391777) (lf 2105533) (lf 2105533)) (node (lf 105785658223678075989245982) (lf 9224434994127162933316) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326245)) (node (node (lf 1315075283132653572) (lf 9298086850338686091310) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 181425459003467) (lf 5534662808028219293704) (lf 181425459003467) (lf 181425459003467)) (lf 136355549839528) (lf 3441009)) (node (node (lf 7449468967) (lf 9371909873022863589454) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 1062927585304739854) (lf 16174948557) (lf 16174948557)) (lf 139104933028053) (lf 7379472327789397770256)))) (node (node (node (node (lf 13221568645) (lf 9371873810140984098832) (lf 13221568645) (lf 13221568645)) (node (lf 11879702673) (lf 9372063014101892137072) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610195) (lf 7453367393773962166294) (lf 64327403610195) (lf 64327403610195)) (lf 66528440393785)) (node (node (lf 927837191354318991) (lf 7600977378459460927516) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 1157515274522755098) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 9224281854147646013476) (lf 67626072629275) (lf 67626072629275)) (lf 3293443)) (node (node (lf 120409073901723) (lf 9371765739143089799212) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840344261) (lf 909835987185123398) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 111058594152522) (lf 1827033) (lf 1827033)) (lf 3547567)) (node (node (lf 100067236446375) (lf 9371864823832450269238) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436448837) (lf 747672312853348360) (lf 5436448837) (lf 5436448837)) (lf 139104127639725) (lf 3342715))) (node (node (node (lf 40133315338247) (lf 8043618169236979400728) (lf 40133315338247) (lf 40133315338247)) (node (lf 1387172460931514421) (lf 882794046778015752) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134705007206597) (lf 1098960780236013590) (lf 134705007206597) (lf 134705007206597)) (lf 9372081034555501134042)) (node (node (lf 12147957893) (lf 7895981169550786134046) (lf 12147957893) (lf 12147957893)) (node (lf 4228341815) (lf 1125988427864424474) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 909818391576526886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211535)) (node (node (lf 17044242358287) (lf 8855364991469339918380) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834057990151) (lf 1157540566511796298) (lf 47834057990151) (lf 47834057990151)) (lf 1876163) (lf 3162451)) (node (node (lf 97318121808009) (lf 8043708259921224646714) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 1098953083788886024) (lf 43435743043599) (lf 43435743043599)) (lf 8523751535) (lf 1144046259834699888))) (node (node (node (lf 900812294115631236) (lf 9297870667660967264284) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819292311) (lf 725164211931660302) (lf 12819292311) (lf 12819292311)) (node (lf 122609976631447) (lf 882790197279359002) (lf 122609976631447) (lf 122609976631447)) (lf 139104664527069)) (node (node (lf 47832447000599) (lf 9150422816960100646942) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 90170758971428) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 891820486278299716) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 1318945) (lf 9371756733043346669614) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1157559260491448428) (lf 13490512069) (lf 13490512069)) (lf 909383) (lf 3440993)) (node (node (lf 7315234853) (lf 9371900864724097204300) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 747675611388231694) (lf 7583965263) (lf 7583965263)) (lf 16846332147) (lf 9371648630159615164432))) (node (node (node (lf 17043571204103) (lf 8043564128240474112028) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416622745) (lf 1157559254183215118) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 8707610890496253411364) (lf 16711885015) (lf 16711885015)) (lf 140754602934462)) (node (node (lf 10268893321) (lf 9371927861033094037534) (lf 10268893321) (lf 10268893321)) (node (lf 1450145) (lf 1157559255793827878) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 8707773038774536716358) (lf 14967070879) (lf 14967070879)) (lf 3522857)) (node (node (lf 95119098552453) (lf 9371927869829187059758) (lf 95119098552453) (lf 95119098552453)) (node (lf 113813212455051) (lf 639585921259388936) (lf 113813212455051) (lf 113813212455051)) (lf 1117024664285675688) (lf 3539313)) (node (node (lf 855780697969049742) (lf 9150666037728258162766) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 1125977980356378638) (lf 16174948497) (lf 16174948497)) (lf 139104664330421) (lf 8043555114444149587984))))))
set_option maxRecDepth 524288 in
private def p25352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd428983b894531a2c34889ad0d1a26cc2c6891f06aa1a3c4d8830105ee09c4136890b131a26a60be81ee8eeb1a2c34789b1134a1a344d985ed0d2226b4311858d123e0d5418082f70eea29542a586090f1737b40f747758d161a344d98691135a188c2c5899f06aa14d4295872d86d60ee2311c3550d161a3c4d88691135a1a344d98681149e0dac3ba89a90eee1aa43c5872d0c4626942f689ab88e21892311c68b0d1e26c41aa8a4f0e5a0d9c1b58691135a1dd44d487770d521bec594862308f220f402c890b0ace06aa396c27104e6242c02c883c8c470d54527836b0d161a444d6877513521ddc354878b0daa28a434789b10d1a26cc34086250c4617bc396898d01f6030c41e49a986aa1a2c34889ad0d0214d429585d507c622261dc899e8eeb085c10c890b00ae2032396c0d706aa1a2c298852306ce2ca423584511351144e1aa868b0d2226b434689b3063a267c2c5836b149d0d562a48add0b121a2c34789b10d2226b434689b30d0214c429585230b6637bc1aa850f0a2611bc238847508f226a44d2899b107a0c7422285eb017a2224156865b08ce1e8407f86a71bee1dd440682190ba90d566f786910d1a2b742d985890d161a3c4d889b30d0214c429585231bfa17ac2f685ef134a263422280c301920c3c1d4831d107a22244cd816509aa0ab41aa86a70dca1e840998659020a12f44d5849d093e2cfa1aac68b0d2226b41f3868f136209cc0b286810a62148c369872d0f1203e41aa862301ae114423389a89bfb1624345868f13621a444d6868d13661a0429a8303060237f444484d5055a37ec32d82e304e209cc3d0890b107a1a9c3ba85d507ce0fac4cd880d00b202da6fec6910b121a2c34789b1135a1a046fe86250f121e2c3c886a70d521ab43d087770db2380441e816501fa00ec6fb880d1c0708641f585d49c031a3434589b30d0202f405d89a5131a133c6ffc2a90cb537f6139826d107a02ec4c64dfb855a1354312865b0f1237e63d187a09bef14d41818301016d37ce00c8df3063537d634786910aed37ce39486f702f537c637a87278eae1c9a6f7cadd0d161eec2f485468db71abc36d4add8a761624345868f13621a344d9868115ba05c40108def131a06442f782a904da1684120899f0e1e134c35487a50cb537be1258adc9bdb05f42bb4deb8d1e1a442ba4de9821618cc5604add8a761a2c34789b10d1a26cc34885350a560c0417b81e70b6a16f42a085830aea0ec418e8601134a17b456e4de783b22b5256ec68b06020bdc56e81e703b2247a6f2c5e7053608ea6f0c53d0475377e59d83bd16d935562ac85e31aa904ae032812a9bbb102c3a1c0030e861dc434e47038536048a378cd3f0e811a861cc81d9014a1fe22a1cddd168a150c5ae469b88c20d2a2a1c6910d1a16cc2c08b6d0b7a07540e787030d361d0438086950de21c8438386a10e76377c58a854300460cd420d84371bc1378e032800a9bc32d4424c84089bbf1a4434685b30b7a07542a0868f1bbe2d9c301823d1aaa35d456c4ddf8d221a342d9858116da1a3c3458399002e0ddc18d862f0bda27c26eec54916b9046e26e811b02750aae15582a5054221d2155c8690556225a6e7c3f51b9d376e29183da9bb30bbc291815a82330464005470d8e1a09026ebc19d040d37560b582b3059a0c126e9c54f031d374610d81ec9b9f0c741b74dcd863a137c1d84dcb8e2a0b9a004c00900d20d241eb4dc9860e0cca6e3c1b904c5371635787669b871aa43c54dc18a361b943d1875c9b7f1e8c3a447638d5a1d8c28d47ad8f5e1eb2366c7970d9936f6652849b193d36ee3d1870c958f2b1c56283049b7315341994db78aaa07b26dac471085116ee2c085ba9b2f365c3664db3853209746d8c5e7047536be11182b702fa079a572cae315ca0c126d6c16d1b3214c41824dab8b0215242a34da98b02151a6d3c5450015369664e855d1935121e2438d989b470e4c1ba4da1849603326cfc3751aa335440e84d9d8aa6151a6cdc5e70a8d36660b6810282af05a416881569b2f1e5c39a4d9586ee364e39b87408f3b1d5c3ce4d918616002a6c7c7870d810d1618483448cef0e4c1bb44f18d0613c433b4d8d8d0619da6c5c7a30dc91e6634485d30e330b9c3bc877b0e31165634286890b291e0e3a087870f310d2e184834a8e8b10243a285f50d421e0a3b4c7950ed1361e2a78d869b13073c38086950ed216622c9c6950ed2164a6c3c25303211b3e3b886ce9b0b1a44346868b140e17145004d8386020bbc1004d818a6a0c0c18080b29abb35741bc4d7f9afa074a34cc69900051a9635287089afb1c1c34fc0030d421a7a6bdc3791af335440e946bf8f2e1afa6bbc02100151cde3c387369aeb00640bd4d73803235c638181770d361bca37bc6a50ded3596348868d1ac935be6af87009adb352c39f4d438006350c0bd4d6b8eae1d126b4c7710e85359e1af85749acb0ea42d94d6396d60ef459b4d61804203526afc7950de11ade3ca86b69abb000c39b8d5b8f0e1a626acc6131409355e00c81769aab1a3c346824d0c05354e6a683169aa31c1c6a7c7570e7535363998d4b8f2a1c826a4c31d075d351e0bc8d458006350e37887950d2535060ed8ad89a7f1e1c3814d3d8aca15845b54d3b8b1e164450b46f98f2e1be269cc1f703a534de1f382170ba5) (q (ReplayFast.packedGroup 6 0x17bc4ca806f12ae05f4485868b0d22029c353846f029a282a221c6910d16029c353846f14161e84372868d14420ab426a86810cae196c2c4862d0d161a4429a8301060602dc411868d14420ab426a81630a56148c0998071020a16f41dc8443086e12fc5a9849d143111be34586910a6a0c0418180b710461e843a4868d14420ab426a868f143e1a0429585ed08e2196c2c4842900e20c3c1dc85bc829b1a2c348853506020c0c05b8823029a0c7416ec0710b7905362a7868b0d2214d41808303016e208c05386a70f421a3451084d50d1e287c340852b0aee01bc03889570b7a05f41dc89950b12279a053c68b0d22058c3478a1f0da6029c421847904e603e2053c68b0d22029c4ca87890d1e287c18082fd05ee0bbc0a68dad1bb2030c54a8a0b08e226ac138890f00b22cfa0a6c68b0d1e1a4429a83030602053441180b700a601542be414d8d161a3c3488a1f0a1a2844237875d0dda1a3451084d502c61a0430982dd04ce0aa4073890309de146c054814c8c271e243458691014e26543478a1f0a1a28442378e010e2a1a3451082ad02c61a041738dd90c42184c15480e712060b0c11689d29c030b8c4d5c68b0d1e1a4450f86811bb21892286c68b0d22029c4ca87890d1e287c34080eb0552099c6ec80c31356282a053c7150dda1b4c346868b0d22288415681630d1e287c340853506060c042f7826d1c02210c703850d08de11d450889d71c0a03a4075890305520b1c173814d00fa02cc05388229c0b263454a42df88863812053c6910d1614c417e82df042a029c487814d00b2240c0748d989c0f1a2c348868f143e09b43468a210bde1e2434086249c0b2ba40054e0184da058c23c80f88dab1e3436a47178e2e0b9a6ffc6a70f1218926fec9d30c6628626fbc54d0ae91b1636a878d0d8937c650580c9132937be50880df055137b62a785749bb31a34345869114421a3c50f85ed0bde282c061899495ff07e457e4ae98d221a2c29a852b06060c0417b83b10706019c034837f143202cc09d8dd91406208c4588903010a04245304add8eca1b62514cb1503ee2ba24f8c067001527b60758d9893cf17bc6ff49df8d221a3c34685510c0215042da43558d221a3c1aa46238a560c0c17b8623019d1d7e28d86c78daa1e343af46ab8d561b1a3c2c7970f0926f612783589363152c30149ad8a6a0c0c180834700ba0254059498d8a9620f2451c6910d1a1a2c451898d144126961d085bc907b1a3c346883c82e700640b98df10631267e05b8822933715640c740bd96320e5c5a540bb8d1e1a3405e80bb06b12646347868d0d16288c3098a14931b163c4ae496d8d1a1a2c29a830306020bdc05b81ef104a247e039895c91471a4434588a292171a44347857c9147162c2c8895691131a4434785350a620dbc2ba483d8bc6093c301481b86d60cc23bbc31b1be205e2365c6910d1e06f42bb46af8d5e1b2a2dec3010eee1a2c2de868d13e61a444f682f703de24f42c68de6901b14d4181830100ae02da3bbc5bd0d1e1a2c4f8868d13e61a444f687771322206c41e817d101a24f4451858d16be03242f689de907b153c6fa481b8d161ddc1298990901b1a2c3bb89910a6a0c0c180817d038a24f405b806f10351eee2a786910d1e06d42bb47779aaa1a2c34689f30d1e27c42f7854f0d221a3c2bb81b515fe15845b345bd8b7a1a3434885b90d1e15fc0be81870aed16f62de868d0d161a3c4f889f313221ddc2f7857f0aaa063c0da8b670d160c04177820115fe07dc4b6457f8d1a1a442bf85b88f1f0c5c3bccdf102ed1dde348868f0d1a154430185410b651c3637287a30da5182635587788c0b26f431989e68b7b1a3434886050b7316f429d85b88c0b00842bfc30105ee079a289c30105ee07a21acc6090a7a18121aac5490ae90aa6348868f0d1a1a2c34089b3135a26c4289899b07ce11d4154883d02ca09cc1aa891f042616342ea87770d521b5438680fc86ab1a2c34789b10a260d5434689b306020bdc1ac85ef131a07a4348868f030e05f42bf43598d161a3c4d882a9107a09cc4448691135a144c4cd847507ce0d5434689b30d0214d42958b5f0c4a162c3c7899f0d561cbc3868add06b11c3634582a9107a144c4cd803b008a37dc40642a98f761a2c34789b10a26266c23a83550d1a26cc340830105ee269448580c3131a0aa413686250f1207bc35381710e19242e3dd868b0d1e26c4346890b1365269644487bb0d161a444d6868f13620d5434689b3123e16345af890b8bde030c4c648898d221a3c2898a288f771a2c28987bb1112008c6dc48898d1a1a2c4d989a50d2226b4289899b06aa14d4295890b11112cfe348868f1453152c2ba490b8b160c44588477580460cd2289c68b1216267c289803b0a6a0c0c18080b70eea2032485c3550a6a14ac527868b0d1e26c4514890b04e20d5434689b30d0214d429589a50bda11c426786250f121a9c3a4842915bb0c3c1dc4a2994520d5456e8b5f0a6a14ac2b58a4f0d1e1a342f1860095bb0d54345868f13621a344d985350a5617b44d28a4f863a0ee2514c3550a6a14ac1dc868b0d1a26cc514868f13621a04187831d134a17b423884cf0c4a1e24353874908511dd6345835506020bdc03981ed123d188e09d80690015144e1aa868b0d2226b434689b30a6a14ac311858b133e) (ReplayFast.packedGroup 6 0x2ee038807310ed029e1b0805c80ab263417b852b06061a2c34880551162029c00d80cb02761a3451087bf00160464286811b13a62d7c50c863316e2160432240a7822e029c345869100aa22c434687bf0d1e090405d82df06b102ee345869100aa22c417b852b048202ec05387bf0a6a0c0406482530c460ed40f389de84831a3c34680c5018e0d6208bc0a70d161a4429a8301060602dc41180cb0a560bdc02a88b102761efc2988a55014a29fc0328241108601144eb82dd00460ec41dc836f0b060f3c1c8811701350b763458691060614ac17b8055116204ec032861284831a2c348805511621efc12040a78d161a4429a8301060602dc41180cb0a560bdc02a88b102761efc4c68a55014a29fc0538065121e010c42182418172002a065c68b0d220154458868d14421a3c50f85ed0bde37c2053c68b0d2214d41808303016e208c05382f70a560154458898d02761a3451087bf0d1e287c6d789950bde29540528a7f00ca002c01081e6814f16f4348868b00e6255a02ac68b0d2214d41818301048202dc41182dd0d161a3c3488a1f06020bbc17b82fd014e035c1208dad108609cc23c8535060602dc41180550d1a288415684d5088617b450584a11b9a275c02280ca888714d402a852b076a1624345868f0d22287c18082ef05ee0bf405380d7048236b4421827308f21a3451086811bf509063458691007611c4505824110861a3451084d5055a12843478a1f08f211ba065c1630195090625080550d1a1a2c3488a21055a13540b1868f143e1a0429a852b06020bdc6ec80c3132a04cc37386eb0d521ab438787a90482196c0b8858903de110a250c055014e035c348868b0a6a14ac291830305de04140ac89030212286425e857f108637644c68437162e2d1c1d883990b7911c602a80a701ae1a34345869114420ab426a868f143e1a04295852306060bbc2f68471094204140ac89030212286426084bd0c5a100432b87a50d521c52250c68b0d1e1a4450f84710d1a28842f68055055a13540b186810a6a14ac09986e70dd61aa4356874b0f5210a432d830f07622692237c16304e6032e07e870d0265015634586910196015403487bf0647006c00540cb8d221a2c02a81050646282c065868f143e0c0417782f705fa029c06b8dad108609cc23c84a1143212d43468a21055a13540b186810a62148c09986e50d4e1e2431285ef132a119c1178dee86471a2c3478691143e0c0417782f705fa029c06b8dad108609cc23c868d14421a042f68dff08dd032e345869100aa01a43df800b08361a2c348830105de0bdc17e80a701ae36b44218535060602dc41180550942286425a800d0196275c0228a4b00e2102439f80230d2a2904390831a81971a3c34685310a560c8c22280cb1361128605380d70d161a44298852306060bbc25084e909da139c5018903142205741e7846a8d63079c2da44a189160154034810506e21a34345869114420ab426a81630f7e14d4295830105ee04cc37186eb0d621ab43a987a9094210043a481ed12ae002c0108023077209b23d0c02300151d2602a80690d1a1a2c3488a21055a13543df868f143e1a04298852b0b12160c32d838f0bd617b41d48445141502b60b180ac873f058c31680ad89461d4c35886e30265015605380d70d221a2c291830305de0564481805514320424276839f10861a2c3478691143e09cc23c868d14420ab426a81630d0214d4181830102661b9435386d30eba03f428d803b015a267a1cfc68b0d220bbc29180a701ae0c0c0ac890302121d2202ac68b0d2201541cf88430e9337644c68ab8873f0154345869105de148c05380d706060564481868d14421a3c50f853101ba28443a4839f14151d26347868d083617b44de8ab88e2b1d2c21340558d161a441778523014e035c181815912060bdc0a1810713a61c5450580550c5a0a7238ac68b0d220bbc29180a701ae0c0c0ac89030afe210c09f8dd901821c54033898d14fd1c5634586910c271efc005457f8d161a441778523014e035c1818159120614c406e8a11073f103423340558d1a1a2c3488a21055a13540b1868f143e1a0429a8303060217b423886570f421e9435386a90da61d743a5851b08520e7c2de837b14060f841ee882313ae02dc40680550076243c421827101f909b617b830103ce1a4434685bd0b72228c6f3414d85ee0bbc2c2829c814f1a2c348830105ee053405381e712ad029e346868b0d22288426a80a70d4e1a043478a1f0f42184c2c489e7132a0ab432d85ed1416032c2bf87bf0a6a0c0c18081d500de208c059800b04da0c9457446138c261a2c34882f7060205340f781dd12ad184e345869105ee0c040a681ef1bce255a2bfc14d0d221a2c18082f70b7a15fc0f7807512ad15fe2bf814d814e1a9c3d0868d0d161a4451084d50d1e287c340814d0b12279c1258994829b053405386a70e921a343458691144213543478a1f0a6a14ac30983b9061e0c7450585ed1b69184e2de86910d160c0417b807503da255a199c55b066514362c485350a560c0417b806903da110e1da88a30b7909b6346868b0d22288415684d50d0214d4295852305ee0bbc0328067076a16242da86590b02130414e8dfc829b05340e2890a848317bc1368240829b1a34345869114421a3c50f853506060c0405b88230886))) (q (ReplayFast.packedGroup 6 0x39e10c820d1309037e0108dd280b317841868439082d014e13984790a361b1c07c403b80b2006c295853500a6037c1d8803b00ce15fa06fc03b00b21a3434587c1060614ac18082f713e6037c0f6895d04da01d400e88b31bc604ea06fc68d00b21a4418082f70b72079c2aa81c51be90166346868b060614d418082f7016e209402c80e701be07b2073c68b0d1a09c206fc68b0d1a01644f9830100a61a4417b82ef0b7215240f385b30f76160c100898b14520e6457881f71689016629a8301060602dc029803b0d1a1a4429582f705de0ec41dc80670b0601641e7809d040215243dd86b080b314d4029868f0d2214c41b781ab0aaa15d2029c68b0d1a14ac01d80230afe019417b8303027622cc29a83010d1e1a4402c80b7104a01bc4ae807113e601342a6853100a615dc6e78daf01a901662a6836b0ae9014e2a68dea8077014c01d804d8d221a3c1af8df68077014c346868b060614d4180804d104a02d401d836703c1013607380590836013406f8a6514da0064346868b003603040638a31108e22cc022804300de1de418c40e7931a037c53f804d01ce014c346868b0d1e288c3e083030a460c0417e82ef141a17c44cc85e9082a11840ae8a5d120e016400d80bf1462211c022804301b6276448889b3068607240ce86ea81cf037c536898d14fe1a3434585310a561a9c53a40598d1a1a2c06f80e7120e1f0402c8a790016037c026868d0d160c0c29a852b05ee045409d8a61116604240388a1b13e60e0c1d841158d221a3429a852b06020bdc034810383ce03a61d885b881cf0134346868b0f820c0c291830105ee0bbc0ad800b022a22cc0f386a881bf014c346868b060614d4298830105fa084c1b380b5104a037c081820701d2039c4d98991014a2962103c05304260d9c181868b0d1a14d418080b5104a0bbc48380831316081c346868b120e084c029853506020c0c1b380b5104a0214503834305fa14c406f8103042f098407a40df8602014c10983670d161a3429a8303016a20941af80df014a1ab206fc68d0d161a3c511884708f209cc029821306ce14d41808303016a20940b383370a460bbc20080df01ae118434d80f9142a03c4368815b0f5e1d4422984e7143612d41ec40df8d161a3429a83010606014c1098367016a209429182fd05de05744838083010a262c5038343142a037406f8a331366010c131819d1221084e10b81e18d1e1a4402985750a921a34345857d00aa27641f38a2308ea0cdc1ab872f0ef61b5c39887650efa1c6c4c683030a62148c17e82ef08aa0574483816103c229540818a59108e187c07e41e18d1a1a2c29182ef060605744838161009a1a3c51180550d020bf40de851304c625744d9821304ce0b1c2ea81e105cd1156347869100a615d42a6868d0d161f041a484610d5a006c07f89ad0015085e346868b060614d4180803b09dd013610b845501ee1b24029898d0d1a1a2c3478a230d220d343dd854f06be15dc0d3850d14fe29a4536802b0026013435a87110e520c642f8824b13311436346868b0d9214d418083030a1a13be05a80a510491156346868b108e1a2c346853506020c0c28680b5104a059c22a80d70d1e288c23c827301f21b643b2877d0d9201144ec802100aa0fac10c80530d020d7c02c85d488ab1b24345868d0a6a0c04181850d016a20940b38053066e14c429182fd05de040c0ae8847120e011402189d9122211541a18a070dd6021452e80db1bae26ca22ac68d0d161a3c511847904e60bf41778a1501ba13bc07c86d10f5e1d4422a899113661eec13146c98a1a1eec51e856514b11ab6520898d14aa1a3434585310a56292c353c4450846283202cc68d0d161f0429a852b0b1201641dc88b300e227ca286c05306ce085e348868f1bd9014e18082ef0d161a3429a830300a602d4412852307b6081437541ab8a6a1a34345852b111215241dc896d13e50166181852b05ee04ec286800a80a71a34345868f1446014c3538053042e0dac38a868b0d1a36044128167007606ac3b286c9015e1ab43bf871f0dfe1b643478a230e1a244402c884708f203f2356c0550d1a1a2c34085350a56174c2ea870f0b121ab4584470d834e1a44347868d0d1614d4295830105ee06b40b885770a920ee40f78271923e27ca0d5c68b0d1a36044128053042e00ec3478a230dfa1c340c981bd122209c40d547158d1a1a2c02a83030a6a0c041f580b31049085e02a868d0d16085c10c891100ae2092387c68d0d1614d429183c50e29014e345868d0e1e211c34786910afa06f402988250e1b14d4291830105de1c32387c0f70e1d1c561ed8a068e1f006c6c0805c8e1b0f6c10386eb8d1a1a2c50380551316171c346868b140e262c0438a7c8dcf1df4372c7650d911ab61d083b913e51aa6037895c8d4f09c4139891100b2211a34ac3830015188e05f800a8c27152c2a3457f8d1a1a2c3e0800a89d3118407840df8d1a1a2c4c880df142912863b286ea81bf037c54c44718bc6151a237c3270771090612088af1132043443042418482238c08489ce88870c242a343618bc6093c11c4359821a2b0216fc68d0d1614ac29184c1097a16042f2864085bb1c642ea42418216041c47f41178d16045c44141198522074208bc68d0d16262c4bf8de912d1032e0858ac0817702ec3ef80751005) (q (ReplayFast.packedGroup 6 0xf9e16080191abe352c3b4817b02ee0c5c2cb829f04d2082c1f38798908f15944234a118d4a073a506c2730e39282e1ad83468c8b0d7c1a346438c8a1504321432f80460cba503c1f9039d281620d8d69080d211e4238a038aba3202423c84713f5209641281fa93f7158c4fd49ff80222442423c9ff03b615341af83470776211c37a876d073a0dd42cb87390b9e35a42bc8407034e106c0bb800d110527fe22589f713f7157465d49f7888e27d2377c6ef05cd27d61af834893cf15e42ba828513c711fc31549df8916102a423cd4f1ad60dd41c9884706592766143812293af0c1c2a6854693a703fc4e2c01b00c1270e6a580029383211c6e449bf83ea073a4dec1b3031126ce16a83049363009c34f49ad8d2e1cf41ba49ab850e07424d2c0a500f1268e0d081a70f0126865c180131811267e008817693330e5c00c831b08060dda4cac3791323111c1dd834a9317126c1a383490776111c4c2c3791b261d724bac80b07760d1c1a6896d862e257639187291a7e1e5e37b879692af01940a78209123f026c0fe80b69233126c6ca875c922f1a640018d3f1abe07440bd8761850e1d82488c0290d3d243e35d870691e706940d181f1034e23ca485cd3f03e2073a483c1d303e20692481c34d07760d1a479cd71039d232e01380a5001e1a6435c8078916709840d248b18bce098411d48af84c23792405c1db072e00643d183748f5f1c8c3ad85988f471ccc39e8d5f0d4a1e5e0bb8795839e1e1e0d381f103411e0600a81768ee30ac40f6476b8bce0a6c11c4767880e35b418d4765873a0dd23b0c23d04711d7624d840a8ba31744360c6090e35032e24580ca8b9b1734360405382ca014a004c06500111d5e034880a88a711cc22942678d0a099a388c68713cd189634386248267058c09946758d0619d2310c6870c41195634286548bab1a242ea40fd82ca03f207cc16501f103ee0b280fa8caf1a1432b465b8d0a196a329c6850ca5196634286588ba31a242e846ef8eca1bba34bc7110d2d1b8638886e08d7b1c4435e46df8eae1b7a35dc7570d751d563d187548ea71ebc3a946dd8ee21b723adc7870ed51ae63c386b88d671e5c35947598f2a1e0228dc7670a351c6e3b0851a8d471d7428d46938eb6146a27bc75909ed0b9e38d82e680071a4c00146978d46000a0b0c697000505260b08148829705840a540af82ce02ba1abc68b06ad0cce0128332840f0c1c10348a3856237420f0c30703c122660108d86822b133408a48898d12380a3bac3070ee9046e0b5811a91070c1c6dc48818c3e361205bc16f016d02c60b780b0816b05bc05a4331860e0cc2059c16f016504ee0b5813a871b0c2c1c6415d82d205720acc16902b1177634885dc865f0c1c1974335860e0cd220ac30d0829104e186841288230c3420848778d1234da196c30706590d261848348868f0c241a34417861a105a20cc30d08310e26185838887230c2c1c8438b86160e2a1c7c30b071d1e362c18d648ccf1a34333467f8d1619fa315c68f0c55056e0b4815a8cfb1a2c33e467b8d1619ea332c68d0cc9198e34686628cc31a343304213860e084a37dc78d0df51c76173851b1b8a1c72423c41b080d1c4e38982e68e3f0b9c38f871c8dff053c04d412b829e04aa104c0650dfd080e10182eb0411210e36588888f1315242a58789165120963b9870b8f5e1c2a3cec56115d91cee2b38afc8c33157c57e460f8c321a3c345860e8db318dc3ce873a8d3b1a7400146d18da21bac36c482380aa1a4434688228db31a3434586d8904727043188a00817302e4092481f8d221a3c29a853106020bf40e4836f0af902e605c80ee903723cc041881e8c331a3c34586191ab20aa230cc60d0c32268a386cb4b0e1a2dd2405c4b507212026346868b096618fa3cdc7710f35200e00580c101e11e7e3cf86368fbf202c04288cc8c1f183c4fb47bf897218fa3bdc7bf0ef62cc23e0c1f515fd1efe1e083c516411e263268b328f072cc42258b508ef70efc5a2404f81e2013c04c47798d221a3402a8a170c6227223a8c6910d1a01543178a0088df14d4295846e8e9319ac31b47318b1616f2181c49f06f1013e18185350602013a397c72f0e922cda397c7310e5d1d2e50289750b8a27fa307c9a10c1e27d23a4cb25089e2a2a398c44b08a22a32397cb57089a2a62390c6370f06102a38cc14f01e91c5630f86910d1627042e289c48e131c2431b87110f3d013e02780b68e1f259431889828e1b1a34345897912ee18c43178d7a8dff053c05046eb8c6a18cc01d46d98da227f431889fa8daf2d741de8b288da31a3434589bf138a18bc4e146c98d1a16f44dd862f136d1b1e345803b12fe18cc4b446c18b86202404288ca8d6b24642e189168d63248c43480710fe91ab62e1897a8d5307745ae46a7924a18c44a740cb8196187e2e685c700a9032e34881170b86259444086350195174e55a849f16d915fe55a829116d9144e403881701161f92286c24b1ac113be4f289e30b1a24d2273c5bd0d221a344ed85c3126616344ee4455827e00bc04880031ab61b02229c16304de03f21abc4fd0cfd0b1e1fa84d90a7109c634485d284db1a3414085f90c55099e15686588427007c2a6881a840f154c19841e18aa60cd20d5c47d0a020fbc29c411582c60a8c085813281cf039c405820f1045) (ReplayFast.packedGroup 6 0x35a465b8313083618f2044c1f1014628440f5856501110c4e189834d0692111c20e408994aa28cc1ba83bb01120d1c1b3834d196e2e74009866894ab1ccc39e86b714662952536c1dd00f118f618485e70a8e32dc31e8a6d199d18f62f3824d047218f43034a758a9e07141b3857894db108c1898a65880e29861a684470691295665b81dd002e01e4040869694670e5c65b4a23814600942ad83090aca013432289f5091a0d7c22385010e720ccc1988d69083611ec26f83ed080e2bcc29c41eb80fa07aa508c1b5034107ae05180250ab60dc432289f506be140419881bb87da0f620baca110e79028e2ae8175014607ac2b18c9315b22b5c2c481bb19160e5c5118a550a7628cc5cb8367037a0d1c0d08a598af208841ee4a3388362b5c56c88771466303a52acad715b206ec511841b10ee303c64585e5061a16243098a55172e0d9c0de8347069206840d18501081a0b5433f86490c7e0ad4270866694ab0e5c519c02900260f9a511cad715b221dc6078c8b085a288c1b1873d0e6e0d1c1e583f314962f5c5cb802f037a1a5c006805e90ef118434d834907de21da0ddc54d13ea0d7c22b834714aa10bc21a8a3307e215e42ba81bb0c55295621683ed0659292e00980290d3128a61cb831a92bb07c40e94877869204541b28420901700a43cbc6990cd21cdc30d442d8bca105c20a8457084105d605181eb0ac6076c2f28175085a33741cb80190f460ddc24584170836257418d442d8ac610dc5988b2d085a1e8c2a685e510ee202a216c00d0022220c1b58baa82eb076c2f281751452106c00a88f3085a076c1cb831b0f321e5c394442d96262c5421c8433085a26645198363068e0d241f883cb08c215f45f18c23034e00bc520cd4502ed28ce210853908ba0452518c2d5040928a60ed80150f46288e2f28415082e115c245837706f20e5c1dd8b13162a0d1c1b1842082eb076c2a689f506be115c1a383bb02ea0e4c21b832c9443191c32082d906ad287e324863f056a199a4efc011033a23ca4e1c2b90ccd266613d862a92eb0d8c1a340a383d6028c4ba8ca0891b15341af848d068d25d60ed899919d60e5c00c856312ea34124ccc1db0ac634144fa835f0a9a0d1c1dd8501002a1e8c479837504c20e4c233847b0659247e37989039a7e074243bc417082a11f41b484209017105c196848b0ced07ae2b281eb19011e1624584170e27106c1f3c9c3063509a625b8416841710cc20b41eb83d615944fd8019072e082c3c286f4841700641cb879903b600640bb81cf04160744160817b053e09a41cb8af715f61c4c1f3870b0e6607ec1ba808900051e6638387858e4e353c18b861b92060dd2257c56513f507ae2b281eb13f5108625384af0a7107ae21081db014612542f2845703d60d7c1a383bb073a05d62a683750e66357c3b485990b2e192c2e785790aea069c14281750c5608f421a8606892b1594662448d8776368c198442193ea07ae2b28cb6825710d420a41158bca1062051c55d014607ac30d812b0ac6045220ec4070e821cfc39b8d4b06ea240c1894115822a324a1f0cd950815045621083bb068e0d3400b83170e4634fc39b8377091a12543928d690eb61ae4203841d03ba01ec03c859503a2058c08a83e11b8119a64e1831688430dd439c8d690e66352c203840b083a108424a8017062e0dd439987690d6e077403d80790b2a367c0b1811507d23702095c55d0256028c64541eb8aba112c0518c930f32186c095844706960eec1ba873d0d4a0d241f786110b120dc40ee83b3039e07c40d081b90ae607ac49c461b8aba028c0958397191504ae2ae812a87bb0fc42ee435386f2364c204412b83ba04ac0518563192504ae095879906be0d1c1dd839d06ea367c39a87330e721cf414387850ed235a435281cf03e2069412a854d0b2e16642e7864b0aea187430d866913be190a095c0a3088e112c4fa8c92814715743cc81db0146158c095891f0f4633745978b2b072e202c43b83dd06ee073c24a848d03e206840d381bd0f022eac37a86bb0e4e01ec03c8317022a0f841a98dc092db06e40d0491f80323372095c799014626640ed839d002a1e8c479837706ea122c1dd834b068e0d341b3847d06c625b448c8401162a31745d388cb17c6019409584670a0a247c050412b80ca096c0768209025604940fe8dd4938300bc48b49a3804e2f1a309c5df0c25261624d89849333112c4e081db19ba2cbc595801907ba1e8c0e7899903e21ca437b89a293830e7422381db06960d241dd836710160dd43d18011174d028e3cc839d143e076c48c85631382318c00a876b053622c411e8c2b02f61bd435d89ff00f22eac05181bd06d6007c02f49c18a9a0d7c1a383bb06ea1ce43d18d69001a270250fc1db089e112c22389f51856287c4578c62943f126c1bb873d11621a944d54a1b8e86101a50ac41b0811211e1a683128f33159450188470aba076c57d8af7196e0e5c43b83dd039e0f9c399837713f6126c3cc8c5487bb00641cb87070e021c9c6a78d5f0ed20c6c18b83dd06e921de00c839703b607446cf87070e021c9c6a78d5f0ed20c6c18b83dd86ee05dc2cb841d08420f7443b84950d811e6600c839715ee0f9c399837507761e6460c800300520d1c1b38b9c8f330eec0f88209068e2f741a68087062e01e435ec6bd0e51)))) (q (q (ReplayFast.packedGroup 6 0x18bc154c60b130d0486318854303a60e4c3838d4f06ed013e16f804f0c5a1cec18485350a4613cc1ec85cd0c3e0aa409045cd809e14d429182df09e60f643868d810cd61a44346878d0b86260c317897b023e1734541478d8e7614d429182df09e60f643168aff061220344b9470d8cd618b43c6870f0b861c32387c6910d1a1c3a3c6c61f0b8a208a16fc04f0c5a1a4434682f705de0a7416f878d0dd618bc4e885c512cd1e3634687790b8a1e344b14185830a08e2279c73b0612019400582a995fe203202bc5350602040c00e80b6809f18b417782f7009e0a7439d80cb15fe13cc02b880d0839015e17785350a460f6434d815d00ae08b40d282a91b021f7c5348a8304ae297202bc52305de057429a830105fa08dc13181a1068e23343ef805701691f7e345881b0fbe25e240dc68b0c3e206a466c55d150513ce31682ef05ee013c14e8961045a14ac29184bb15fe1cec18484f310770194005880d8d221a3429a852b0762040c40685b88f3b1cec1848065001614d418083470f3a1d2e02880b689e71cec2c485350a62148c1ec834b08ce1d2c01d80550d161a0413080eb01da2c8441d88cd12fe257c4bc816508f213cc265871107be2c966fc86a292c32bfc065823712c22bda027c0cb0476013c0d08aff0196258411c4b1795fe06844b0c6910d1a14d429583b11b5e16e2363c6090dd1013e316873b0a6a14ac29182fd05de098c4b081f70d8e130425d869b08c20f64032814f009e10723c6c5c50f1926062df89828e972604348868f0d161d2a199c5c31305032e19980cb12d3172c2e080549207240c3a040cb8e760134065833312d22c6433585e7163925a64b481a501961a3c345803b13122c944c68b16964b17bc117895e95ff013439d496992d20cca4b7c55d16dd25a62b089618aba2c0a3c6c63112f91c964b086910d161c944b446d18f76079a356c55d16ad0dfe5ab866b16b5032e39d878d019614f434686910a8216cc1bf8afe822f15745ba40cb8a560c3c29885e30bd211142f3853d0d1a1a442a085b30f1a0ccc17b82ef164a01a4033838302760a7406586d116b62dc4543842303f225ba065c6910c3e032c3568116964b1cec29e868d0d22150457fc5b506120c0417b800b03ce20360bf8af68f1b0c3c348868d0a7a15042d9877b8a6a14ac1d847258b862592199c53d0d1a1a442a085b30ef62d143c68b15002e0e4c2f185e916d62d9c5a8842306361c946b48d3d15fa0694130833315251dee1b8877a8f3b148c177809d013e019407681588ef71cec348868d0a7a15042d985350a5601341d8473b8f3a2cc439d8aff0f3a2d1434786910a9215dc2ba85350a460f54346852b06020bdc17787bb15b22c943bd8a7d101a079c0ec809d0b6a01942c085d30afe130414e8924964b1e743dd8ad90a922bfc5a2868f0d2215dc0d3830105ee079c348868d0b720e4c1ba87330f0307646af87808f3b2bfc29a852307aa0c0417b879d0f76079c35a855f03b22b2a3cec55f0f392c860fc81f714d12c262af8b208d6b1a4434586b48f6318243d849f983660682090c8810d220bdc17785c50c5e208c09089f892e71a344bb868b12f20bdc17786310c5e25844b98121853a048400549818c3e1a44347868b1302170c4c441038d221a3429a852b06020bdc08146b592861ad448e49438c3e1a44345893f0b8a250a57fc78d0b061a44347868d0a6a14c418082f70a9215d42da857706de07140f3478d8aa61e3257dc58307192bde2a48df48bab08641f5877d0ba92bc6159813a95d3135c2604ab58bce18f215dc2bb03d92ab629d8365069211fc2ba42038406081410e81a284d317941344a4b8142026c10f80b693f71574044480b8cae37e46e54333889e101a044c0a30666009400e800d0112158c2b28aad101627ec5d581b5142207740d181f104c2073c6158d3f1495202e1cb879903ba073c0f88a1115fa2be45ce887710163062556cba7162a32dc5898cdd03ba284443b81f11846073c0148d7c95570e5c545c31b06ee106c2458416936735f40e843338aca2a2c04480a3066626ca545c287014602242f2863c9367158c2b28a8a86670e741b88589066626cc0ee80170f3207424d9c54f162a32dc0da818d1366063a199c54f061a19141af8333066210bc1f683b48c7b092c11c4495836209640d1441d861a378a088c69d0dba0442044c0a30112107431e849495330adc10d83048c7b07742c483710ac6341431e8ceb072e073c38087990ed2004c2cb8a99176918f650881b503460b542a780250c7a063410d82049533173c53a49c38c92190426d89c2951b2ab45558304883b02242b285630146008420e8a8b151a06d40e28cb7173a0e5c0098799152b07740e74a8d883a153c6fa818d031e07540e789b3072e005c3cc49b3856e2c4c65b8a110346086c4d9441d804a10742b18a8b8a9e2cb45988cbb036a28440c6818f0346086c15b89b384ea26ca52ac48b06ed28ce6be81ce944708942ee4a059b86189231ec54f06120094322835f07960ccc19884df076912361f88346883b0c2401289f5091a0d7c2238739140a0cca189c73706ed07ae1268236811307c40518a11011215942b18cba811307c40518089142215946628a2301461594184839d03d60ddc24d8bdd18aa01946bb41eb873a153c39987391a96) (q (ReplayFast.packedGroup 6 0xaa417782f7053a015419580c70776030429f8301079e081438681f900161c3c0068256883b013c348868d06020bdc4e889b90b22125c4934359883a14ec15482ef05ee1b4414e80550656031c3488301079e081438681f90e1e25941ac897a883b14f420c80c10a62148c2354187830e14ec154804f0d1a0c0417b841d0da22b042a5854f157207a454f864d03b6230a20ec0c10a7a14ec027852305de05740ac84b50e1210742378416830f030429d82a90a7a013c345852306020bdc177810502b20a74392805500761634462818704711c9629d82a905de0bdc082829d0182148c0ac832b0d221a3439285bf12022374318855f1675061e0c381e88e4b14ec15482ef05ee041414e80c10a46056419580c706020f3c102870d03f2231c14881168e2b15745b046d18a761b44384470d809e29e45438a830cd600ec326854b14fd0cae18082f7009e07b429d82a905de1b44384829d0d221a342bf8b5d0d520caa384c069096a0e3a368c5350a56013c29e80c706f61b2620b8325077119de31788e28ba7013c18082f7092f153c0f440c78a760aa429f82f705de1d5c14e80c10a460bbc29d853f0eae0564154804f0a6a0c0417b84970ab607bc1aa80230016019c10280b3018e1ad42bf4497892e14ec154853f0eae174c2bf460f809e11d41488ab103b62a7a2e9c2ef0a76013c29a852b06020bdc1dc81ed071a019c10286b50ba3153c1aa449785de14ec02785350a560c042e985d1092e08122e9cb6b0a9e013c5ae8ad903b6013c347868b06020bdc0f4892d0c1624a22e8c7150e49125e03383b90719031e45d86b512261fd40418a7c8183031c29d80c1009e14d429583b9071a019c24b432b924e24ac2c58922818f14ec15482ef0a7e03043ab82f7053a14f4295813b0472125c0338023086e188c06740c1818e030208dc55f165103ce2c7858d1375030629f853d083210541c3800b065614fc29e8419070e002c25a84150a460bbc4018021003603040ad80f3079e098440f40c78a7e14f406385d10236030c2e986228ba3031c23085d0818f14ec154853d05ee0bbc11c8237053a03b403480c68ba3092c2e845d3870e105a2e8c53b0552013c29a852b05ee0bbc2e882611bc20a7425a806907720e3a2e8c53f0a6a207c6ed80670645125e29d82a90a7e14f429a852306020bdc17787570d36056c14e82391bc2125c13080eb0236153c40f801b0166016c2b5805c823714fc29e82f7004610dc00584170236033a24bc53d082a030c07844918f8229f223ac04f06020bf417b82ef16ca076c572435583ba379a02bc01d00ad032e346868b0195039e6bc8374819718fc320848b050e35ea02bc1b30319013e027834d06a9013e02781f10d221a3c346830105ee015c2a9804d0aea0dac06585b503aa079c3dd80e7148a2bb40e7800f07c700ac6be40e78ace28f40e7800f005a35f2065c057009a032c1f185630aba2cc2065c68f0a821a4402b85530aee013c180804d05de08040ce80e70a6a148c1ea82050b0215d41b580cb0c1e2dac2af8b36819714d4298852305ee0bbc2358957053a08ea02bc04f06020bbc2a480571086080202bc4970726032c34786910a9215dc24887bb0aea0d9c0d380e70d1a17440ea85b50b02015c00c83170e4634fc39b810308ea13ca2e8c04f03e2150c51c8013039e173618b8d4b0e01150e00c878e892f1a3c34885490aee12443dd81a70d1a16e40ea8497019513ce5a5855d1689125e02781f1039e1c046af8d5700ad032e0658b1882eb05d41ba44919b06013a23ac04f03e21a4434681cf03a6075437586770b710f8e0738d6316950b7e3dd820085531794404425795362b0422a8a86818f0c2c25a8125082e031c005405780ae2b62073c5830d221a34073804f06020bdc17786d10401082638481d2830b1e6c3824103822e2db2027c549009d032e2ae8b1480af1574570404f809e160c06584430e75013e57f810300ae013c065873b061215542a38581024315843dd8b0480af013c57f80cb0e760c24346868b16da2c542c08641050e015c56c80e98aaa151a02bc05701d207546b981d081d31a4434680e78a9216d202bc1a715ed013e39d85350a46015c1ec83bb15fe013c58a8b450c5a032c18486910d1a14ac1d88103073216e40ea8d9f050e15fc03281850015015e57f80570f76040a02bcaff009e2c545a283990d221a3457f804f00ae1f0453e877b0b72075457e8b450c5a14ac29182fd05de16f4073848b09820ddc104873d1526098c5b586a504ae267431881d081cf2bfc02780570f8229f43bd873b0c5a0c2417b82ef01ce20ec14e40e78e760d2c31680cb0d9208ec3ce857e80af013c5a28aff162a032c39d8589024200ec02b83bb0a860e4c073848b0dd612640e98b510e0e105c393841b108e0d1a073c04f0b121cec0658057024200ec2a1839307761a2c5a2862d0a56148c17e82ef12fe0ddc25d87390d361e6c31b8287047608e458b826280af013c5a28aff0d221a3429a852b00ae0de439e86a5039e075407440578e7614d4291868b024225e41ec868f131201540278b45145618b457f80cb0b121a44340848b0ba61bac24b84990922074c5a88707083210746a7834300ae0dd44b580e707c611d42e84121809e2d142c482df02422dac347868d05510b7e5b5868f0d1a) (ReplayFast.packedGroup 6 0x13c18082f716d607b430683288d9322844758107136d1ad625b812481e703cc4dc4619924621b408388bc86570cac43646159096230408588ba82eb0214041817489431ea425081328c23046c29a852b009e16f40c3860f809a0eba2dec04f16c215745ae4187830e16f218fc6910d1a0c7c49a894f0b16253218fc1d50d221a3469d831e892f00940c643258522074a08dcd3d0a6a148c1ea811b0c322bb208dc2f70602013c3dd81e9017a1b2c348868f0aee13cc08d86d7092e0c941de81db148a277c35a44978236013c27986d7017a1a4434786cb0f7615dc0d38b3114a62b6401681db0022290208dc0bd0d221a3c36587bb09e60bdc180804f03d215dc0d3868d0236294c5ae8ad903b6004449f894102ee162c24b411b89e6013c08d80bd0f761b2c34786910aee069c30786f30abe291456581db133d183e39b876486b3013c1ac449196421242306c04f03ba2d822f6c0650dfd174e348868d00aa260c317897a8ba3273408388ac8a7f076c48b44ef88c210621aac49f052235ea195c10911790c7e348868d09dd0bf61ce804f07322c42060c26101dd02f606084f3017a069c060804f0a6a14ac2a6854b0a9e0ebc18f82fd05ee0c0402781e90d1e1a345b38ad9162a0e5c0ed893b065624e217ec31f06aa0bf224bc3751a9e1bd21aac3970a9e0bdc180804f03d214d4060852b0a9a0ebc194804f0ba10bf62a782f70602013c0f4831f0a6a0304295854d075e0bf41778ac703b6183c194431f8a9e013c18082f703d2030402780bd034e153c29a852b0a9a0ebc2a58b5f063e2c42195c0190bde17b43bb43298b7a1a442df8936863f013c56a80190d1e1a341aa8d5707321bd449d89390e4e17b418d42578d1e1a344f7858d1271032e24d8408817b095c065803b0b7e1a3434880cb0652280418f84970d221a3419589eb0a9a1a343478691143a00ec06080bd0afa18341a18a0e81970ca418f849704ae030402786910d1e14d4295854d075e14fc2a5857d0ba6015430789e913b60d0c4f0860d16de19340658b748c1f03042ae80bc8ba714d4060852b009e0ebc2c585bf0b7914fe12b80c10aba2d2a065c53b0a7a25a406543298a9a0ca223ac019062d0ca629a80c10a56013c1d7849704ae14fc23a83288a7f172401d44758b861cc2194c5c900a90c7e24b854f0182095c29e853b0d1a1a2c23a863f0c82122c143831f0c3e0c940ed81cd0e0e353c58483770b92061a192cacf077a2b2a18fc54f05ee0c0402781e9018214d429183d5092e1a44346852b064a2504500858f063e2772192c54f05ee0c0402781e9018214d429183d5092e095c29583290a9e0bdc180804f03d2030429a852307aa125c12b86910a5624fc2c5832488eb030412b84751611139e348868d09cd11d62a782f70602013c0f4849704ae1a443468475077a377c56581db0f12139e01d85c312a911d62a782f70602013c0f480c10a6a148c1ea849704ae14ac23a894311020ca62c8832589ce0c7e1d78329063e0c9444144758a9e0bdc180804f03d2030429a852307aa125c348868d0a7e11d44a0893f0b1605d229fc0c10a6a148c1ea84970a9e095c17b8301009e07a42af8acb0d1a157c3c481db1281125e027871504ad1076211831886ff35441bb42578a9a1a443478535018214ac02783af168a2d7458a83970b7a153c346830105ee2dac30589ef13d216340f489388183174c06041179ad21012060c37f083a095c08b80c10d1e14c4295854d0a962c542228b670846251a1bfc257022e0dfc20e80c10d1a14c4295854d0a96153c58a844516ce2b642118019080e252439f85ef08df357c0bd441d809e045c20e8b5c86ff013c08b8b5d06fe10760ed854f15b10dfe08b8b6b0c22045c345868f16d618544ad435996c2076c5704257822e03045a84117822e077412b433380761a44346833312ed0cae02785350a5615341dc41218eb6165a08bc11704ae03043168121030e0dfc33586910d1a14c4295854b16de19342a68b19088a108c2df8a08830f01542c5803a824315745ab81210a962dba090c64d0b321db4393854d0a9e2c64570801908460c6a08bc117009e0c0417b81210a9a07a4345868d0a7a14ec08b863f0182048423a854b163a2d6c348868b0a6214ac5b884450846252c2df894482431a2c346853d0a7618fc0904117822e122c12b80c10a7a14ec346868b0a56148c25f86410d5a0a1c2ae854b16de15342a78b1915c2108c0ed89030811045e0c381168553019c0504257809e1c520c3c53d0a761a3434587be830719ac39040c7820a1a2c295852305ee0bbc316849d052212fc14e89cf0b7e1de2060c53b009e1a2c29182f705de0aa406080c70656060c5478b650da2056414e8ab10522061c1e78b610e1a19ac09f88e2830f013c0c1811b0655060e29d853d009e14d42958183096a1b2438441838656095c2df853b0552095c0c182ef05ee0a74027868b060200ec2c681ed1259060e29d82a905de0bdc14e81870656031c060853d009e1a34345830105fa08e46f08359079e098c102870d034207e40c181e90c1e247448d8631153604fc5604359865614fc2374257830e0cac063853b05520bdc17786d1053a0d641c3837b083a095c24b853f8522157c55344978da2031c1ac838704ae11be29d82a91676157c19542578a76))) (q (ReplayFast.packedGroup 6 0x2aea377c6d50e2d1bae15686568daf08b407746d18bc608da366c41b047a034204bc3f3012d09d613e827503451b2e12580de8d8b127420546ad85260132354c367068d188601983bf13590bc617c82f104ea063c6db818880c3018402d847d07fa013a236c21907d609c2234c27308f203ec36280ae88bf11b428f846882b709cc31041578bd21ab411d815705a2056c22f86a88d5b17a416b84e702b61aa627f8418881312742044691834a068c11b823b059e087413e824900991a3e241847b06911a3626184c109f611741a5468b8a3a14a41ec41e383ca078c0264681880e19be6b683188cdb019c1e7838c836711342034057836600742a78a11031e015c30fc1a305aa09d401d461784f2068a308c6610cce147426d867f0c91183e26d8664830306040d0427b836a09ec0d14097843e025c059460d8c8619242ef8666858f141c1634603868e0d2c063c4f9018d17d61fc80b68be32c9432b41c1803a07040c745d388f611aa1dbc4df009d0ece1db85290765171600e89bc8b87141c33e45bd875207ba2c8c351062d163e283867e8aff0a0c07745398932145a29ac4fb0a021062298c4b3022914ae0de81a0818f11f4063452387820de228bc3791b26102a279c3a706ba013a278c2770561139e16b80ed0a0a0572158c22305620132248c1b50af510b60b7816d003a10b2060c16902da0302216c1b300b51086010816b02da36821efc34d00c50e1601180ce870305ac0b680ce86fb05bc0b6801b00b50d662f48414866711ec18fc501009d0c16259838e8603179c11c42fd872e0dd208fc2d109fe047c0ac42f78bce08da177c2b7056208e216fc50f0a2a145c31882c510150b2628182c785b219f2145c3a915f5095e12b807100ea1fda12bc86b00e61f52107c56b0a8d07ce309866683d30774536890f039d07362a7818a835712cc2f2841682e7136426f8416829b10cc06a80cf04fe36620a4c02f0d7e1b34048899101c900ee01d8a98823700ec43b4103807610b2075c03b0841031e01d82c6817b00ec0d5404f807614e2026c3050077046c01d8585061602f46cd403b809a178c08180c7007603ac4b78103018e00ec075804f0c9a1c52075c04f029a2d72063c0c716d6182c063804d01d6178c5b340eb81d6031c5b5804f16ba040c026868f0d1a19344ea8233029103ae08180c716d619b4337868f0d1a18c414582910c1603ac0a4c617135d03ae5b581730802013408d868f0d1a0c04177822f132e03ac509878304ae2a4c130834b04020f3c248898681d728ac347868d0d0214c4291830105de119c07680eb01ae0984482884504022bf40a4826b130e07cc37740c78206013433580c70bc62dba063c04f020619ac5b0817308021a44346864d018e2af42df81cd03d218344aa41e9809e02f4348868f05bd07360b984010bd6046c034804f16c2040c326830b0a6214ac0e687a108890736348868f0d1a28744c985f1141105ce0b986ad16a105ce2f4804c829b19345b340b98ba223f202ac109112d01362de8103017a013402a864d107a2d9a02ac055009a046c05e830b0a8e013c18082f702e607a46a0814d07260df405c414d82361a34495814d0d1a24ec0e683a100462c520e6c11b030f01a46c8417380aa013408d80bd0616151c027830105ee07b408d804f02e60e4c1be86a9017300ec348868f0d1a25644aa859912821dbc1ef86a5039a182c164820f017213c20b9cd5516ce02f4027868d0d5224ec0e883a10e022c543ac8025066a064420d823d0be90156026811b017a0c2c2a38103009e1a44347830105ee0a1c11c80550f160a1c2bf81030dd6013c354803b0472046c05e830b0a8e040c34686a7070212d45a8823d131a2d9c3a280bd0836108c3ba8b1480ab1bac08d804f0d160c0417b864d0c622d9c02a81871aaa05ca16fc30105ee1e2a05cc7b104e1013608d830b017a151c08180b90c9a013205cc03b0d221a3418082ef12d202e41008980817325a4081803b05be122c08d86910d1a14c4291830105de0bf405c831f0ba6283c102846b079e17243a840b992d2040c16f86eb09160c7c081811b06161a44346830105de174c4e88205029a019c6f1814f04c202e217ec96902060b7c375848b02361a44346830105de111c18f85d313a208140a682fd04c21c6217ec44708320bf41a5872e863f16fc01d42fd888e040c08d830105de174c10283cf08321cba16fc103017a046c1858547063e19ac027830105ee0b7c0f4835905fa0ccc326883d16dd0cce34684e712810b7e081831f0cd6046c348868d06020bbc6aa8b6f0c9a13cc50b838511020b7c19944f382361a3418082ef0b8a170c3dd820112ee0e144be431f8236013c345830105ee0bbc02a803b030e16341be838113fa254430f81e905be25fa0b9c1e90b1a0e044a8404d817a1a3c346896f0c02180c20d823d017a1a44347855f0ac2157459b8b030aee15d402687bb034e0d3458c8ae106b205ca17ec11b06fa0e1418f411b8b7a013c348868f0d1a0c0417b82fd023614d42798a1c8a6b1a3c17e8691023616f42c5830105ee013c2c881ed12a513ce2c781ed12b1095e5a8844f16d5046e08d85350a56013c307868f05fa16f434889e904ae0c0417b804f03d90bf608d804d05f90ca6211876685fb184427982fd0a6a14ac02783af0c16) (q (ReplayFast.packedGroup 6 0x5ac3e9889307d6057c29b852d0aea18943c887630992131c4468d49111d051e0b7816b01f204243e9883d11260fac10c816910560904341814709da207c353815f00aa190c2658b630b1a162c434888d03e6208c13984790e3a1d8c32887910c4907ce0b7816b0fa61cb452d80450086222c2b98862828f05ac0b483ae81f30afc29b82ff01f217744e440f982da0afc41f82a7139611e413981f302d622440b7880f02d2236c0af880d025e03e41f58219026304c438e40f9843203e2029c21908f209cc156805301f3051c0a182e715ba03e2029c2ad09aa0fac10c847904e61c740a08052854f07cc15f816d107e05ac0b7880f02d2236c353853305f60a9c229826f04d624344c7856f1056272412083eb09ea18ac0b6883f02d622440b488db02be17ac2fd85f9138e174426884730be107ce15f87bd02d2236c353816b05ea14b43418685145a09042e8863b03e5114e15f880d054e14540b6883f02d622440b7880f02d2236c353815f05ea14b417f82e71b961c5c56e864f1bf21bec4da86ef121a010c22989c70ad6199c2e8856d09aa099c0d689c902e216340f789248ddf0afc40682a70a2a1bba406c16911b605ac1d7c2cb0bfd0a9e0b582bf112205a446d82f50a5a0a9c156898f075e1742377c16d107e05bc407815f05ce193c2b989b48c9f2b7423b87b88ad717ac2fb85d109aa195a28ac16f101e085410c890d0ade272215fc6a702de05a40af87b30c9e041c15187e9057e1454287847308ee11e447a88e511f615ac2f786730e3e085410c88b70ae223e2339c16904de15cc45b45ef8a660bec0b487ab0c5617ac2fb85ee8ad705a40b582c50bfd0afe0b4864f020e05ac15f88b70ad617fe41582408ad71ecc137816f02d2041c3f482a302be1a0c16286ee857f05a432781070f661a9c2b582bf04ca09cc13588d311f623442b7831511f10ebe2fc8666862b05a40b58107105609040b787e907d60a8c299815f04da266440688fd0c8617ac5b986570f4e1ea430487630ce611b215fc64f020e05a418a82c1057e2324469819d05fe0bb410043158c9e041c0b781690fd214dc17f831504320eba18ac64f020e15ac0b781690fd20a8c3d9815f0e2e1b543dc88e5062a15cc47d45ef8cae23f218ac64f020e05a418a88d10f6605bc3f4815f0ad60a8c38b86d50f7223942b888f90e3e1d3c3d582f50a5a17bc33385eb0bfe23d42688428862b057c32781070ad60a8c38b86d50f660c5407e442981fa01c4214803d008219a22f7c64f0546041c353816902d60bd417f880d11fa099c32b85ef0b1a23444d486148f73011407e456b82d21a2434388f90ade23ea1d7c5dd11f10c563278169020e1ecc0b787e9007a010434b8729008a239411e87b90d4e14cc0b585370a5a01c4364884311ea0c5418e8b1b075e15ac2c285470c261794222484382d605b420d80d08f171134205464f82d60bd4296816d0c9e22b4333878b106717e42fb80d08ddf010c10a86ef01f91e2e0b5864f115a1ecc455827308f21e2a33ac60b0ce91e2e0b588ab0d0e14b417a86670bd605a442c82c302de1f6c0af853705fe152c31285dd0f2622a410c871f05420a7c439878b1109193e0b4816b10b20b0c3d982a5106622ac13984790c9e192c41586428c9f05ac0b486a70a4a0bb45b1867d048205a40b5885909ea1a140b787db02be20f4454821907d61c7c38e87930c9e189241ec53705fe1772419c64b0f6620ac3218832907717ec45248338d4e2d8c0b5816f0fb605a441988a90b16163436488730e5a296c0228043113a15cc432472d8a6e14b4396816f05ea0bfc0b68063038a07ba419c16b02de1f6c0b6856f0ada2194031804314b520ae29282ed0cfd1a9e29282ed0c5a19f4353482382d205ac46f8109112901560b4816b00a9207e0b4816b02da20ac0848830903722ac08388fa901b041c26a88fc8f6705a40b5816d1066041c41746a78a5a0bd4316866502de05a40b585370482202c404880f101a1ecc10882190d4e288c4e447b382d6224429682f50c5a19944e684d5055a05a446d84f5059605b441f816f101e1a0c0af881b0e3e1ecc6c6881f1392182c4e5856d136a0fa423b871c903f057c38f877f02de11b4407481b82d2236c27a816d107e05bc407868302be09bc139890d139615bc4e483eb0ae609c44da877d08ee1d8a406c16902d6090429682f50c5a199440588090a6e0bfc2ee85bf1391202e0b4816b0c6a18c405c480982d205ac317805580aa2382401caa90fef0e745574681868e0d2c1a684470d0110fe149823882cf07640bb407782c6059c03b40ed81da14140ac443b887610fc02747df87520e3a3eac34907de0d2a3e0cd6f02f51efe1c783ed07211eee2c085df0cba191a3d8c1dd073a0dfa2c8c0130b211e7601383c11ab91e3e20d80d48f1b161450f44f1859a0644278899a86670fb42f281730bca045419984168f130a2c27d838e8f070d7c2a685788ef706d42bc4779840202620c1c44f03051dde22380f08eeb14dc29689d70a8e15241dc476782de05a404d476582de05a43adc3cf01351d662b38a668ea32aec2ae8ab28e8b1cbc39fc5670abe2be239dcb070e63157c589472f965a158457547258ace2a8238acaa506a228d2387c5c90c6d13a60b4816d09d11c3659187098abe2d3a37fcaa50ac6) (ReplayFast.packedGroup 6 0x18b41b945bf82de05a40a58053020e1fa4036816b07ca0fac36484a30b2716a40378614825f17942a3405382de203c029806f1249014e0b7880f00da014c10c812e80a716fc05c816f101e01b4029812f939216a42c9405389aa1a140b7880f02da20fc0b488db029601b42c4815f02d6014c1f5839f101a22243bf8609025e24342b9882b136a090423b84f50e3516fe0b7880f00da16c42c9c071136d163e32d83e516490b7610c83eb05b916360b5816f0fb622440a5806d0422086443985a70945162e2d288088ad70fac360888888a7052c2b5806d0f7617ac2c4816902d605b41d78241106605ac0b787d3103e05b402a88090996194c3d386091112224c2b7856d08a6218a2b5c06d0f7617ac0a5858902de05a40b5816d021604343e68827075e090431a851510be0a9432a87a70c12222442d856f0ada114c424451582da05ac419423f82d205ac0a5806d0f760ebc120885905861ecc2f5815f051a202c2fc888504d6372c6dd823e894705a40b588a9020e23e21dac16902d6052c29282ed0cfa09043d9816f02da15bc2b6806309460ed402180491029128e0b4816b10ca041c45b412f84de04bc38f445380c6010c1daca5b14ae19ac528439f82960e7c4e540b9829605a40b580b8873f05a40b5881a864300bc6ae41f388f228320a5c16902d6049c3a840f9861a151a056c30b01d101fe292853707b101b603680f902d205ac0938aaf02de0bd429b852d05fe07b40ee807f076a200c3fc407f82d205ac09380f900da0bfc17a81ed155e07740b787f50ffe01fc31687cf054613340f984ed06e202b203fc16f05ea14b43328abf0c662002036c0f902d205ac0938aaf00da0e4c3fb8aa9029601fc51a83a104262a8a0a5c39305ea14b4176838f071616143328abf0b862abc0b7816b05ea0bfc0f6807103ba02ec439862f10e901fe03380a514bd01b60b4816b024e03e455781dd0a6e14b41cf83b505ea0bfc0f6839f02d205ac09380f903e614dc29683b900fe052c434806d06420744383816d08a620d2190c16d106a007c1908a35008a248203fc16b02da21cc41c806d00fe128c0e787070a2a007c1908a35008a24c228ac16d1072114e20f8a35007a1a7a20fc16f02da0dac02e407f82d621cc0368a5f010601fc519414b83e613b4161837102d205ac09380f9155e107c52f814b0dda1d542298d890947019c0b78169054d114e26586330945107e07c816902d6049c0f984ed06e22abc04180a9039e1c1c3808d6b0ed21664319841f0b0a2afa224c1c50319107e0b4816b024e2afc51282fb02be0bd417f82ed0c96132c32384a30bbe17943a98ab7151a2aec349841f0892101a1cfc0f902d205ac09381f305ea0bfc0f6886d126a248c26684ed05860a8c229839f05ea14b43328abf0c6624ea229c17502961bb46c58132885310a44f2863513e510a6302862f0c6226da1d7c52505da19f216fc6c7026507ce415816902d6049c07c82df05ea07cc0b782ff075e1fac03781ed11890ebe2df8ab286e719f41b986330c6223fa1b9c67711b5051e0f8816f02d20eec0a342df81f205a40b5812705ea14dc29682ff05be199455f85dd11ba23e4319890085bf05a417682df06e620f42c788f086e70b7c07c816902d6049c17a852d0c1a190c2c2864b15522abc40183750b261cca16fc0f902d205ac09382f50a6e14b417f882b0c1a17742c282df11f1051e04f814685bf2aa41b983b511d907ce0b4816b0a6e0bfc0f985dd10b50a9e0f8809883e705a40b5812701f22acc41585bf10c1051e0438a5e81f307cc0b580f9028e04340b7816902161f3441e885b07d60864344816d104e14cc17d82f50a5a0a9c333885f09960a944158241058a0b7c23c862b10b90b7e0b4816d02d6209c299815f0e3a0994139884f13322172153c1f302d603e40a3810d02de05a408587cd107a216c1f582190d1205b441386a702be17ac153885f09960a9432b87a90ec611cc23c885710ba17ec415884d048209ac16f42a78a5a0bd4332816b01f2051c086816f02d2042c3e6853705fe20ac3068585076a07b442980730c2907ce07c816b02d20afa0bec67f0481051e0b781690a6e0bfc0a387e302fa0fac2ee88dc82fb14dc17f85dd01f2207c0be882308f2057c0b4816b028e214426682a71056090427587630efa05bc3f188dd0b7e11b20f7c6db01f905f61538169028e03e40b581ef03e605f415fc4eb0bfd0a9e0b4816b0d0617fa0f9c169028e03e440f847308ee236446a816902de1f8c0b588510a6e14b40388a4f11ad07be0b4816f0fc606b61f583e911ba15b446a417d81f205a40b5814710a213340b787e3103e057c3b186a30a361ea437e8dbf0db605f446e856f0ada22d446a826f0f7105f607c816902d6051c42884cd02de1f8c40f86a705ea14dc29685cf043207cc2f5866700aa099c2c5858d11ae18540d688d902fa233c13587b9149e23520bec2f50a6e14b417f81ef0772153c0be831d0af106b60b4816f0fc60bd417f85f3119e07bc0b8817d116a010c13781ac83e705a40b787e302d6214417a852d0dd6238433385f70bf22364467826b0f7210a20a3c0f902d60bd4296816d028e199c0f98833104507ce0b580f9021220f4276816910560904341852d05ea051c33385eb0cca18342c2881f04e611e429d861d02de))))) (q (q (q (ReplayFast.packedGroup 6 0x223a07dc053029605a40b5885102de1f4c40f806d00fa1eec1d78241059613b42f580b904e611e4343815f01f604c43c887930ec61c7c1f283eb111a224c2d485a5055504c623c80fd8c16056a07dc16b02de1f4c0a58053103e0154022888b0086218c10c8571112501560b4816b029601b403e87bb075e0904029885109da05bc3e985eb0172207c13984790d0e16240af80fb01fa224c09882e1042221a42d485a7111a163c02a413182d6057c40f816f0fa605a442884ed01fa224c165826b07ca099c2c5888c81fb08641f5826a81f7052c036807d0f76014c249848f00b22d6203ec16f02d6014c0a5826502121f4c40f806d05ea14b407e84cb0992131c2478055111a223c331859d00fa010c10a886280fb01b40a5805304ca04240b5816f0fa603ec4498589026201f4041823f10f108560b5888d0f6a05bc3e98045008200f44458669041e0c742f28b0c826305bc0b587d307d6086405786e50ba903f60b7816b00a6052c13281090fa603ec44984ed0172207c23c868700da16240af856a81f705ac029814b04ca042427680b9103e11e4343806d02be09bc07d8863042a146c36d816f02d61f4c40f827308f203f40228130842b014c0a58265021205ac07d886302de1f4c1f481318ae2222a07dc06d0296014c084826f02de05ac3e984ed0172207c13984790d0e14940b4815f05da09b41f2888d0b4a015407d862d0c5e04c207dc10902d605bc3e9815f103e13b4137826d07ca22342d280550b520aac02182150b12099c32c81410f4a1b5407d426f82d6132c26480550b4a2232136c043042a09ae137851b0d5e02ba133c16f02d61f4c2c4815f0a220f9444685a90b4a0aac02a871f0f561962132c14b00da05bc0b4816b0fc62144415826507ca0fac46b859311b909960a5805302d205ac120826509d6214426680b9103e11e4343806d0b12057c17a852d0ec61ea4133805504da198a132c2f50a5a18b4331880881f305a40b787e302be15c407c41ef808a0fa40d6c1ef0a3503e62b588dc8173014c0a5806d0b1205bc0b4815f02d605b405c8109099a042c3f1883111be03e42b9856f11aa06b446e84770d1222243be82bf0ec503e6029814b017204240b4810b11be05b4418816f0fc601b40b588b5008603e43dd83af0a2a0904404837d14b503e60a580530172042c0b4810911be14cc17d862a8173014c0a580b902d205ac411810d10b902e6029853305f6114c3154053829605bc0b5805311221f6c07c821504322194251831500da014c07c814b02d622440b787db0432128c135858d0172084443985a91142134c1f285a30b360b8c172816910b205b441787b70b12057c23c826501f6036c0a188870ec61ea43888885045e151a132c05301f2163405c816b02de1f6c108887300da052c4488219094616a445084d305c216243698df904ca1962137c13f028a1d7c07d426b82d605bc3ed821510ca05b441780450ae2227207cc16902d6014c1da80f8847f0bfc176820481f30a3c0b580531122052c0b48859058605b4417815f05ea14b407c862d051a198c2f583af04821a0c11f839f08f209cc502871681f305ac029889102960a240b6816b00a620bc147816f0fb603e40218865008a22742b9839f04e61a1c448816910b20b0c3db806d02be1c5c6e1826b0b0209bc31c820e84df01b4136c5810bce1922135c16d02d6014c4178865113a15cc1cf827308f20bd429686630bd6189207cc28f04de05ac029889102d22164161816f0fb601b429982fb02be02bc37280f9073e18ac135826d0f762214516829f05cd03e60b5816f00a61f6c13780af0dca0a3c448816910b20b0c0b6882f00da14cc292815f0d0e09cc23482e701ae036c06e82a1053e221c4538873110a119c2cf85ad045e03e2135c16d02d6014c417826b06e62212147c26f02d6014c0a5816902de1f6c05c828f09a6133c36488a504ca20ac32184730a1e13d4057450f82da05ac417816f0fb60114020803d113a19a4285c31d163513d6132816b00a6224405c82a50d0a05a442c82c302da20bc03685890a660bec0af86c30dca37e4173865504e617ac315839e88e705a40b58053076b21640b787db05fe0bb403e8083040a21fa147c0b9051e0996316852505da05a40b5814b0172014c1328890851f05ac0298891054a1a14137816910b20b0c0b6882f029601b42c4853305f6057c32c87a90f561c7c139826b073e2214415824109ea1d8c239883b0c5509be0b58053112205a442c82c302da20bc0b787db029601b42c4815f0a3214441f283eb0d92128c2d485a501720aac14786590f561c7c137827310ca0c562b7839e851f052c292816902d60bb431682658c6204c633e824080a7052c029831504ca0a3c098426582de05a40a58053020e1fa403686890d0a128c47e85a504c90c560b781690296014c08387e90432128c036816b042218542d4826580e223aa098c1690296014c08382a30f66057c0b582f50a5a04c4287847308f211dc47a839f11ca20ac33982410e3e17bc316880b0bee198a098c1690296014c08387b302d604c4132827304d6234c1cf88d1105609041b9864310160ed418a84a286e714cc136413182be014c15185bf0e3e1eac0b781690296041c3f4806d0b1214940b582ed0262142c03780710c2a1b242d880b90cb2) (q (ReplayFast.packedGroup 6 0x159c327415f8b06057a053c01f014d15be034856e8dab177c2c086d38aa2110a367c223057a07b2364c65d0c7d19ce01086728d8f0d9c2bd46c387f6288a360c55f1a651af62af8d1e8303062c0c0818c8d5b12746ee46a78d4e152c35645a38a9e168a356c5090a921a9e354826506ce06f4280857b08fe119a349c6a9037a068417883cf14611a2618585850c251a1e2ae8be68d07157465f46818ac234ca33bc309064519d600385a28ce7006c5c9466f80262e6a04bc6a906ce06f400d80968cdb0c2c4f84665879e0d1a11fc067047d16ee32e85ba8cb7340c2ae8d008adf16142b74659992a1574649422987ee08a232bc57b045308a42ee4655802e1a5a329c44f01c912be2578cbd0c9f15842b28d108c9730b4323c55d1855190e68a855d1a2518f65f4863b8abe2ff231cc55f19a118d6609855d181d13c62788c4c86a7108c1a940978342025c02f40b5844e02d2317c5030cf512ae2c184aa8c5b19ac1044625805e1a7a30fcca30aba328230ec5650c371584657461580262e62308ca03190518362ae8cd28c1732ac2ae8ca68c0b07e46bf42d38cba0b4c3dd46038cba181a2ffc3cd0695052609f81488bfb06d40c645fb9872157461e45f3802624421a9c3530d0112ae1e383cd009e0eac255838e8b131a5c6ee873d13290dfe1cc81d906fd0c5621183148197162406545f18d4a15fa065c4230cde032a2f7c4990f390d4e24c83bb06a516762ce85ad8ac2159468f459d8b3a32fa2d2c5ad1989167e2cf85a518e917ae1e7834a81cb00bc09f80e50d3913d6017813f09ea1a722eac0170d3d039636780e48ba300bc2e1c44f1bb916fe0148bb08b63005c26145ad8aba331a2d3c5851b3516962b28c548b4728440da818f0c3e06322cfc5610aba315a2cec55d19810b4e31f82d30cfd04be2c2812e88ab0f0422a459b9a7200d46be4479806211e22c5c58b091d164e0ed81ce8b1f1e540b342fd85fa3534514458d8aba346222ac1f908a915ae2a4856a8b170e5c18f451b8a92146a1e9c3d30796013a2c4c34d13150c4e189831a8aff126c3a3873d132a1d722b7c4b9071d0afe132854b057d15ae2a58bf489e7108c279451b8a96342a28cc02916f111e634f84788a2b17f4320451182420c6a287c1db0a1700bc0fc8a328a130afc13244f58dba044a11fc07d047d13ce34b87470e520c52278c55d189d04e609c80d089db00bc34b423f8cda0f3c11f44eb85a20562239c54d08e5134e2a484d289bf152426f433f867e1d72269c54f09a5137e2a58cca89a7152c65444cf8a92152c61d44cd8a92152c68d40cb8846032a265c1dd03a1132635e807a898f00540ec8d42898b14240ac44c387420f9a022c2270089128e1d0866889270e4c3894491888a0342247c1db0dea1c1c243c7951aad11e638389be88ef00cc34f44738a96152467944698abe308a22dc0330d2d114e11e81788853017402d834d034e150a136c037089a09b21f2c51d0a520f52090c1210e450ed614889b2875f07dc0e7439f8c222882189c3130e450df624d83738e8610121b2c4fb15d10cce37a831f8e4e353c30d8474857f1aa40de81a1034601b415f431594ca0c62182cbdf0aba2f7213fc27f09023662178c1bd03450b8e16682e285cf14f422b868f08290b961c887bf063d096e12d857f03450b8e16781a485c305b40b580cc857f0d0c15f834307ba15f216ec45706ca0d22165cbd90aba2f5a162c1a7033d0b0e19e869e857f08842be42ab840a0682152c55f0ac62ff2150c261046d0a7e3a38729080e0cec18c428f850e014a146c36508b60d22139c55d17bd09be26b84df071d09b634b87470eb909ae25980fd06660e42133c4d7009d09961b383488483033424380d4847f180c1c841f3869a19a20b2c16503e5085616686ac84230a1c21441ef8ab213c20d6c35b09e504ae2f0812a82cf00540b3417d84ee0bc20afc3a90f11056e00789a48297135437541318b061f7a086c5e90831042e033875a81fb161418240fb8a9e124207cc5e90c7903b6186875681730b5c076407d80ce1d9202bc42d00ad01b623f899880ab17a411d40538bd208e2022c3f30165010e262851d0985010626d8662807b14940b4816b05da052c0be80b90296014c01e810b02d205b40b5810d104e09cc23c816f0f9a1a1c036858902be18d427582c50082217c26582a50cb21ea43d587630e3e0f941f5821110a6216c2d48614808300f416280530172052c085816902da05ac086882704e605bc3e6868700da16240af80410992214c2d285b110b6185415082dc808301b40a58053007a042c0868041058a13ac31a80b902d205b40b5882708f21a1c0af86930f5a19d2020c16b02de05a43e683e507d6214c2d2885a807b02e43438053029601b40b7816902be05ac40f847904e601f43dd803d021213343f183af048213ac0f7805302d205ac0a5806d00fa1eec01e8109075e0904275816f0fc613342f580b9103e11e4343815f00820f943b1879101f90106029814b007a04240b4816b00da01f43dd83af048213ac0b787e3099a02e440f827308f21a1c2c488d70082164c0b4816f0fc6057c46e83eb035901060b488d502de1f8c23c8687008603e445a403d80da01f43dd814b00a6207c0b7816b0fa601540228041007a222c07d84c9098e124c44686690a16) (ReplayFast.packedGroup 6 0x10a406081c905da07fc20f8147022e1244074803d050e05bc0b6808b158628dc2b381f5014a2b243f787c700920d7c402408b82de05a40b581d903a21c1c35d808b147607d43f888b910ce01c40ba408b83b214940b781690a6e05b4052869502b61f843e287ed01160e4c3d5804907ae0d7c12b44298466051a20fc147000e045c248816f05fe0bb45388acd018207fc57781f50d2a291c119c01f083d051e0038117092203a401e828702de14dc29682ff05da0ec406081ff028e08cc04283bb09d210a45778a4709ce2b32214c399085113a60b78ae7147e2b14273c1f50d2910a60b78429158628dc0fa80a5100d10a60ec8d9e84670bfc17d81c90a5a14dc1d88491145e298c5338a7114d607640d483991211051e17f82ed018207fc2968537022e0ec4003849101d200f4143816f02d205ac1198a6314e229ac0ec837f073210a43fc89150656367c0028125028d08ce08b82ff05da03040ff852d0a6e0ec42488525004b0f6404240078182009429b816902d6045c0748233024a001c19b82ed092214940b7852d05fe0ec410083d5013202143ac4233892203a401e816902da0014077822d09cd001e11980e9007a0bb408b85af0bce009424882870a4a05bc0b485370a5a0bfc2a78191000a001c1d8820101320f6439784e91b5602145388a730f26126c52f423381d200f40b4816d0dad009624880e9007a05a40b680250ab61b5c0c84117861603a401e852502d20bd429682ed02da03bc119811700d20a742c286131b5619fc3c6411781d200f417682f502d205ac092829d0b0a0e3c185816d01de08cc292852d0cfe18fc2a385ab08e21e32074c16f02d20bfc17680c1022e1edc06080e909d21d12202c00f0d3d03a60b4816d0eee03a400d80e9018210142898031005628ba289c0c101d2101428980e88d2b02940ec87f08a27144c2b28b548a2700343d94405801a122c5798a670efe3772074c2ff022e0bd420281e703da15542c1818701d1101617f82ed018207fc08b830b080a299c2898387001516863ec87fd00ea2062289c30b0d2a0212202c565080902160b7816902d6021428985a1122a01bc43d45a18106021c473440581822c042b08b68822f0304245852502d205ac29682ff05da05b424887cf097a12ec2d087030f5a019407881ff088e1f443c4841b080a15945aa8a810fa6045c39c47d389161f4a202c2ff05da07fc5798a67080a1d0439b87d28f13122c3c48af3160227ec1f08af507260e640f08ae68f1315843c447d386ee0de41dd80848fa32d242b28aee8f9f13a4060874482f300640bc47bd872619a23dccb350aba2cb23dbc0670ef1095e0b7816b04ae226c409806f125d17f62a785fc870b05ac0b684370709081e1d48206864f0c9c20b47b58ac62b7a3d9c48b1bb91ec603481228f5b0014292816902d614b401e812309791e4e53887b114ed02160b781690f2602143d680750fc2022c3f847ad82de05a40b587d101161f32042c16902d601cc042807110951e4e3d580710f251eae0b7816b0ff601d43eb47a980ca04923d3c56314ad1e96226845116a91e56292853707ae05bc0b482ff05da08141de88ef103a020c4b846b38d6605821e2c29b096e00f21dec3c5163e0ef459643c5877e0f145a147598eb229ba3c9c16902d621f404188548f2317946d545af8a4a0bd429682ed0b5d124621084908f1315945b445bd80ca02622d7c29d098200f22d4c5e71b551686292852d097a0a6c25d43bd877a0f04537449185fe0bd40f34383837a016a118c2f505fe16f20bfc53302d614b40b685e3046217a424840ad85ea0bfc0f685a10a5a14dc18783b103ce05fc2f180ac82ff0e0c17f82f503ce05fc0f685a90b5e14cc17d862b0aed1dfe013803114750e0e2968537061e0ec418582ff05ea07b42d782ed0016061c1c1877f007903a618585250a5a03a42d385e9097d1dfe2d3829c8ecb14cc0b5852d02da0b84067825308891d7e292816f02d214dc1ea809a8883122c143803c885305bc0b68428887b10f4220804e83d7178c0f5475d8a02119a333c0210a9e199a16bc5e905a20b5a333c0df05620642330c10d05ca11ec280846a89c3198433384a709c20b923adc1a3043a06920dbc1b70a0707f40d043578cfe0d5c281810c8eaf089c05b44498a9e1122180c47b09c2013a14ac29506011d5611181e68ea70b34131422b87fe08aa37dc5e3049a1bea15dc2230575139e2a78190819308b408682e50192049c094806509cd1c7613c871c8e8709e44f646918bc61a4209dc0cd01a6138c09d472d8bc608e238fc1e311451c7624089ec8e371c6c38e849b093a33a238eccef093e338a38dcc6118b6126462c45598ab231446258499189115666de849f093a3262172c5e9082d09be13782e486f713641bd84c0831709342ac818a88bf117c233847d068d1c5e02a823b0bce010a16bc2d70475131604c84c501391c462f4823689cb139409d422b845602ca37ec159013d1bee0f782388ddf178420b422185aa088402646638b6e16cc15e84e10cc50b9623d82e48ddb135c23d84f9009d1bae6d78578818f031c6e446e587320dda063c335018e105a1dbcdc9066211ec1db448d86c612342ba44718a9611c236dc1c50d9512ae03484aa825f0c2c09745a78616169a135c58504d519d62a786748c9f))) (q (ReplayFast.packedGroup 6 0x15bc18580910bca06ac20d84e9005e130c6d58aae8123012c02d856f01fa16140b5816d012200141e2409189d200bc0b086bf071a0e3c1dd848b05f62acc0fc850b011e02440ea807301ba044217dc2ed05ea0bec17f8ddd15190e0e226826881fb012c02d856f02d605b407e800500ce0e0c1e2c0cf0a660bd4296816d088a093c09d43838b0a001c29282fb02de05ac29b82ff05da05b42598531007a0e241438383040a0f6c0d28343045a0174120438389d2299c2cd8a7a81fb012c02d80fd070629cc03e870c8707016c1c1807d0eb10e0e2748383089e113459a438380b6012c2c2838f091613a40b7816904d229bc2058ddd0e8200a43a28d3f0132290c21681f10b562b22134c0371bb90026004834480b7016c274849106560f1408880d90d2e1a6439e8d3f04d22aa41bb848b007a0a1c0e8842103b22a72134c4e909220cac1e2811101b2012c1c1871304d10e0e274849106560f1408880d9009605ac0b6838307ce106c12780d0878b124402d804b07320e845548b4101820f141c1c53302d205ac296816d088a033c002870286570cac349411182d605b4416816f02da20dc03787c8821f04fc087844102210cae0b7816902d60cac429806f0fc90cae0b7816902d601d403987cc80b7016c02584910706030444c86550e7a05a40b5844907321b94245849b065601640ec8ad0889305ac0b68b41159a16c436684c68707016c32a873d0892139c2fe8acd07062b6c2118ad105ca2b3424586e48bfb05b40b580d10b7708f4263444980b6012c299852d083611142d8830d0bca1122229c1d9122d11261f383991b562d021c1c39907cd03062a885ba80b7041402585250a5a12441c1805b050e00f425e828702d205ac1cc86190bca041401e80c109d200a40ec81dd08a611246d58a4c88a7179427480351b562bd2224c5e5085a36ac569438382de12442748029006a05b45238aef085a2b340ec869301b21cea02dc49109d200a401a805b14760e6435981d91586039e00e844880b705bc02d81690706026404d83bb073207c40734383892200142fe849109d200a41c18a37073207643594383800a05bc0b6838280b713a40178029006a05bc0b68a67145e29c42168a630de6001402d805d034e0d341cc84750e520b8437b84528de713a40178029145e00dc33b8a6e8cfb00a40178a2e885308f421445af893e13d21f1c2f505da0a7425f40e9803619b2025c04b07c605bc0b4867d0b5e2c2c07486f314d51cee0fb87c48e7305bc0b486971afe1cf40f883790776027a074c04b010a0f8c074469382de05a40b588bd109601c43f040e981d21a4a33ec4e900960f8c03f8a6b005e02146bf80e983f22c4a042c0150ea101fe03e873a80970f8c025808501d216bc248801707321acc33e83750b7a1cf403f86a512b919f60b78169077619f4024809f091607c46bc86e48d6713a40b4816d03a220dc45e87390e0d16f60b7816b102e24cc037889e80ff16bc0b781690b7a01fa042c04b0922005c1f184e9005e1acc0f881f5010a0eec3bf8789873226b23bfcaef0342069c1538a1115990a9e0ec891f02cd07de0b5816d105201c441b404b802e0f8c274804b03ee0a9c3acca7b0aba2a02359c0170d2713a40fbc02f1afd012e0f882a7002e0f8c02581f709d21a4c01b802914de1aa451746938d3e1c1c0e8867d8842076453141f789d200bc237808481772c8c12b8aa4809707c415383e30a4a14dc176867d07b6012c0fc81f7150a299c540866b142205bc0b582f505fe079c53180bb03b224f2025c1f1002e0bfc53d81f515f206840d3804b0d262942025c4e9005e001c299852502de0bd417f82ed014a1acc025834d0692108423381e715ae095c0ec829d0fe91ace274802f0d650a9e1f1816f02d2019c153807d0f72005c3ac477980ca1d7a3acc4e9006e35fa379c0650092026c04c848b077607c46bd446f83aa26ca1f1c287007a12fc379825707c6122c2378751002e1d64372873d0ef21084531477989da13a23acc42115991d462108ac488df0a1c01e84bf0de6095c1f1849100a60bfc176875114d62c2c00a81d90d2a08f423787328ea308f400c82570bd2122c27481d902f61bd46a786e5138229c2379c287007a1d44292852d09821ddc0338387050e12fc029823d09d21bcc1488a85005e108426387588de708f452f86f308422a72379c01705ea0bfc0b881d903ce05ec042890b0de51d4614384bf00a608f4186816902d6048c210875906461d442748291098e00a452d477795460a4458d475995c60a4454e474589d200d401b8aea822300bc09f8110897f00f4292816902d614b425f87b109751ce606c869e8daf05a40b581228d6307643584695840a1f4a33fc7070eda2a542e0859689d3001c548800709d10636010818c8b5707640e745138b020c1c6ce44e98aba2a5a273c16b02da00840674429802a350a12bc16902d6095a1f1c16902d60f8a20fc4b500910f8e032812284af12d40ffc069024905d601182e0828f001c5518a6b09ea2a2208bc01b00b903a65a1855d16910306292852d06160c3425e408b88422b42003c16f02d20bfc176800701821de4074803d02d205b4077822d000a0b82024c16902d61ea2003c00701d200f41438429009228bc53180c1001e076453383e303a1012617f800705f6) (q (ReplayFast.packedGroup 6 0x5a40b580490249022e088807303ed01f60b585bd0f5601cc038886e809301f4245803d066e012203ec06f00ca01d424584e9007a01bc20f805b0f4a09a43844075821e01ba01ec07500b61a5c01e807d0e8e012c0b5816d00460e145918a15019d01fe2ad849680fb27dc0254075807a111c02589f5015900f603a80ad00de041401e8075028e02ea03ac06f007a01a412b804b02de05b4053807d00fe03f409f8075014a01bc02584e902de05a40b582f505fe05b438184bf028e022c01180cd0842076411681e70fe6036c3f0407580de095c03e816d009605bc053807f01fa0294025816f00fa05b4053807f00de016c3e584b91bba01bc12b84bf050e05ac0b6816f0f86012c03e80a700fe016c23787c503ba01d45a683a90f91045e017807f014e29ba01ec03d00de016c0b7816902d6045c03286b502ca1a5c39e809b077637741bc8b3c82cb01bc032804b09d205bc0b4816d0052026c1dd8165014e1d7a0b2ca490a2e291a08bc04b09d205ac0b680e702ca29bc591802f0046033c20d811682cb012c0b7816d014e01fc025816b02da008c067841b022e29cc5248b3d00b61e745a7414780b6377209fc05b1bba2922097c35f065900f6073803c80931de4037403d82da012c0b780070a4a14cc01e8465014e14b425d806f02d205ac09280490922001403f8381083603f408b8a49011602940ec87fe822f016c1b940fd80b63774539403d8a4a14b425d816d108213a40b488f701b6269c01e822d025d01be025838500de0f8a056c0ad009502362a983a905160014198406f822e1bfc08b806f166a157c5b4406f8ac614cc0038525022e11ac046806f0a62019c02584e91646113c07e80ad846602b207ecb230096016c0a38ddd0e0e122c01e8131050e132c593406f822e012c3ac806f0ac613a402d84ed0e8e008c1c28b23089e101c20d838080df13a43ac813f009605bc0468533000e149408b846b00b605a459a80fd070a1e943f3807100de23a445f8421046103661df8374811b012c1c2808d0836045c29980070a4a11ac02d84e902d214b40b684bd02ca2cd45918aa5163e113c1be849b1082036447b416589d21e9401b805b0d3a35a42038708811b14cc0038525022e11ac0468165007a0a1c274816f02d605d459a8b23154a2c7c227849b1232208403888a682eb13a401b81750ac62aec5aa8b4900b6126c39c417589d21e9402d817514be29cc1368a7082eb045c29980070a4a11ac3ca41658bca1042046c525011a012a08bc525000e14cc0738467022d051e02d869e82870ea42c185b2825f05d4025411793ea012a073c385009502b627480370052290a046c52d070a12f202dc04b084200540078233146d012e0b4816b011a016c03482570e0612fc056830b009605fc3ba40ad811a012c29b852d00c7160c1dc405b811a0c2c02580ad0b061dd42f4805b00c6001c299852508ce0d2202dc08d0096051c031807d00b60e4c1a6836700fe19a2056c04b0a6e14b41dc4063809614dc29683b90096016c05680e70aaa06340738063036a1cba073c06302862b2404680e7034e045c38381d902322ce42a485a6822f016c025839309d205bc0b687270be611d41ef8a4281cf016c274804b072605bc0b6816703b21bd42a185f3069a045c5214063809613a402d80ad02de05b401b81470d2e1ca409780e702ca0d3403181bd0e7d059602d804b072611d43da412f828e016c09783510f4d051e00b805a8287016c025801709d22a9401b839302de05b40a18725037a07cc031414380b6005c5528715025f13a401b805b0f7a012a042c39307cd01fe33e84e880b701fc042805a80ff012c27485370a5a00dc0178b0714d601f41d8405b80b6122c0b4816b00fe07fc046c04b0a6e14b41d8407f809614dc29683b100fe0eec02d848b007a0bd4176829d0b0a0e440028421158a0764097407f884214b429b804b0762050c03f808c8287016c245814182d205ac0ff408d94d62b1434c8d8f0006357c27482f502da2a8c07e813f011a01bc0528a3f003605ec11e813a825f0bd40b684290275016e042805b161a14b429b804b0762095c3988b0700fa051c1438777096600f2083c5e90872093c303405b820e016a087c16902d60492083c04b0726041c535801b004228fc56281d91195041e006852d0a6e012c1d884e900fa0e0c583405b880214cc0b5852d02da0b84067824f0889012e248805b0096041c2b78aa309d20cac09f807f14d5041e274816f02da1244195810701b204441e28071021301d43e24107821e0424245805b02de05ac025812f14d6124404284e915460cac0a081431616289c0b487390d2e1a7c1438289020e1cf43838717078a0ddc1bc80dd073a0e541cd83bb161e027c06081f1039e075c03981650fb201b43ee410980b604bc5358491010a0cac585810f154613a401e828705f604241e280d90d3e1c1c0e881d90ea10f160b7816b02da044441480730f850bee01e828709d205bc0b5816d0e720364088882f00e21f2a097c05b021e2a8c274813f09220caa087c04b00b62c2c274816902d60bfc176870305360194248803d14d60214276873d0d2903f6274802f0d3a1b740874091861a1e4202dc01709d20bd417f805b01fa024409f832b03ce07b409780210ec904be2aa812f0095024607e804b00b6) (ReplayFast.packedGroup 6 0x120405980b1044e01820a5c2f3040104560a584d5094101be0378114829f2fcc1d08be28183053c1a080c1056e067c11281e704a60d020cfc65d0b0215442d985df0c02189c183830b01820d040cf825b0af20db41d8851d09b20b4a12dc0c11b5e0d020cfc5810b661bac183830907ea0dba093c4fb07a9030606085810aa219742da83f70bbe1804093862705a6136402741278b02154432e85b50bbe18041a082810bb2049c27e864105320912093c3270f7619e4093414f8aa2177c6d4413f83ba056a09ac2f50962013a091c26100ca053c12d80ef024602fc14b804d033e07f41138098817f08d405f813e824704d4149812284df1a5c395873d04de0a7a1c2c49b0f39033e0678414848b0914124804c823b093c39681f308720164068811d09ba2bc21c1c58509660e221c0c39900950df60168404822f0d7c08b437381fe02020b2c0050aae05921b5c011136104b635b8d4b00f60c6c096878e8103001402e403f807e083404080ae863b17a4130831d046d0d961d1804e8683177c2a88602866b2ad4125805f05ed0cae00284fb09fe0282193c5df0b021b22190c711063b0b8402a40ed8046061a031c069095a148428e80ed00c60e2a189c4350ddd0c061e38a0a85c30abc171875b05c10bfe2a680c685f7091c14a41df8742077c3d7831a823b103408e80d0817b019c05e42f58832105c176c45d085e013a170c27500990b461ab863e8567095407242b187920e3208bc54d0692045c1a342a186921d741a341118a9a0442144c5e9018d0a162ab84350bc20cb41938dc8835f093c3684189892a092c1428239046e0904166805f056615540d781891ba20682142c24b054109fe27c84c0835f098c0d7804c803f06f400f426f8682100c1bc426d8832087e20a821386961f5427d84d70d1e013a073c2b3023a1392049c4890c5501f62a780e70a8d017e1668191031e09dc03e401f83420c1c1b5801f0426017c1fc800b0126087a0cfc1fd033d09ae1d081dd0b3104464fa864506be1404088422f87421642116c3c107320dd20f4c22d045e28820ebc39d03d1044601183311b920fb4088415d8132075c0504125824a057409442698952082a067c27f019d099e29e853b045a1452082c10d020a0b9212bc2990c920b6411d42338a5e11fc1a483da84630ba41798204843f087c05940bb86be19144fa828d0a020f1c05d804f074e0cb2110c3c106410826217821508260d0c1048335082e00142a08220841310bc1044221871e0f9210ac32d041314f420b41ff87120e2c29d8005066907de2a68d670f060a144f189f483d711b4373817e800f001c0f541f38bc210e420a415d85a205720f7c3f5009d05fe1f5817e83c707640ee8c908237098408d41d787e61d5a0d9c3ef009d06b61b1804e831b076400a8a3282ff086405740c7804610dc06340c9896e3794064876a82eb07642c7416f8d3613bc2308073051a13ec0b487d50952013a0b6c4ff0a0a04320b5c2910411045e280833107da045a0b4c41506ca10620b2c5e1086a031a0a3cd7103a105061b3805e81170084045413f9b4e08ea079c39701e6248a063c0c7082904be11d823705c6049e157804c809314f427784610091001e00386fa8237001c34840c7800e031a08bc007076d0446003843c821f001c1804109800e0882082c00704dd040e00386ec81fb001c38f40eb800e199a073c0070ce9037600385a281b7001c25540d9800e0f4a05ec00704d502ee003843a815b001c10a40a7800e078a030c00700c1022e00381ee80fb001c1584075800e06b201dc007007501ce003811a80e3001c081406f800e03aa02dc0070179013e003804e809b001c026404b88460c4a024c007069613ec3ea841505ce099a01ec3a90aa604ba012c49907c1002603281531495001e037805b09d205ac0b68025000a019405380cf08361a5c3a3803d036600f4004805b00de009403280a700960e1434b873d000e0e4c06c8a72807b012401e87b88093002402d806f004a019405386970e7a001c1c983bb06e900f60258007004a05b40b580050092033a004c05b00de009403280a700d2012c1c286970e8e05b40b58005019e001c18e841b09d2149429b8b3d0366101c58f8447001100960378025050e1b5a012c007007a016c2748025006e1a5c39e839300ea122c1bb84e9006e016c19b8d7f0a4a14dc1ea8767168607e4538403d80de05a40b589d90096001c1d4806f04ae016c2748025006e1a5c3a3869f0e0e05a40b5812509161e2c2658b4c804b00f4037816902d60092024c31d068d00962458124800f0124012807d01ce29bc053805b09d2001c299852514e6119422686970e7a01c405d848b01f901c60b5849114e202b406d837700e601c4438407d804a0124053806f0096001c299852505ea14dc17f807d00d2095c05d84650916022c0f683db0515022e02584e90656036c052808b01ba084c09f407d8a4a14dc24883d7077a01f206dc4e90656041406e816f02d61682012c049014e01bc02d816902d60cdc01e848b024e0a1c06d8d7f066e00f424580bb0922149429b8024820b05bc0b6811102120f12012c1f10049036e19b803d091602ec02480ad01ce29ca05dc14100dd02b60b4816b00de122c0938a7109320a6c54240a7809613a40b7816d006e045a024c06f00ca)))) (q (q (ReplayFast.packedGroup 6 0x2a12bc2b7191506ce2a985570966099c1ab82948253179c2c284b303660c4c094825705a10c7e2b0856519f106ce259810d05ca11ec2c28105000a0ea41de81b282f700540ec831f02f50f7e00a8d5c856b00640ec839905b109fe083805906c209fc15a860e84ff041c02c81f30cbe09fa144c54d05110a063158999050208da0bbc6f50e0e05dc3c38592838b0f8408883df03890f9e0fe896c87bf158c1ef41c589e207141f38c64838b07141e943ed804e16221e9c3ed18bd0d960de852b0a120d9c354854b14b1088624c8220838b0f4c0e280190b3e0d942028c7b08160d4c63c440b8802046c3538c07171e101e01483b0880b0d942cf83d3038a101400c855d18ee0d4c63944058802046c35380190aba31dc5c68c05080712641e8c44f005237720e2c59f06ca0fe40e283d087f30c242d442e18bce098417088b087ef129c10543e5805e0e521e9c3d307c30f941f043e78aba318a1f2c55d0ac6318a1e9c3d309e20f9c1f28c5e87eb06f436343e787ce0fb62ae8c5c87cf13c41f2c365045700641cc81d90f320744115829887c7009c1ca43e198ca0f7e2af8c7487a731b42ae8c6a838b15740e243d198be162c63843af8db20de2196c04f06c6036208bc005022d096e1af854d086a0f44322825b06590c7e6b783ae80e30f4c038428f87320c7a115c23d051d036606c8348838b028c637412f825e366a0c5c01d038a1aa453a8141012a08aa07ec1b5092a09340c5805301fa284202fc0210496017a1c7c25d071d036606c8346843f17a4230821f09dd0ee601080dc86cb0d94634405f8e22017c02943898e22014c166826304ee09e44e243658aba319a0e0c25103810b86170823686b7371c026414b8abe332206cc45701b1050e283867a82570b3c0a5829c811b0fc41fd808c80b7155c21a812b00b60cb2020c5530b06050c09880410b6d0af62c18662844f0f241134041857a0102173c2e706b50d762f4826c8413120c23e835883ff129410481fe82d310bc156804f077a1062037c42f05da01bc09a816906890b9e215835d05ce0cb21adc35b06020e2415683cd07710d6e10a8541082a10ac217834906b617fc02742d785ae056210ac3df08ba115c1b283c706860bb4156821487bf282c22e845706ca0bb415681fe87130c04156838887af088c3b843d386b60cb41f68a0a87070d7c2a681e683670d94217838303660cc21e8c35f05090d961d38364878b160c03480db0719081e2a485d713cd040e2c1803d07520c040818131071200141a18206877b13e428083888563019c15843b98412013a1dbc291093a1c821c8c01707420e421d2c3a102410abe11d82af046d04860908316855b12b415643a387560e94027439d804e06321cdc04f077213e41c44397802e132418b43918b9a2a521bac015001e2e420f7c3470696118c0f743398f021c02199c26111e50c460ec86f70d4a121a023c1d90732011c2d542d9863637cc391823d1a7e26ac0294047802a1c1c38086bb0e4e357c03c8475008e05da14ccd751be61bd420d8d4f14aa0b92133c53b0bce0a6402a805305b2099c4e142c98a7a14d213ec16d09d5071e13e81c6858f12141ac42398a7a27e412585c5114608e20c4c02103110a7e017829a85272994149429b8846113c50d4139848e10cc09c42958a7a14ec31f812989c20ae414a40c5800a0a6c3b584b9018a04a2137c2c9058e0d2a0cdc247087d05d614884f4807309bc188829e800700e426f8003099a134c2398019073206a428d81750e4e353c0cd831706720dd20bac6f50e0e05d20e5c7870b5506a61cc80b3063e069c38381a103e216aa01cc003099a11cc26981cb0072146c1cc831f0351072e0cd81a98e0e1bd42698167032a16aa0cdc4d308e6006434f40b387320ccc0b3400383360e8c00184df016603a42b540b389a6076405984728007000c0d4839d099d06a629d802f006e0e5a001c4d303b211cc00c853d00061a642638d5f1a7e08f40b381a7034207c40e582870471066e1cd84d308e600646a283b70ad60e6c2698473003214f40b086f90722137c0d481f502f2066c11e8255046d0e461cd839109a50ede1cd84d308e6006429d823f0a36159c26f83b18006357c1c843a38a9615245db439d84c204ba1cdc53b004e00b41cbc56b047e146a1cac6990d2e1cdc3948aaa8653113c19441c9839208da13ec27704fa1c420cec277033900c61758030872306343c3816684eb0f040fc8d7a825f1d6c29e812f04ea08da17bc29505ee0e3e12c804c86f71efc1c783ab009d089e1e8804e838f071c0264031844e1312015c02b006a0dea015c031178a00ac5bb4031806200bc1c842838506185a1c8c02717090dee017802916f50db61e08984857f152415f435199f6157467e43418ac233aa193c011170d0c662f88118860f33b42ae8cea85a715745f242b78aba3232114c57b045215d2067c0cf01a90ab6252804e83930b8411d419d843a06740e441df802a077a119c489046500262908008822b0ab408a40bb8a9a02ea12bc5e704ad03f616780fc84a70fd43a5403f87d200fa045c2530115050e2a981428527006418c425b89f60dea112c3070f4103be11b80c301dd02c61fe80b084030b6c16a80ee83cf195c2ba406186a207aa02ec06100b9067e1f883d88167006423c4061809e) (q (ReplayFast.packedGroup 6 0x191412b832f040e03620a1c62f02860d2a0ccc017033108c615f83f4840f0eb40dd41098b0608fa07ec3991aa61b92024c313040d0006000804900020d7419084950a9e06d450880fd046204244f18576842b0a0c6cc4001800201d41b9800080eb0854173834906960f3403a40018002013e2f4835d05ba1174140804f055a082a140c3c712e9030e25a80690209000610f80c300023692061c0010102000406182ab050230ca155c0010186038c140c02f0bd2114a128c55d19c908e62038b80846f15746914093812615da0e3c02f031906260ec88f282df00640a6c02f076103de00c83b081c7157461840c3802e0054643408197d615745f64001829a0002035c5e900be012401dc2390311000600e803b044619dc2f4800106e208dc035819b04a209941b386a9008a0b74223845d07760f641f883f302de0aac140857d0102071c07b80c3052e0b9411d848b04aa0de46cb80e284a300ec04b822280d700ec111867706e201aa11bc03b044619dc1b880c900d504061288ba8818717a408080c3046e1d4c02942ab815a006431a427f9916004c5cb4279802a31f213bc327134109462ae8ba683d31594340417d8c2a323207cc55d19f500ee0be803b032601262f4805f049603e40108049046e0b34039418b831e0aec0c840df84a2037a0bec03b02ce18720b7c27706c206bc08e829704f2098a0a6c27f13e9031e12c825d048a013415c81e880e705f4131403b807600762a7805e80170c2400e818b001500ee01d80c701220d941b8806f00e617940a682ab02de2f0c1698b8282df0dc40a682ab01220d9403785e508160e540b78bd2855702440398bd502de30320a6c09106ca0dc403780730bca0534155858b03b60fdc48b42ab812201cc2fd414d81220d941b8806f055602441b8806f029a2f840b7c0c9056607120a6c091029a05ba159c35d0642111c15942d387c630220a6c02f02990aae2c581770d3e27fc0178b7c82ef076c0bb40c78076024403980c7182e028c60d40c7807602441b8806f0bca031c63f8c7d07ca2f42063c03b0122031c6668bdf0a1e3342063c0a3018d05a6215816884ff08541ab42778a9609fa139c27706b504be184812e843b005c1d2404187520102018c21d006108e62aa823884af10ac17642498b060dea122cdb305ed08ce28f823283ff0e9c0ff4223802e0dd2083c54b020d086e2a7877a825b005c096420f973a15745cf420784da07de22b832c833f067c32241bb83ee0e0c1ee82f90c5505ce0b98cb4835b15745e441738aba32c20b7cbf30aba2fda0a3c60d19ad02c61698be2815b308c2ae8c24807700ec3088371007602b40e285e906e205bc058837f08aa09ca058c3cb183102b62f4826d007602c41a1845d06e217a40b783d903760fc405681f7028d02b6186854b08e215d42bc85870c5205cc05680550e220a5c12240ad815a0d820b9c2eb0446098c2dc85f90e21051e01d80b106e211741ec83f10686115c2f482810afa069c05981259972043e2ae8cb6816302c41ac810d068a120c25884a9035902c635480b1068d03ce66680c78aba3322058c45d08ae0dc42f4816f024900ee1b88249038a02c418e835d088e0c8412a820f00760d741a183bb0642097412c845d063a17a41b8830d06e60f6434581bb07e21a34172841b028e081c17e403b8642097412c835d08ba115c2f483470c8a0d8c0278173018e117422b8363009e0c340798549021e26642b68573086200ec303420f97b6039460a40f381e6095a087c10f0ae21764155410f8a9216e42bb82ef0ea903ce148849f06e2161c221820f0ad206840f88231040a086c192829d0e0e03cc6a78ca70a462f52058c24906e202c40e240c789b6043c17240b18642097412c835d08ba0c742f48371061a02c41a183d90d1606ec1f8868d05ca031c0a3c54b08e212342bc85870bee0d6c17785b8818f0c8412e825906ba115c18e85e9050215f40d3835b048e014c14381d9028d02c61b8837306420d7422e8457068e1aa41b187430162013a01dc1a1007616e2058c5e902e60c8412e8259063a0bd4219820b027202c426d84dd06b603440d0823d03e2042401d80c70b722ee467b86a117f10bd62f481730642097412c831d052210cc1058139016213741ad829d01a2068401d86b084930bd4190825d04b20d7422e8457063a17a41b8834307b20fc4206825d04b20922206c2810afa066c1ad42f586ba117422b831d081904d609a84a905e910361a386a9024b0d8c09242498a9615e41ad8249087d0bf612b82fd0c150dfe669837f17b9102e0178518880b157460941379716009c5e54125809e12a409b800502490fde4d18b868797157460d414d87321e5a09bc1370299049609b812486ab172c1aa437f852216ba0c6c1f90319072e1cc80b30f32072a1b9c9f506af191422e868b03760f641f8805b03ed03060608cac86730f2c505432d88ba0cb217fc5bb0ed5066634b873d07321e143724197984227ec6124167802a059a0cac2ff1a09059e0cb869f0dea06340ca8166832f06640cb83390b55011633b86a906ce0dcc02289d2818f164c0ed87c080e3154c063406f812217942a6835f00e210d421581f700de176c1ee8644862717941fb42d18aca339a15bc28706fd0a561848612818b01a4062426783b2142a062c30b018a) (ReplayFast.packedGroup 6 0x146000804b843e196a021c00104a500c66138c2d014630a2004c0091b66179c1f381c904b20bec026402d8abe00962b18cf8803b102437881188013002400e8025005a00c40e28043042a127c14881a9012a1c1c3828d4f0f360c0c31b85c9022233aa021c2431a4d00c6004801d005a07140218025194a328464c814302f2328a016c02d004b081c00ec0090096007401881c5004a014403a801900d60384619809704e5038600c855d1862025c134406b84c2068c0d38291054d01460d48236804b007401880090ab20714021804b028605cc035857f0dc20a4402881f11166044c0918c13004a038432a412382f206cc607406b80120074018806a80a30c940b586a50afe048a018c01d005b0024018401d80120074004866d001a006c129802d07c2014409e81d904b60ccc616402d8cda006c00683b10c8600b406840518ac60ec40168226809700240258051038a0504088871b06a206dc6738ce5052206120a0c0090096014402181c5028605040888c8d191e05e4645414180960144004806b80d6326a025c0090096007612981c50376127414881410cb604f468880950e0a00743cd870e827b0a4424e8015012a1c1c38286df1ad61a7c3cd81130d8a1d2409e80e1088e085c61541418282087a0ddc2130c85012e004866d0046006c1a8804b07a6127414881bb19ba337c0c2c095030a1d220ddc0950e0e1c141be879b174e1d245d441b783b20c620a0c291002a02541158706824732743358c9a809700243368023190a0504645400983760024025861f00a206a410a404b801201941128306801306dc09181bb00120eec0288065044a088c131804b04ca09a4139c1a9076200a45d9426983520ec42ae85be84cb09940d48c3284cb06a4071404b84c6019411281b70446048c02582688367113c012404b8246019411281b70446012c0d98c9d04ca2e620d9c12300ca08940db82230096113c29c8da48097302c6078c1307321264335804b075e06cc6084269982a2e6c64f826580521e22131c065044a06dc111812304c6099405681b700ca0894134844f080e2ea2134c3b10a7200a45d1426580ca08941a842638446321c6048b91191a100c64741bb840e048c0328225036e088c129826303760994134825b184e09b624c81d90f461b92134cc2f080e2eba132c065044a06dc111812304c900961cc8024836f01941918545036e07240cd838e8377098c129812300ca089411181bb1742337c6708c1d080633620ddc065044a048c11181bb08d1098e1298065044a0c2c19182230246098c132c1bb03bd098e325825b876200a412bcbab0aba2eb20c1c18319b9094e0a98658840f067c103420b82a6324a023cd03008e2eb20bcc49f052219ac0bc862d0776171c0f8834704162862121c55d1a5108de11b8d2080a3014401842318e8234fc483422b9a9e35ac34f833f0605089e2af8bba843f158c35e42158b1a345a0efc55f03bd084e2b186c0841715c40d042079a0e07fe2ae8d04833f157c0cf41df8ac63102049c0930af106ee01b83b0833f158c69241838aba337a0bdc64d03bd04c62f381c882170e145cc410386be275c4fa8645054214040cf8aac81731274148818280130d2c004845e80d700c464f8c9d038a1564148866b02d6060c0f888b3181500c6336823f0bd60f3c0338541068e072423e82610172119c018810b09f2094c1c540518612378c11f85eb079e15041a3806b039211f402882610012119a036c23104ca1a2403682f081770c044fa80bb0c8900f60818131042600f205dc0bb051a040c0dd415f8cde323a020c05b0516057c020808d07b505066448c8f02f632340a08c4682f319ac24f817883fb0b942e9810c83ef0a4434b879e80c712d420b841908f611ac28080628183106c21180c083670a1c1b0417b9912112c64640a1800a0cac16b80a082f30a441d741658996003c6be41538abe158c65741418cd60eda094c1b30251016e1d4843502ca07fc02d4139996a0a44627405b80b60a2a09ac255035d04ae25a843705c903f62c18067044e0e8c1c640d996fe00bc5c440d183fa2f02067c49907d900460088027076102ce0fc839c813315745f7405d8aba345a022c01b000209941b386a9008a1404150852f00b902560ec81d080eb12641cc80d914c20092037c015076101ae03280010bda0d2c04d815308bd0176240852700b9013e1848dab06c9012600b83808003087c000807500dd0076148849f06aa0eba000c0010bd209b40fb82dd0626007409a8098803b00042f4826d03ee082c245804f00d6007418486a906ce025c191801b077602541c48141047a069c02480b3019e32740bd8d1e819f0de43998d5f02f2186a059cc25191a339c01a83de8093320c66080b31971007600e813901fa012400085e904da07dc04cc5290bd20004134843304161374067800501a20abc11d827d02560a7404c82eb016d034638e80b901a2090c13182eb05aa02dc04c413981fa00042f4826d03ee0b7409ac1c9042a097409c813483fb15745de4049800217a40244135839209641398503009900c60fe80310341043e1cc841b05320b9411e848b056e014a07ec565009e025c08786830456280a06cc01701f901be037800105ba0ce41af89f501b2081c09a840f0509081e12d80d980020b7419c835f13ea))) (q (ReplayFast.packedGroup 6 0x2e0a00cc011000a006413088b305c2068c0d782030502050c05a82e305b6085c22380251942312c6518b95194a0294335829110210096111802f0aba31345cb8025196100be6468cb5189e02ec6594025804e1ab200cc011000a00646268c0f195e3284645827f089e0a7c0728135195900660088005044610140fc802f02c235fc14380190aba04e200cc1f91b6209542ae8149189d0046002815302221962002c00500220056152800100d50016008800500620c740ef40058062004400280150abe158c0238d1e802b0044018855f0ac60a2467c400581ae00c400885e9000200141878063003200542238451021a14c4245855f18ea05d46994015803200cc000801507c217a407282550e220154157823d053a351c16782c4802b035c019804e800b00c40088005096a0b9421b802c800b00c40088033000200e42af83e1004a17a400280150a7e00f4696403981ae024401c40058002016c2c180410aa60ea400281e1057a02340b44039800212cc0d585850a6204a40fe866108f61474290839a806300c40088039008f0ad40ec810e8073004401c80470002337a023c289002100e600880010aba33742f4800108020652018c0110062011c02e4031802200040408d030102035c0368031003200440008039096a030c03482e50b06106c3308d0d0716076c03a408180da00c40088001009600bc06b80190002020425a806905ca1984249838a810300bc2ae8d13007a318a036c031002203240ab8001009600642f48001096606ac2c28531083601b40fe83bd03b201d61c982d880db0984077404f800212cc0d585850a6207f420d8085077900c6018804f00220176000831d1859013e0188011008f000418e8646807300e40008c648063004401880010096000402380ed0305011e00a8001005e00e40c68c62807300bc000869f0e0e076428581191a2500c6000804b000204a400a826719b900460088031033d004601880391a0e00e4018804f002206a468c4039806207fc01c8031009e0172018c0470ac600c431d40478062013c0088081008e06a45f4404780621a1c01cc1a9002100c60088019006200e403640318022013c018806d0132028c03a8c2d1a2209840fc82f1008d01d6008803100da0264051801900ea178c0e48261188a31042f78097171501d600c80b108460d4c03a8c45004e098417880d08163310c69a8d3104c217bc1788bbe814700640d48d150442344204cc011009e00c40368099014630b468888b1115e0a1c0e2849b04e9028e04c858b05c20fe461e40998bce0064017845280db00c4008804f003205bc0368c328063158c018407580321a5c05140318022013c00c803102de01d42ae8d0104da344a03ac0110032072c0278011003201b40714031809e00440188075115e192c008804f035222bc071407580620714058801905c2025c03a40318bce0064017853f05fe00c203ac0e3093615741f68b88809f01d40278bf1009e026403ac075017e013c008801900da30da05fc075009e004400c855d00da30d203ac16f0021013e008804f054a00cc07b404f809e01ac0088075018a300c06c8bcb11660984101811b05c6080460080bf017601a45e740d98032025c11c40c5802201d4062855d17fe2f2445982610406046c171820117f602fc05d80691799031600c855d012e101c5bf40758b0a01d414a8c0108460c44051407585c206b42c280190aba0a541878bfb06520fe40a7404f802200640b78075009e01b4616404f809e01d4008816f0aba344c61580c50236343a062c2610176318c03482610eb606941028201059e02fa05dc423052208c42044075802205bc03a80bb0bc607240568261187a123c04b836b171502ee00c806d1886108c00c80a30d2e025c09b4075802205bc03a85e3039202b4130855d1872123c04b836b171101d600c855d017601b42118019014601d434b40bb803201b461f40b39166098410182e30402188c11a40ad8b061b4a027c011009e02b405982e1185902ce00c82e1012e1a2409b84f3188502b605680b185c2192a056c585052a0b8400c855d187e13cc03ac027012e0362027c585018a179c1858019005e13b429f87470e5200c403a8315009e31c436a8c7880eb16a4686404f805e0584279812f04aa05240fc8d2b0daa34c2018c29f089e1574098825501ca318c63986d518dd00460188011005900f60ec83b48023007c0188337007a18f42af8011177500f62b18031802a00c40358031022202c2018c0310306007c01e8011175500f62ae80b3175900c60888307006200f404b8111009e094407c84990aba0fb45d3404f99f2339c67e85ef175100f601e814d009e3094036c2610311013e0ec88f30aba0984611403d8502153408b864506be02ec01e82a10466079a018c06d05c200c40278cdd038e3072027c5e7009e0fe41708075032e307a03ac62502ee33c40598ba48063179c00f851302020b8401880ad04ce01d4684410185c2179c08140ad9a02143c67f406d8b0a0c2c2f385a913ae0b840368cdb19ba143c60e406d9b660c2c2d485850bce275c23882e100da04bc06382f303720e7c0d0828703e2074c38380ad13fe040201cc3bf00661a5c01c862081c304b439940cf99622f5c0678b9681471d1c394829280eb028c0bb836b175901ae5f3855d17d1) (q (ReplayFast.packedGroup 6 0x157c2b381dd0742005400b8a6d00f6083415181330dc61ba438586ab0c1207ec236813f015200cc10e40258742005c0ee8025072e01ec35c809c804b004c1d08015002e0094135876d0e4e0b0c18b4025804a0452019c1dd00661c1c38084770ed205fc2cb403383ba2a54106803f015e1a7c503876d08da165a012c1dd0742005c0198a6d004a08742cb80970edd00ce1d08017005f1ae405340258742005c0128317005e00cc265402f802e0e840128317005e00ce1618706805f18c431980170742009418b834f03ba2a54017855f00c100be1f5868509a2058c5038087010611b43be876308b60cec27b402584320e8400b87230e521c9c69f8025152a132c160800f08da1dcc385845b03f5004e0ee83a1002e0c6c28887230e521c9c35c8a6d004a003c009845b03d500562b18049063a01240178017000a00542f48d2f188a077401b85d5122e1db40428cb4802b1794024801700a201540198015017a30cc023803b182501560028c3d0bca0e540408c3280a317940248017000a00dc2ea86970e0e1ca4028808103323472028c5e5002e16c41ca8a95045e106c0f881ab0a562eca024c00f0c7100be017800f009200142b1831d199901261488017080207741d084cb0e0e1c0435286bb0e4e1da403b807900f608bc18b831b04d616542cb83e909a20d3c20d864d04320d641728427088e122c3a7874d1b7e1abc30486a302fe09c41e181450ce213da017c02f0522003c02484cb0e021da4135864d00b201ca024c00f000a052a017c5e9002e077c01b85d50e0e0c941da806303e207540a9854f036a0602002c001000a00b42f48070800b00142f4830d0a92151c2c18051008e017c0a94005813617a4002805b00e2000432c8001008e00b2014c247009900360b6811f00810016002804900a1001600083e100a2160c002800d00de0062006c0050b06024400080670cda0414006848b00aa00bc03e8c97192a082c3358673005207da03ec58300df17a403e402f8002192a002c001000a01bc01780558b06019c02a810480df00140338001061a0c8c12b802900dd016e2aa805e80ab015422c80bd000217a402d826100d902160ee83a1010a165c1a6808c80ab12b402a40ad813e02ae0b68158812b0fec2ee408b8116153c0da80930d860254511408b8a9e022c13d86c301f5029e3918317013b0cf434c408b83620272004c361035e022c02c8008805700ac27940a581ba0022051c3b90011027613d85768137000403640998bea026a036c64f00d901ce0398cce812f0cf434b401383ba004c288831b0e461ae469f8a6d02b6073c26580ab08da0b0441240958a5e18ac07d408f849a06d450881cd11461cb2046c5cf043501ae4f182c70c5500ee01d806a8103161404040898aaa01aa040c5e5017a01f4008406580ca0272039c55d19a901b60368cbb0ac63342036c55f095d003e0b3800e80d30a3c031400f801e187202cc1af00b204740f9801b0e39018e38386f503b202543b08d7480b30d8412781070872016407380d480b70abc11d80f50e32055414e405580ce03f425282488093160c06140438932012201ac28d078a036c1d581ee8063132c0ee83a10101003e02e805b063e003c36d80210cda15842b2824b0042153c0c88bfd17760754031400f8042001c2a7800f006216b4010824b032207541cc8035025a1c0408c89bf0aca159c6368bf100e6341a018c5ad001e0084125819103aa0e64018803580da07a2018c0e100a9003e02d834100b602240368021049606440ea8567001e00c42b28cfd184a126401a847917ca008402d808d00e6337c2e18c1c8063016c03680890ace003c010824b032207540c980430aca337c5d48cfd00d20c6405281f518be075c0188cf4811b016c2b083b518b901a666f8cfd17ca01cc18c8c5e801f016c00785650db62ea2021c0210496063c03480428113016c1684085802e128a040c12d0e0101d63938d4f002e0e6454540738612378a036c54f00d7008419a40698aaa070407f85550042064406680d303ca029c09d84e3088a11ec0a880f080c7004c23c405d8002193a02dc1110c9d00c6013824b0062064411a825f014d015624c8376809f062c120403184960a5c0184043837e092c0c8818b07ae07b4066823505d203fc039402d805a060a020c00103f900f600b8278807300043304031804e03aa017c1df0c95009e0e180de800b05c4002400980120042012c1dd0cfd006630e861100230044002804280230014165800502a6196404b800502a619640088005004a00646508c89172a00bc64c4019804a0064008800500622e5c6578c8b193609fc01380cf115e02246078ca7089e030450d4031804a0044002855d191a32745cc802f878207e4013822d014a1cd435f808e804b0064008800500d200bc012861e805f0c240594025830e00340128b97181e32bc6458027053632b42f180ad06c2329c1438164804b061c006855d191a2e6460984ed004e1d1c3948605062a0a1c1b08cb28033001430f800500320714008802505c200bc64d827f019d00be2ae8030804b001400c81c5002200945cb8c0f195e326c13f849b07a100960e28031005e09540e485e70ab2009400b82770172057a012c5d1004900c664e817d021500be017801704ee321c227836c805f194c012cc0b070a) (ReplayFast.packedGroup 5 0x10146003c004800d00061674002800700da01a430840058bce178c0a3804300e5000e0028009000e00f40368003003232043328109069a31fc1c883a103ba1704090400380da00340028009000e00f400185410bce178c11f814700e6108c02281d902f60074079859f006a00aa001c06d0006083c00d866d0089000e00480630e4e1aec0ec806d001a0014003803d0612002c1d08011083a000c2a3858301e50046004806d000a001c01e8063069a19944d8830480170c5c0ad834d0cca0c12003c021000e01cc12580090016167400684230a9e06440ea81870b4e167c00e8146801b00042d2400b8002008400380730012002c044814700861692005c0010012005c010800700e6092c036800b0ed62ad414380311986032c629400b828e00041b88005076600241cc80170042001c125806d0016009c2a786cb009e06440c586cf051a07541eb850d0f3208d422281d104de135c1084009800a003c09240058002008c052811100d90006025805d008e0a24000855f008e00146648013196d0006004831d0052014c00685e904ba0964017801107ce013421f8245000201ac00f8033002a06f40ce803b007e0b241ea806702b9005629d801107ce0c7400a80250a5214840248040802b0044023800101d2071400a802c803f0964035802f00220f9c12e831d0bd20014000854d003e00e2014c25904ba00bc00883e7005100ce12c806b005e00441f3825d063a001401981bd006d011e023804b8642026a023c09b000a00042f48259005e0044023801f0a56078c0f881cf0e0e00b403a80e90095011e04d800901360964017801107ce097418e85e9000a000403580470a9a00e64eb8033033a014405b80550156131401f8067024e00e202ac005025603242c340518a9a00142908369008208a42ba833107ba0ffc03280a0808f026c12c806b04ba00bc00883e7009a0c742f480370a76031c02380250a521484020819b015601262608067079202641584025800a00042ee80250af9011e04d8259005e00441f3831d04ba00dc29d80c70bd201340ce803b0336000404d8011063a02ac01f82c900720f541c3815c807f1d5c04f403b8bd214a429080410336130405583c9055100de035804d0bd20014019819d006e079c2ba83f107fe066c0564037800208241b783ef07fa148403286fc8067024c04a857a805f0014000854f00ae06d4047809300d6022c07d807f07f60096104836e8027009400a855f002610940198a95005e132a019c1dd0742005c38387010d761da4536807b04d6165c236865105bd00be1d08017005e0b040128013084a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25352 : (runProg 6 (evenMask 217) (s25352,get4 s25352 0) p25352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5833,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2083,(R Z7170 u123 123),Z2083,Z2083⟩,Z2993⟩,⟨⟨Z306,Z5111,Z306,Z306⟩,⟨(R u96 Z1452 96),(R Z6162 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z7497 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨(R u74 Z605 74),Z5308,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1656 96),(R Z6442 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R Z7772 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3517⟩,⟨⟨Z923,Z5581,Z923,Z923⟩,⟨Z1905,(R Z6746 u123 123),Z1905,Z1905⟩,(R u113 Z2712 113),Z3842⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4889,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1236 96),Z5871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,Z7357,Z2141,Z2141⟩,Z3075⟩,⟨⟨(R Z352 u67 67),Z5160,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),Z6298,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2317,(R Z7548 u119 119),Z2317,Z2317⟩,Z3326⟩,⟨⟨Z664,Z5454,Z664,Z664⟩,⟨Z1751,Z6572,Z1751,Z1751⟩,⟨(R u112 Z2474 112),(R Z7814 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5681,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u6 Z1943 6),Z6839,(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z2770,Z3874⟩⟩,⟨⟨⟨Z152,Z5042,Z152,Z152⟩,⟨(R Z1333 u10 10),Z5992,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2180 74),(R (R Z7393 u119 119) u123 123),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3153⟩,⟨⟨(R u74 Z500 74),Z5217,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1574 32),Z6348,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,(R Z7610 u123 123),Z2345,Z2345⟩,Z3385⟩,⟨⟨Z736,Z5486,Z736,Z736⟩,⟨(R Z1787 u33 33),Z6610,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2515 113),Z3701⟩,⟨⟨Z1029,Z5728,Z1029,Z1029⟩,⟨Z1993,(R Z6883 u123 123),Z1993,Z1993⟩,(R u51 Z2794 51),Z4732⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5072,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1400 89),Z6112,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2230,Z7452,Z2230,Z2230⟩,Z3206⟩,⟨⟨Z530,Z5266,Z530,Z530⟩,⟨(R u32 Z1633 32),(R Z6396 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z7740,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5534,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z6684 u123 123),Z1848,Z1848⟩,(R u51 (R u49 Z2588 49) 51),Z3761⟩,⟨⟨(R u6 Z1115 6),Z5803,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u48 Z2039 48),Z7132,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2927 113),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5848,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7310,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2998⟩,⟨⟨Z319,Z5137,Z319,Z319⟩,⟨(R u21 Z1474 21),Z6254,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2285 112),Z7524,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z622,Z5318,Z622,Z622⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R Z7787 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩,⟨⟨(R Z930 u81 81),Z5585,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1918,(R Z6775 u119 119),Z1918,Z1918⟩,Z2734,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4906,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1245 96),Z5934,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u10 10),Z7365,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u6 Z357 6),Z5183,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u32 Z1532 32),Z6318,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,Z7558,Z2328,Z2328⟩,Z3333⟩,⟨⟨(R Z669 u73 73),Z5461,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1757,Z6584,Z1757,Z1757⟩,⟨(R u112 Z2478 112),(R Z7832 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3641⟩,⟨⟨Z992,Z5697,Z992,Z992⟩,⟨Z1956,(R Z6846 u123 123),Z1956,Z1956⟩,Z2776,Z3878⟩⟩,⟨⟨⟨Z161,Z5057,Z161,Z161⟩,⟨(R u89 Z1340 89),Z6002,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2192,Z7403,Z2192,Z2192⟩,Z3157⟩,⟨⟨(R u74 Z504 74),Z5230,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1581 32),Z6366,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z7623 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3397⟩,⟨⟨Z747,Z5492,Z747,Z747⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6622 u123 123),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u116 (R u113 Z2549 113) 116),Z3708⟩,⟨⟨Z1036,Z5743,Z1036,Z1036⟩,⟨Z2007,(R Z7064 u119 119),Z2007,Z2007⟩,(R u51 Z2804 51),Z4742⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5091,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1424 32),Z6120,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2239 u123 123),(R Z7466 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3211⟩,⟨⟨Z545,Z5279,Z545,Z545⟩,⟨(R u96 Z1643 96),Z6412,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7747,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5541,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1856 116),(R (R Z6694 u119 119) u123 123),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2666 116),Z3810⟩,⟨⟨(R Z1143 u85 85),Z5811,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2048 48),(R Z7143 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 (R u89 Z2939 89) 113),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1215 32),Z5859,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2130,Z7317,Z2130,Z2130⟩,(R u51 Z3007 51)⟩,⟨⟨(R Z326 u5 5),Z5143,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1486 21),(R Z6278 u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2303,Z7534,Z2303,Z2303⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5417,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1723,Z6552,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R (R Z7792 u119 119) u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩,⟨⟨(R Z934 u81 81),Z5624,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1923,Z6796,Z1923,Z1923⟩,Z2754,Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4926,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u89 Z1287 89),Z5960,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2168,(R Z7373 u119 119),Z2168,Z2168⟩,Z3109⟩,⟨⟨(R Z401 u70 70),Z5189,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1547 96),Z6332,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,(R Z7563 u119 119),Z2334,Z2334⟩,Z3341⟩,⟨⟨(R u6 Z680 6),Z5468,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1761,(R Z6588 u119 119),Z1761,Z1761⟩,⟨(R u112 Z2482 112),(R (R Z7849 u119 119) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3658⟩,⟨⟨Z1017,Z5706,Z1017,Z1017⟩,⟨(R Z1972 u70 70),(R Z6859 u119 119),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2780,Z3884⟩⟩,⟨⟨⟨Z180,Z5062,Z180,Z180⟩,⟨(R u74 Z1347 74),(R Z6014 u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2209,Z7410,Z2209,Z2209⟩,Z3176⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5242,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1601 96),Z6374,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R Z7628 u119 119) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3432⟩,⟨⟨Z762,Z5502,Z762,Z762⟩,⟨Z1822,(R Z6640 u119 119),Z1822,Z1822⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5748,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,Z7082,Z2018,Z2018⟩,Z2864,Z4754⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5096,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u32 Z1431 32),Z6138,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z7481 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3225⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5288,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),Z6420,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z7759 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨Z883,Z5560,Z883,Z883⟩,⟨Z1871,Z6708,Z1871,Z1871⟩,(R u116 Z2673 116),Z3823⟩,⟨⟨Z1148,Z5815,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z7156 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2962,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4870,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1221 32),Z5865,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2135 u73 73),(R Z7328 u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3018⟩,⟨⟨(R Z347 u67 67),Z5147,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1505 89),(R Z6288 u123 123),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2312,Z7539,Z2312,Z2312⟩,Z3321⟩,⟨⟨Z652,Z5427,Z652,Z652⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6564 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z7801 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3617⟩,⟨⟨(R u51 Z955 51),Z5652,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u6 Z1931 6),(R Z6804 u123 123),(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R (R Z2759 u50 50) u53 53),Z3869⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4961,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5976,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u74 Z2172 74),(R Z7388 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3132⟩,⟨⟨(R u74 Z496 74),Z5208,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1558 96),Z6340,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z7595 u123 123),Z2341,Z2341⟩,Z3375⟩,⟨⟨(R u74 Z716 74),Z5478,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1772,Z6598,Z1772,Z1772⟩,(R u112 Z2487 112),Z3666⟩,⟨⟨(R u116 Z1022 116),Z5721,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1976 u70 70),Z6877,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2784,Z4236⟩⟩,⟨⟨⟨Z187,Z5068,Z187,Z187⟩,⟨(R u89 Z1388 89),(R Z6024 u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2219,Z7445,Z2219,Z2219⟩,Z3182⟩,⟨⟨Z517,Z5261,Z517,Z517⟩,⟨(R u96 Z1605 96),(R Z6388 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z7733,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩,⟨⟨Z773,Z5506,Z773,Z773⟩,⟨(R Z1844 u52 52),Z6650,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u113 Z2557 113),Z3757⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5788,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R Z2027 u119 119),(R Z7093 u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u116 Z2879 116),Z4762⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z5104,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u96 Z1445 96),Z6152,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z7486 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3253⟩,⟨⟨(R Z588 u10 10),Z5303,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1652 96),(R Z6434 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R (R Z7764 u119 119) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3500⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5565,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6734,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u116 (R Z2677 u115 115) 116),Z3829⟩,⟨⟨(R u21 Z1164 21),Z5828,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2071 112),Z7166,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2985,Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4812,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5834,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2084,(R Z7172 u123 123),Z2084,Z2084⟩,Z2994⟩,⟨⟨Z308,Z5114,Z308,Z308⟩,⟨(R u96 Z1456 96),(R Z6164 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7499 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z616,Z5309,Z616,Z616⟩,⟨(R u96 Z1657 96),(R Z6444 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z7774 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩,⟨⟨Z924,Z5582,Z924,Z924⟩,⟨Z1906,Z6765,Z1906,Z1906⟩,(R u113 Z2713 113),Z3848⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4900,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1238 96),Z5872,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,(R Z7358 u119 119),Z2144,Z2144⟩,(R Z3077 u52 52)⟩,⟨⟨Z353,Z5164,Z353,Z353⟩,⟨(R u32 Z1522 32),Z6310,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,(R Z7550 u123 123),Z2319,Z2319⟩,Z3327⟩,⟨⟨(R Z665 u73 73),Z5455,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1753,Z6574,Z1753,Z1753⟩,⟨(R u112 Z2475 112),(R Z7817 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3635⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5684,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1951,Z6840,Z1951,Z1951⟩,Z2773,Z3875⟩⟩,⟨⟨⟨Z158,Z5053,Z158,Z158⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5994,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u74 Z2182 74),(R Z7395 u123 123),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3154⟩,⟨⟨(R u74 Z501 74),Z5220,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1575 32),Z6350,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,Z7613,Z2346,Z2346⟩,Z3393⟩,⟨⟨Z737,Z5487,Z737,Z737⟩,⟨Z1796,(R Z6614 u119 119),Z1796,Z1796⟩,(R u113 Z2516 113),Z3703⟩,⟨⟨(R u116 Z1030 116),Z5730,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1994,Z7054,Z1994,Z1994⟩,Z2795,Z4733⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5077,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1411 u123 123),Z6114,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2233,(R Z7457 u119 119),Z2233,Z2233⟩,Z3207⟩,⟨⟨(R Z536 u9 9),Z5267,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1636 32),Z6398,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z7741,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1850 116),Z6686,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u51 (R u49 Z2589 49) 51),Z3762⟩,⟨⟨Z1134,Z5807,Z1134,Z1134⟩,⟨(R u48 Z2044 48),(R Z7133 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 (R u89 Z2928 89) 113),Z4773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4825,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1206 32),Z5849,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7312,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u51 Z3004 51)⟩,⟨⟨Z320,Z5138,Z320,Z320⟩,⟨(R u21 Z1475 21),Z6260,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2295,(R Z7527 u119 119),Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z628,Z5362,Z628,Z628⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2456 48),Z7788,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3536⟩,⟨⟨(R Z931 u81 81),Z5586,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1919,(R Z6777 u123 123),Z1919,Z1919⟩,Z2748,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4910,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1247 96),(R Z5938 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,(R Z7366 u119 119),Z2164,Z2164⟩,(R Z3101 u123 123)⟩,⟨⟨(R u6 Z365 6),Z5184,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u32 Z1534 32),Z6322,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R Z7559 u123 123),Z2330,Z2330⟩,Z3335⟩,⟨⟨(R Z670 u73 73),Z5462,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1758,(R Z6585 u119 119),Z1758,Z1758⟩,⟨(R u112 Z2479 112),(R (R Z7844 u119 119) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩,⟨⟨(R Z1014 u52 52),Z5701,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1958,(R Z6852 u119 119),Z1958,Z1958⟩,Z2777,Z3879⟩⟩,⟨⟨⟨Z164,Z5058,Z164,Z164⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6004,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2203,Z7404,Z2203,Z2203⟩,Z3158⟩,⟨⟨(R u74 Z505 74),Z5231,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1582 32),Z6368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z7624,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3399⟩,⟨⟨Z748,Z5493,Z748,Z748⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6624 u123 123),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u116 (R u113 Z2550 113) 116),Z3710⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5744,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2010,(R Z7066 u123 123),Z2010,Z2010⟩,(R u51 Z2805 51),Z4746⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5092,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1425 32),Z6130,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u123 123),(R Z7470 u119 119),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3222⟩,⟨⟨Z548,Z5280,Z548,Z548⟩,⟨(R u96 Z1645 96),Z6414,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R Z7750 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5550,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1860 116),(R (R Z6696 u119 119) u123 123),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2670 116),Z3813⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5812,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u48 Z2050 48),(R Z7148 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2946,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1216 32),Z5860,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2131 u73 73),(R Z7318 u123 123),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3009⟩,⟨⟨Z329,Z5144,Z329,Z329⟩,⟨(R u89 Z1498 89),(R Z6280 u119 119),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2305,(R Z7535 u119 119),Z2305,Z2305⟩,Z3317⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5420,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6554 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7793 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨Z936,Z5648,Z936,Z936⟩,⟨Z1924,Z6797,Z1924,Z1924⟩,(R (R Z2755 u50 50) u53 53),Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4932,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u89 Z1293 89),Z5968,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u74 Z2169 74),(R Z7375 u123 123),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3115⟩,⟨⟨(R Z403 u70 70),Z5192,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1548 96),(R Z6334 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R Z7564 u123 123),Z2338,Z2338⟩,Z3352⟩,⟨⟨(R Z694 u10 10),Z5473,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1762,Z6592,Z1762,Z1762⟩,⟨(R u112 Z2483 112),(R (R Z7851 u119 119) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩,⟨⟨Z1018,Z5707,Z1018,Z1018⟩,⟨(R Z1973 u70 70),(R Z6861 u123 123),(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z2781,Z3886⟩⟩,⟨⟨⟨Z184,Z5064,Z184,Z184⟩,⟨(R u74 Z1353 74),(R Z6016 u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2211,Z7418,Z2211,Z2211⟩,Z3179⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5253,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1602 96),Z6382,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z7629 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3433⟩,⟨⟨Z765,Z5503,Z765,Z765⟩,⟨Z1833,Z6644,Z1833,Z1833⟩,(R u113 Z2554 113),Z3733⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5749,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2021,Z7085,Z2021,Z2021⟩,(R Z2865 u52 52),Z4757⟩⟩,⟨⟨⟨(R u6 Z263 6),Z5097,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u32 Z1432 32),Z6142,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z7483 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3228⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5291,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1649 96),Z6422,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z7760,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3491⟩,⟨⟨(R Z904 u17 17),Z5561,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1873,(R Z6710 u123 123),Z1873,Z1873⟩,(R u116 Z2674 116),Z3826⟩,⟨⟨(R u21 Z1149 21),Z5816,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2065 112),(R Z7163 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2965,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4875,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1229 96),Z5868,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z7330 u123 123),Z2136,Z2136⟩,(R Z3022 u57 57)⟩,⟨⟨(R Z348 u67 67),Z5148,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1511 89),Z6292,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2313,(R Z7542 u119 119),Z2313,Z2313⟩,Z3322⟩,⟨⟨Z653,Z5429,Z653,Z653⟩,⟨(R (R Z1737 u33 33) u50 50),Z6566,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7809,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩,⟨⟨(R Z957 u17 17),Z5671,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u6 Z1933 6),Z6805,(R u6 Z1933 6),(R u6 Z1933 6)⟩,Z2764,Z3870⟩⟩,⟨⟨⟨Z141,Z4978,Z141,Z141⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5978,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2176,Z7389,Z2176,Z2176⟩,Z3133⟩,⟨⟨(R u74 Z497 74),Z5211,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),(R Z6342 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R Z7601 u119 119),Z2342,Z2342⟩,Z3378⟩,⟨⟨(R Z721 u70 70),Z5479,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u51 Z1773 51),Z6600,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2507 113),Z3668⟩,⟨⟨(R u116 Z1024 116),Z5723,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1977,(R (R Z6879 u119 119) u123 123),Z1977,Z1977⟩,Z2785,Z4512⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5069,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1394,Z6026,Z1394,Z1394⟩,⟨Z2224,Z7446,Z2224,Z2224⟩,Z3184⟩,⟨⟨Z518,Z5263,Z518,Z518⟩,⟨(R u96 Z1606 96),Z6390,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z7736,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439⟩,⟨⟨Z774,Z5507,Z774,Z774⟩,⟨Z1845,Z6652,Z1845,Z1845⟩,(R u113 Z2558 113),Z3758⟩,⟨⟨(R u21 Z1102 21),Z5792,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2028 u119 119),Z7094,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u116 Z2885 116),Z4763⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z5106,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u96 Z1446 96),(R Z6154 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z7488 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨Z590,Z5304,Z590,Z590⟩,⟨(R u96 Z1653 96),(R Z6435 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z7765 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5577,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1899,Z6735,Z1899,Z1899⟩,(R u116 (R Z2678 u115 115) 116),Z3830⟩,⟨⟨Z1173,Z5830,Z1173,Z1173⟩,⟨(R u112 Z2073 112),(R Z7167 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2988,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5836,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7303 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2995⟩,⟨⟨Z309,Z5122,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6166,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7522,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z618,Z5310,Z618,Z618⟩,⟨(R u96 Z1658 96),Z6448,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z7778 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3522⟩,⟨⟨Z926,Z5583,Z926,Z926⟩,⟨Z1911,Z6766,Z1911,Z1911⟩,(R u113 Z2724 113),Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4903,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1242 96),Z5895,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2153,(R Z7360 u123 123),Z2153,Z2153⟩,(R Z3078 u52 52)⟩,⟨⟨(R u6 Z354 6),Z5173,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1523 32),Z6314,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z7551,Z2326,Z2326⟩,Z3328⟩,⟨⟨(R Z666 u73 73),Z5459,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1755,Z6576,Z1755,Z1755⟩,⟨(R u112 Z2476 112),(R (R Z7828 u119 119) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3637⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5692,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1953,Z6843,Z1953,Z1953⟩,Z2774,Z3876⟩⟩,⟨⟨⟨Z159,Z5054,Z159,Z159⟩,⟨(R u89 Z1337 89),Z5996,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2183,(R Z7397 u123 123),Z2183,Z2183⟩,Z3155⟩,⟨⟨(R u74 Z502 74),Z5221,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1576 32),Z6362,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,(R Z7614 u119 119),Z2347,Z2347⟩,Z3394⟩,⟨⟨Z739,Z5490,Z739,Z739⟩,⟨(R Z1812 u115 115),(R Z6616 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2518 113),Z3704⟩,⟨⟨(R u116 Z1031 116),Z5731,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1996,Z7055,Z1996,Z1996⟩,Z2796,Z4736⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5083,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1419 32),Z6116,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R Z7459 u123 123),Z2237,Z2237⟩,Z3208⟩,⟨⟨(R Z538 u9 9),Z5272,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1640 32),Z6400,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),(R Z7744 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1852 116),Z6688,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u51 (R u49 Z2590 49) 51),Z3763⟩,⟨⟨Z1139,Z5809,Z1139,Z1139⟩,⟨(R u48 Z2045 48),(R Z7135 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2936 113),Z4775⟩⟩⟩,⟨⟨⟨⟨Z35,Z4848,Z35,Z35⟩,⟨(R u32 Z1209 32),Z5852,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,Z7315,Z2110,Z2110⟩,Z3005⟩,⟨⟨(R Z322 u5 5),Z5139,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1476,Z6268,Z1476,Z1476⟩,⟨Z2300,(R Z7529 u123 123),Z2300,Z2300⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z634,Z5368,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6542,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7789 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3564⟩,⟨⟨(R Z932 u81 81),Z5597,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1920,(R Z6789 u119 119),Z1920,Z1920⟩,Z2749,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4912,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u89 Z1281 89),Z5951,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u74 Z2166 74),(R Z7368 u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3105⟩,⟨⟨(R u6 Z366 6),Z5185,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u32 Z1535 32),Z6324,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z7561 u119 119),Z2332,Z2332⟩,Z3337⟩,⟨⟨Z671,Z5463,Z671,Z671⟩,⟨Z1759,(R Z6586 u119 119),Z1759,Z1759⟩,⟨(R u112 Z2480 112),(R Z7845 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3653⟩,⟨⟨(R Z1015 u52 52),Z5704,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1967,(R Z6854 u123 123),Z1967,Z1967⟩,Z2778,Z3880⟩⟩,⟨⟨⟨Z165,Z5060,Z165,Z165⟩,⟨(R u89 Z1342 89),Z6010,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2204,(R Z7407 u119 119),Z2204,Z2204⟩,Z3163⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5234,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1599 96),Z6370,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z7625 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨Z749,Z5499,Z749,Z749⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,(R u116 (R u113 Z2551 113) 116),Z3712⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5745,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2014,(R Z7078 u119 119),Z2014,Z2014⟩,Z2807,Z4751⟩⟩,⟨⟨⟨(R u6 Z258 6),Z5093,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u32 Z1426 32),Z6132,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u123 123),(R Z7472 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3223⟩,⟨⟨Z557,Z5281,Z557,Z557⟩,⟨(R u96 Z1646 96),Z6416,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R Z7752 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5558,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1863 116),(R Z6700 u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2671 116),Z3816⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5813,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2058 112),(R Z7150 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2958,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u32 Z1218 32),Z5862,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2133 u73 73),Z7319,(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R u51 Z3016 51)⟩,⟨⟨Z330,Z5145,Z330,Z330⟩,⟨(R u89 Z1499 89),Z6284,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2306,(R Z7537 u123 123),Z2306,Z2306⟩,Z3318⟩,⟨⟨Z646,Z5422,Z646,Z646⟩,⟨(R Z1734 u33 33),(R Z6556 u119 119),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2466 48),(R Z7796 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3615⟩,⟨⟨(R u51 Z943 51),Z5649,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u6 Z1928 6),Z6799,(R u6 Z1928 6),(R u6 Z1928 6)⟩,(R (R Z2756 u50 50) u53 53),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4955,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5970,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2170,(R Z7379 u119 119),Z2170,Z2170⟩,Z3121⟩,⟨⟨Z404,Z5197,Z404,Z404⟩,⟨(R u96 Z1549 96),(R Z6336 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,(R Z7566 u123 123),Z2339,Z2339⟩,Z3359⟩,⟨⟨(R u74 Z703 74),Z5476,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1763,(R Z6594 u123 123),Z1763,Z1763⟩,⟨(R u112 Z2484 112),(R Z7852 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩,⟨⟨(R u116 Z1019 116),Z5712,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1974 u70 70),(R Z6865 u119 119),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2782,Z4148⟩⟩,⟨⟨⟨Z185,Z5065,Z185,Z185⟩,⟨Z1360,Z6020,Z1360,Z1360⟩,⟨Z2214,(R Z7419 u119 119),Z2214,Z2214⟩,Z3180⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5258,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1603 96),Z6384,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z7630 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨Z767,Z5504,Z767,Z767⟩,⟨(R Z1839 u52 52),(R Z6646 u123 123),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u113 Z2555 113),Z3735⟩,⟨⟨Z1095,Z5750,Z1095,Z1095⟩,⟨(R Z2024 u119 119),Z7090,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z2866 u52 52),Z4758⟩⟩,⟨⟨⟨(R u6 Z267 6),Z5100,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u96 Z1440 96),Z6144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R Z7484 u119 119) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3234⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5293,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1650 96),Z6430,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z7761 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5563,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6712 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u116 (R Z2675 u115 115) 116),Z3827⟩,⟨⟨(R u21 Z1160 21),Z5825,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2067 112),Z7164,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2971 u50 50) u57 57),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1232 96),Z5869,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,Z7353,Z2138,Z2138⟩,Z3052⟩,⟨⟨(R Z349 u67 67),Z5152,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1516 u85 85),Z6294,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2314,(R Z7544 u123 123),Z2314,Z2314⟩,Z3323⟩,⟨⟨Z654,Z5430,Z654,Z654⟩,⟨Z1749,Z6568,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R Z7810 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩,⟨⟨Z967,Z5678,Z967,Z967⟩,⟨(R u6 Z1934 6),(R Z6814 u119 119),(R u6 Z1934 6),(R u6 Z1934 6)⟩,Z2768,Z3871⟩⟩,⟨⟨⟨Z146,Z5001,Z146,Z146⟩,⟨Z1307,Z5980,Z1307,Z1307⟩,⟨(R u74 Z2177 74),(R Z7390 u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3140⟩,⟨⟨(R u74 Z498 74),Z5213,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1560 96),(R Z6344 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,(R Z7603 u123 123),Z2343,Z2343⟩,Z3380⟩,⟨⟨Z724,Z5480,Z724,Z724⟩,⟨(R u51 Z1775 51),Z6602,(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u113 Z2508 113),Z3670⟩,⟨⟨(R u116 Z1025 116),Z5724,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1989,(R Z6880 u119 119),Z1989,Z1989⟩,Z2786,Z4536⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5070,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1397 89),Z6108,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2226,(R Z7449 u119 119),Z2226,Z2226⟩,Z3189⟩,⟨⟨Z519,Z5264,Z519,Z519⟩,⟨(R u32 Z1628 32),Z6392,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z7737 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨Z775,Z5508,Z775,Z775⟩,⟨Z1846,(R Z6676 u119 119),Z1846,Z1846⟩,(R u51 (R u49 Z2586 49) 51),Z3759⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5794,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u48 Z2035 48),(R Z7103 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2890 u119 119),Z4765⟩⟩,⟨⟨⟨Z300,Z5107,Z300,Z300⟩,⟨(R u96 Z1450 96),(R Z6156 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z7491,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z591 u10 10),Z5305,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1654 96),(R Z6436 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z7768 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3514⟩,⟨⟨Z920,Z5579,Z920,Z920⟩,⟨Z1900,Z6738,Z1900,Z1900⟩,(R u116 (R Z2679 u115 115) 116),Z3831⟩,⟨⟨Z1180,Z5831,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R (R Z7168 u119 119) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2990,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u119 119),Z5837,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7305 u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2997⟩,⟨⟨Z310,Z5133,Z310,Z310⟩,⟨Z1466,Z6168,Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z7523,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z621,Z5312,Z621,Z621⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7780 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨Z927,Z5584,Z927,Z927⟩,⟨Z1912,Z6769,Z1912,Z1912⟩,(R (R Z2731 u85 85) u119 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4904,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1244 96),Z5915,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2159 u10 10),Z7362,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u6 Z356 6),Z5178,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u32 Z1531 32),Z6316,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,(R Z7557 u119 119),Z2327,Z2327⟩,Z3331⟩,⟨⟨(R Z667 u73 73),Z5460,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1756,Z6582,Z1756,Z1756⟩,⟨(R u112 Z2477 112),(R Z7829 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3639⟩,⟨⟨Z989,Z5693,Z989,Z989⟩,⟨Z1955,(R Z6844 u119 119),Z1955,Z1955⟩,Z2775,Z3877⟩⟩,⟨⟨⟨Z160,Z5056,Z160,Z160⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5998,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2189,Z7401,Z2189,Z2189⟩,Z3156⟩,⟨⟨(R u74 Z503 74),Z5224,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1578 32),Z6364,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z7616 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3395⟩,⟨⟨Z740,Z5491,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),Z6620,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3706⟩,⟨⟨(R u116 Z1034 116),Z5733,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2004,Z7058,Z2004,Z2004⟩,Z2797,Z4737⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5088,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),Z6118,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u123 123),(R Z7464 u119 119),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3210⟩,⟨⟨Z544,Z5277,Z544,Z544⟩,⟨(R u32 Z1642 32),Z6410,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7746 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5540,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1854 116),(R Z6692 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u51 (R u49 Z2591 49) 51),Z3764⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5810,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u48 Z2047 48),(R Z7141 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 (R u89 Z2937 89) 113),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u32 Z1210 32),Z5858,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2121,(R Z7316 u119 119),Z2121,Z2121⟩,Z3006⟩,⟨⟨(R Z323 u5 5),Z5141,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1480 21),Z6276,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2302,Z7530,Z2302,Z2302⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5414,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1712,Z6550,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z7791 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3566⟩,⟨⟨(R Z933 u81 81),Z5603,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1922,(R Z6791 u123 123),Z1922,Z1922⟩,Z2750,Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4916,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 Z1284 89),Z5958,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2167,Z7369,Z2167,Z2167⟩,Z3108⟩,⟨⟨Z378,Z5186,Z378,Z378⟩,⟨(R u96 Z1546 96),Z6330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,(R (R Z7562 u119 119) u123 123),Z2333,Z2333⟩,Z3339⟩,⟨⟨(R u6 Z679 6),Z5464,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1760,(R Z6587 u119 119),Z1760,Z1760⟩,⟨(R u112 Z2481 112),(R Z7848 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨Z1016,Z5705,Z1016,Z1016⟩,⟨Z1971,Z6855,Z1971,Z1971⟩,Z2779,Z3881⟩⟩,⟨⟨⟨Z178,Z5061,Z178,Z178⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6012,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2205,(R Z7409 u123 123),Z2205,Z2205⟩,Z3175⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5236,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1600 96),Z6372,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z7627 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z761,Z5501,Z761,Z761⟩,⟨Z1820,(R Z6638 u119 119),Z1820,Z1820⟩,(R u116 (R u113 Z2552 113) 116),Z3715⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5746,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,(R Z7080 u123 123),Z2016,Z2016⟩,Z2840,Z4753⟩⟩,⟨⟨⟨(R u6 Z261 6),Z5094,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u32 Z1430 32),Z6134,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),(R Z7479 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3224⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5286,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),Z6418,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z7753,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5559,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,(R Z6704 u123 123),Z1866,Z1866⟩,(R u116 Z2672 116),Z3817⟩,⟨⟨(R Z1147 u70 70),Z5814,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2061 112),(R Z7154 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2959,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4868,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u32 Z1219 32),Z5864,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2134 u73 73),Z7327,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R u51 Z3017 51)⟩,⟨⟨Z336,Z5146,Z336,Z336⟩,⟨(R u89 Z1504 89),(R Z6286 u123 123),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2309,Z7538,Z2309,Z2309⟩,Z3319⟩,⟨⟨Z648,Z5423,Z648,Z648⟩,⟨(R (R Z1735 u33 33) u50 50),Z6560,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z7799 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3616⟩,⟨⟨(R u51 Z946 51),Z5650,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1930,(R Z6802 u119 119),Z1930,Z1930⟩,(R (R Z2757 u50 50) u53 53),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4957,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5974,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u74 Z2171 74),(R Z7381 u123 123),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z405 u70 70),Z5203,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1556 96),Z6338,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R Z7593 u119 119),Z2340,Z2340⟩,Z3372⟩,⟨⟨(R u74 Z704 74),Z5477,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1765,(R Z6596 u123 123),Z1765,Z1765⟩,(R u112 Z2485 112),Z3665⟩,⟨⟨Z1021,Z5720,Z1021,Z1021⟩,⟨(R Z1975 u70 70),Z6875,(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2783,Z4172⟩⟩,⟨⟨⟨Z186,Z5066,Z186,Z186⟩,⟨Z1380,(R Z6022 u123 123),Z1380,Z1380⟩,⟨Z2217,(R Z7421 u123 123),Z2217,Z2217⟩,Z3181⟩,⟨⟨Z512,Z5259,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z6386 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z7632 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩,⟨⟨Z771,Z5505,Z771,Z771⟩,⟨(R Z1843 u52 52),(R Z6648 u123 123),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u113 Z2556 113),Z3756⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z5785,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2025,(R Z7091 u119 119),Z2025,Z2025⟩,(R u116 Z2878 116),Z4760⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z5101,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u96 Z1444 96),Z6150,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7485 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3236⟩,⟨⟨Z565,Z5298,Z565,Z565⟩,⟨(R u96 Z1651 96),(R Z6433 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2427,Z7762,Z2427,Z2427⟩,Z3496⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5564,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6732,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u116 (R Z2676 u115 115) 116),Z3828⟩,⟨⟨(R u21 Z1161 21),Z5827,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2070 112),(R Z7165 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2984,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1235 96),Z5870,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2139,Z7354,Z2139,Z2139⟩,Z3056⟩,⟨⟨(R Z351 u67 67),Z5157,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1520 32),Z6296,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z7545,Z2315,Z2315⟩,Z3325⟩,⟨⟨Z660,Z5453,Z660,Z660⟩,⟨Z1750,Z6570,Z1750,Z1750⟩,⟨(R u112 Z2473 112),(R (R Z7813 u119 119) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5679,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u6 Z1937 6),(R Z6816 u123 123),(R u6 Z1937 6),(R u6 Z1937 6)⟩,Z2769,Z3872⟩⟩,⟨⟨⟨Z148,Z5007,Z148,Z148⟩,⟨(R (R Z1330 u10 10) u25 25),Z5990,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2179,(R Z7392 u119 119),Z2179,Z2179⟩,Z3152⟩,⟨⟨(R u74 Z499 74),Z5216,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1573 32),Z6346,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,(R Z7608 u119 119),Z2344,Z2344⟩,Z3384⟩,⟨⟨Z735,Z5484,Z735,Z735⟩,⟨Z1783,Z6604,Z1783,Z1783⟩,(R u113 Z2509 113),Z3697⟩,⟨⟨Z1027,Z5727,Z1027,Z1027⟩,⟨Z1990,(R Z6881 u123 123),Z1990,Z1990⟩,(R u51 Z2792 51),Z4720⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5071,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 Z1398 89),Z6110,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2228,(R Z7451 u123 123),Z2228,Z2228⟩,Z3201⟩,⟨⟨Z522,Z5265,Z522,Z522⟩,⟨(R u32 Z1629 32),(R Z6394 u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z7739 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩,⟨⟨Z777,Z5520,Z777,Z777⟩,⟨(R u116 Z1847 116),Z6680,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u51 (R u49 Z2587 49) 51),Z3760⟩,⟨⟨(R u6 Z1114 6),Z5801,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u48 Z2038 48),(R Z7105 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2924 113),Z4767⟩⟩,⟨⟨⟨Z305,Z5110,Z305,Z305⟩,⟨(R u96 Z1451 96),Z6160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z7496,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u74 Z593 74),Z5306,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1655 96),Z6440,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7771,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3515⟩,⟨⟨Z921,Z5580,Z921,Z921⟩,⟨Z1901,(R Z6744 u119 119),Z1901,Z1901⟩,(R u116 Z2680 116),Z3832⟩,⟨⟨(R Z1195 u85 85),Z5832,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2076 112),(R Z7169 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2991,Z4808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25352 ok25352)
